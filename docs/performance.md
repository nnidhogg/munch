# **Why Munch Is Fast**

[benchmarks.md](benchmarks.md) documents the mechanisms and the measured numbers. This note explains why a library this
small can outrun engines orders of magnitude larger: it gets to cheat in a way general-purpose engines cannot. It knows
the entire matching problem before the first byte of input arrives, and it spends all of its complexity at build time so
that almost nothing is left to do per byte. The size is not a paradox; it is the mechanism.

## **The Problem Is Radically Narrower**

General regex engines solve a huge problem: capture groups, backreferences, lookarounds, Unicode properties, unanchored
searching, submatch extraction. Those features force runtime interpretation of pattern structure, and every one of them
costs something at every match call. munch solves exactly one problem: longest-match, anchored, byte-oriented
tokenization with a token set fixed before matching begins. The code paths that make general engines slow at lexing
simply do not exist here. In the comparison of [benchmarks.md](benchmarks.md), where the corpus averages under two bytes
per token, most of the gap to the general-purpose engines is *them paying for generality*, re-entering a full match API
at every token boundary.

## **Every Decision Is Made Once, in `build()`**

The pipeline (Thompson construction, subset construction, minimization, run per pattern and then once more for the
combined lexer) is where alternation, ambiguity, and priority get dissolved rather than deferred. After the final
determinization there is no "try the keyword branch, then the identifier branch": all registered token patterns are
matched simultaneously by one automaton, so adding tokens costs nothing at match time. Priorities are baked into the
accept table; longest-match is just "remember the last accepting state and keep reading." Construction is a one-time
cost, paid when the lexer is built and never again.

## **The Hot Loop Is Engineered Down to Its Serial Dependency Chain**

A DFA's speed is fundamentally limited by one thing: the next state depends on the current state, a serial chain of
dependent table reads. Everything else in the simulator is arranged to stay off that chain:

- **Symbol equivalence classes** collapse the 256 possible byte values into the handful of columns the automaton
  actually distinguishes, so the whole transition table stays cache-resident.
- **The row-per-class layout** makes the row offset depend only on the input byte, which is known before the current
  state is. The CPU computes the offset in parallel with the previous transition instead of after it.
- **Narrow table entries** (`uint32_t` states, `uint8_t` classes) double what fits in each cache level.

Per input byte, the work is one 256-entry offset read, one transition read, a one-byte accept-flag probe, and two
compares; the matched token itself is resolved once after the scan. No allocation, no dispatch, no interpretation, and
no data-dependent branching beyond the dead-state exit and the accept check.

## **Data Beats Code**

CTRE, the closest competitor in the benchmark, also compiles the token set ahead of time, but it compiles the *regex
structure* into code: the alternation over token kinds still exists at runtime as branches to try, and which alternative
matched must be discovered per token. Determinization erases the alternation entirely. A data-driven table walk has no
alternation branches to mispredict, and the equivalence classes keep the table small enough that memory latency does not
take back what branch elimination won.

## **What Beats It, and What That Buys**

Lexer-specialized code generators beat this design, and the margin grows with token length. logos, the Rust lexer
generator, is measured in tools/benchmark/rust on byte-identical ports of the benchmark's two corpora, validated to
produce the same token stream to the token: across measurement sessions it runs from under ten percent to roughly a
quarter ahead of the whole-input `tokenize_all()` entry point on dense input and forty to sixty percent ahead on
source-shaped input, and CTRE overtakes on the source-shaped corpus as well; re2c occupies the same class for C.
munch's own throughput is nearly identical on both corpus shapes, which is the table model's signature: it pays per
byte, so token length neither helps nor hurts it, while generated code consumes multi-byte runs. Within munch's own
class the lead survives falsification: even with regex-automata steelmanned through its low-level automaton walk
rather than its search API, munch measures about one and a half times ahead on the dense corpus and forty percent on
the source one in the archived session, and further ahead of lexertl. They win by escaping the one cost the table
model cannot shed: a table walk performs one dependent load per input byte, a serial chain of L1 latencies, while
generated code fuses multi-byte consumption into the matcher, comparing whole keywords at once and eating identifier
runs without a per-byte state step.

That chain is untouchable from inside the loop, and this was measured rather than assumed: packing the accept
flag into the transition entry put one extra mask on the chain and lost about ten percent, and consuming
self-loop runs against a per-state bitmask lost far more, because realistic runs are a few bytes long and every
run ended in a mispredicted exit branch.

The SIMD form of that run consumer was then built, measured, and reverted as well. The build certified at construction
time every state whose self-loop bytes form at most four contiguous ranges, probed ahead of the cursor to filter out
short runs, and classified sixteen bytes per vector compare to find each run's end, with the token stream proven
identical by the test suite. It lost on both corpora however the attempt was triggered: fired on every byte of an
accelerated state it measured 202.4 MiB/s dense and 366.2 source against 651.7 and 629.0 serial, and fired once per run
entry it recovered only to 241.6 and 398.2. The arithmetic behind the failure is structural rather than a tuning miss:
on input averaging under two bytes per token, roughly seventy percent of tokens enter an accelerable state, so the
attempt runs about four times per ten bytes, and any trigger that reads data before deciding, whether the acceleration
entry or a probe byte, hangs a late-resolving data-dependent branch on nearly every token. The mispredictions cost more
than the skipped table steps return. Hyperscan and regex-automata ship exactly this acceleration, but certify it only
for states whose loop sets span nearly the whole byte alphabet, string literal and comment bodies, where every run is
structurally long and the short-run gamble cannot arise; a lexical token set of identifiers, numbers, and whitespace
contains no such state. The conclusion is the same one the interleaving experiment reached from the other side: the
table model wins by making no data-dependent bets, and every acceleration is a bet.

What could still close the gap is a code-generating backend, and that trades away the property this design
exists for: the code generators freeze the token set at compile time, while munch builds lexers at run time from
ordinary values, which is what lets a driver hold several lexers as modes, and lets a language be defined by
data rather than by a build step.

## **Branches, Not Conditional Moves, on the Accept Path**

Clang 19 used to build this loop at less than half of GCC's throughput, and the deficit had a telling shape: a constant
four nanoseconds per token, indifferent to token length. The disassembly showed why. Clang if-converted the accept
bookkeeping, the two updates recording the last accepting state, into conditional moves, making the accepted length
data-dependent on every state load of the token. The next token cannot start until its predecessor's length resolves, so
under conditional moves that start waited out the full load chain of the prior token; as a correctly predicted branch
the same bookkeeping avoids extending the dependency chain, mispredicts rarely on real token structure, and lets
speculation overlap consecutive tokens in the out-of-order window. This is the same mechanism the lane interleaving
post-mortem identified: the reset to the start state cuts the serial chain at each token boundary and the processor
overlaps the chains itself. Here the compiler had quietly welded the chains back together. An empty asm statement in the
branch body now blocks the conversion, with a comment carrying the reasoning; alongside a 64-bit scan state that spares
a per-byte zero-extension, Clang went from 211 to 475 MiB/s in the isolating experiment and from 236 to 498 MiB/s in the
benchmark, within ten percent of GCC, which itself moved nowhere. The compilers now agree closely enough that the
published numbers describe the library rather than the toolchain.

## **Construction at Unicode Scale**

The runtime loop never paid for Unicode, but construction did, and the XID identifier classes made it measurable: an
identifier pattern over the two generated property tables expands to an NFA of roughly 55,000 transitions, and
determinizing it took 230 seconds. Two structural faults in subset construction carried almost all of it. The walk
advanced once per state-symbol *pair* rather than per distinct symbol, and the states of a byte-expanded class share
their symbols almost entirely, so the same transition was recomputed thousands of times per set; epsilon closures were
recomputed from scratch inside every advance. Deduplicating symbols and memoizing per-state closures brought 230 s to 34
s. The remaining cost was the set representation itself: reachable sets hold over a thousand members, and node-based
sets pay an allocation and a hash per element. Rebuilding the construction over dense bit sets, with closures stored as
member lists and set identity as a hash of words, brought 34 s to 0.6 s, 372 times faster than the starting point. The
keyword-scale build fell from 33 ms to 27 ms as a side effect, and the construction benchmark's XID grammar, its
identifier with a number and a whitespace run, lands at 485 DFA states, small enough that the runtime story is
unchanged. Registration had its own quadratic: lowering a choice folded pairwise unions, copying the accumulated
automaton once per alternative and chaining one extra start state each; an n-ary union under a single fresh start state
(`merge_all`) registers the XID identifier pattern in 72 ms where the fold took over a second, and the shorter epsilon
chains cut determinization further, 0.6 s to 0.45 s. The construction figures are tracked by `register/xid`,
`build/xid`, and `total/xid` in the benchmark alongside `build/keywords`, and `lexer_all/xid` runs the Greek-identifier
input through the UTF-8 scenario's grammar with the XID identifier in place of its Greek range: it tracks the
hand-rolled `lexer_all/utf8` scenario within noise (515.8 against 523.8 MiB/s median in one same-session pair): the
property adds no Unicode-specific per-byte work, and its runtime impact is limited to the resulting DFA and table size,
which for these grammars stay cache-resident.

Bit sets cost memory in turn. A key with a bit for every NFA state, held once for every DFA state, grows with the
product of the two counts, and in a large union of literals both grow with the entries: a one-rule union of 200,000 byte
strings of up to 32 bytes determinizes to 508,507 DFA states, from 1,837,941 NFA states as the union of the strings'
chains, whose keys alone would take 117 GB, and from 508,507 as their trie, as `regex::to_nfa()` lowers a choice of
literals alone, whose keys would still take 32 GB. Each set is therefore held as its members in ascending order. A union
of closures stamps the members it takes in an array kept for every union, so the stamp array needs no clearing between
unions, and it keeps a hash of its members that does not depend on their order, so it is looked up and compared unsorted
and only a set seen for the first time is sorted. The union of 200,000 builds in about 13 s at a peak of 0.45 GB, and
the XID identifier pattern determinizes within a few percent of its time over bit sets. The trie looks each prefix's
child up in its own transitions, which index the edges by state and label already, rather than in a map of children kept
beside them: over 200,000 distinct random literals of 1 to 32 lowercase letters, `regex::to_nfa()` peaks at 436,532 KiB
in 1.77 s where the separate map took 616,816 KiB and 2.22 s under GCC 13.3.0, and at 436,448 KiB in 1.67 s where it
took 616,728 KiB and 2.38 s under Clang 19.1.1, medians of five runs, with the same NFA, and the one-rule lexer of those
literals, 2,149,924 DFA states, builds in 87.2 s at a peak of 1,807,464 KiB where the map took 98.8 s and 1,859,000 KiB
under GCC 13.3.0.

## **The Remaining Headroom Is Parallel**

The two-corpus comparison measured the bound precisely: munch's throughput is the same at under two bytes per token and
at three and a half, because the cost is one dependent table load per byte, a single serial chain of L1 latencies that
nothing inside the loop may touch. The chain cannot be shortened; what remains open is running more than one. Several
cursors stepping independent chunks of one large input in a single interleaved loop would overlap their latency chains
on one core, and threads would scale the same chunking across cores for batch work; the input is read far below memory
bandwidth today, so the ceiling is genuinely unclaimed.

Chunks must begin at real token boundaries, and in this design that is not a heuristic but a property the automaton can
certify at build time. A state matters only if some input can reach it and some continuation from it still accepts,
since no emitted token traverses any other; call those live. A byte that no live state consumes live, except possibly
the start state, can only ever begin a token, so on any completely tokenizable input every occurrence is a safe split
point. Computing it takes a forward pass from the start state marking what input can reach, a reverse pass marking
what can still accept, and one sweep over the transition table. The start state's exemption holds only while no live
transition re-enters it, which a nullable pattern's self-looping start state does; the exemption then certifies nothing,
and only bytes no live state consumes remain vacuously safe. A token set whose strings or comments can contain any byte
certifies no safe points, and the byte planner then refuses rather than speculates, in keeping with
[limits.md](limits.md). Since 1.4.0 the explicit window sibling can recover certified cuts where no byte carries one,
still without speculation, under the window certificate's completely-tokenizable condition; where neither certificate
exists, the refusal stands and the scan is sequential. The certification is built: `Lexer::is_split_point()` reports
the certified bytes of a compiled token set, computed by those passes in the simulator's constructor.

A window plan decides each start it tries that its memo does not answer by one walk of the cloud of hypotheses
`is_split_window()` decides by, and before the first byte that cloud is every live state, blocked. The walk leaves it
implicit, so building or resetting a walk takes constant time and its first step reads the live states off the simulator
in one pass, where every reset wrote the cloud out in a pass over the states and the first step then searched it for an
accepting state: over {aab, aabc, ccd, x^4096}, 4,104 states, a plan of (aabccdaab)^64 in eight chunks takes 4.18 µs
under GCC 13.3.0 and 3.62 µs under Clang 19.1.1 where the written cloud took 7.13 µs and 6.09 µs, and 3.2.0 took 6.78 µs
and 5.67 µs, medians of five runs. A step over an emptied cloud only counts the byte, and no later step tests for the
initial state, which a non-re-entrant initial state leaves to the first: a walk read after every byte of a^65536 under
the token aa takes 0.960 s and 0.619 s 2,000 times over where it took 1.025 s and 0.710 s, and one over a grammar of
words, numbers and strings whose cloud empties early 0.143 s and 0.200 s where it took 0.566 s and 0.234 s.

The threaded chunking is measured, and the prediction stated here held. The benchmark splits the input at the first
certified point at or after each equal-division offset, runs one whole-input scan per chunk on its own thread, and first
proves the eight-chunk token stream on each corpus and size identical to the serial one by an exact (kind, length)
stream comparison before the scaling rows. The timed passes keep a lighter check, each chunk's consumed length against a
recomputed plan plus a token tally, so every chunked row plans twice per pass; planning at bytes this frequent costs a
fraction of a microsecond against tens of milliseconds of scanning. On the benchmark token set, chunking scales the
one-chunk 730.1 MiB/s to 1434.2 MiB/s on two threads, 2828.0 MiB/s on four, and 5568.3 MiB/s on eight, with the
source-shaped corpus within a few percent of the dense one at every width. Those numbers are the pinned bare-metal run
in `paper/data/bare-metal-pinned-run2/`, on a 512 MiB corpus four times the machine's last-level cache, taken at the
commit its `environment.txt` records. `paper/data/benchmark.txt` holds the older virtualized run, and
`paper/data/README.md` explains what separates them. That is 92.6-95.3% parallel efficiency at eight threads on the
restricted CPU set, on the dense corpus, measured against the same API driven with one chunk, and 3.46-3.94x end to end
at four threads, both across two benchmark revisions on one machine, either way clearing the 70% bar this section treats
as the threshold, and the shape is consistent with the diagnosis that the chains overlap because each thread's working
set is a table that stays in cache plus a streamed slice of input. The chunking has since been promoted into the
library: `chunk_boundaries()` computes the certified plan and `tokenize_all_parallel()` runs it, one thread per chunk
with the last on the calling thread, and the benchmark now routes through that entry point. The plan computation stays
pure, so a caller owning its own thread pool can take the boundaries and leave the library's threads unused.

The single-core variant was then built, measured, and reverted, and its failure taught more than the threaded success.
The experiment flattened the scan into a per-byte state machine and stepped several lanes per loop iteration, each lane
a chunk of the same input at the same certified boundaries, predicting that the lanes' per-byte load chains would
overlap in one core's pipeline. Measured on the source corpus against a 623.1 MiB/s serial scan, one lane ran at 373.7
MiB/s, two lanes at 372.8, four at 193.5, and the dense corpus fared worse still, so the code was removed under the
two-times-or-revert criterion applied to it. The control at one lane is the first lesson: the serial loop is fast
because token-end handling sits outside the byte loop, and flattening it into per-byte checks costs forty percent before
any interleaving begins. The flat lane count curve is the second and larger one: the prediction modeled the scan as one
long dependency chain, but the scan resets its state to a constant at every token start, which cuts the chain, so on
inputs averaging a few bytes per token the out-of-order window already overlaps several tokens' chains in the plain
serial loop. The instruction-level parallelism the lanes were meant to create was already being harvested, and paying
structure, register pressure, and branch-history interference to recreate it can only lose. Threads scale where lanes
could not because each core brings its own registers and its own branch predictor, not just its own execution ports.

The engine comparison confirms the threaded picture across implementations rather than just within munch. With both
lexer classes chunked the same way and validated token for token against their serial scans (`munch_benchmark_compare`
and the Rust driver, 16 MiB, best of fifteen, the archived transcript of [benchmarks.md](benchmarks.md)), munch goes
from 577.0 MiB/s serial to 2035.0 on four threads and 3755.4 on eight on the dense corpus, and from 563.8 to 2075.6 and
3873.3 on the source corpus, while logos goes from 728.0 to 2708.0 and 5148.9, and from 891.1 to 3462.0 and 6141.5. Both
classes scale strongly, close to linear at four threads and sublinearly at eight, so threading multiplies the serial
verdict instead of reordering it, and the meaningful difference between the rows is epistemic: munch's chunk boundaries
are certified by `is_split_point()` from the compiled table for whatever token set was built, while the logos rows rest
on a hand-written safety analysis of this one token set that the generated lexer can neither produce nor check.

Measuring this added one mechanism worth recording. The first version of the threaded comparison scenario let each
worker update its slot in a shared array of sixteen-byte tallies once per token, which put four workers' write
targets on one cache line; the false sharing cost about a third of the four-thread scaling, 1505.9 MiB/s against
the 2302.0 measured after each worker accumulated locally and stored its tally once. A parallel scan is only as
scalable as its least private write, and a sink that writes shared memory per token quietly rejoins the threads the
chunking was meant to separate.

## **The Theory Is Old; the Discipline Is the Feature**

None of this is novel. Determinization is Rabin and Scott (1959), the NFA construction is Thompson (1968), and "a
minimal DFA is the optimal single-pass recognizer for a regular language" is textbook. The minimizer here refines
over a partial transition function, so it is minimal in that setting rather than in the Myhill-Nerode sense; the
difference shows only where a subexpression denotes the empty language, leaving states no input can reach acceptance
from. See [limits.md](limits.md). What this library does is implement the sixty-year-old right answer without
compromise, which is only possible by refusing every feature that would break the model: no captures, no
backreferences, no unanchored search. Where a construct is impractical for a single table, such as C++ raw string
literals, whose bounded delimiter is regular in principle but ruinous to encode, the answer is a hand-written scanner
beside the automaton (the tokenizer's `seek()` escape hatch and `scan_raw_string()`), never a compromise inside the
engine. That refusal is the performance. The full inventory of what the library refuses, guarantees, and provides
escape hatches for is in [limits.md](limits.md).
