#!/usr/bin/env bash
#
# Fails if a commit the documentation names cannot be resolved from a fresh clone.
#
# A published figure is only checkable if the tree it was measured on can still be fetched. Squashing or force
# pushing rewrites SHAs, and a reference written before that points at a commit which still resolves locally, because
# a backup branch holds it, while resolving nowhere for a reader who clones. That is exactly how README figures came
# to name two dead commits on 2026-08-03, so this is checked rather than remembered.
#
# What counts as a reference: a backtick-quoted hexadecimal token of 7 to 40 characters carrying at least one letter.
# Reachability is from HEAD or from any tag, since a clone fetches both.
# The letter requirement keeps token counts and byte sizes out, which are decimal. A short SHA that happens to be all
# digits would be missed, so write eight characters or more when one turns up.
#
# Usage: tools/check_doc_commits.sh [files...]   (defaults to the tracked documentation)

set -euo pipefail

# Commits belonging to other repositories, which this one cannot resolve and must not try to.
foreign=(
    652435f                                  # lexertl17, the revision the engine comparison pins
    884f17a24301955d47cbb22318f06b8d8bee7ca3 # mdspan, the revision the archived split-points benchmark built against
    ab8058aa09e8c14b86b3d06c08ade66f863d22fe # rust-lang/rust, the corpus pin of the malformed-splice archive
    30c6ea0dac4a03f0f8bb454a6d15435c424b6f69 # antlr/grammars-v4, the pin of the JSON.g4 the audit page audits
    5045d0056413266e57c625dcd7c365b10e377c52 # leanprover/lean4, the revision the bundled Lean 4 grammar was read from
    2da3ab0a20dc0c66f56a557e37df39f7d36cb953 # leanprover-community/mathlib4, the corpus pin of the Lean 4 benchmark
    fc4f59e577feb1a4956671bc04ac18aaaf8cd842 # leanprover-community/mathlib4, the revision the Lean formalizations pin
    caff92b                                  # hopper, the revision whose JSON lexer the window campaign compiles
    aaaaabbba                                # not a commit: the split-windows paper's example input over {a, b}
    abababbab                                # not a commit: the panic-mode paper's example tail over {a, b}
    aaaaaaab                                 # not a commit: the finitely-verifiable paper's counterexample over {a, b}
    aaaaabc                                  # not a commit: the bpe-left-ripple paper's example input over {a, b, c}
    aababaaabaa                              # not a commit: the bpe-left-ripple paper's example input over {a, b}
    aabaaaabaa                               # not a commit: the bpe-left-ripple paper's example input over {a, b}
    abbabbba                                 # not a commit: the bpe-left-ripple paper's example input over {a, b}
    abbaabba                                 # not a commit: the bpe-left-ripple paper's example input over {a, b}
    abbababbab                               # not a commit: the bpe-left-ripple paper's example input over {a, b}
    abbacbabbab                              # not a commit: the bpe-left-ripple paper's example input over {a, b, c}
)

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# A clone fetches the branch and the tags, so either keeps a commit resolvable. The benchmark tags exist precisely to
# hold trees that master no longer contains, and the commits they preserve are cited on purpose.
reachable() {
    git merge-base --is-ancestor "$1" HEAD 2>/dev/null && return 0

    [ -n "$(git tag --contains "$1" 2>/dev/null)" ] && return 0

    return 1
}

if [ "$#" -gt 0 ]; then
    files=("$@")
else
    mapfile -t files < <(git ls-files '*.md' '*.tex' 'CITATION.cff')
fi

status=0

for file in "${files[@]}"; do
    [ -f "$file" ] || continue

    while read -r sha; do
        for known in "${foreign[@]}"; do
            [ "$sha" = "$known" ] && continue 2
        done

        if ! git cat-file -e "$sha^{commit}" 2>/dev/null; then
            echo "$file: $sha is not a commit in this repository" >&2
            status=1
        elif ! reachable "$sha"; then
            echo "$file: $sha is reachable from no branch or tag, so a fresh clone cannot resolve it" >&2
            status=1
        fi
    done < <(grep -oE '`[0-9a-f]{7,40}`' "$file" | tr -d '`' | grep -E '[a-f]' | sort -u)
done

if [ "$status" -eq 0 ]; then
    echo "every commit named in the documentation is reachable from a branch or tag"
fi

exit "$status"
