cmake_minimum_required(VERSION 3.20.6)
cmake_policy(SET CMP0097 NEW)
project(munch_nfa)

add_library(${PROJECT_NAME}
        src/builder.cpp
        src/label.cpp
        src/nfa.cpp
        src/token.cpp
)

target_include_directories(${PROJECT_NAME}
        PUBLIC
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
        $<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}>
)

target_compile_features(${PROJECT_NAME}
        PUBLIC
        cxx_std_23
)

target_link_libraries(${PROJECT_NAME}
        PUBLIC
        # The public headers include munch/common/concepts.hpp, so consumers need the include path too.
        munch_common
        PRIVATE
        # Build-interface only: a header-only build dependency a consumer of the installed package never needs.
        $<BUILD_INTERFACE:munch_boost>
)

add_library(${PROJECT_NAME}_tools
        tools/src/graphviz.cpp
)

target_include_directories(${PROJECT_NAME}_tools
        PUBLIC
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/tools/include>
        $<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}>
)

target_link_libraries(${PROJECT_NAME}_tools
        ${PROJECT_NAME}
        munch_common
)

if (MUNCH_INSTALL)
    install(TARGETS ${PROJECT_NAME} ${PROJECT_NAME}_tools EXPORT munch_targets)

    install(DIRECTORY include/ tools/include/ DESTINATION ${CMAKE_INSTALL_INCLUDEDIR})
endif ()

if (MUNCH_BUILD_TESTS)
    add_executable(${PROJECT_NAME}_tests
            tests/nfa_test.cpp
    )

    target_link_libraries(${PROJECT_NAME}_tests
            PRIVATE
            ${PROJECT_NAME}
            ${PROJECT_NAME}_tools
            gtest_main
    )

    gtest_discover_tests(${PROJECT_NAME}_tests TEST_PREFIX ${PROJECT_NAME}_tests.)

    target_compile_definitions(${PROJECT_NAME}_tests PRIVATE SOURCE_DIR="${MUNCH_SOURCE_DIR}")

    add_executable(${PROJECT_NAME}_tools_tests
            tools/tests/graphviz_test.cpp
    )

    target_link_libraries(${PROJECT_NAME}_tools_tests
            PRIVATE
            ${PROJECT_NAME}
            ${PROJECT_NAME}_tools
            gtest_main
    )

    gtest_discover_tests(${PROJECT_NAME}_tools_tests TEST_PREFIX ${PROJECT_NAME}_tools_tests.)

    target_compile_definitions(${PROJECT_NAME}_tools_tests PRIVATE SOURCE_DIR="${MUNCH_SOURCE_DIR}")
endif ()
