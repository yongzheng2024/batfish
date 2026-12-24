load("@rules_java//java:defs.bzl", "java_binary", "java_library")
load("@batfish//skylark:junit.bzl", "junit_tests")
load("@batfish//skylark:pmd_test.bzl", "pmd_test")

package(default_visibility = ["//visibility:public"])

java_library(
    name = "starloom",
    srcs = glob([
        "src/main/java/**/*.java",
    ]),
    deps = [
        "//projects/batfish",
        "//projects/batfish/src/main/java/org/batfish/representation/cisco",
        "//projects/batfish-common-protocol:common",
        "@maven//:com_google_code_findbugs_jsr305",
        "@maven//:com_google_guava_guava",
        "@maven//:org_apache_commons_commons_lang3",
    ],
)

java_binary(
    name = "symbolic_starloom_cli",
    main_class = "org.batfish.starloom.core.SymbolicStarLoomCli",
    runtime_deps = [
        ":starloom",
        "@maven//:org_apache_logging_log4j_log4j_core",
        "@maven//:org_apache_logging_log4j_log4j_slf4j_impl",
    ],
)

java_binary(
    name = "slice_starloom_cli",
    main_class = "org.batfish.starloom.slice.SliceStarLoom",
    runtime_deps = [
        ":starloom",
        "@maven//:org_apache_logging_log4j_log4j_core",
        "@maven//:org_apache_logging_log4j_log4j_slf4j_impl",
    ],
)

junit_tests(
    name = "starloom_tests",
    size = "medium",
    srcs = glob([
        "src/test/java/**/*.java",
    ]),
    runtime_deps = [
        "@maven//:org_apache_logging_log4j_log4j_core",
        "@maven//:org_apache_logging_log4j_log4j_slf4j_impl",
    ],
    deps = [
        ":starloom",
        "//projects/batfish-common-protocol:common",
        "@maven//:com_google_guava_guava",
        "@maven//:junit_junit",
        "@maven//:org_hamcrest_hamcrest",
    ],
)

pmd_test(
    name = "pmd",
    lib = ":starloom",
)
