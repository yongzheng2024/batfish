load("@rules_java//java:defs.bzl", "java_binary", "java_library")
load("@batfish//skylark:junit.bzl", "junit_tests")
load("@batfish//skylark:pmd_test.bzl", "pmd_test")

package(default_visibility = ["//visibility:public"])

java_library(
    name = "specloom",
    srcs = glob([
        "src/main/**/*.java",
    ]),
    deps = [
        "//projects/batfish",
        "//projects/batfish-common-protocol:common",
        "//projects/bdd",
        "//projects/lib/z3",
        "//projects/question",
        "//projects/starloom",
        "@maven//:com_fasterxml_jackson_core_jackson_annotations",
        "@maven//:com_fasterxml_jackson_core_jackson_databind",
        "@maven//:com_google_code_findbugs_jsr305",
        "@maven//:com_google_guava_guava",
        "@maven//:dk_brics_automaton",
        "@maven//:org_apache_commons_commons_lang3",
        "@maven//:org_parboiled_parboiled_core",
    ],
)

java_library(
    name = "matchers",
    testonly = True,
    srcs = glob(
        [
            "src/test/java/**/*.java",
        ],
        exclude = [
            "src/test/java/**/*Test.java",
            "src/test/java/org/batfish/specloom/smt/RepairCaseEncoder.java",
            "src/test/java/org/batfish/specloom/cli/*.java",
        ],
    ),
    deps = [
        ":specloom",
        "@maven//:org_hamcrest_hamcrest",
    ],
)

junit_tests(
    name = "specloom_tests",
    size = "small",
    srcs = glob(
        [
            "src/test/java/**/*Test.java",
        ],
        exclude = [
            "src/test/java/org/batfish/specloom/smt/FullEncodingTest.java",
            "src/test/java/org/batfish/specloom/smt/ConfigurationObjectEncodingTest.java",
            "src/test/java/org/batfish/specloom/smt/ProgrammableObjectSharingTest.java",
        ],
    ),
    tags = ["z3"],
    runtime_deps = [
        "@maven//:org_apache_logging_log4j_log4j_core",
        "@maven//:org_apache_logging_log4j_log4j_slf4j_impl",
    ],
    deps = [
        ":specloom",
        "//projects/batfish",
        "//projects/batfish:batfish_testlib",
        "//projects/batfish-common-protocol:common",
        "//projects/batfish-common-protocol:common_testlib",
        "//projects/batfish-common-protocol/src/test/java/org/batfish/datamodel/matchers",
        "//projects/bdd",
        "//projects/lib/z3",
        "@maven//:com_google_guava_guava",
        "@maven//:com_google_guava_guava_testlib",
        "@maven//:dk_brics_automaton",
        "@maven//:junit_junit",
        "@maven//:org_hamcrest_hamcrest",
    ],
)

junit_tests(
    name = "full_encoding_tests",
    size = "small",
    srcs = [
        "src/test/java/org/batfish/specloom/smt/FullEncodingTest.java",
        "src/test/java/org/batfish/specloom/smt/ConfigurationObjectEncodingTest.java",
        "src/test/java/org/batfish/specloom/smt/ProgrammableObjectSharingTest.java",
    ],
    tags = ["z3"],
    runtime_deps = [
        "@maven//:org_apache_logging_log4j_log4j_core",
        "@maven//:org_apache_logging_log4j_log4j_slf4j_impl",
    ],
    deps = [
        ":specloom",
        "//projects/batfish",
        "//projects/batfish:batfish_testlib",
        "//projects/batfish-common-protocol:common",
        "//projects/lib/z3",
        "@maven//:com_fasterxml_jackson_core_jackson_databind",
        "@maven//:com_google_guava_guava",
        "@maven//:junit_junit",
        "@maven//:org_hamcrest_hamcrest",
    ],
)

java_binary(
    name = "repair_case_encoder",
    testonly = True,
    srcs = ["src/test/java/org/batfish/specloom/smt/RepairCaseEncoder.java"],
    main_class = "org.batfish.specloom.smt.RepairCaseEncoder",
    deps = [
        ":specloom",
        "//projects/batfish",
        "//projects/batfish:batfish_testlib",
        "//projects/batfish-common-protocol:common",
        "@maven//:com_fasterxml_jackson_core_jackson_databind",
        "@maven//:com_google_guava_guava",
        "@maven//:junit_junit",
    ],
)

java_binary(
    name = "cornetto_example_generator",
    testonly = True,
    srcs = ["src/test/java/org/batfish/specloom/cli/CornettoExampleGenerator.java"],
    main_class = "org.batfish.specloom.cli.CornettoExampleGenerator",
    runtime_deps = [
        "@maven//:org_apache_logging_log4j_log4j_core",
        "@maven//:org_apache_logging_log4j_log4j_slf4j_impl",
    ],
    deps = [
        "//projects/batfish-common-protocol:common",
        "//projects/starloom",
        "@maven//:com_fasterxml_jackson_core_jackson_databind",
    ],
)

java_binary(
    name = "speclens_smt_encoder",
    testonly = True,
    srcs = ["src/test/java/org/batfish/specloom/cli/SpecLensBenchmarkEncoder.java"],
    main_class = "org.batfish.specloom.cli.SpecLensBenchmarkEncoder",
    runtime_deps = [
        "@maven//:org_apache_logging_log4j_log4j_core",
        "@maven//:org_apache_logging_log4j_log4j_slf4j_impl",
    ],
    deps = [
        "//projects/batfish",
        "//projects/batfish:batfish_testlib",
        "//projects/batfish-common-protocol:common",
        "//projects/minesweeper",
        "//projects/question",
        "//projects/starloom",
        "@maven//:com_fasterxml_jackson_core_jackson_databind",
        "@maven//:junit_junit",
    ],
)

java_binary(
    name = "specloom_smt_encoder",
    testonly = True,
    srcs = ["src/test/java/org/batfish/specloom/cli/SpecLoomBenchmarkEncoder.java"],
    main_class = "org.batfish.specloom.cli.SpecLoomBenchmarkEncoder",
    runtime_deps = [
        "@maven//:org_apache_logging_log4j_log4j_core",
        "@maven//:org_apache_logging_log4j_log4j_slf4j_impl",
    ],
    deps = [
        ":specloom",
        "//projects/batfish",
        "//projects/batfish:batfish_testlib",
        "//projects/batfish-common-protocol:common",
        "//projects/starloom",
        "@maven//:com_fasterxml_jackson_core_jackson_databind",
        "@maven//:com_google_guava_guava",
        "@maven//:junit_junit",
    ],
)

java_binary(
    name = "starloom_handoff_exporter",
    testonly = True,
    srcs = ["src/test/java/org/batfish/specloom/cli/StarLoomHandoffExporter.java"],
    main_class = "org.batfish.specloom.cli.StarLoomHandoffExporter",
    runtime_deps = [
        "@maven//:org_apache_logging_log4j_log4j_core",
        "@maven//:org_apache_logging_log4j_log4j_slf4j_impl",
    ],
    deps = [
        ":specloom",
        "//projects/batfish",
        "//projects/batfish:batfish_testlib",
        "//projects/batfish-common-protocol:common",
        "//projects/starloom",
        "@maven//:com_fasterxml_jackson_core_jackson_databind",
        "@maven//:com_google_guava_guava",
        "@maven//:junit_junit",
    ],
)

pmd_test(
    name = "pmd",
    lib = ":specloom",
)
