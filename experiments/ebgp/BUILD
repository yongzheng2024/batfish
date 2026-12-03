load("@rules_java//java:defs.bzl", "java_binary")

java_binary(
    name = "simulation_probe",
    testonly = True,
    srcs = ["java/SimulationProbe.java"],
    main_class = "org.batfish.starloom.SimulationProbe",
    deps = [
        "//projects/batfish",
        "//projects/batfish:batfish_testlib",
        "//projects/batfish-common-protocol:common",
        "@maven//:com_google_guava_guava",
        "@maven//:junit_junit",
    ],
)
