load("@rules_java//java:defs.bzl", "java_binary", "java_test")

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

java_test(
    name = "observer_test",
    srcs = ["java/RouteMessageObserverTest.java"],
    test_class = "org.batfish.starloom.RouteMessageObserverTest",
    deps = [
        "//projects/batfish",
        "//projects/batfish-common-protocol:common",
        "@maven//:junit_junit",
    ],
)
