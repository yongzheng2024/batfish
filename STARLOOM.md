# Starloom

从 Batfish / SpecLens 的 `1a7e846df4` 创建的独立实验分支。冻结的原目录不参与实验修改。

当前入口：[eBGP simulation lab](experiments/ebgp/README.md)。先建立可以反驳方法的错误案例、原生仿真和测量，再探索设备级解释与修复。协调与验证必须基于 concrete route-message simulation；不调用 SMT，不先求全网目标 RIB。

原有 object module / programmable repair 保留在历史与代码中，作为模块语义和配置实现的参考。它们不自动成为本实验的求解后端。
