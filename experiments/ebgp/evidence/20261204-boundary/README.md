# 设备局部关系复用证据

本阶段执行：

```sh
python3 experiments/ebgp/benchmark_boundary_reuse.py --output experiments/ebgp/runs/boundary-reuse-final
python3 experiments/ebgp/benchmark_message_flow.py --output experiments/ebgp/runs/messages-boundary-regression
python3 -m unittest discover -s experiments/ebgp -p 'test_*.py' -v
```

两个拓扑家族各五次环境/本地变化，10 次 warm/cold 全条件关系对照及 fresh native 对照通过。另重跑 13 个修复回归与 6 个路径/排序对照，本阶段合计 40 次 native 仿真；54 个 Python 测试通过。没有修改 native Java 引擎。

`summary.json` 记录每设备的关系计算量、模块复用、实际选中路由变化和原始 intent 结果。`n001-boundary.json` 是各阶段导出的局部关系与输入投影，能由 `replay_snapshot` 独立执行。`serialized-replay.json` 记录未读取字段变化时的复用与未知输入处理；`assumption-failure.json` 保留 policy 可复用但选路适用条件失效的情况。

每阶段保留 native 配置/runtime provenance，以及明确标记为派生切片的首个 prefix main-RIB。完整快照 SHA256 和本地路径在 `native-artifacts.json`，不会把切片当作全量证据。重构后的完整 repair 回归汇总另存；`source-hashes.json` 固定本阶段实现和测试版本。

关键负面结果：串联菱形的两个上游变化场景复用了 36 个设备模块，却也改变了 36/37 台设备的选中路由，原始 intents 不再全部成立。当前仅省掉部分本地策略解释，仍重新计算消息并执行全新 native 仿真，未证明网络更新局部性或端到端加速。

详细解释见 [DEVICE_BOUNDARY.md](../../DEVICE_BOUNDARY.md)。本地关系是设备边界的一部分，不是完整设备 AG 证书或所有环境下的 repair guarantee。Native 任务有部分并发，时间仅为运行记录，不用于性能结论。
