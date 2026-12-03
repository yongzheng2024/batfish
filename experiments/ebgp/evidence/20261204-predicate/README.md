# Predicate-flow 实验记录

对应 [实验说明](../../PREDICATE_FLOW.md) 和 `predicate_flow.py`。最终命令：

```sh
python3 experiments/ebgp/benchmark_predicate_flow.py --output experiments/ebgp/runs/predicate-final-suite
python3 -m unittest discover -s experiments/ebgp -p 'test_*.py' -v
```

10 个对照全部符合各自预期状态，合计 17 次 native 仿真；7 个成功修复场景，2 个实现选择未解决场景，1 个固定接口冲突。Python 共 28 个测试通过，其中包含已有实验回归、共享输入一致性、隐藏的串联依赖、局部反馈、可行但贪心卡住的反例，以及小规模穷举作为测试 oracle。穷举只在测试里，不进入修复程序。

- `summary.json` 是最终代码的测量，每行包含 engine hash；`source-hashes.json` 固定相关 Python 源码和 native runtime manifest。
- 各 case 的 `result.json` 保留规模、输入 config hashes、失败 intent IDs 和结果。native provenance 固定实际执行的配置和引擎。`native-artifacts.json` 保存完整本地快照/evaluation 的路径、SHA256、规模和通过计数。
- 三个语义边界案例另保存输入、共享函数要求、局部冲突、生成 diff 和完整小型 native 快照；其它大快照留在 ignored `runs/predicate-final-suite/`，可从生成器重建。
- `flattened-provenance-summary.json` 是中间版本使用展开路径条件时的诊断记录；`without-feedback-*` 是中间版本过早固定阻断位置而无法实现的结果。它们的 engine hash 与最终版本不同，不能当作同一版本的重复性能采样；这些中间代码未单独归档。最终单元测试仍覆盖导致前者的长链存储约束和后者的实现失败反例。

时间为本机单次顺序执行样本，系统负载不受控，没有峰值 RSS 数据。native simulation 时间不含 JVM 启动和解析；最终成功记录另列 native process wall time。没有修改或重建 native Java 引擎，因此本轮复用此前完整构建并固定哈希的 `.runtime/fresh`，没有重复运行 Java 单元测试。

本实验没有证明一般 AG 推导、通用 end-to-end 完备修复或大型真实网络性能，也没有声称首轮八类故障都已自动修复。
