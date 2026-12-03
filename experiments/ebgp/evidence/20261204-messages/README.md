# 对象重选、多路径与属性分支证据

本轮执行 `benchmark_message_flow.py --output experiments/ebgp/runs/messages-strict-suite`：13 个 repair 对照全部符合预期（11 个 satisfied、2 个有限模型选择穷尽），另有 6 个 native 路径/排序对照，合计 30 次原生仿真。46 个 Python 测试通过。详见 [方法与范围](../../MESSAGE_FLOW.md)。

`summary.json`、`controls.json` 保存规模、计数、结果和源文件 hashes。每个 case 的 native provenance 固定配置与 runtime；大快照的路径和 SHA256 在 `native-artifacts.json`。三个联合/回退案例保留输入、义务、冲突事件与配置差异；六个独立路径/排序对照保留完整小型 native 快照。

`default-tie-counterexample/` 是最初按 router ID 处理默认 EXACT_PATH 等优竞争时，与 native 不一致的配置和结果。修正后的程序明确返回 OUTSIDE_MODEL；只有显式 path-relax 的 fixture 才执行 router-ID tie 比较。没有把这份反例改成成功记录。

`path-projection-comparison.json` 对比 commit `51ed09e555` 的完整路径版本与本轮投影版本，使用相同 `diamonds(stages, prefixes=1)` 家族。基线从该 commit 的 Python 文件加载，可从 Git 复现；投影在 24 层时避免枚举 `2^24` 条前向完整路径，但 guard/path-slot 存储仍随规模增长。

原生 Java 引擎未修改，复用 `.runtime/fresh`。单次耗时不构成基准结论，没有 RSS 或通用复杂度保证。这里的可实现性结论限于固定仿真、结构和 literal 配置语言，不是任意网络配置的不可修复证明。
