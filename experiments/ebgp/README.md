# eBGP simulation laboratory

运行真实 Batfish IBDP 的 concrete route-message simulation。当前提供实验基础设施，还没有自动修复算法。

## 范围和输入

六设备案例借鉴 `user-study` 的拓扑、community producer/consumer、共享过滤与选路问题，重新规范化为直接相连的 eBGP、IPv4、default VRF、单路径。原文件哈希保存在 `baseline.json`；这些案例不是原 user-study 的逐字复制。

`cases/*/faulty/configs` 与 `intents.json` 是将来修复器可用的输入。`reference`、`oracle.json`、`injected.diff` 仅供评测，不得用于定位或生成修复。参考配置只是一个实现。intents 检查 exact-prefix main RIB、选中的下一跳和双向 session，不代表端到端包交付，也不要求整个 RIB 相同。

八个案例分别覆盖：两个对象串联阻断、三处复用的 prefix-list 泄漏、send-community 与下游 consumer 同时错误、缺少 peer、缺少 network origination、缺少 backing static route、路由存在但 best path 错误、结构缺失与策略泄漏组合。每例同时包含目标和必须保护的行为。

## 运行

需要 Java 11+ 和 Python 3。首次 bootstrap 可以固定已有编译产物，复制后不依赖原目录的 jar：

```sh
python3 experiments/ebgp/runtime.py --manifest /path/to/repair_case_encoder.runfiles_manifest
python3 experiments/ebgp/run.py suite --output experiments/ebgp/runs/suite-new
python3 experiments/ebgp/counterfactuals.py --output experiments/ebgp/runs/counterfactuals-new
python3 experiments/ebgp/scale.py --shape chain --sizes 8 16 32 --output experiments/ebgp/runs/chain-new
python3 -m unittest discover -s experiments/ebgp -p 'test_*.py'
```

也提供 `//experiments/ebgp:simulation_probe` Bazel target。Bootstrap 对 jar 和新 probe 做 SHA256 固定，并不声称旧 jar 与某 source commit 一一对应；只编译 probe 不能替代整个引擎的 source build。`.runtime` 和完整 `runs` 不进入 Git。

单独验证候选，不读取参考配置：

```sh
python3 experiments/ebgp/run.py simulate --configs /path/to/candidate/configs --intents /path/to/intents.json --output experiments/ebgp/runs/candidate-new
```

所有 output 目录必须不存在。超时记为 UNKNOWN，不能视为意图失败或不可修复。解析、仿真、未定义引用错误不能视为反例。

重新生成案例：`python3 experiments/ebgp/generate.py --output /tmp/new-ebgp-cases`。Suite 校验 fixture manifest。`counterfactuals.py` 是预先指定的干预实验，明确使用评测 oracle，不是自动修复。

## 测量边界

`scale.py` 有 chain、ring、diamonds、mesh，分别拉长依赖、制造环、累积备选路径和增大邻居扇出。每个样本运行 reference 与 missing-origination 两份全新快照，保护其他 prefix。测量 parse、simulation、进程时间和迭代数；这不是增量撤回，也不是修复速度。尚未测量的量必须为 null，不能用迭代数冒充 message count。

Native prefix trace 是聚合摘要，不是按时间排序的消息因果图。当前所有保证仅适用于执行过的具体场景。
