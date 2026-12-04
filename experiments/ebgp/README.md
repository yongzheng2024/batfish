# eBGP simulation laboratory

运行真实 Batfish IBDP 的 concrete route-message simulation。当前有实验基础设施、消息观察、一个受限的自动 community 修复原型和结构缺失检查；一般的模块化修复尚未解决。参见 [探索计划](PLAN.md)、[执行边界](ENGINE_MAP.md) 和 [实验记录](RESULTS.md)。

后续方向已转向 [predicate-flow 实验](PREDICATE_FLOW.md)：固定已有结构，从 symbolic message 中的共享对象调用联合推导行为要求，让局部实现能力反馈给跨设备阻断位置的选择。旧 `frontier.py` 保留作历史对照，未继续扩充其故障修复规则。

最新进展：[对象重选与多路径消息实验](MESSAGE_FLOW.md)。增加组件内回退、相关 community/LP/MED 分支、条件选路与撤销，以及避免完整路径枚举的 AS-path 投影；默认 EXACT_PATH 等优历史依赖仍明确拒绝。

[设备边界复用](DEVICE_BOUNDARY.md) 已开始验证更换上游时的局部关系复用、按需扩充和版本失效；policy 语义复用不代表网络保证或全网增量计算已经实现。

原始 IOS 案例的新入口：[userstudy_task1 端到端实验](USERSTUDY_TASK1.md)，运行 `userstudy.py`。该入口保留 ECMP，支持 connected 起源、prefix-list 与受限 route-map disposition 修复，并以 native 数据平面 traces 验收；下述早期八个合成案例仍作为历史对照。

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

也提供 `//experiments/ebgp:simulation_probe` Bazel target。Bootstrap 对 jar、引擎 overlay 和新 probe 做 SHA256 固定，并不声称旧 jar 与某 source commit 一一对应；编译少量类不能替代整个引擎的 source build。`.runtime` 和完整 `runs` 不进入 Git。

单独验证候选，不读取参考配置：

```sh
python3 experiments/ebgp/run.py simulate --configs /path/to/candidate/configs --intents /path/to/intents.json --output experiments/ebgp/runs/candidate-new
```

所有 output 目录必须不存在。超时记为 UNKNOWN，不能视为意图失败或不可修复。解析、仿真、未定义引用错误不能视为反例。

重新生成案例：`python3 experiments/ebgp/generate.py --output /tmp/new-ebgp-cases`。Suite 校验 fixture manifest。`counterfactuals.py` 是预先指定的干预实验，明确使用评测 oracle，不是自动修复。

## 测量边界

`scale.py` 有 chain、ring、diamonds、mesh，分别拉长依赖、制造环、累积备选路径和增大邻居扇出。每个样本运行 reference 与 missing-origination 两份全新快照，保护其他 prefix。测量 parse、simulation、进程时间和迭代数；这不是增量撤回，也不是修复速度。尚未测量的量必须为 null，不能用迭代数冒充 message count。

Native prefix trace 是聚合摘要，不是按时间排序的消息因果图。当前所有保证仅适用于执行过的具体场景。

## 消息观察和探索原型

Observer 默认最多保留 512 条事件，另外精确计数已插桩的 IPv4 delivery/import outcome。`STARLOOM_TRACE_LIMIT=0` 只计数，`-1` 完全关闭；`STARLOOM_TRACE_PREFIX=192.0.2.0/24` 只限制样本，计数仍覆盖全部 prefix。事件顺序不是分布式因果证明，ACCEPT 也不等于路由被选中。

```sh
python3 experiments/ebgp/check_observer.py --baseline experiments/ebgp/runs/bootstrap-002 --observed experiments/ebgp/runs/observed-suite-001
env STARLOOM_TRACE_PREFIX=198.18.0.0/24 STARLOOM_TRACE_LIMIT=4096 python3 experiments/ebgp/barriers.py --devices 64 --barriers 8 --output experiments/ebgp/runs/barriers-new
python3 experiments/ebgp/frontier.py --configs experiments/ebgp/runs/barriers-new/restored-000/configs --intents experiments/ebgp/runs/barriers-new/intents.json --allow-community-edits --output experiments/ebgp/runs/frontier-new
python3 experiments/ebgp/frontier_controls.py --output experiments/ebgp/runs/controls-new
```

`barriers.py` 是知道注入位置的评测；`frontier.py` 只读输入 configs/intents 和其仿真结果。后者用明确的 `--allow-community-edits` 指定可编辑对象类别，最多尝试 `--budget` 个候选。未处理的语法、结构或意图报告 UNSUPPORTED/STALLED；不能解释为无解。它只支持同名文件 stem 与 hostname 一致的本实验配置。

```sh
python3 experiments/ebgp/inspect_missing.py --configs experiments/ebgp/cases/04_missing_peer/faulty/configs --snapshot experiments/ebgp/runs/observed-suite-001/04_missing_peer/snapshot.json --intents experiments/ebgp/cases/04_missing_peer/intents.json --output /tmp/missing-peer-evidence.json
```

结构检查仅支持此 lab 的 IOS/default-VRF 子集；它输出对象缺失证据，不会猜测发布权限、Null0 backing 或 policy attachment。

## 从当前源码构建

```sh
bazelisk build //experiments/ebgp:simulation_probe
bazelisk test //experiments/ebgp:observer_test
python3 experiments/ebgp/runtime.py --manifest bazel-bin/experiments/ebgp/simulation_probe.runfiles_manifest --runtime experiments/ebgp/.runtime/fresh-new
python3 experiments/ebgp/run.py suite --runtime experiments/ebgp/.runtime/fresh-new --output experiments/ebgp/runs/fresh-suite-new
```

本地已保存一个通过全部案例回归的 `.runtime/fresh`，可显式用 `--runtime experiments/ebgp/.runtime/fresh` 选择。旧 bootstrap runtime 和测量记录保留，各自的 manifest 都记录了使用的产物哈希。
