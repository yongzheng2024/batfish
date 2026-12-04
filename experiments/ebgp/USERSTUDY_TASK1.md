# userstudy_task1：原始 IOS 配置的端到端修复实验

这次使用六台设备、五个起源 prefix 的原 user-study 配置，保留 peer-group、community、AS-path prepend 和 ECMP。实验已完成：**七条原始 reachability 规约与用户澄清的双 ECMP 约束全部通过**。最终候选修改 r1、r3 上三个对象。结果是有限实现语言中的一个可行修复，不是唯一根因或最优配置。

输入副本在 [fixtures/userstudy_task1](fixtures/userstudy_task1)。原始六份配置和 properties.json 与 `/home/deza/codes/batfish/specloom/user-study/userstudy_task1` 逐字相同，SHA256 见 manifest.json；源目录未修改。

按用户要求，运行时把五条用于起源的 Null0 静态路由替换为对应前缀的 connected loopback，保持 network statements。该环境调整有独立的 environment.diff，不计入自动修复。原 JSON 因 Minesweeper 的 ECMP 表达限制只有 reachability；用户明确要求保留两个 ECMP routes，因此 [intent-clarifications.json](fixtures/userstudy_task1/intent-clarifications.json) 显式增加 r3 对 203.0.113.0/24 的两条 BGP route、两个不同下一跳约束。算法不从任务名称猜测这个要求。

## 一个命令复跑

已有固定 runtime 时：

```sh
python3 experiments/ebgp/userstudy.py \
  --runtime experiments/ebgp/.runtime/task1 \
  --output experiments/ebgp/runs/task1-new
```

输出目录必须不存在。默认读取归档的原始案例和同目录旁的 intent-clarifications.json；也可用 `--case` 与 `--clarifications` 显式提供输入。新机器先按 [README](README.md) 固定 Batfish runtime，然后用 `runtime.py --runtime PATH --compile` 编译更新后的 probe。runtime 的 jar、overlay、probe 源码和 class 均检查哈希，不从冻结目录动态加载类。

自动流程为：原文件归档 → connected 环境调整 → IOS 受限解析与 peer-group 继承 → 相关路由消息传播 → native baseline 对齐 → 从初始结果识别目标与保护条件 → 对象组件协调和局部实现 → 输出原 IOS 语法候选 → 新的 native simulation 与数据平面验收。既不输入正确 RIB，也不输入修复位置或参考修复，不调用 SMT/CHC。

`model.json` 保存对象调用、局部实现选择及规约 guard；`boundaries.json` 保存设备拥有的 policy relations；`requirements.json` 保存部分决定与回溯记录；`implementation.json` 和 `repair.diff` 保存具体修改。完整 native 快照、逐地址 traces、日志与 provenance 保留在本地 runs 中。

## 实际结果

[归档报告](evidence/20261204-userstudy/end-to-end/report.json) 与 [修复 diff](evidence/20261204-userstudy/end-to-end/repair.diff)：

- 原始七条规约：4/7 → 7/7。失败项是 private 129 prefix 过滤、customer 到 isp1 可达、isp1 到 isp2 的 no-transit。
- 双 ECMP：修复前、后均通过；加上这条显式要求，总计 5/8 → 8/8。
- r3 到 203.0.113.0/24 的下一跳保持 `192.18.1.5` 与 `192.18.2.1`。
- 两条 AS path 分别是 `[100, 200, 500]` 和 `[200, 200, 500]`，LP=100、MED=0，相关 community 分别为 `200:100` 和 `500:200`。
- 所有 30 个设备/prefix 对的路由存在性，以及非起源设备的完整选中路由集合、下一跳、community、LP、MED、AS path，与 native 一致；12 个有向 eBGP session 也一致。
- 每轮数据平面验收覆盖七个 /24 规约的 1,792 个 source/destination 请求，不只测试一个代表 IP。双路径目标产生两组完整 traces：`r3 → r1 → r2 → isp2` 和 `r3 → r2 → isp2`。

自动生成的三个对象修改：

1. r3 的 community-list `500200` 增加 `400:100`，让来自 r2 的 ISP1 路由通过现有第二个分支。
2. r1 的 route-map `R1_OUT_TO_ISP1` 第 10 项由 permit 改为 deny，阻断向 isp1 泄漏 ISP2 路由，同时保留发往 r3 的路径。
3. r3 的 prefix-list `default_ips` 增加对 `192.168.129.0/24` 的 exact deny，随后保留原有规则。

这不是对预设错误 token 的逆修改：例如 r3 的 `400100 permit 400:101` 原样保留，修复器选择了另一个允许的实现。它也没有将私网规则自动泛化为一个 supernet。community-list 的其他未约束输入不保证保持旧行为；prefix-list 的 exact overrides 则保留其余输入的原规则。没有代价最优性或一般环境的正确性证明。

## 这个案例揭示的实现能力冲突

只让 community-list 与 prefix-list 可修复时，七条弱化规约存在可行方案，但它会消除一条 ECMP 路径，不能完成用户的实际任务。

补上双 ECMP 约束后，谓词对象语言的有限选择被穷尽。独立的 guard 检查还能自动得到一对直接冲突：`property-07`（isp1 到 isp2 不可达）与 `ecmp-r3-isp2` 的合取恒为 false。结果与完整搜索记录保存在 [predicate-only-diagnostic.json](evidence/20261204-userstudy/end-to-end/predicate-only-diagnostic.json)。该结论仅针对已实现的消息语义与实现语言。

原因在 r1 的共享对象：路由从 r2 到 r1 后 community 固定为 `{200:100}`；向 r3 转发它需要 community-list `200100` 接受该输入，而发往 isp1 的 route-map 第一项也使用同一个列表并立即 permit。同一对象的同一输入不能因使用位置不同而分别为真、假。

本轮增加的 route-map 实现语言允许**现有 clause 的 permit/deny 选择**，共享对象冲突因而可以交给恰当的 policy 实例处理。它不改匹配表达式、条目顺序、属性动作或附着位置，也不创造新条目。其 18 个 Boolean 是明确标记的 `implementation-parameter`，由一个 clause 的所有调用共享；它们不是 18 个自由的 symbolic route attributes，更不是完整的功能子规约。community/prefix 列表仍使用真正的对象输入调用，共 32 个语义 predicate cells。三类对象通过 `(device, kind, name)` 组成协调组件。

这给出的证据是：有限的局部实现反馈确实能影响跨设备方案选择，并阻止用不同调用位置伪造共享对象的两个实现。它仍未解决一般 route-map 综合和完整设备级 AG。

## 本次新增语义

`ios_adapter.py` 只接受明确审计的 IOS 子集。它展开本例 peer-group、规范化 prefix 表示，记录被忽略的非转发命令；候选输出保留原始 IOS 文本。未知 ACL、NAT、PBR、策略控制流等不会静默丢弃。原始配置以及多个独立语义变化均与 native 对齐。

- connected origin 与原 Null0 origin 均可建模，环境调整独立于修复。
- ECMP 在显式 multipath-relax 下保留同等优先级路由，比较的是集合而非任选一条。这个固定 Batfish 版本将 maximum-paths > 1 当作 Boolean multipath 开关，不实现数量上限。
- 固定 AS prepend 在 export policy 后、sender ASN 前及 import policy 中按正确顺序应用，保持 AS-path 条件相关性；receiver-AS 防环使用经过 export action 的路径。
- 同一个 projected route shape 中若并发存在不同完整 AS path，当前位置投影无法代表这个路径集合，会明确 OUTSIDE_MODEL，不能把各位置拼成虚构路径。
- 当前 native 的 `BgpSessionProperties.computeAdditionalPaths` 对 eBGP 返回 false。配置中的 additional-paths 命令不构成 RFC7911 能力证明。
- 策略缓存身份增加实现语言 profile。可能从 deny 改成 permit 的分支也参与保守读取字段分析，避免缓存隐藏旧 deny 分支的输出依赖。

## 验收与成本边界

68 个 Python 测试通过；本次最终证据包含 **49 次 native 快照**：30 次原消息实验回归、10 次边界复用回归、7 次新增 IOS/ECMP/prepend 对照、2 次端到端 baseline/final。归档索引见 [checks.json](evidence/20261204-userstudy/checks.json)，快照及 provenance 摘要见 [native-manifest.json](evidence/20261204-userstudy/native-manifest.json)。新增 controls 检查原始文件、connected backing、精确 prefix override、import prepend 导致 ECMP 撤销、export prepend 顺序、export 后 receiver-AS 防环及 additive community 相关性。

```sh
python3 -m unittest discover -s experiments/ebgp -p 'test_*.py' -v
python3 experiments/ebgp/benchmark_userstudy.py --output experiments/ebgp/runs/task1-controls-new
```

最终这次六设备运行：消息传播约 0.020 秒、153 次 transfer、最多 6 个候选变体；对象协调约 0.0016 秒、两个组件、40 个试探决定、2 次回溯。native baseline/final 进程分别约 3.07/4.28 秒。部分回归并发执行，未做重复采样或峰值内存测量，不能据此推断大网性能。

扩展实现语言后，guard 节点从谓词实验的数百增长到 7,819；即使只有六台设备，表示成本也需要关注。当前修复语言与 ECMP path-set 投影都有明确边界，仍可能状态增长或预算耗尽。逐 IP 的 native 验收在本案例是穷举验证，不是修复搜索；默认 4,096 个请求预算，超限返回 UNKNOWN_BUDGET，不会抽样后冒充完整通过。大地址空间仍需要可靠的等价类分区。

本实验对每个目的 IP 要求所有选中路径成功交付到匹配的目标，隔离要求没有路径成功。成功采用 native 的 ACCEPTED、DELIVERED_TO_SUBNET、EXITS_NETWORK 分类；因此 loopback 主地址被接受，其他 connected 子网地址会有 subnet delivery 或网络边界 disposition，并不声称所有地址上都有真实主机。TCP 443 请求仅在已审计的无 ACL/NAT/PBR 范围内代表其他报文；这里没有重新运行旧 Minesweeper 的 SMT reachability。
