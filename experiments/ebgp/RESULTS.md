# 2026-12-04：实验记录

首轮证据位于 [evidence/20261204](evidence/20261204)。完整配置候选、日志、快照与 provenance 保存在本地 `runs/`；Git 保存摘要和原始 JSON 文件 SHA256。每个进程最多使用 `-Xmx2g`，测量时部分实验并发执行，未做重复采样或峰值内存测量。

## 已通过的语义检查

- 8 个故障案例的 reference 满足全部 intents；faulty 恰好违反预期目标，并保持每例的保护条件。
- 4 个单独恢复操作都没有解决相应双故障案例；另一份使用不同 community 的人工修复满足全部 intents。这些是预先指定的干预，不是自动搜索成绩。
- 加入 observer 后，reference + 8 个 faulty 快照的 main RIB、BGP RIB 和 session 与未修改引擎的 baseline 完全一致。
- 每份 observed snapshot 的 RECEIVE 等于三个 import outcome 计数之和；样本上限正确。独立 JUnit 验证了关闭模式、只计数模式、prefix 过滤与并发上限。
- 完整 Bazel 构建已通过；新 observer 的 3 个测试、原生 `BgpRoutingProcessTest` 的 9 个定向测试、Python 的 14 个测试通过。使用此次 source build 的独立 runtime 重跑了全部 8 个案例，并再次确认 9 份快照与原始 baseline 的 RIB/session 一致。

## 长链与高密度基线

512 台 chain、32 个 prefix：reference 收到 32,704 次消息，512 轮；native simulation 12.63 秒，含解析与进程开销 25.96 秒。

48 台 full mesh、32 个 prefix：reference 收到 72,192 次消息，仅 2 轮；另有 212,064 次 export-policy 拒绝。native simulation 6.82 秒，进程总时间 17.55 秒。

更小的 chain、diamonds、mesh 对照也全部通过正确/缺 origination 的语义检查。上述样本说明深度与扇出是不同的压力；不能以轮数或设备数单独解释成本。它们仍是单一来源、规则简单的受控网络，不代表 Internet、多源竞争或一般策略网络。Missing-origination 以两份全新快照对比，未测试在线撤回。

## 多个隐藏阻断点

32 台、4 个 barrier 的预设干预让获得 P 的设备数依次变为 1、8、16、23、32。64 台、8 个 barrier 的对应数量为 1、8、16、24、32、39、47、55、64。每一步其他 prefix 均保持正确，最终目标直到最后一步才为 true。消息观察中可见的拒绝设备随前端修复向后移动。

这些干预的顺序使用了故障注入信息，仅用于说明“中途没有最终成功”不代表没有语义进展。

## 无 oracle 的受限自动修复

`frontier.py` 以 64 台、8 个 barrier 的 faulty configs 和 intents 为输入；不接受 reference、oracle 或预设故障清单。它从真实 import rejection 中读取 input communities，匹配本地允许编辑的单值 community-list，逐次生成候选并完整仿真。

此次用了 8 次候选仿真、接受了 8 个对象修改，达到 `SATISFIED_IN_SNAPSHOT`。候选仿真的 native simulation 合计 7.37 秒，进程总时间合计 40.44 秒；均不含最初 baseline。没有穷举 8 个对象的全部组合，也没有预先指定中间正确 RIB。

这只是一个特定的 frontier 启发式。单 prefix、单值标准 community-list、正向 presence target、单调传播进展使问题很容易局部化；不能由此推断一般复杂度。它仍中心协调，仍每次从头解析并仿真全网。

负对照也通过：共享 list 的修改恢复 P，却破坏 Q，因此候选被拒绝，返回 STALLED；missing origination 因没有相关 route-message witness 返回 STALLED；missing peer 和 next-hop intent 返回 UNSUPPORTED。后两个状态明确不代表不可修复。

## Missing configuration 的解释

在缺 peer 案例中，结构检查找到 r1/r2 的接口子网候选及 r1 缺失的 peer object，没有伪造 session 或消息。

缺 network 案例显示 isp1 有 static backing、没有对应 network statement；缺 static 案例显示 isp1 有 network statement、没有 active exact-prefix backing。它们在下游都表现为 P 缺失，但需要不同的设备内依赖解释。

这部分输出标记为 evidence/hypothesis。尚未自动创建 peer、origination 或 static；尤其没有把“补 Null0”当成一般修复。

## 当前结论与缺口

值得继续的是：用实际执行逐步暴露局部义务，让对象实现和边界要求一起收敛；暂时不要求全网正确 RIB。已经出现的反例也说明，需要显式处理共享对象保护、静默的结构缺失和没有立即全局收益的中间步骤。

尚未实现正式自动 AG 推导、跨配置版本增量仿真、完备候选生成、最小修复或通用 functional subspecification。上述 timings 使用固定 jar 加原生观察 overlay；随后完整 source build 和独立 runtime 回归也已通过，但没有将不同 runtime 的耗时混合成一个性能结论。详细后续门槛见 [PLAN.md](PLAN.md)。

## 后续实验：共享谓词要求与实现反馈（2026-12-04）

新方向见 [PREDICATE_FLOW.md](PREDICATE_FLOW.md)，不继续扩充首轮 `frontier.py` 的故障规则。固定 session tree 与 origination，沿消息传播共享对象调用的条件，联合正负 intents，再把局部实现反馈用于选择阻断 witness。

10 个 native 对照中，7 个配置修复场景满足全部给定 intents；另外 3 个按预期返回固定接口冲突或未解决的实现选择。最大 prefix 对照为 512 prefixes、4,096 intents，聚合到 16 个对象输入、修改 4 个对象；长链对照覆盖 130 台设备、128 个串联对象。每个成功样本仅用原始/最终两次 native 仿真，检查全部建模 node-prefix 的存在性与可达路由 community。

最关键的反例是：行为层随意分配负面义务可能得到不可实现的局部函数；加入本地表达能力检查后，两个对象可以分担阻断。另一个测试仍能让贪心选择卡住，因此本轮没有声称一般端到端完备性。长链条件从展开路径改成共享前驱，把该 128 层家族的 child references 从 33,020 降至 1,016；这不代表全算法或原生 BGP 的复杂度变为线性。

证据见 [本轮记录](evidence/20261204-predicate/README.md)。上文保留首轮结果，不能把它们当作新方法已支持八类故障的结论。

## 原始 userstudy_task1 的端到端实验

[USERSTUDY_TASK1.md](USERSTUDY_TASK1.md) 记录了原六设备 IOS 案例、用户授权的五个 connected loopback 调整，以及显式恢复的双 ECMP 要求。七条原 JSON 规约与 ECMP 条件最终全部通过，修改三个对象；纯 predicate 修复语言在 ECMP 与 no-transit 间存在直接冲突，加入受限的 route-map clause disposition 实现后得到可行解。

本次 68 个 Python 测试与 49 次 native 快照检查通过。新的证据与复跑入口见 [20261204-userstudy](evidence/20261204-userstudy/checks.json)。这扩大了实际 IOS、ECMP 与局部实现语言的覆盖，尚不构成一般 programmable route-map 或完整设备 AG。
