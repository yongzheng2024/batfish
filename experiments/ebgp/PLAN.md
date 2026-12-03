# 探索计划：让边界要求与配置实现一起确定

**后续进展。** [MESSAGE_FLOW.md](MESSAGE_FLOW.md) 已实现有界对象重选、多路径/属性分支与条件 AS-path 投影；[DEVICE_BOUNDARY.md](DEVICE_BOUNDARY.md) 开始将局部 policy relation 与邻居条件分离。后续验收聚焦组件规模、摘要持续压缩能力、跨环境的复用与失效，保留默认等优路径的历史状态缺口。首轮八类故障和完整 AG 推导仍不能据此宣称全部解决。

**2026-12-04 后续调整。** 按新的讨论，暂不处理 missing peer / origination；不再把下文的 structural capability 输入作为当前下一步。先假设已有 session tree、单一 origin、无路径竞争，检验共享对象调用能否聚合大量 intents，并用实现反馈延迟选择中间边界。可执行进展、反例与限制见 [PREDICATE_FLOW.md](PREDICATE_FLOW.md)。这些假设是可放开的实验边界，不是硬编码故障类别。下文保留首轮计划与证据，不能将其当作新方法已经实现的能力清单。

本轮先建立可反驳的方法实验，不把一个修复启发式固定成架构。当前可执行部分是 native concrete simulation、有限消息观察、受限 community 修复、结构缺失检查；自动 assume-guarantee 推导尚未实现。

## 固定骨架

1. 路由语义由 Batfish 的真实 route-message computation 决定。修复候选必须落成可执行配置，再仿真；不使用 SMT、约束求解器、预先算出的完整正确 RIB。
2. 配置对象沿用 `(device, kind, name)` 的身份。一个共享对象只修改一次，所有调用共同受影响。不能给同一 community-list 的不同调用偷偷赋不同函数；不能把 peer identity 添进本来没有这个参数的对象接口。
3. 分开保存当前事实、未兑现要求、允许实施的配置操作。要求“希望有一条 P 的路由”不是一条收到的 BGP announcement。
4. `SATISFIED_IN_SNAPSHOT` 只指提供的 concrete scenario 和 intents。超时、预算耗尽、样本不全、没有候选，均不能报告不可修复。样本关系不是全称 functional subspecification。
5. missing peer、network、static 属于对象存在性和连接问题，不能都伪装成某个 route-map 的属性错误。

## 边界到底保存什么

给设备或对象维护三种记录，暂不合并成一个“大 symbolic RIB”。

- **Observed transition**：此次真实收到的消息、执行位置、策略接受/拒绝及实际输出。给出配置版本和环境版本；可以有有界样本，计数独立保留。输入是 witness，不保证覆盖其他输入。
- **Pending obligation**：来自 intent 的部分要求，例如 P 必须存在、只能从某下一跳选择、某 prefix 不应导出、某 session 应存在。保留未知字段，不默认指定所有 community、LP、AS-path。它尚不是 guarantee。
- **Implementation capability**：允许修改或新增的对象、语法/平台限制、固定的协议 envelope、共享引用和不能破坏的行为。peer 创建还需要端点与策略 attachment；static 创建需要合法转发动作和来源授权。

当前 `frontier.py` 只是这个分离的最小试验：真实 rejected message 提供一个 community 值；当前对象给出可编辑位置；intent/protect 给出外部验收条件；候选经完整仿真检查。它并未算出正式的 AG interface。

更像 AG 的中间结果可以是“在已见输入集合 W 下，配置 c 产生这些输出，并满足 obligation R 的这些部分”。把 W 扩大、把 R 细化是后续迭代；若想覆盖所有合法环境，必须另外给出穷尽边界或健全抽象的论证。不能把当前邻居 RIB 作为永远成立的 assumption。

## 实验已改变的判断

串联多个阻断点时，后面的错误在当前仿真中根本没有被目标路由执行。修好第一处之后，第二处才暴露。沿途获得目标路由的设备数可以增加，最终 intent 仍为 false。因此仅按“满足多少最终 intents”贪心会停在平台上。

受限 frontier 原型在 64 设备、8 个阻断点上根据实际消息依次修改 8 个对象，没有读取 injected faults 或 reference。这个结果说明不必预先枚举整个修复笛卡尔积；**不说明该启发式一般有效**。它偏爱传播范围增加，在禁止传播、多源竞争、必须先撤回、需要临时退步的场景中会失败。

共享对象对照中，修改同一个 list 可以恢复目标 P，却破坏原本正确的 Q。完整仿真拒绝此修改，原型报告 STALLED。这不是候选生成的小问题：以后局部 replay/cache 必须包含其他调用义务，不能只记当前 P 的成功 witness。

missing origination 和 missing backing route 在下游都表现为没有 P 消息。只看消息无法区别；设备内的 origination activation 与 exact-prefix main-RIB 依赖必须进入结构解释。missing peer 更不会产生可供反向追踪的真实 BGP 消息。

## missing configuration 的下一步

`inspect_missing.py` 已能把显式 session intent 与设备接口、ASN、现有 peer 配置联系起来；即使 session 图没有边，也能指出一端 peer object 缺失。它只给同子网候选，物理连接仍需 inventory/L1/L2 证据，不能凭 IP 同网段宣称有线缆。

对 origination：分别查看 network statement、configured backing 和当前 active exact-prefix main RIB。static 存在而 network 不存在只是缺少 origination 的假设；可能是有意不发布，也可能使用 redistribution。network 存在但没有 active backing 提供更局部的解释，但依然不能自动补 Null0。

下一小步先引入显式 capability 输入：谁拥有哪些可发布 prefix、允许哪些接口间的 session、允许的 forwarding action。它是需求/资产约束，不是正确配置 oracle。先做单个结构对象的候选实例化，保留 attachment 未定；让真实消息及保护场景逐步约束 attachment。不要一开始为每一对设备建立全部可能 peer。

## 沟通仍然可能全局吗

是。当前原型是中心协调器，原生协议计算是设备之间的分布式语义；两者不能混为一谈。修复请求可以通过 inventory/dependency graph 传递，无须依赖一个尚不存在的 BGP session，但不能混入实际路由通道。

局部性只能依靠可验证的影响边界：某改动只改变了少数对象输出，才沿受影响边继续传播。一次 local-preference 变化可能引发长链撤回和替代路径；一个共享 prefix-list 也可能影响很多 peer。最坏影响区域仍是全网。需要保留版本、失效和撤回，而不只是添加新的好消息。

跨设备闭环暂时用 concrete replay + 全网回归作为基准。随后可以尝试局部缓存和增量失效，但每个优化都要与基准比对。遇到强耦合的组件可以临时扩大协商范围；组件过大时报告成本，不用“模块化”一词掩盖全局工作。

## 分阶段实验与停止条件

**已经完成**：八类 eBGP fault fixtures；双故障干预和非唯一实现对照；bounded observer；512 节点长链与高密度对照；隐藏障碍家族；受限无 oracle 修复；共享对象负例；missing-object evidence。

**下一阶段：模块执行边界。** 将 vendor object 身份与 native policy 调用对齐，保存足够执行 local replay 的真实输入。摘要字段只能用来展示，不能拿缺字段 route 重建执行上下文。验收：同一对象不同 attachment 的 replay 与 native 全网执行结果相同；共享对象冲突必须被发现。

**随后：有条件复用仿真。** 缓存 parsed configurations，明确变化设备；再研究 policy/object 改动怎样撤回旧消息、重算 affected RIB delta。验收需要 peer up/down、origination 消失、best path 切换、先前 rejected route 变为 accepted、多个对象同时改变；与全新仿真逐项比对。当前引擎支持路由迭代增量，不等于自动支持跨配置版本增量。

**随后：结构对象候选。** 从已授权端点/来源生成 missing peer、network、static 的局部实现；先处理可确定部分，未定 policy attachment 留作后续义务。验收必须包含缺失双方 peer、缺 backing、多个候选来源和有意不发布的负例。

**随后：更一般的进展与冲突处理。** 比较局部 unmet obligation 数、跨越阻断的 witness、受保护行为变化；允许有限暂退和替代分支，并记录失败组合。是否需要符号摘要尚不决定。若使用摘要，必须说明等价性依赖哪些字段，并被反例驱动地细分；不能直接将逐字段集合的笛卡尔积当作可实现路由。

每阶段都可证伪：若局部重放的依赖集接近全网、摘要几乎不能合并、候选数随对象数指数增长，记录并调整方向。只要超时或预算用尽，保留 unresolved 状态和成本，不输出“无解”。

## 时间与空间应该怎么分析

设 K 为实际候选数，P_j 为第 j 次解析/转换成本，M_j 为处理的消息数，X_j 为本地策略调用及 RIB/调度工作。当前成本近似是 `sum_j(P_j + X_j + message_processing(M_j))`，再加 JVM 启动、序列化和协调。它不是 `O(devices)`，也不能只用传播轮数描述。

实测 chain 的轮数随长度增长，mesh 轮数很小但消息和 export 拒绝很多。语义工作量还受 prefix 数、变化次数、路径竞争、共享对象扇出影响。K 没有多项式保证；纯仿真避免构造某类全局公式，并不自动避免组合搜索。

observer 的 retained sample 条数有固定上限，计数器种类固定；这只约束观测层。Batfish 本身仍保存真实 route/AS-path/RIB 状态，深链 AS-path 长度可随深度增长。当前运行未测峰值内存，不能给出整体空间可扩展结论。

下一轮应固定 JVM/并发，重复采样；分别变化 N、E、prefix 数、故障数、共享对象扇出和候选预算。记录 local replay/cache 命中、被失效的设备和 prefix、消息/撤回、候选数、unknown 比例、总耗时和 RSS。当前 timings 是并发运行中的单次可复现样本，不是论文性能结论。

## FPGA 类比保留在哪里

Yosys 区分较粗和较细的表示，并在 technology mapping 中落实到实现原语；Vivado implementation 接受 synthesized design，再做 placement/routing。这支持“行为要求与实现资源分层落实”的类比。[Yosys 官方文档](https://yosyshq.readthedocs.io/projects/yosys/en/0.45/using_yosys/synthesis/index.html)、[AMD 官方流程](https://docs.amd.com/r/2025.1-English/ug904-vivado-implementation/Beginning-the-Implementation-Flow)。

对我们的启发是把对象能力、连接和部分行为要求分别表示，让实现反馈约束下一次选择。不要先填满所有内部 wire/route 属性，也不要一开始就固定全部 peer 和路径方案。这个设计建议是我们的类比推断，不是上述工具提供了网络修复算法。传统 synthesis 的行为输入与网络错误配置不是同一个问题；intent 和可修改范围仍需显式提供。

## 与已有工程的关系

`speclens/PROGRAMMABLE_REPAIR_RESTART_PLAN.md` 的对象身份、函数确定性、native envelope、共享调用一致性继续作为语义约束。现有 symbolic functional subspecification 可用于离线比较和检查概念，但不进入这里的修复引擎。

`~/codes/netx-old` 中的 prepared candidate universe、合同边界、domain propagation 和 backtracking 提供了值得复查的经验。其文档明确 joint repair space 围绕同一个 prepared candidate universe；本轮暂不复制这条搜索架构。详细属性输出本身不能证明状态爆炸，必须用候选数、不能合并的相关状态和实际成本检验。后续只在具体边界需要时借用独立片段，并记录来源。

收尾时发现源 `~/codes/batfish` 已另行推进到 `d8f857cf98`，而本实验仍固定在起始 `1a7e846df4`。新的 architecture correction 区分了“共享 replacement function”和“先独立定义 native parameterized object，再连接调用”；前者已验证，后者 Java 集成仍有缺口。这个修正很重要：不能假定已有代码已经提供可独立重放的 native object body。下一阶段应先定义这个执行边界。本轮没有合并期间的两条 SMT/文档提交，也没有修改源目录。
