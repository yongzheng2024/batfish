# 消息仿真、对象重选与相关属性分支

后续已开始 [设备局部策略边界复用实验](DEVICE_BOUNDARY.md)，明确区分局部语义复用与网络保证更新。

这是 [predicate-flow](PREDICATE_FLOW.md) 的下一步：解决其已知贪心陷阱，允许现有 eBGP 拓扑中多个候选路径，并让 community、local-preference、MED 的分支保持相关。固定 peer、单一 origin 和现有 backing，仍不创建缺失结构。

入口是 `message_flow.py`。只读当前配置和 intents，不读参考配置、注入位置、目标 RIB 或人工中间合同。网络语义来自消息迭代；修复协调是显式、有预算的领域搜索，不是“完全不搜索”。没有 SMT/CHC/SAT 后端，也不先建立一份全网目标方程再求解。

## 贪心陷阱怎样被处理

每个 intent 使用消息仿真产生的一个条件。协调器按**对象身份**连接 intents：同一 community-list 的不同输入也属于同一组件，因为它们必须由一个函数实现。不同组件独立处理，不枚举它们的方案笛卡尔积。

在组件内，每次为一条 intent 选择足够的局部行为 witness，立即检查对应对象是否能用当前 literal-membership 语言实现。实现冲突保存为带对象身份的 nogood。后续失败时，回退先前选择，继续尝试替代 witness。实现不是基于已知错误模式的字符串替换；从有限函数输入/输出义务编译为配置，然后重新仿真。

旧陷阱现在需要一次回退即可修复，原生 Batfish 验证通过。把同一问题复制到 96 个 prefixes、8 个叶节点，仍是相同的 7 次行为选择、1 次回退。16 组相互独立的陷阱分为 16 个组件，各回退一次，总共 112 次行为选择；没有把 16 组选择相乘。

这不是完备高效算法的证明。共享对象可以把组件连成全网；组件内搜索最坏可指数增长，且目前是回溯加局部冲突记忆，没有通用非时序回跳或最小修复保证。`UNKNOWN_SEARCH_BUDGET` 与有限域穷尽分开记录。

## 多路径是通过消息计算的

每台设备维护来自每个 peer 的当前条件消息，并计算本地条件化的最优路由。新消息**替换**旧消息，包括撤销；只有选中的路由进入 export。export 拒绝最优路由时，不擅自把次优路由发出去。

不同分支保存完整属性组合，例如 `c -> ({A}, LP=250, MED=5)`、`!c -> ({B}, LP=50, MED=50)`。不会产生 `({B}, LP=250)` 这样的虚构组合。相同输出元组合并其条件；不同输出继续分别传播。条件使用 canonical decision diagrams 去重和判断消息是否变化，作用是表示消息条件，不是构造全网 intent 合取公式。该表示本身仍可能增长到预算上限。

选路支持此固定 Batfish 版本的 LP、AS-path 长度、MED，以及显式 AS-path-relax 模式下的 router-ID/neighbor-IP 比较。weight、origin type、直连下一跳成本等在子集中固定；不支持 ECMP、iBGP、AS-path regex、任意 set 动作或所有设备平台。

native 对照特意覆盖较长路径因 LP 更高而胜出、MED 改变赢家、晚到的更好路径撤销旧公告，以及“上游路径选择与下游 export filter 同时需要修改”。每份候选检查所有建模 node-prefix 的存在性、下一跳、community、LP、MED 和完整 AS-path，不只检查最终 intents。

## 完整 AS-path 为什么没有枚举

第一版仍把每条完整 AS-path 作为不同 route variant。串联菱形中这个表示迅速膨胀：8 层、1 个 prefix 时最多 384 个本地候选 variant、2,550 次 symbolic message transfer。

现在按本地选路真正读取的字段分组：属性元组、路径长度、接收 peer 和 originator。AS-path 每个位置的 ASN 候选保留自己的 guard，**所有位置使用同一组对象函数赋值**。防环读取条件化的 ASN 成员关系；native 验证时在一个确定赋值下恢复每个位置，得到完整路径。没有独立选择每个位置，因此不会产生不同分支的混合路径。

同样 8 层家族最多 3 个候选类别、94 次 transfer。24 层、73 台设备，有 `2^24` 种源到末端的前向路径组合；单 prefix 的实验仍最多 3 个本地候选类别、286 次 transfer。16 prefixes 的 native 修复对照有 384 条 intents、48 个函数输入，联合修改 24 个对象。

这个投影依赖当前操作只读取 AS-path 长度和 ASN membership。增加 regex、ordered path matching、prepend、AS-set 等行为时必须扩展或拒绝，不能直接复用当前摘要。存储的条件和 path-position 项仍会增长：24 层、16 prefixes 样本保存 2,306 个 guard nodes 和 55,296 个 path-slot terms，不能宣称整体线性。

## 核对发现的默认等优语义边界

固定版本的 `BgpRib.compareAsPath` 在默认 EXACT_PATH 模式下，对不同 AS-path 的等优候选比较会产生 incumbent/arrival-order 依赖。直接套用“随后比较 router ID”会与 native 结果不一致；额外对照确实捕获了这个错误。

当前实现对可能影响结果的这类默认等优竞争返回 `OUTSIDE_MODEL`。输入配置已显式指定 `bgp bestpath as-path multipath-relax` 时，长度比较后可以继续按 native router-ID/neighbor-IP 规则处理，已单独对照。修复器不会偷偷添加该配置，也没有修改 native 引擎来配合模型。

因此，多路径支持不等于已覆盖全部 BGP 调度语义。这个反例也说明设备摘要需要明确状态依赖：若选路依赖 incumbent，不能把设备简单当作无状态、与消息历史无关的函数。当前边界通过拒绝该输入保守处理。

## 输出究竟是什么

- `model.json`：条件消息、相关属性和路径摘要，供解释传播与依赖。
- `requirements.json`：对象的有限输入/输出义务、组件划分统计、回退和局部冲突证据。
- `implementation.json` / `candidate.diff`：由义务落实的实际配置修改。
- `baseline` / `validation`：独立 native 仿真与 provenance。

消息层有 symbolic route information，最终交给对象实现层的是部分函数关系，不是完整正确 RIB。但当前仍没有通用的设备级 assume-guarantee 证书：输入域来自这次有界仿真，局部义务已选择了一个足够 witness，接口没有覆盖任意邻居环境。

## 明确失败和成本

`EXHAUSTED_FINITE_CHOICES` 仅表示在当前仿真模型、固定结构和 literal 实现语言中穷尽了相应组件的选择；不能推出允许改其他对象或结构后仍不可修复。超时、递归上限、guard/variant/message/search 预算分别报告 unknown。某些配置的部分行为可能不收敛，不能把未完成仿真当成不存在路由。

覆盖式属性分支可以合并：32 层样本只有两个本地属性类别；但它仍建立了 22,584 个 guard nodes。逐层 additive 加入不同 community 的样本则无法这样合并，16-variant 限制会明确停止。这是真实反例，未隐藏或转成“无解”。

原生 `simulation_seconds` 不含 JVM 启动、解析、输出和 Python 阶段；报告另列 process wall time。测量是本机单次样本，未测峰值 RSS，也没有一般复杂度保证。

## 复现

```sh
python3 -m unittest discover -s experiments/ebgp -p 'test_*.py'
python3 experiments/ebgp/benchmark_message_flow.py --output experiments/ebgp/runs/messages-new
python3 experiments/ebgp/message_flow.py --configs /path/to/configs --intents /path/to/intents.json --output /tmp/message-repair
```

`--search-budget`、`--guard-limit`、`--variant-limit`、`--message-limit` 控制研究原型的资源边界。默认使用已固定哈希的 `.runtime/fresh`。证据保存于 `evidence/20261204-messages/`；完整大型快照留在 ignored `runs/`。完整路径枚举版本可从 commit `51ed09e555` 复现，便于验证表示改变的作用。

下一步是设备边界复用：先分离设备自身的 policy relation 与邻居条件，换上游后复用相同本地语义；遇到新输入扩充关系，遇到本地配置变化或选路适用条件破坏时失效。该步骤仍需 native 对照，不能把一次成功运行的完整符号状态直接命名为可复用接口。
