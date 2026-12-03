# 共享对象行为：一个可反驳的起点

后续已增加对象重选和多路径/属性分支，见 [MESSAGE_FLOW.md](MESSAGE_FLOW.md)。本文保留第一阶段的实现、反例和限制。

本实验探索：大量失败与成功 intents，能否约束少量共享对象的行为，并让局部配置的表达能力参与跨设备边界选择？暂时固定已有 peer、origination、backing 和路由路径。假设用于缩小问题，不根据注入的故障类型编写修复分支。

`predicate_flow.py` 只读取当前 configs 与 intents。它不读 reference、注入位置、正确 RIB、用户给出的中间合同，也不调用 SMT/CHC/SAT 库。`predicate_experiments.py` 与 `benchmark_predicate_flow.py` 是外部评测生成器，修复程序不导入它们。

## 实际执行了什么

1. 用严格限定的 IOS 解释器读取本地 route-map、prefix-list、community-list 和现有 session。沿树传递带条件的 route messages。路由属性中的 community 集合仍是具体值，路由存在条件可以是符号。
2. 每个 community-list 的调用使用 `(device, community-list, name, community-set)` 标识。同一个对象收到相同输入，只能有同一个返回值。prefix、peer、attachment 不被偷偷添加为函数参数。同名对象在不同设备上仍然独立。
3. 未定的匹配结果不会立即截断传播。例如两个过滤器串联时，末端路由条件是 `F_A(S) AND F_B(S)`；即使当前 A 拒绝该路由，B 的依赖也能暴露。符号消息是“在这些行为实现后可达”的条件，不伪装成当前收到的 announcement。
4. 对必须存在的路由，提取其路径上的必需条件；对必须不存在的路由，保留“至少一个条件失败”的选择。targets 与 protect 都使用给定的 intent 真值要求，不冻结成功 intent 的当前具体 RIB。
5. 协调器选择负面 intent 的阻断 witness。每次选择之前，本地对象检查累积输入/输出要求在其实现语言中是否可表达；不能表达就尝试另一个位置。此阶段不枚举具体配置。
6. 把确定的有限输入/输出要求编译为 community-list，生成 config diff。重读候选配置，再用 native Batfish 完整仿真验收。成功样本使用两次 native 仿真：原始和最终候选；并非每个 prefix、对象或候选都运行一次全网仿真。

这属于**受限的 symbolic route-message simulation + 共享函数要求 + 局部实现反馈**。符号解释器是新的 Python 研究原型，不是已经接入 Batfish 原生 policy executor 的 symbolic engine。原生 IBDP 负责独立对照和最终验证；目前比较所有已建模的 node-prefix 路由存在性、可达非源节点的 community 集合，以及全部 eBGP session。有限对照不是解释器语义的形式证明。

## 先保留选择，再接受实现反馈

考虑所有 intents 使用相同固定路径、依次经过 A 和 B：

- 含 `{x,y}` 的路由必须到达。
- 只含 `{x}` 的路由不能到达。
- 只含 `{y}` 的路由不能到达。

若先把两个阻断义务都分给 A，任意布尔函数可以表达这组输入/输出，但当前允许的 OR-of-literal-membership 实现不行：允许 `{x,y}` 需要允许 x 或 y，两个单元素输入却都要求拒绝。

加入局部反馈后，可以让 A 允许 y、拒绝 x；B 允许 x、拒绝 y。含两者的路由穿过两个对象，两个单元素输入分别被阻断。不需要先指定完整正确 RIB，也不需要枚举这两个设备的全部配置组合。`implementation-feedback` 对照保存了被拒绝的局部要求和最终两份修改。

但这还不是完整的协商算法。当前选择是单调贪心，没有撤销已选 witness：一个较早的合法选择，仍可能堵死后续要求。单元测试构造了这种情况，并另外给出可行替代赋值。返回 `UNRESOLVED_IMPLEMENTATION_CHOICES`，不能解释为网络不可修复。下一步更值得研究冲突依赖与小范围重选，而不是直接加入全局穷举。

## 明确的假设和状态

- 直接连接、对称、已启用的 eBGP session 构成树；设备 ASN 不重复，每个 prefix 只有一个固定来源。
- 来源是 network statement 加现有精确 Null0 static backing；不创建结构对象，不修改发布范围。
- intents 只检查指定 node-prefix 的 main-RIB 存在/不存在，不覆盖包交付、故障环境或 best-path preference。
- route-map 支持有序 permit/deny、固定 prefix-list 匹配、单个 named community-list 匹配和固定 set-community。对于一个调用，允许的 accepted community 输出最多一个；多个相关属性分支明确拒绝，不做逐字段笛卡尔积。
- 对象可编辑类别目前只有 standard community-list，每行一个普通 literal；编译语言是若干 literal membership 的析取。输入配置中的单 literal deny/permit 按顺序解释；保留原实现若它已满足要求。不支持 regex、multi-literal conjunction 或 reserved `65535:*` 协议行为。
- 路径义务只支持 conjunction；负面路径中未强制变量需要统一 polarity。一般布尔选择返回不支持。这是本实验推理的适用域，不代表未来方法必须如此。

`INCONSISTENT_FIXED_MODEL` 仅表示当前固定对象接口和结构下要求冲突。例如同一个对象实际输入完全相同，沿同一组过滤器传播，却要求一个 prefix 到达、另一个不能到达。修改固定的 producer、增添 prefix-sensitive 对象或改变结构可能使其可修复。

`NO_IMPLEMENTATION_IN_LITERAL_LANGUAGE` 表示当前有限函数要求不能由这个小语言实现。协调器不能继续选择时使用更保守的 `UNRESOLVED_IMPLEMENTATION_CHOICES`。`OUTSIDE_MODEL` 包括未建模语义或 native 对照不一致。只有最终 native 验证通过才输出 `SATISFIED_IN_SNAPSHOT`。

这些部分输入/输出要求接近有限场景中的 functional subspecification，但不是已证明的全称 assume-guarantee interface。跨设备约束仍由中心 Python 协调器汇集；“路由协议分布式”不能推出“修复计算完全局部”。

## 规模与表示：不能只数符号变量

共享输入可显著减少函数要求，但不会消除所有工作。设 P 为 prefixes 数、E 为树边数、K 为实际不同的对象输入数、D 为路径深度、I 为 intents 数：

- 消息传递仍为 P×E；原生 BGP 的迭代、AS-path、解析与序列化另有成本。
- K 受实际 community 输入多样性决定。许多 prefixes 使用相同 tags 时共享很好；每个 prefix 有不同输入时，K 仍可随 P×对象数增长。
- policy cache 仅在语法确认不读取 prefix 时忽略 prefix。源端 prefix-list 匹配仍按 prefix 计算；当前线性扫描长 prefix-list 也可能产生平方成本。
- 第一版把每个消息的完整祖先条件展开保存，链上 child references 近似 D²。改为保留共享前驱节点后，这个链家族的 provenance references 是线性的。读取 leaf obligation 时仍需遍历相关依赖，解释证据本身仍可能有 I×D 的大小。
- 本地可实现性检查只判断有限例子能否由 literal OR 表达；它扫描当前要求。协调器有多轮选择和覆盖统计，并非线性复杂度，也没有修复最优性或一般完备性保证。

固定 13 设备、4 个串联过滤对象、8 个叶节点的实验，将 prefixes 从 16 增至 128、512：intents 为 128、1,024、4,096，失败 intents 为 64、512、2,048；函数输入始终 16 个，每例修改 4 个对象。它验证了共享输入归并，没有证明一般大型 BGP 网络可扩展。

32 与 128 层的长链对照，第一版分别保存 2,108 与 33,020 个条件 child references；共享前驱实现对应 248 与 1,016。128 层样本共有 130 台设备、16 个 prefixes、512 个函数输入，需修改 128 个对象。这是有意构造的长依赖，不是一般网络性能上界。

时间是单次本地样本，native `simulation_seconds` 不包括 JVM 启动、解析、输出和 Python 阶段；报告另列 native process wall time。未测峰值内存，不提供整体空间可扩展结论。完整记录在 `evidence/20261204-predicate/`，大型快照留在被忽略的 `runs/`。

## 复现与下一步

```sh
python3 -m unittest discover -s experiments/ebgp -p 'test_*.py'
python3 experiments/ebgp/benchmark_predicate_flow.py --output experiments/ebgp/runs/predicate-new
python3 experiments/ebgp/predicate_experiments.py --prefixes 32 --depth 3 --leaves 4 --output /tmp/predicate-input
python3 experiments/ebgp/predicate_flow.py --configs /tmp/predicate-input/configs --intents /tmp/predicate-input/intents.json --output /tmp/predicate-result
```

使用已有 `.runtime/fresh`；可传 `--runtime` 指定另一个 hash 固定的 native runtime。输出目录须不存在。`functional-model.json` 保存共享调用、条件图和 intent 关联；`requirements.json` 保存行为要求、选择及局部反馈；`implementation.json` 和 `candidate.diff` 保存实际修改；baseline/validation 保存独立 native 证据。

下一轮先比较两项互相独立的放松：其一，利用冲突里的对象与 intents 做小范围 witness 重选，并显式计量重选成本；其二，允许多个相关 community 输出，保持条件与属性绑定，观察 K 是否爆炸。随后才讨论替代路径和 best-path 的反馈。缺失 peer/origination 继续暂缓。FPGA 类比在此仅是研究启发：延迟内部实现选择，让可实现性反馈到行为分配；并不据此声称已有通用网络综合流程。
