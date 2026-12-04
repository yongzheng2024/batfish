# 设备边界复用：先把局部策略关系与邻居条件分开

本阶段接续 [消息与修复实验](MESSAGE_FLOW.md)，检验“换上游，本设备哪些语义仍能复用”。新增 `device_boundary.py`，并已接入消息仿真。**当前分离的是设备拥有的 policy-execution 关系，不是完整设备级 AG 证书。** best-path、session envelope、防环与历史状态仍由外层模拟器处理。

## 边界保留什么

每台设备有独立的 policy relation、局部条件图和对象函数输入。局部条件图只引用本设备的配置对象，例如 `F_n001_CHOOSE({65000:7})`；不捕获上游某个对象的函数、全网 guard ID 或某次具体 RIB。组合时才把局部函数引用接到当前消息条件上。

策略执行输入区分 original route attributes 和经过协议预处理的 output attributes。例如 eBGP pre-export 重置 LP/MED、处理 send-community 后，再执行 export policy；把二者混成一个 route record 会丢失执行上下文。当前 DSL 没有 continue、嵌套调用或在匹配前执行 set 的控制流，不能把这个简化接口推广为任意 native policy 接口。

输出是 `Reject | Accept(community, LP, MED)` 的条件分支。同一个局部函数赋值下最多有一个 accepted 输出。多个分支仍保持属性相关性。

## 输入也按语义依赖压缩

缓存不是只凭已见样本相似就合并。支持的策略语法允许保守分析哪些字段会被读取或保留：

- 有 prefix-list 匹配时保留 prefix。
- 有 community-list 匹配时保留 original community 集合。
- 任何 permit 分支保留或 additive 更新 community 时，保留预处理后的 output community。
- 任何 permit 分支没有覆盖 LP/MED 时，保留对应 output 字段。

如果每个 accepted 分支都覆盖某个 output 字段，就不依赖它的初值。原始 LP/MED 在本 DSL 中不参与 match，不能仅因为 route record 中存在就强行塞进接口。

例如，一个策略只读取 community，并在两个分支中完整覆盖 community/LP/MED，则输入投影只需 original community。换 prefix、改变未读取的原始 LP/MED，都可复用同一关系行。另一个无条件写满三个字段的策略，输入投影可以为空。这是依赖分析下的输入等价类，不是推测所有未知输入都行为相同。

新的**已读取字段值**出现时，计算新的关系行；旧行继续有效。没有覆盖的字段不能省略：测试专门保留一个分支的 LP，确认改变初始 LP 会产生不同输入类和输出。

## 复用与失效规则

`BoundaryStore` 使用 `(device, local configuration SHA256)` 标识版本。本地文本变化会保守建立新边界；没有尝试证明不同文本语义等价。只改邻居配置，本设备版本不变，可以复用已有局部关系。

`device-policy-boundaries.json` 是独立可读的关系材料：局部 config hash、作用域、适用条件、输入投影、局部函数引用及相关输出。`replay_snapshot` 能在不载入全网模型或重新解析 router 的情况下执行已覆盖的投影类；未知投影返回 cache miss，已知拒绝返回空结果，配置版本不符则明确拒绝。导出的快照不会随内存中的后续扩充而悄悄改变。

但这些规则只约束本地 policy relation。选路的适用条件不成立时，不能因为 policy 缓存命中就继续宣称设备保证有效。默认 EXACT_PATH 等优竞争的历史依赖仍触发 OUTSIDE_MODEL。

## 实验揭示的区别

`benchmark_boundary_reuse.py` 对小菱形和 12 层串联菱形分别执行五种状态：原配置、上游改成已见输入、上游产生新输入、本地策略变化、恢复原配置。每次同时检查：

1. warm 与 cold 的全部条件消息和 AS-path-position guards 等价，不只是当前赋值下结果相同。
2. warm 结果与全新 native 仿真的存在性、下一跳和全部已建模属性一致。
3. 原始 intents 是否仍成立，哪些设备的选中路由变化，以及究竟省掉了多少本地关系计算。

37 设备、16 prefixes 的串联菱形中：

- 上游改为已见输入时，36 个设备模块复用；warm 需 16 次局部关系计算，同一新配置的 cold 需 40 次。
- 上游产生新输入时，36 个模块仍可复用，但需要按需增加相关输入类；warm 需 40 次局部关系计算，cold 需 64 次。
- 本地 n001 策略变化时，只有其版本失效，该次新增 2 次关系计算。
- 恢复原配置时，已有版本与关系全部复用，新增关系计算为 0。

**同时，两个上游变化场景都有 36/37 台设备的选中路由变化，原始选路 intents 不再全部成立。** 本地语义可复用，不等于原网络保证可复用，也不等于影响范围很小。这是本阶段的重要反例，不应只展示缓存命中率。

当前每次仍从头进行 symbolic message computation，并运行全新 native simulation。减少的是部分本地 policy 解释工作；尚未实现跨配置版本的全网增量 RIB 维护，也没有证明端到端耗时下降。缓存目前是进程内的追加版本存储，没有长期驱逐策略。单次时间、内存和真实网络性能仍需单独评估。

## 与 SpecLens 的语义要求对齐

参考 [PROGRAMMABLE_REPAIR_RESTART_PLAN.md](../../speclens/PROGRAMMABLE_REPAIR_RESTART_PLAN.md) 和 [OBJECT_FUNCTION_INTERFACES.md](../../speclens/OBJECT_FUNCTION_INTERFACES.md)：对象接口应来自实际读写依赖；相同对象输入不能因 peer 或 prefix 偷偷得到独立函数；有限调用一致性不等于一个实现对所有环境都安全。

本阶段保留这些约束，但不调用其 SMT/量词消去后端。Starloom 的 `requirements.json` 是当前场景下一组足够的有限 witness 义务，可能比必要条件更强；它不是完整的可实现解空间，也不是跨所有环境的 functional subspecification。复用同一设备的语义关系，同样不能替代跨环境的安全性与可行性论证。

## 接下来怎样检验完整设备边界

继续区分三件事：可复用的局部执行语义、随输入变化而更新的 assumption、需要重新验证的网络 guarantee。下一步应把 import、best-path、export 连接成显式设备算子，保留接收端口、缺席/撤销和必要的 incumbent 状态；再研究哪些输入摘要足以覆盖新的邻居行为。

评估时分别报告修复依赖组件大小、关系/guard/path 摘要大小、真正失效的节点与输入类，以及与相同修复能力和验收条件下的 fresh baseline 的成本差。不能用共享对象的数量代替实际更新范围，也不能用缓存命中次数冒充模块化整体收益。

```sh
python3 experiments/ebgp/benchmark_boundary_reuse.py --output experiments/ebgp/runs/boundary-new
python3 -m unittest discover -s experiments/ebgp -p 'test_*.py'
```

本阶段证据在 `evidence/20261204-boundary/`。这是设备边界探索的第一步；完整 AG 机制仍待建立。

## user-study 扩展的接口边界

[userstudy_task1](USERSTUDY_TASK1.md) 新增可选的 prefix-list predicate 输入和 route-map clause disposition 实现选择。后者是所有调用共享的局部配置参数，artifact 明确标记 `input_kind=implementation-parameter`，不能称为语义 route input。policy relation 的 profile 和缓存身份区分这两种能力开关；可改变 deny/permit 的分支一并参与字段依赖分析。

固定 prepend 用 transient policy effect 传递，协议 envelope 应用到相关 AS-path slots 后清除。ECMP selection 和路径集合能力仍在边界外，policy relation 不是完整 RIB AG。对于一个 projected shape 同时具有不同 AS path 的情况，当前实现明确拒绝，而非破坏路径相关性。
