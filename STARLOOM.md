# Starloom

从 Batfish / SpecLens 的 `1a7e846df4` 创建的独立实验分支。冻结的原目录不参与实验修改。

当前入口：[eBGP simulation lab](experiments/ebgp/README.md)。先建立可以反驳方法的错误案例、原生仿真和测量，再探索设备级解释与修复。探索基于 route-message simulation，可以保留未定的对象行为；最终配置由原生 concrete simulation 验证。不调用 SMT，不先求全网目标 RIB。

最新实验：[共享谓词行为与实现反馈](experiments/ebgp/PREDICATE_FLOW.md)。暂时固定 peer、origination 和单一路径，联合成功与失败 intents，探索从共享对象的输入推导部分行为要求。这是受限的 symbolic message 实验，尚非一般的模块化修复方法。

随后扩展：[对象重选与多路径消息](experiments/ebgp/MESSAGE_FLOW.md)。已有回退、局部冲突记忆、相关属性分支、条件 best-path 与 AS-path 投影，继续保留明确的协议与搜索边界。

最新端到端案例：[原始 userstudy_task1](experiments/ebgp/USERSTUDY_TASK1.md)。保留真实 IOS peer-group、prepend 与 ECMP，经用户授权改用 connected loopback 起源；七条规约加双 ECMP 要求全部通过。实验也揭示共享 predicate 的实现冲突，并加入受限的 route-map 条目 disposition 修复。

原有 object module / programmable repair 保留在历史与代码中，作为模块语义和配置实现的参考。它们不自动成为本实验的求解后端。
