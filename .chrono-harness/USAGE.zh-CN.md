# chrono-harness-host-release 使用说明

[English](USAGE.md) · [产品说明](../README.zh-CN.md) · [中文规则](../CLAUDE.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

构建和发布宿主平台包。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

## 准备工作区

首次检出运行 `mise trust` 和 `mise run harness-setup`。每次普通安装为[安装请求](installer/request.json)中的每个 Chrono 命令解析最新公开正式版。请求单独固定安装期间使用的 Host Release 解析器版本和平台摘要。安装后运行的 `chrono-host-release` 使用自己的 `stable` 选择。核对版本时，将执行文件摘要与发行资产和 `.chrono-harness/state/tool-selection/versions.toml` 中的记录对照。

[模板答案](template-answers.yml)默认选择 `stable`。用 `tool_versions` 逐项覆盖时须同步渲染后的安装请求。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 可选择各工具的最新测试版，也可换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。各分支、标签和 detached HEAD 使用相同规则。

安装器按[平台配置](config.json)为登记在 `.chrono-harness/bin/` 下的程序建立链接。使用 `mise exec -- chrono-host-release template-next-version-v1` 运行[首次命令](../README.zh-CN.md#安装并首次运行)。[mise 配方](../.config/mise/conf.d/chrono-harness.toml)提供选版前的默认值，并固定 Rust 与 Verus 配对。CI 检测、单元和汇总使用[固定组件 Action](ci/fixed-components/action.yml)和 [CI 安装器](ci/install.sh)，固定引用由依赖更新 PR 独立维护。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。失败时先看诊断，保留上次指南直到刷新成功。完整中文规则和本仓开发步骤见 [中文指南](../CLAUDE.zh-CN.md)。

## 跟踪拉取请求

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 本仓验证

产品位于 [`crates/host-release`](../crates/host-release)。原生测试位于 [`crates/host-release-tests`](../crates/host-release-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 按 Git 变更选择发布配方的生产证明、独立边界预期及原生检查。GitHub 汇总读取固定候选的单元原件。

本地和 CI 按操作系统及架构选用同一份检查配置。检查读取 Git 事实时使用 Git 2.15 引入的 `--no-optional-locks`。工作树操作使用 Git 2.31 引入的 `rev-parse --path-format=absolute`。检查入口支持 macOS 自带的 Bash 3.2，并把实际 Bash 主版本交给启动器以保留对应的执行诊断。原生构建使用 `rust-toolchain.toml` 选定的 Rust 与 Cargo 锁文件。形式化验证使用配套的 Verus 工具链，并核对本仓安装的证明启动器。工具准入沿用组织的冻结决定。[依赖准入决定](https://github.com/chrono-harness/chrono-harness-main/pull/278)

## 安装 Action

正式发行作业将精确版本与 Linux x86_64、macOS arm64 下载摘要写入本仓的 `component-actions/stable`。回补公开正式版时，从 `dev` 派发同一 Release 工作流，`tag` 填完整版本标签。沿用本仓内容写入权限。同版重放复用提交，晚到旧版不移动分支。

## 切换项目语言

要切换项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

## 选择依赖落地提交

依赖落地工作流运行 `chrono-host-release select-dependency-landing`，从 GITHUB_REPOSITORY、GITHUB_EVENT_NAME 和 GITHUB_EVENT_PATH 读取本次事件。CodeQL 工作流支持 workflow_run 和带 codeql_attempt 的 workflow_dispatch。只用匿名 CodeQL 源的宿主传入 --codeql-only。同仓 Dependabot 写作业传入 --pr-check .github/workflows/check.yml，由固定 head 和原生自动合并授权约束一次合并请求。命中时在 stdout 写 JSON，向 GITHUB_OUTPUT 追加 sha 和 base；自动事件未命中时说明原因并退出 0，输入、来源或操作失败时退出 1。

## 本地工作树维护

在主检出运行 `mise run harness-setup` 会按[发行固定值](maintenance-worker.toml)安装或刷新本克隆每两小时一次的维护。CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。要停用已有服务，在主检出运行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。

升级后用 `mise exec -- chrono-worktree status --host-root .` 查看登记与保护原因。旧登记不会自动改写。核对目标检出的归属、尚未交接的工作和[清理策略](cleanup.json)后，在主检出逐项运行 `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy`，其中 `path` 是已登记检出的绝对路径。若迁移被拒绝，保留现场并按回执处理。

原策略以创建后 23 小时和 24 小时分别判定复用与删除。现在两者都要求连续空闲 24 小时，首次观察、受管使用和最近写入均须满足窗口。只读访问需使用租约。仍在使用、身份未知、诊断未交接或保全失败的工作继续保留。维护不删除原分支。按回执 `source_preservation` 中的 `original_ref`、`index_ref` 和 `retained_ref` 在新目录[恢复并核对差异](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50)。
