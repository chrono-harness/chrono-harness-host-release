# chrono-harness-host-release 使用说明

[English](USAGE.md) · [产品说明](../README.zh-CN.md) · [中文规则](../CLAUDE.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

构建和发布宿主平台包。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

## 准备工作区

首次检出运行 `mise trust` 和 `mise run harness-setup`。本仓默认安装策略为 `pinned`。固定配方读取 [.config/mise/conf.d/chrono-harness.toml](../.config/mise/conf.d/chrono-harness.toml)。模板答案 `tool_versions` 可以为每个工具选择 stable、preview 或精确标签。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 会为已选组织工具安装各自最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。本仓 CI 由 `.chrono-harness/ci/install.sh` 安装登记的检查工具。各分支、标签和 detached HEAD 使用相同规则。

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
