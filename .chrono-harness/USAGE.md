# chrono-harness-host-release 使用说明

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

构建和发布宿主平台包。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。本仓默认安装策略为 `pinned`。固定配方读取 [.config/mise/conf.d/chrono-harness.toml](../.config/mise/conf.d/chrono-harness.toml)。模板答案 `tool_versions` 可以为每个工具选择 stable、preview 或精确标签。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 会为已选组织工具安装各自最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。本仓 CI 由 `.chrono-harness/ci/install.sh` 安装登记的检查工具。各分支、标签和 detached HEAD 使用相同规则。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。完整规则和本仓开发步骤见根 [CLAUDE.md](../CLAUDE.md)。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 本仓验证

产品位于 [`crates/host-release`](../crates/host-release)。原生测试位于 [`crates/host-release-tests`](../crates/host-release-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 按 Git 变更选择发布配方的生产证明、独立边界预期及原生检查。GitHub 汇总读取固定候选的单元原件。

## 安装 Action

正式发行作业将精确版本与 Linux x86_64、macOS arm64 下载摘要写入本仓的 `component-actions/stable`。回补公开正式版时，从 `dev` 派发同一 Release 工作流，`tag` 填完整版本标签。沿用本仓内容写入权限。同版重放复用提交，晚到旧版不移动分支。

要切换项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```
