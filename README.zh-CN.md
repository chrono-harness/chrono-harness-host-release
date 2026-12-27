# chrono-harness-host-release

[English](README.md) · [开发与检查](.chrono-harness/USAGE.zh-CN.md) · [中文规范](spec/catalog.zh-CN.json)

构建和发布宿主平台包。

## 安装并首次运行

本仓发行覆盖 Linux x86_64、Linux arm64 和 macOS arm64。安装或回退时从同一标签读取二进制和 SHA256SUMS，核对对应平台摘要。以下只读命令计算下一版，预期输出 `"0.1.12"`。

```sh
printf '%s\n' '{"floor":"0.1.2","latest":"0.1.11"}' | chrono-host-release template-next-version-v1
```

## 开发和保留结果

在仓库根目录运行 `mise exec -- ./check.sh`。本仓的 mise 配置固定 Verus 版本，检查按变更验证发布配方及其消费者。

本地完整检查的固定汇总报告、准备输入和执行原件由 runner 保留 24 小时。最后一份成功报告到期，且读者与交接义务结束后，模板维护任务释放其引用，后续轮次回收原件。两组证明编译库及依赖清单位于 `release-proofs/`，供原生检查核对编译输入；整次检查持有工作树租约。工作树维护在取得排他租约后回收该批编译文件和专用的 `native-check/`。需要长期使用的结果应在窗口内复制到检出外。既有未登记目录由持有者核对并转存后显式接管。

按宿主登记执行 `mise run harness-maintain-checks` 与 `mise exec -- chrono-worktree maintain`，分别处理检查结果和工作树产物。

安装宿主选定的 chrono-judge-registration，并放入 PATH。发布配方从 execution-methods 读取登记方法，预览按固定提交读取登记字节，并从 test-owners 取得测试归属。两项查询的子进程使用宿主所选 chrono-harness 所在的目录作为 PATH，以调用同一份 runner。

两项查询通过固定版本的 `chrono-bulk` 库协商私有文件。传输大正文前请使用支持该协议的 Registration。请求和响应分别选路。小于 64 MiB 时传原字节，恰好 64 MiB 的请求使用文件，更大的项目文档超出 Registration 输入限制。响应可用核验文件传输最多 256 MiB。进程失败或回执无效时终止查询，不重放。

原生发行前端使用 PATH 中提供 `original-report-v1` 的 chrono-host-bootstrap 验收构建原件。传输大型报告前请使用支持可核验文件的 Bootstrap。请求和响应分别在达到 64 MiB 时使用文件，最多各 256 MiB。[安装器](.chrono-harness/USAGE.zh-CN.md)记录该工具的选定版本与两平台摘要。导出从宿主根目录读取登记的构建报告与操作流。历史验收向报告生产者传入原提交和原树。发布配方及工作流由 release 自己从宿主的固定 Git 树读取。

本仓 Cargo 构建只需要自身源码和已锁定的第三方依赖。运行发布命令时，安装清单中的 chrono-harness 通过 `observed-command-v1` 提供实时原始输出、执行身份、超时和终态。各发布单元把两流及回执保留在自己的输出目录。

## 检查依赖和标签

Copier 生成的只读作业可运行 `chrono-host-release classify-compatible-update`。它读取 `GITHUB_EVENT_PATH` 中的 PR、`UPDATES` 中的 Dependabot 元数据和 `GITHUB_REPOSITORY`，由已获只读权限的 `gh` 在 30 秒内查询事件 head 的提交。单个直接依赖的稳定同主版本更新通过签名、消息、目录和文件核对后，程序向 `GITHUB_OUTPUT` 追加 `eligible=true`。不符合条件时输出通知，两种结果都退出 0。输入读取、请求或输出失败时退出 1。该命令不检出 PR，也不发起合并。

标签触发的发布工作流可调用 `chrono-host-release check-pushed-tag TAG --prerelease`。正式标签通过 main 检查后输出一行 `false`，预览标签通过 dev 历史检查后输出一行 `true`。拒绝时退出 2 并向 stderr 报错，stdout 为空。省略 `--prerelease` 时只通过退出码报告准入。

`chrono-host-release source-tag-history OWNER/REPO BRANCH TAG_PREFIX` 在受保护分支第一父链上输出最新匹配的发行来源。来源是小写 Git SHA-1，由名为 `TAG_PREFIX<SHA>` 且指向同一提交的轻量标签确定。读取方核对候选后向 stdin 写入换行，取得下一条较早的来源。关闭 stdin 结束查询并释放临时 Git 仓库。没有匹配也成功。标签身份、分支保护、Git 或 API 错误退出非零。

`chrono-host-release release-document OWNER/REPO TAG BUDGET_MILLISECONDS` 读取指定标签的 GitHub 发行 JSON。HTTP 404 返回 JSON null。通过 Chrono Harness 调用宿主凭据下的 `gh`，每次请求最长 120 秒且受总剩余时间限制。限流的 403 和 429 根据 Retry-After 和配额耗尽时的重置头等待，最多尝试八次。标签不符、权限或传输失败、预算耗尽均退出非零。

## 选择和安装版本

每次安装调用 `resolve-install-v1`，stdin JSON 提供 `repository`、`selector`（`stable`、`preview` 或精确标签）、`assets`（`linux-x64` 和 `macos-arm64` 的实际资产名）及 `releases`（该仓 GitHub REST 全部页的原始 Release 对象数组）。成功返回 `tag`、`version` 和两个平台的 `url`、`checksum`。通道只接受已公开、非草稿且 GitHub 预发行标记与 SemVer 一致的版本。`preview` 选择 GitHub UTC 发布时间最新的预发行，同秒并列按 SemVer 排序。`stable` 选择最高正式版本，同版本优先级按发布时间排序。两者最终并列时按标签文本排序。选中版本缺所需资产、上传状态、正确 URL 或 SHA-256 时退出 2。

安装器写入一次性 mise 清单时可用 `resolve-install-v1 --fresh-mise-tool`。它向已核对的 GitHub release 端点发送 `Cache-Control: no-cache`，并在下载时添加当前 Unix 秒的查询参数。每个平台仍以 GitHub 实际资产的 SHA-256 校验下载。`--mise-tool` 输出供登记和持久化的规范 URL。

需要从 GitHub 读取全部页时，安装器在一次安装专用的临时目录下选择尚不存在的子目录，运行 `chrono-host-release resolve-install-v1 --download-pages OWNER/REPO DIRECTORY`。程序调用 curl 获取每页，遇到最后一个有效响应后才公布按页号排序的 `*.json` 与对应的 `*.headers`。成功退出 0，下载失败返回 curl 的退出码，响应无效或目录已存在时退出 2。调用方保留成功目录供同次安装复用，并在安装结束后清理临时目录。

每次下载按顺序选择首个非空的 `GITHUB_TOKEN`、`GH_TOKEN` 或 `gh auth token --hostname github.com` 返回的登录凭据。未安装 gh 或没有登录时仍可匿名读取公开发行。授权头只通过标准输入交给 curl，请求固定发往 `api.github.com`，不跟随跳转。已授权请求失败时原样返回失败，避免改用匿名身份重试。只读本地页文件的选版命令不查询登录。

Shell 安装器可直接运行 `chrono-host-release resolve-install-v1 --mise-tool COMMAND OWNER/REPO SELECTOR LINUX_ASSET MACOS_ASSET PAGE_FILE...`。每个文件是一页原始 JSON 数组；完整读取后，stdout 给出该命令的 mise TOML 安装项。调用方将 curl 的原始响应头文件交给同一程序的 `resolve-install-v1 --page-state HEADERS`。最终 HTTP 200 响应中，GitHub Link 字段有 `rel="next"` 时输出 `next`，末页输出 `done`。响应头缺失、不完整或 Link 格式错误时退出 2。调用方负责从 GitHub 获取全部页，并使用同次返回的 URL 和摘要下载和校验各自的平台文件。

## 验收运行与晋升正式版

模板生产者从 dev 派发 workflow_dispatch，唯一输入 `preview` 填写本仓已公开的预览标签，例如 `v1.2.3-alpha.15`。发布器以标签提交核对本仓成功 CI、版本、预览资产和 main 的快进关系。正式计划输出 mode、sha、tag 和 preview；发布作业从 PREVIEW 读取该标签，核对预览字节与 SHA256SUMS 后晋升。使用方自行选择何时升级。

可选的 GitHub 发布配方在选择预览和晋升正式版时使用以下两个只读命令。每个命令从 stdin 读取一个 JSON 对象，接受时退出 0，拒绝时向 stderr 写原因并退出 2。

- `template-run-v1` 接受 `repository`、`branch`、`workflow`（工作流文件名）、`sha` 和原始 GitHub `run`。它核对两处仓库身份、工作流、分支、提交和运行成功状态。可验收 push 运行，`pages.yml` 也可验收 schedule 运行。它只在单个完整命令参数时启动。GitHub 定义 run 字段，Serde 读取输入，缺失或非字符串的 run 字段作为缺失值交给八字段证明。错误转换使用标准字符串末次分隔、UTF-8 边界切分和 litrs 的成员名解码。已证明的分类只为原重复键报告返回原成员名及位置。调用方读取原退出码与诊断。
- `template-acceptance-v1` 接受 `sha`、`required_jobs`、`step` 与 GitHub 指定 run/attempt 返回的 `jobs` 数组。每个要求的作业都要在该提交成功，且至少有一次指定步骤成功。调用方负责从指定运行及尝试读取这些原件。同一尝试返回多条同名作业时，使用 GitHub 原数组中最后一条精确同名的记录。构建来源也按同一规则取作业。

从 Dependabot 的普通 PR 检查恢复时，`landing` 提供落地工作流的 `id`、`attempt`、`event`、`jobs`，以及 `pr_check_run`、`pr_check_attempt` 和三份 GitHub 原件 `pr_check`、`pull_request`、`commit`。原件分别来自上游运行的指定尝试、PR 详情和合并提交。先核对原 PR head 与合并提交的第二父提交，再读 `.github/workflows/dependency-landing.yml` 中标题为 `PR check RUN/ATTEMPT` 的完成运行，核对选中提交的两个成功作业。预览和正式晋升都使用这条入口。CodeQL 来源沿用 `codeql_run` 和 `codeql_attempt`。[来源与实际使用方](https://github.com/chrono-harness/chrono-harness-host-release/issues/147)

`template-promotion-v1` 读取规划器从 GitHub 取得的晋升证据。请求的 `kind` 和成功时的 JSON 输出如下。

| kind | 输入 | 输出 |
| --- | --- | --- |
| `contains` | 按 base...head 读取的原始 `comparison` | head 包含 base 时返回 null |
| `candidate` | 上一正式提交...待发布提交的 `comparison` | 已覆盖返回 true，可继续返回 false，分叉或未知则报错 |
| `explicit` | 计划的 `tag` 和同名 `release` | 已公开正式版返回 true，草稿或预览返回 false，身份或必需字段不符则报错 |
| `adopted` | `checked_main`（手动晋升传 null）、预览提交 `selected`、`tag`、`version`、`repository`、`workflow`、源检查 `origin`、selected...dev 的 `development` 和 main...selected 的 `main` | 返回 null 表示已选择的公开预览可由该源检查晋升 |

调用方按固定的 tag 读取提交并用 `template-release-v1` 验证公开预览和资产。GitHub 的比较方向为 head 相对 base。晋升核对成功 dev push 的仓库、工作流、提交、实际正整数运行号和预览标签的规范十进制序号。GitHub 负责提供原始观察，更新 main 时仍须使用非强制快进。

## 配方命令参考

`template-consumer-pin-v1` 从下游已落地清单判定安装版本，成功返回 JSON 数组 `[tag, checksums]`。Copier 请求提供 `kind="copier"`、`repository`、`version`、`rolling` 和解析后的 `answers`，源模板产物的 checksums 为 null。二进制请求提供 `kind="binary"`、`repository`、`version`、`binary` 和 mise 的 `tool` 对象。返回对应 Linux x86_64 与 macOS arm64 安装资产的完整名称和 SHA-256。调用方从该宿主选定提交读取 YAML 或 TOML，随后以返回的标签和摘要核对公开发行。

`template-binary-origins-v1` 从标准输入读取发布者的两个平台观察。根据固定 check、来源 SHA、release run/attempt、构建和上传步骤、artifact ID 与归档、文件 SHA-256 输出来源记录。同一 run 重试时可沿用较早且已经成功的平台作业。GitHub API 的读取与下载，以及下载文件的摘要计算，由发布适配器负责。

`template-latest-stable-v1` 从标准输入读取所有页的 GitHub Release 行组成的 JSON 数组，返回规范正式标签（例如 `"v1.10.0"`）或 `null`。选择只需要 tag_name、draft、prerelease、published_at。版本按三个规范十进制分量比较；发布适配器负责读取全部页并核对所选 Git 标签的提交。

`template-next-version-v1` 接受一个 JSON 对象，例如 `{"floor":"0.1.2","latest":"0.1.11"}`，返回 JSON 字符串 `"0.1.12"`。首次发布传 `latest: null`。后续版本取计划下限与上一正式版本的下一补丁版中较大的版本。三个十进制分量允许任意位数并使用规范 SemVer 拼写。

模板预览发布通过 `template-publication-v1` 检查草稿正文。传入 `{"kind":"notes","release":原始发行对象,"expected":预期正文字符串}`，返回 JSON 布尔值。只有原对象的 `body` 是字符串且全文相同时才返回 true。调用方据此更新草稿，并在上传资产后复核构建来源。

宿主保留原 Cargo 发布脚本时，可在参数检查后执行 `chrono-host-release build-template-binary --script "$0" MANIFEST BINARY "$platform" "$destination"`。本入口依次运行 Cargo、`$CARGO_TARGET_DIR/release/BINARY --help` 和 cp，保留当前目录与进程的标准流。由调用方提供目标目录。三个命令沿用原构建脚本第 5、6、7 行的错误位置及第一个失败状态。

## 发布资源与验证回读

内容寻址的资源用 `chrono-host-release publish-assets REPOSITORY TAG TARGET ASSET... -- VALIDATOR ... '{dir}' ...` 发布。每个输入文件的 basename 是资产名。命令按 GitHub 资产 ID 下载到临时目录，并核对大小与 SHA-256。它把验证器 argv 中唯一的 `{dir}` 参数替换为该目录。调用方提供只读的领域验证器，并用其余参数传入清单摘要等领域身份。

新草稿绑定到 TARGET 解析出的提交，相同草稿只追加缺失的命名资产。已公开的同标签记录允许跨后续源码提交复用。验证器读取完整的实际下载，退出 0 后重新核对资产清单并读取最终公开状态。成功输出一行 `published TAG` 或 `reused TAG`。命令保留失败草稿，供以相同输入重试。GitHub 提供发行记录和资产观察，验证器负责解释领域内容。[发布契约](https://github.com/chrono-harness/chrono-harness-host-release/issues/158)

`chrono-host-release update-release-page OWNER/REPO TAG TITLE INTRO_LINE` 读取指定标签的公开发行。正文中没有完整的导语行时，在原文前插入导语，非空原文以两个换行隔开。标题和导语已就位时直接成功。需要更新时按读取到的发行 ID 写入标题和完整正文，并设置 `make_latest: "false"`。成功时 stdout 为空，GitHub 命令的失败保留原退出码，输入或发行身份错误退出 1。

同一 GitHub Release 的资产清单可通过 `chrono-host-release match-release-assets` 比对。stdin 为 JSON 对象，`expected` 数组逐项给出 `name`、`size` 和小写十六进制 `sha256`，`assets` 数组传入 GitHub 返回的该次发行的所有资产记录。stdout 为按名称排序的 JSON 数组，包含状态为 `uploaded` 且名称、字节数及摘要均匹配的资产。空清单返回空数组，非法 pin 或任一清单中的重复名称退出 2。调用方负责取得同一发行的完整分页记录。

发布者在下载后执行 `chrono-host-release verify-release-readback NAME SHA256 PATH`，并将对应的 GitHub 资产 JSON 作为标准输入。命令读取文件一次，核对请求的名称和 SHA-256、上传状态、资产大小及摘要。全部相符时，标准输出为下载文件的 SHA-256 和换行。读取失败或任一身份不符时退出 2，标准输出为空。调用方负责将文件和资产元数据取自对应发行。

## 临时发行与失败清理

临时资源发行可传 `publish-assets --events PATH REPOSITORY TAG TARGET ASSET... -- VALIDATOR ... '{dir}' ...`。PATH 是本次作业保护的全新文件路径。JSONL 在请求创建前写入 `draft-create-requested`；GitHub 确认该请求创建了与 tag 和目标提交匹配的草稿时写入 `draft-created` 与正数 `release_id`。存在的草稿或公开发行、请求失去回包后重新观察到的对象都没有创建归属。新建草稿在领域验证通过后可显式创建 annotated tag，只有 GitHub 确认创建 ref 才会写入 `tag-created` 与 `ref_oid`。每条事件带 `repository`、`tag`、`target_commit`，写盘后才进入后续阶段。

受保护的临时验证作业可使用 `publish-assets --events PATH --branch-target-output "$GITHUB_OUTPUT" REPOSITORY TAG BRANCH ASSET... -- VALIDATOR ...`。资源准备完毕后，发布器读取指定分支的精确 ref 和提交对象，向现有步骤输出追加 `target_commit`，再以该提交创建草稿。后续步骤用这个输出清理本次作业创建的对象。复用已公开的发行时没有创建归属，也不输出目标。

对专用前缀下实行单写者的验证发行，运行 `chrono-host-release cleanup-created-assets EVENTS REPOSITORY EXPECTED_TAG_PREFIX TARGET_COMMIT`。调用方从受保护的作业传入同一事件文件、独立确定的仓库、前缀和完整提交 OID。清理按已确认的 release ID 以及 `PREFIX-后缀` 的实际 tag 和目标检查发行。若有已确认的 tag 创建回执，清理还核对 annotated tag 对象及 release ID，再用 Git 的精确 OID lease 删除 ref。已有或移动的 ref、替换的发行均保留。空文件、文件缺失、仅有创建意图和重复清理均可成功结束。GitHub 已写入而创建确认尚未落盘的对象会保留。发行删除与 ref 删除分别由 GitHub 和 Git 执行。

在本仓的受保护 `dev` 分支手动运行 [Qualify temporary publication](.github/workflows/qualify-publication.yml)，可用该作业的普通令牌发布固定的 Linux 发行产物、从公开发行认证取回产物并核对摘要。每次运行按自己的发行 ID、标签对象和发布时解析的提交清理。作业日志保留创建回执、下载摘要与清理结果。

## 同步路线图和故障单

发行完成事件可运行 `chrono-host-release sync-release-issue OWNER/REPO RUN_ID`，传入 `workflow_run.id` 并向 gh 提供该仓 actions:read 和 issues:write 的令牌。工具读取该次运行的最新尝试，按所有页的带标签事项创建、重开或恢复关闭对应故障单。保持工作流按 run ID 的并发组。默认正文为英文，设置 `CHRONO_ROADMAP_LANGUAGE=zh-CN` 选择中文。成功退出 0，错误写入 stderr 并退出 2。

运行 `chrono-host-release sync-roadmap OWNER/REPO PLAN_FILE EVENT_TAG` 可直接将里程碑与当前发布计划对齐。未提供发行事件的工作流传入空的 EVENT_TAG，缺少计划文件的宿主采用已公开发行。该命令读取仓库所有页的发行、里程碑和符合条件的事项，用宿主的 issue 写权限执行指派及里程碑更新。调用方保留原有并发组，`CHRONO_ROADMAP_LANGUAGE=zh-CN` 选择中文发布说明。成功退出 0，读取或写入失败退出 2。

从原 Node 路线图模块传入 GitHub 客户端时，模块启动 `chrono-host-release roadmap-client-v1`。stdin 和 stdout 每行是一条 JSON。首行包含 `operation`、`repo` 以及同步里程碑所用的 `plan`、`event_tag`，或发行事项所用的 `run_id`。Rust 逐次输出 `namespace`、`method`、`params` 和 `paginate`。`result_ref` 要求保存本次调用返回的原对象，`append_result_to` 要求将本次结果追加到已保存的数组。调用方回传 `{"data":...}`，拒绝时回传 `{"error":{"status":...}}` 并保留原异常。收到 `{"done":true}` 且退出 0 表示完成。收到 `{"rejected":true}` 且退出 2 时重抛原异常。原判定命令失败时收到 `failed_command` 和 `error`，其中包含原错误消息、状态和输出字段，诊断写入 stderr 并退出 2。

可选的 GitHub issue-roadmap 工作流用 `chrono-host-release roadmap-v1` 判定哪些 GitHub 对象需要更新。标准输入和输出各为一个 JSON 值。无效输入退出 2，调用方应停止写入。工作流自行分页读取 GitHub 原件并按返回结果调用原 API。

| 输入中的 `operation` | 其余输入 | 输出 |
| --- | --- | --- |
| `published` | `releases` 数组，每项含 `draft` 和 `published_at` | 已发布且有时间的条目的零基下标 |
| `release-selection` | GitHub 顺序的 `releases`（`tag_name/draft/prerelease/published_at`）、可选 `event_tag` 与 `milestones` 标题列表 | 返回所选 `tag` 与各标题对应的 `final/preview` 原数组下标，缺项为 null。事件标签优先，最新公开发布及同前缀预览在时间并列时保留第一条，同名正式版保留最后一条。时间取 GitHub 的 UTC 发布时间；公开记录缺少时间时跳过。 |
| `rolling-plan` | `plan` 取宿主计划原件或 null | 检查三个规范十进制分量，仅 Copier 的 next_patch 返回 true 并使用滚动版本。 |
| `release-selection`（`reconcile: true`） | 同上，另传计划的 `target` 或 null | `ensure` 按计划、发行顺序列出需确保存在的标题，`refresh` 列出有公开发行的规范里程碑及其发行下标，`destination` 为未分配事项的目标。 |
| `milestone-update` | `release-block` 输入加现有 `state`、`final_release` 和 `open_issues` | 正文或状态有变化时返回完整的 `{description,state}`，相同则返回 null。 |
| `recovery-body` | `original` 正文和非空 `recovery` 恢复文字 | 原文中已有该文字时原样返回，否则在两个换行后追加。 |
| `unassigned` | `issues` 数组，取 GitHub 的 `number/state/pull_request/milestone` | 可分配的 open issue 号码 |
| `milestone` | `final_release` 布尔值、`open_issues` 非负整数 | `"closed"` 或 `"open"` |
| `release-block` | `milestone` 编号、`original` 完整正文、`lines` 发行展示行数组 | 新的完整正文。替换首对发行标记之间的块；无标记时追加。缺一侧标记或首个结束标记在开始标记前时退出 2 |
| `release-run` | 工作流的 `status/conclusion` | 是否需要查询该次运行的历史事项 |
| `release-issue` | `status/conclusion/run_id` 和带 release-failure 标签的 `issues` 原件 | `{"action":"none/close/reopen/create","issue":号码或null}` |

发布重试沿用同一个 run ID。恢复只关闭该运行由 github-actions[bot] 创建、正文以运行标记开始的 open issue。再次失败可以重开同一事项；用户以 `not_planned` 关闭的事项会保留原状。

## 排查和规范

看到 `usage` 时核对命令和参数个数。读取失败先保留 stderr，检查仓库、标签、运行号及尝试次数。遇到摘要冲突请保留草稿，重新读取同一发行的完整资产列表及原始摘要。缺少创建凭据时保留资源。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list host-release` 浏览本仓条款。[本产品规范](spec/catalog.zh-CN.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md) 查询与验收绑定使用[英文原件](spec/catalog.json)。
