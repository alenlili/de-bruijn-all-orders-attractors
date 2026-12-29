# Public source history · 公开版本沿革

[Baseline tree on GitHub](https://github.com/alenlili/de-bruijn-all-orders-attractors/tree/401f949a4b328a4fcaf2b0cd2a6710e4c1a2ce9f) · [Original README](snapshot/README.md) · [原中文正文](snapshot/README.zh-CN.md) · [Order four](snapshot/order-four/) · [Order six](snapshot/order-six/)

The incoming default branch was `alenlili/de-bruijn-all-orders-attractors:main` at
`401f949a4b328a4fcaf2b0cd2a6710e4c1a2ce9f`, tree `b15d3a1ab66f8db2cc587805a2c3d979fb43dd68`.
[The snapshot](snapshot/) contains its **35 tracked files** in the original layout, from Git blobs, including mixed line endings across files. Its fixed-order subdirectories were already there. No second nested archive is needed.

## Recover a version

Run from the top of the new checkout with Python 3.10+. Extraction requires a fresh destination. No network or original repository is needed.

```sh
python -B history/restore.py
python -B history/restore.py --extract 401f949 ../baseline
python -B history/restore.py --extract 51e1f05 ../four-first
python -B history/restore.py --extract 9c05438 ../six-first
python -B history/restore.py --extract 8a02940 ../all-first
python -B history/restore.py --git
```

The first command checks [SHA-256](SHA256SUMS) for every archived file and rebuilds all ten Git tree IDs from paths, modes (all `100644`) and contents. [Revision data](revisions.json) gives incremental path maps per repository, full commit and tree IDs, and Git dates in their original offsets. The last command additionally needs a full Git checkout. It checks that the baseline is an ancestor of the checkout, then verifies the original commit metadata, parents and reachability in a temporary clone of the bundle. A source ZIP can reconstruct all ten file trees without Git.

## Signed history

The web publication continues the all-orders main branch. The [complete Git bundle](unified-attractors-337c248.bundle) preserves the exact local integration graph, including all ten original GitHub-signed commits. In that graph, merge `c317fbd` has parents `401f949`, `64d7121` and `2b32f75` in that order. Commits `1be4668` and `337c248` contain the unified study and the clarification of the cuts. The integration commits are unsigned. The web checkout adds this bundle and adapts the archive checks and documentation. Its main branch does not have the retired projects as Git parents.

From the repository root, restore the original integration to a separate directory with Git alone.

```sh
git clone -b unified-attractors history/unified-attractors-337c248.bundle ../unified
git -C ../unified rev-parse HEAD
git -C ../unified log --graph --oneline
git -C ../unified fsck --strict
```

Expected HEAD is `337c24814a7c3f293f839ae663a5c7818c3bb6b5`. Bundle SHA-256 is `766bd9b8cddef8abdb7a8bf2a6d1128ddd4806199f6b0da0fd201530487ceb5d`. Both Python checks verify this digest. To authenticate a commit separately, use `git -C ../unified verify-commit 64d7121` with the [GitHub web-flow public key](https://github.com/web-flow.gpg) in your keyring. All ten original signatures were checked against fingerprint `968479A1AFF927E37D1A566BB5690EEEBB952194`. A signature authenticates the recorded commit metadata. The public observations below are independent evidence.

Order four matches tree `e694b657e4c47ae9a864b528791cb9351a8c196e` exactly. Order six originally had tree `29106cb10ef3c57cc3078820c8959f28a853b3f3`. The only changes during that import were links in the two READMEs. [Variants](variants/) holds those originals and the two earlier all-orders READMEs. Shared files occur once in this archive. Read each restored version using its own instructions. Statements of unfinished work in earlier documents describe those versions.

## Timeline

All dates below are in **2026 UTC**, month-day and time. Git author and committer dates are separate fields even when identical. The two former project names are historical GitHub addresses. Their SHA prefixes work offline with `--extract` or in the restored Git repository. The first rows for each repository identify its original public work.

| Repository | Commit | Author | Committer | GitHub activity or public observation | Content |
|---|---|---|---|---|---|
| order-four | `51e1f05d28` | 12-26 13:56:43 | 12-26 13:56:43 | by 12-26 13:57:20 (clone) | Prove optimal attractors at every cut of an order-four de Bruijn cycle |
| order-six | `9c05438e53` | 12-26 17:26:13 | 12-26 17:26:13 | by 12-26 17:26:47 (clone) | Construct an order-six de Bruijn cycle with simultaneous minimum attractors |
| all-orders | [`8a029402cc`](https://github.com/alenlili/de-bruijn-all-orders-attractors/commit/8a029402cc0e8f25829c12731d80c7ef2a5adbb5) | 12-27 01:41:52 | 12-27 01:41:52 | 12-27 01:41:55 branch_creation #56876659651 | Construct minimum string attractors on de Bruijn cycles of every order |
| order-four | `64d71215f3` | 12-27 01:50:25 | 12-27 01:50:25 | by 12-27 01:51:07 (clone) | Prove order-four attractor optimality at every cut |
| order-six | `2b32f75733` | 12-27 01:52:23 | 12-27 01:52:23 | by 12-27 01:52:38 (clone) | Prove order-six optimality at the six-zero cut |
| all-orders | [`8bab3bfcea`](https://github.com/alenlili/de-bruijn-all-orders-attractors/commit/8bab3bfcea037294c932e409c82dd6c2383a0b3e) | 12-27 03:08:07 | 12-27 03:08:07 | 12-27 03:08:08 push #56886158813 | Prove optimal attractors at prime orders in Lean |
| all-orders | [`9120cfa472`](https://github.com/alenlili/de-bruijn-all-orders-attractors/commit/9120cfa472847ef77ef361a7091b2e71dd0c1972) | 12-27 03:57:42 | 12-27 03:57:42 | 12-27 03:57:43 push #56891533946 | Prove optimal de Bruijn attractors at every order in Lean |
| all-orders | [`d530784403`](https://github.com/alenlili/de-bruijn-all-orders-attractors/commit/d530784403102ea459e6348e9583e2aae5692b5a) | 12-28 13:05:13 | 12-28 13:05:13 | 12-28 13:05:17 push #57141152563 | Add the order-four construction and proof for every cut |
| all-orders | [`a1ccd12ebc`](https://github.com/alenlili/de-bruijn-all-orders-attractors/commit/a1ccd12ebc9addc92a561007bc0716134211d194) | 12-28 13:06:18 | 12-28 13:06:18 | 12-28 13:06:23 push #57141330241 | Add the order-six proof and rotation example |
| all-orders | [`401f949a4b`](https://github.com/alenlili/de-bruijn-all-orders-attractors/commit/401f949a4b328a4fcaf2b0cd2a6710e4c1a2ce9f) | 12-28 13:06:48 | 12-28 13:06:48 | 12-28 13:06:49 push #57141397883 | Explain the cut conditions for each construction |

The six all-orders activity rows come from [GitHub repository activity](https://api.github.com/repos/alenlili/de-bruijn-all-orders-attractors/activity?per_page=100) on `refs/heads/main`. Each activity ID, predecessor, resulting SHA and timestamp is recorded here or in the revision data. The [repository](https://api.github.com/repos/alenlili/de-bruijn-all-orders-attractors) was created at 12-27 01:40:57 UTC. The first recorded branch creation with content was at 01:41:55. A [public event](https://api.github.com/repos/alenlili/de-bruijn-all-orders-attractors/events) for push 56891533946 also appeared at 03:57:44 (event 31553380381), one second after the activity timestamp. Event feeds can expire. These records date branch activity. They do not establish the instant of a visibility change. At capture the [Releases API](https://api.github.com/repos/alenlili/de-bruijn-all-orders-attractors/releases) and [tags](https://api.github.com/repos/alenlili/de-bruijn-all-orders-attractors/tags) listed no entries.

For the former `alenlili/de-bruijn-order-four-attractors` and `alenlili/de-bruijn-order-six-attractors` projects the dates marked **by** are upper bounds from successful anonymous GitHub clones of the stated commits, using local clone clocks. Their public endpoints returned 404 on recheck. The preserved repository metadata dates creation to 12-26 13:55:53 and 17:25:24 respectively. The order-four project's initial repository-level `pushed_at` was 13:56:46. Exact initial visibility times and any separate Releases for those projects remain unconfirmed. No private clone logs or credentials accompany this archive.

**License.** No license file was present in any of the ten source trees. The baseline GitHub license field was null. All original notices remain in place. This consolidation adds no license.

## 中文索引

`snapshot/` 是主仓库原默认分支末版的完整目录。四阶原树与其中的子目录完全相同，六阶只改过两份导读中的链接。`variants/` 保存这两份原文及全阶最早的两份正文。用表内任一提交号前缀和 `--extract` 即可在空白新路径复原对应版本。普通检查逐文件核对 SHA-256、逐版重建 Git 树。网页发布沿用全阶主线。上方 [Git 包](#signed-history)保留三条完整原始父链、十份原签名和本地合并版的三个未签名提交。完整克隆中用 `--git` 可核对主线基线和包内三条父链。单独复验签名需要 GitHub 公钥。

表内均为 2026 年 UTC。作者日期、提交者日期、GitHub 分支事件、匿名克隆证明的最迟公开时间各有含义。旧仓库链接目前可能失效。三项首发分别对应 `51e1f05`、`9c05438`、`8a02940`。后续合并或形式化日期不能替代首发记录。没有为新版本填写上线日期，原树均未附许可文件。
