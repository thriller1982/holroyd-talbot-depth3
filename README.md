# 深度 3 均匀蜘蛛树上的 Holroyd–Talbot 猜想

作者为 thriller1982，ORCID 为 [0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)。

设 \(T_m\) 由 \(m\) 条长度为 3 的路径共用一个端点形成。对 \(m\ge1\) 和 \(1\le r\le\lfloor(m+1)/2\rfloor\)，任意相交独立 \(r\) 元集族的大小至多等于固定叶的星族大小。该界由叶星达到。最小极大独立集大小为 \(m+1\)。

## 论文与先行结果

- [中文论文](paper/paper-zh.pdf)及其 [TeX 源稿](paper/paper-zh.tex)
- [English paper](paper/paper-en.pdf) and [TeX source](paper/paper-en.tex)
- [中文自含证明](PROOF.md)和[文献核对](LITERATURE-AUDIT.md)

文献核对区分了先行的低秩蜘蛛树定理、最大星定位结果，以及 Nagy 对配对端点界的更强定理。本项目证明了深度 3 均匀蜘蛛树的目标秩区间，并将证明落实到 Lean 声明。检索结果不用于主张发表或形式化优先权。

## Lean 复验

在 PowerShell 7 中启用 Lean 4.14.0，再从项目根目录运行。

~~~powershell
./verify.ps1
~~~

也可通过参数 `-LeanBootstrap` 指定本机安装的 Lean 环境脚本。复验每次创建空输出目录，用 `--trust=0 -j1 -M256` 按依赖顺序调用 Lean，运行公理清单和正负对照。通过 `-KeepBuild` 可保留输出。整个证明只导入 `Init` 和本项目模块。

| 数学内容 | Lean 声明 |
| --- | --- |
| 顶点子集版本的主定理 | `Spider.graph_holroydTalbot` |
| 最大叶星与最小极大独立集 | `Spider.leaf_star_maximum`、`Spider.minimum_maximal_independent_rank` |
| 两种压缩、联合稳定、投影相交 | `Spider.B_shrink_good`、`Spider.Root_shrink_good`、`Spider.normalize`、`Spider.endpoint_intersection` |
| 圆排列与有限双计数 | `Spider.Circle.count_intervals`、`Spider.Circle.paired_template_bound`、`Spider.sample_bound`、`Spider.paired_layer_bound` |
| 逐层叶星的精确计数 | `Spider.orbit_rooted_star`、`Spider.orbit_unrooted_star`、`Spider.count_orbit_star` |

文章按投影逐层计入所有中点完成。形式化对每个圆排列模板先固定一个合法完成，再对完整层上的对换和翻转作用做有限双计数。该作用在相同成分的完整集合之间传递，因此能直接计数完整集合，再通过端点关联数与该层叶星精确比较。证明使用有限枚举作为计数对象，编译不展开这些参数化枚举。

## 论文复编与完整性

安装好的 MiKTeX 需已有英文与中文 TeX 宏包、Latin Modern、SimSun 和 SimHei。Poppler 用于提取和渲染。

~~~powershell
./paper/build-offline.ps1
~~~

脚本禁用 TeX 套件自动安装和 shell 执行，输出在 `paper` 下随机命名的空构建目录。验证结果见 [BUILD-RESULTS.md](BUILD-RESULTS.md) 和 [REVIEW.md](REVIEW.md)。[SHA256SUMS.txt](SHA256SUMS.txt) 记录交付包内各文件的 SHA-256，清单自身除外。

Lean 和 PowerShell 源代码按 [MIT](LICENSE) 发布，论文与文档按 [CC BY 4.0](LICENSE-DOCS.md) 发布。

## 引用与归档

thriller1982 (2026). *The Holroyd–Talbot conjecture for depth-three uniform spiders* (v1.0.0). Zenodo. [DOI 10.5281/zenodo.24973987](https://doi.org/10.5281/zenodo.24973987)。

[GitHub v1.0.0 Release](https://github.com/thriller1982/holroyd-talbot-depth3/releases/tag/v1.0.0) 与 Zenodo 收录同一份 ZIP，SHA-256 为 `a2c67ddae21502a092903d0f5ba50c59ddb0623ddcf9d630b7a12f818633fc4d`。当前分支的校验清单包含 DOI 回填后的文档；正式标签和归档包保持原样。
