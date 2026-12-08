# 深度 3 均匀蜘蛛树文献核对

核对日期为 2026-12-08。检索目标是对所有臂长均为三条边的树 $T_m$，在 $1\le r\le\lfloor(m+1)/2\rfloor$ 比较任意相交独立 $r$ 元集族与最大顶点星族。

**检索结论。** 已找到覆盖部分目标秩的蜘蛛树结果，以及覆盖本项目配对端点引理的先行定理。在检索到的文献和公开仓库中，未发现覆盖深度 3 均匀蜘蛛树整个目标秩区间的公开证明。这是本次检索的结论，不能据此作首次发表或首套形式化的断言。

## 目标范围

$T_m$ 的每条臂必须与任何极大独立集相交，否则该臂的叶仍可加入。大小恰为 $m$ 的极大独立集若存在，则不含中心且每臂恰取一点。此时为了使中心无法加入，至少有一臂取了 $a_i$，但该臂的叶 $\ell_i$ 仍可加入，矛盾。集合 $\{o,b_1,\ldots,b_m\}$ 是大小为 $m+1$ 的极大独立集，故 $\mu(T_m)=m+1$。因此项目的秩界正好是 Holroyd–Talbot 的非严格猜想给出的范围。$m=1,2$ 只有 $r=1$，且两棵树分别是 $P_4,P_7$。

## 已有覆盖与相关结果

| 文献 | 对本题的适用范围 |
| --- | --- |
| Holroyd–Talbot，*Graphs with the Erdős–Ko–Rado property*，Discrete Math. 293（2005），165–176。[原文](https://arxiv.org/abs/math/0307073) | 提出原猜想，处理路径和一般图的 $r=2$ 情形。后者覆盖本题允许的 $r=2$。原文还提出严格不等式条件下的极值结构猜想，本项目只处理非严格上界。 |
| Hurlbert–Kamat，*On intersecting families of independent sets in trees*，Discrete Appl. Math.（2022）。[原文](https://arxiv.org/abs/1610.08153) | 对蜘蛛树的所有可行秩确定最大星的位置。对均匀蜘蛛树，各叶由自同构互换，因此所有叶都给出最大顶点星。一般相交族与最大星的比较仍需另证。 |
| Frankl–Hurlbert，*On the Holroyd–Talbot conjecture for sparse graphs*，Discrete Math. 347（2024），113742，定理 7。[原文](https://arxiv.org/html/2207.01661) | 正式发表的秩界代入 $n=3m+1$ 是 $r\le\sqrt{(3m+1)\ln 2}-(\ln 2)/2$，并与本题秩界取交。该界量级为 $\sqrt m$，例如 $m=7,r=4$ 即在本题范围内且超出这条显式界。采用原论文公式，综述 v4 的转述把常数项写成了平方根。 |
| Borg 的遗传族一般上界与 Kupavskii，*Intersection theorems for uniform subfamilies of hereditary families*，定理 1。[原文及 Borg 边界](https://arxiv.org/html/2311.02246) | 独立集族是遗传族，因此这些一般上界提供其他低秩覆盖。Borg 的一个充分条件是 $m+1>(r-1)(r^2+1)+r$。Kupavskii 定理 1 在 $t=1$ 时要求同时满足 $m+1\ge 2^{13}r\log_2(2r)$ 和 $m+1\ge 2^{19}r\log_2^2((m+1)/r)$。两个结果均与目标范围有交集，但未覆盖 $r$ 接近 $(m+1)/2$ 的区间。 |
| Borg，*Stars on trees*，Discrete Math. 340（2017），1046–1049，及 Estrugo–Pastine，*On Stars in Caterpillars and Lobsters*，Discrete Appl. Math. 298（2021），50–55。[Borg 原文](https://www.sciencedirect.com/science/article/pii/S0012365X16303594) [Estrugo–Pastine 原文](https://arxiv.org/abs/2009.00732) | Borg 的反例针对一般树的叶星性质。Estrugo–Pastine 研究叶星性质、逃逸路径与相关树类。两项结果比较的是星族位置或大小，未给出本题的全秩相交族上界。 |
| Borg–Holroyd，*The Erdős–Ko–Rado properties of set systems defined by double partitions*，Discrete Math. 309（2009），4754–4761。[原文](https://www.um.edu.mt/library/oar/handle/123456789/75621) | 由双重划分诱导的族是完全多部图无交并的独立集族。本题的图含诱导 $P_4$，无法直接用此结构表示。 |
| Feghali–Johnson–Thomas，*Erdős-Ko-Rado Theorems for a Family of Trees*，Discrete Appl. Math. 236（2018），464–471。[原文](https://arxiv.org/abs/1506.07741) | 得到深度 2 均匀爪树在 $2r\le\mu+1$ 时的严格 EKR，以及根邻接至少一片叶的细长爪树在 $2r\le$ 叶数时的 EKR。$m\ge 3$ 的 $T_m$ 所有叶距中心均为 3，不满足两种结构条件。 |
| Feghali–Hurlbert–Kamat，*An Erdős-Ko-Rado Theorem for unions of length 2 paths*，Discrete Math. 343（2020），112121。[原文](https://arxiv.org/abs/1910.08849) | $T_m-o$ 是 $m$ 条三顶点路径的无交并。此文处理该无交并的 $r\le m/2$，未包含 $o$，奇数 $m$ 时也未覆盖本项目最高秩。其加权圆排列与本项目方法相关。 |
| Fuentes–Kamat，*On intersecting families of subgraphs of perfect matchings*，及 Nagy，*An Erdős–Ko–Rado type theorem for subgraphs of perfect matchings*，定理 4。[Fuentes–Kamat 原文](https://arxiv.org/abs/2407.12289) [Nagy 原文](https://arxiv.org/html/2407.17455#S2) | 对应本项目的整对与单点对分层。Nagy 已证明整个 $1\le 2d+s\le m$ 区间，包含本项目所用的 $m\ge 2(2d+s)-1$ 区间。论文应明确归功于先行定理，可保留本项目的自含圆排列论证。该先行定理不含蜘蛛树的中心压缩与投影步骤。 |
| Gunderson–Meagher–Morris–Pantangi，*Hilton–Milner Theorem for the $r$-independent sets in a union of cliques*，arXiv:2511.18785。[原文](https://arxiv.org/abs/2511.18785) | 应用到深度 2 爪树并处理更高秩。未找到涵盖深度 3 的定理。 |
| Hurlbert，*A Survey of the Holroyd–Talbot Conjecture*，arXiv:2501.16144v4，2026-08-22。[问题 1(d)](https://arxiv.org/html/2501.16144v4#S6) | 保留一般蜘蛛树的 EKR 问题，也询问 $\ell$-均匀蜘蛛树与相应的路径无交并的 $r$-EKR 是否等价。这不能单独排除固定 $\ell=3$ 的先行结果。 |
| Iľkovič–Yan，*Distribution of independent sets in perfect $r$-ary trees*，以及 Zhang–Tu，*Stability of independence polynomials of spiders*。[Iľkovič–Yan 原文](https://arxiv.org/abs/2601.16953) [Zhang–Tu 预印本](https://arxiv.org/abs/2609.04694) | 2026 年命中的近邻结果分别讨论完美树的最大星位置和蜘蛛树独立多项式的实根性，两者都没有给出目标相交族定理。 |

## 检索范围与访问限制

- arXiv 和期刊正文围绕 `Holroyd-Talbot`、`r-EKR`、`3-uniform spider`、`depth-three claw`、`elongated claw`、`subdivided stars` 及作者组合查询，并检查综述、稀疏图论文、深度 2 预印本和配对匹配论文的原文。也查询了 2026 年 8 月综述修订之后的结果。
- OpenAlex 用 `Holroyd-Talbot` 与 `Holroyd-Talbot spider Erdős Ko Rado` 查询。前一查询核对了综述、原猜想论文和稀疏图论文，后一查询显示六条命中，包含 Kupavskii、Hurlbert–Kamat、Estrugo–Pastine 和 Iľkovič–Yan。[OpenAlex 检索](https://openalex.org/works?search=Holroyd-Talbot)
- GitHub 公共仓库检索 `"Holroyd-Talbot" spider` 返回 0 项。公共代码搜索页要求登录，因此还用公开索引限制 `site:github.com` 查询 `Holroyd-Talbot`、`spider`、`EKR` 和 `Lean`，没有找到同范围成稿或形式化。[GitHub 仓库查询](https://github.com/search?q=%22Holroyd-Talbot%22+spider&type=repositories)
- Google Scholar 的直接查询触发访问验证，未获得结果。上述结论以可读的论文、公开仓库与索引为限。

稿件可将具体贡献表述为对深度 3 均匀蜘蛛树目标秩区间的完整证明，说明关键步骤是将含中心成员与不含中心成员一道压缩至端点相交。配对端点不等式应列出 Fuentes–Kamat 和 Nagy 的先行结果。
