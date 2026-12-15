# 主定理的外部输入

下表说明 [主定理入口](TateToHodge/MainTheorem.lean) 中每个参数的数学含义。每一项都是可以展开查看的 Lean 类型。审计脚本会打印主要类型。

**核验范围**　已由 Lean 核验的是对任意满足下列接口的数据，固定余维的 Tate 满射蕴含有理 Hodge 类的代数性。文献与接口之间还涉及几何对象的选取、比较同构、统一的标记及其相容性。本项目没有在 Lean 中从文献的通用陈述逐项构造这些数据，也没有证明整套参数存在一个规范实例。引用文献表示预期的数学来源。对预印本的依赖按原论文的条件处理。

## 1. 类型中的前提

| 入口参数 | 对外要求 | Lean 中用它来做什么 |
|---|---|---|
| `p` | 任意自然数，固定余维 | 整个证明只在 $2p$ 次上同调和第 $p$ 个滤过层工作 |
| [`t : Geometry.Theory p`](TateToHodge/CycleRealization.lean) | Betti–de Rham 比较、素循环基本类、模型基变换、Chow 拉回及 Galois 作用的相容性 | 定义 Hodge 子空间、循环类映射、模型上的固定空间，证明拉回循环类的公式 |
| [`a : Etale.Classes p` 和 `b : Etale.Comparison t a`](TateToHodge/EtaleCycles.lean) | 整循环的 étale 类和等变比较同构，要求与整循环的 Betti 类相符 | 证明循环类经 Chow 商下降、落在固定空间中，并证明满射性在两种坐标中等价 |
| [`L : Mon.Systems`](TateToHodge/CompatibleSystems.lean) | 用 `Present` 标记相容表示，用 `Realizes` 标记某次展开上带基点的几何分支 | 几何输入和算术输入必须引用同一表示、同一分支、同一基点 |
| [`ar : Mon.Arithmetic L`](TateToHodge/MonInputs.lean) | 论文 (A1)、(A2) 对相容系统、一步辅助过滤和共同展开的联合特化 | 推导算术轨道张成空间的秩为 1，并利用末坐标 1 推出逐点固定 |
| [`spread : Geometry.SpreadingOut`](TateToHodge/AffineSpread.lean) | 光滑射影复簇在 $\overline{\mathbb Q}$ 上的有限型光滑仿射展开和给定纤维的笛卡尔方块 | 选取族和泛点，随后才围绕给定类选择 CDK 分支 |
| [`smooth : CDK.SmoothLoci`](TateToHodge/RegularPatch.lean) | 不可约复仿射代数集的光滑部分连通、稠密，且有局部坐标投影的解析逆 | 取坐标纤维，构造孤立 Hodge 点并证明方程下降 |
| [`models : Geometry.NumberFieldDescent`](TateToHodge/CompactifiedCover.lean) | 在 $\overline{\mathbb Q}$ 上定义的光滑射影簇的复基变换有数域模型 | 为紧化后的簇选取数域模型 |
| [`split : Geometry.Semisimplicity t`](TateToHodge/FilteredSplitting.lean) | 态射诱导的 Betti 拉回保持过滤。保持过滤的有理线性映射 $f$ 有保持过滤的广义逆 $g$，满足 $fgf=f$ | 构造相容补空间并提升 Hodge 类 |
| [`relative : Geometry.Variations L t`](TateToHodge/MovingApplication.lean) | 每个展开的相对上同调、CDK、有限 étale 覆盖、消解和不变循环，下文分列 | 推导 `MS`。这个参数不要求任意给定类事先具有数域提升 |
| [`constant : Geometry.ConstantTheory L t`](TateToHodge/ConstantApplication.lean) | 每个数域模型在常值族中的比较及基本群正合性 | 推导 `HLnumber`。这个参数不要求某个 Hodge 类被 Galois 群固定 |
| `tate` | 在选定的代数闭包 $\Omega=\overline{\mathbb Q}\subset\mathbb C$ 中，对所有数域和光滑射影簇成立的 2 进循环类映射满射性 | 这是[原定理的假设](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L64-L81)，在有限扩域后的模型上使用一次 |

`X`、`v`、`h` 分别指定任意光滑射影复簇、有理奇异上同调类和它满足的 Hodge 条件。`theorem11_surjective` 把后两项量化在目标空间和满射性中。

## 2. 算术输入精确到哪一步

[原文第二节](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L113-L239) 将 [OpenAI 的 *Monodromy and algebraic relations among periods*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf)（下称 Mon）中列出的结果作为假设。这里使用预印本对应版本的结论。可另查 [OpenAI 的形式化范围说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md)，本项目没有把 Mon 的一般比较定理或轨道定理作为已在 Lean 中证明的定理导入。

- **共同展开**　`Mon.Arithmetic` 对每个相容表示、超越坐标、整行和合格的辅助子丛给出 `Approximation` 和同一展开上的 `Comparison`。`Mon.Systems` 只给出相容表示和分支的索引。几何理论要提供相应的表示及其实现。预印本 §8.1 中的相容表示条件、允许的共同缩小、扩域与有限覆盖，作为这些外部数据的数学解释保留。Lean 对构造出的辅助旗证明分裂的代数方程、横截性和扭转后指标非负。
- **(A1)**　Mon §4，特别是引理 4.1、4.2 和 §4.2 的标记运输。[`Sheet`](TateToHodge/CompatibleSystems.lean) 给出片上的误差和某个坐标像包含邻域。[`Sequence.Returns`](TateToHodge/MonodromySeries.lean) 给出单个闭点的不同嵌入包、标记以及 $(1+H+\log K)/\delta\le D'K^{\alpha_0}$。`Marking.Base` 包含固定域中的 $\sqrt{-1}$。所用分支上的路径连通性、坐标投影可构造性和基本群解释取自经典几何。更强的粗片和多项式避零估计在主定理证明中无需调用。
- **(A2) 的轨道估计**　Mon 定理 6.1 用于固定整行。`Sequence.Estimate` 只给出有理轨道空间、低高度基和轨道格在饱和中的次多项式指数界。固定这一行后可略去有限多个初始尺度。输入不要求这个轨道空间一维。
- **(A2) 的状态规律**　Mon §5.1 的式 (5.1)、(5.2) 及定理 5.2 的大小、稳定性、映射和留数规则。见 [`Grid`](TateToHodge/ResidueGrid.lean)、[`Push`](TateToHodge/QuotientRows.lean) 与 [`Plan.Comparison`](TateToHodge/Simultaneous.lean)。`Grid.residue` 只在两套适配标架均有界、过滤递减且落在指定范围、两个实际分次维数加权和最终恒定时调用。下界、上界以及它们导致的秩一结论在 Lean 中推导。
- **(A2) 的同时比较**　Mon 定理 5.5 对符合式 (5.4) 的嵌入包，在给定有限测量列表之后选取每包的嵌入、共同指数序列和网格。外部输出为同时选取和测量极限相等。实际的有限群映射、允许的带宽、包质量及运输相消由项目处理。`Comparison` 中的实数代表文献采用的宏观极限，未重新构造超滤子下的全部状态模型。Mon 命题 7.1 的证明启发了分带步骤，主定理不直接假定它的总估计。

完整参数次序见 [`ArithmeticOrbit.Data.A2`](TateToHodge/ArithmeticOrbit.lean)。程序先验证测量、标记、格、带和高度条件，再调用状态规律。投影矩阵在局部标记中的实可微性作为 [`Variation`](TateToHodge/SpreadCoordinates.lean) 的输入，局部距离界从可微性推出。

## 3. 几何输入及文献依据

| 适用位置 | 文献和数学内容 |
|---|---|
| [奇异上同调](TateToHodge/Betti.lean)、[代数 de Rham 表示](TateToHodge/HodgeFiltration.lean) | 有理系数的泛系数定理。Grothendieck, *On the de Rham cohomology of algebraic varieties* (1966)，代数 de Rham 比较。光滑射影复簇的经典 Hodge 理论给出次数过滤与 Hodge 过滤的识别。几何解释包括有限仿射 Čech 覆盖计算超上同调及微分形式表示的标准识别。 |
| [循环与有理等价](TateToHodge/RationalEquivalence.lean)、[素循环支撑](TateToHodge/PrimeClasses.lean) | Fulton, *Intersection Theory*，第 1、6、8、19 章的循环、有理等价、光滑簇上的 Chow 拉回和循环类相容性。基本类的 Hodge 类型及带支撑的 Poincaré 对偶给出单个余维 $p$ 素子簇的限制核由其基本类生成。用奇异子簇的顶维基本类时允许通过 Borel–Moore 同调解释。 |
| [étale 上同调](TateToHodge/EtaleSite.lean)、[比较](TateToHodge/EtaleCycles.lean) | SGA 4 的 étale 上同调理论及 Exp. XVI 的复比较定理，另用大小 étale 站点对有限常系数的标准比较、代数闭域扩张不变性、循环类比较及 Tate 线的平凡化。数域模型上的 Galois 等变性、循环类固定性、有限扩域限制相容性由外部提供。 |
| [展开](TateToHodge/AffineSpread.lean)、[相对比较](TateToHodge/RelativeComparison.lean) | 有限表示下降、光滑性的开放性、相对光滑射影上同调给出的整格、极化纯 Hodge 结构变分和局部解析方程。比较标记还要识别 Betti 格与相应的 2 进格。光滑局部参数使用复解析逆函数定理。 |
| [`CDK.Algebraicity`](TateToHodge/PairSpace.lean) | Cattani–Deligne–Kaplan, [*On the locus of Hodge classes*, Theorem 1.1](https://arxiv.org/abs/alg-geom/9402009)，有界整类的配对空间的复代数性和有限性。还使用不可约分支的路径连通性及有限映射在一般点处到其像的局部开放性。输入只给复系数方程。 |
| [`Mon.Fixed`](TateToHodge/SliceApplication.lean)、[固定部分](TateToHodge/FixedPart.lean) | Deligne, [*Théorie de Hodge II*, Corollaire 4.1.2](https://doi.org/10.1007/BF02684692)。几何拉回后的整 Betti 作用与 2 进作用相容，整个不变空间是常值 Hodge 子变分。单个行向量的分量在路径上保持不变由项目推出。 |
| [有限覆盖与紧化](TateToHodge/CompactifiedCover.lean) | Grothendieck 等，[SGA 1](https://arxiv.org/abs/math/0206203) Exposés V §7、XII 5.1、XIII 4.6(a)。再用特征零下的消解和光滑射影紧化、Deligne 的全局不变循环定理及极化纯有理 Hodge 结构半单性。参见 Voisin [Proposition 0.7 的证明](https://arxiv.org/abs/math/0605766)。 |
| [常值族](TateToHodge/ConstantApplication.lean) | SGA 1, Exp. IX, Théorème 6.1。几何连通分支的算术基本群映到某有限扩域的绝对 Galois 群且满射。这里只对整个群给出像的描述。 |

## 4. 如何复查依赖边界

1. 从 [`theorem11`、`theorem11_surjective`](TateToHodge/MainTheorem.lean) 查看全称量词，尤其是 `L`、`t`、`a` 和 `b`，不要只读最后一个蕴含。
2. 展开 `Geometry.VariationTheorems`、`Geometry.Relative`、`Geometry.ConstantCohomology`、`Mon.Arithmetic` 和 `WireComparison.Plan.Comparison`，可看到逐项需要的数据。在规范几何实例上验证这些字段与原文逐项对应属于外部核验。
3. [证明对照](FORMALIZATION.md) 标出本文所需的下降、轨道、提升、标量反射以及最终拉回的位置。项目没有把定理 1.1、推论 4.1、推论 4.2 或轨道固定性声明为公理。
