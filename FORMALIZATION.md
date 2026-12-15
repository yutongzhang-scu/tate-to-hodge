# 主定理的证明对照

本页按数学步骤定位 Lean 声明。所有项目声明以 `TateToHodge` 开头。外部定理、相容表示和建模约定见 [INPUTS.md](INPUTS.md)。

## 一、从结论反查

[`Manuscript.theorem11_surjective`](TateToHodge/MainTheorem.lean) 给出固定余维的满射结论。可以按以下顺序复查证明。

1. [`Etale.Comparison.tate_iff`](TateToHodge/EtaleCycles.lean) 把数域上的 étale 满射传到同一模型的 Betti 坐标。`fixedEquiv` 把比较同构限制到 Galois 固定空间。`commute` 在整个 Chow 张量积上证明交换图。`surjective_iff` 给出两个方向。
2. `Manuscript.MS` 给出有数域模型 $M$ 的光滑射影复簇 $Y$、态射 $i:X\to Y$ 和有理 Hodge 类 $w$，满足 $i^*w=v$。这里允许 $\dim Y>\dim X$。
3. `Manuscript.HLnumber` 给出有限扩域 $D/M.E$。在模型 `M.extend D h` 上，$1\otimes w$ 被整个 $\mathrm{Gal}(\Omega/D)$ 固定。前两条几何推论各自独立于 Tate 前提。
4. `Manuscript.descend` 在这一个扩域模型上使用余维 $p$ 的 Tate 满射。由 [`Theory.on_model`](TateToHodge/FixedCodimension.lean)、[`FullTate.rational_mem_cycle_span`](TateToHodge/FullTate.lean) 和 [标量反射](TateToHodge/ScalarReflection.lean)，$w$ 已经属于该模型上循环类的有理张成空间。具体地，令 $A$ 为这个张成空间，把 $1\otimes w$ 映到 $\mathbb Q_2\otimes_{\mathbb Q}(H_B/A)$ 得到零，再用忠实平坦性推出 $w\bmod A=0$。
5. `Finsupp.mem_span_range_iff_exists_finsupp` 提取有限支撑的有理系数。`Theory.pull_model` 用同一组系数和同一个态射逐项拉回。`mainH` 得到 $v$ 的代数性。[`Theory.betti_surjective_iff`](TateToHodge/BettiChow.lean) 将逐类结论还原为有理 Chow 群到 Hodge 子空间的满射。

上面的第 2–5 步对应[论文第 4 节末尾](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L679-L698)。`descend` 自身保留所有存在量词和两条有限和等式。这里证明存在性，未给出从数值近似计算代数循环的算法。

## 二、轨道固定性

| 原文位置 | 在 Lean 中证明的步骤 |
|---|---|
| [第 3 节的商空间下界](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L282-L350) | [`ResidueGrid.summation`](TateToHodge/ResidueGrid.lean) 进行分部求和。[`Difference.indexOn_eq_graded`](TateToHodge/Difference.lean) 用实际分次商空间的维数计算加权指标。[`Semilinear.imageIndex_nonneg`](TateToHodge/Semilinear.lean) 由对置性和半线性共轭推出休眠过滤的指标非负。[`quotient_twoStep_index`](TateToHodge/QuotientLowerBound.lean) 算出辅助过滤的指标为 $q-1$。 |
| [同一引理的移动核](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L328-L350) | [`Adapted.lift`](TateToHodge/Adapted.lean) 在极限核的补空间里截短过滤。[`MovingKernel.compact`](TateToHodge/MovingKernel.lean) 提取投影收敛的子列。[同步基](TateToHodge/FlagBasis.lean)和[标架运输](TateToHodge/MovingTransport.lean)给出所需的[两套有界标架](TateToHodge/BoundedFrames.lean)。对截短过滤用留数公式，再用单调性得到 `ResidueGrid.lower_bound`。 |
| [增广行与代数旗](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L352-L399) | [`UnitFlag`](TateToHodge/UnitFlag.lean)、[`UnitLattice`](TateToHodge/UnitLattice.lean) 和 [`UnitMatrix`](TateToHodge/UnitMatrix.lean) 处理 $\mathbb Q(0)$、整格及末坐标。比较矩阵条目和逆行列式构成[图的坐标](TateToHodge/GenericFrame.lean)。[`split_graph`](TateToHodge/RegularFlag.lean) 给出子丛的代数方程与分裂截面。[`Transverse`](TateToHodge/Transverse.lean) 证明一步旗横截和扭转后指标范围。 |
| [有理行空间与饱和格](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L406-L430) | [`RationalOrbit`](TateToHodge/RationalOrbit.lean) 识别复数和 2 进坐标中的秩、原行归属及湮灭子余维。[`KernelHeight`](TateToHodge/KernelHeight.lean) 通过消元控制湮灭子高度。[`Saturation`](TateToHodge/Saturation.lean)、[`IntegralOrbit`](TateToHodge/IntegralOrbit.lean) 和 [`OrbitBasis`](TateToHodge/OrbitBasis.lean) 从实际平移行中选基，证明饱和、稳定性和指数公式。 |
| [标记覆盖与嵌入包](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L428-L440) | [`Mon.Sequence.transitive`](TateToHodge/MonodromySeries.lean) 验证标记轨道传递性。[覆盖次数界](TateToHodge/MarkingCover.lean) 及[指数计算](TateToHodge/Marking.lean) 将 (A1) 的返回估计化为 (5.4)。[`NumberPackets.mass_lifts`](TateToHodge/NumberPackets.lean) 计算限制映射纤维并证明取全部延拓保持绝对质量。[`Sites.lifted`](TateToHodge/Simultaneous.lean) 将高度、质量、固定域与一致收敛条件带到任意有限扩域。 |
| [全带与分带](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L440-L462) | [整核提升](TateToHodge/IntegralKernel.lean)与[逐层核等式](TateToHodge/WireKernel.lean)将有理湮灭子的整格与全带商对应。[`WireRows.exact_subdivision`](TateToHodge/WireRows.lean) 控制分带个数和位数。[`Plan.legal`](TateToHodge/MeasurementList.lean) 检查端点、满射与两份实坐标上的等变性。[`original_reduces`、`original_small`](TateToHodge/SubbandMaps.lean) 验证原行的逐层化简和整系数界。 |
| [测量上界与矛盾](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L461-L491) | [`DyadicReduction`](TateToHodge/DyadicReduction.lean) 处理 Smith 形与有限层映射。[`Plan.Measurements.upper`](TateToHodge/WireComparison.lean) 对共同核大小应用列估计，再经运输相消、分带不等式和整行箭头得到上界 $2Rq$。[`Data.rank_one`](TateToHodge/ArithmeticOrbit.lean) 与同一商状态的下界 $2Rq+2\eta_0(q-1)$ 比较。由 $\eta_0>0$ 及 $q\ge1$ 得 $q=1$。末坐标为 1 消除标量歧义，`Data.HLorbit` 排除无限多个例外尺度。 |

## 三、两个应用

### 数域上的不变性

对应[推论 4.1](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L554-L578)。[常值族](TateToHodge/ConstantApplication.lean)固定数域、Betti 整格和比较矩阵。[`Theory.constants`](TateToHodge/GeometricSpread.lean) 清除分母，取在比较矩阵条目所生成域上超越的辅助坐标。[`MarkedFlags.Presentation.inputs`](TateToHodge/MarkedFlags.lean) 将 Hodge 条件转成对偶过滤的消去条件。利用上节的轨道固定性，[`Transfer.Constant.HLnumber`](TateToHodge/Transfer.lean) 消去非零分母并沿 SGA 1 的满射下降。[`Theory.extend_invariant`](TateToHodge/CycleRealization.lean) 把结果转回扩域模型。

### 从任意复簇提升到数域模型

对应[定理 3.1 所需的投影下降](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L493-L549)和[推论 4.2](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L581-L625)。

1. [`Geometry.apply_cdk`](TateToHodge/MovingApplication.lean) 先取给定类的整倍数，再选一个包含该配对的分支。[`CDK.Pairs.forward` 和 `backward`](TateToHodge/PairSpace.lean) 在分支的一般点处识别投影和局部 Hodge 方程的芽。[`Geometry.Relative.marked`](TateToHodge/RelativeComparison.lean) 利用对偶湮灭子给出同一标记下的方程。
2. 在[复光滑坐标片](TateToHodge/RegularPatch.lean)上选代数坐标纤维。若某个孤立点不在 $\overline{\mathbb Q}$ 上，则有一个超越坐标。[`Mon.Geometric.pullback`](TateToHodge/SliceApplication.lean) 和 [`all_equations`](TateToHodge/RestrictSlice.lean) 将逼近分支与比较标记限制到这条切片。
3. [`WeightZero.Mark.hodge`](TateToHodge/WeightZero.lean) 将 Hodge 条件化成非零型分量的范数平方和为零。轨道固定性与格的单射性推出几何单值不变。[`FixedPart.components`](TateToHodge/FixedPart.lean) 证明沿路径到首次离开坐标邻域为止各分量不变。坐标像含开集，且可构造，故路径可离开小邻域。[`Motion.not_isolated`](TateToHodge/HodgePoint.lean) 用边界正下界导出矛盾。
4. [`SliceDescent.descent`](TateToHodge/SliceDescent.lean) 利用代数坐标稠密性和解析唯一性，逐次控制消失方程。[多项式标量扩张](TateToHodge/PolynomialDescent.lean)及[仿射下降](TateToHodge/AffineDescent.lean)给出定义域。下降后的投影包含泛点，因而是整个底空间。
5. [`PairCover.transport`](TateToHodge/PairCover.lean) 沿路径传递原始整倍数。[`Marking.continue_orbit`](TateToHodge/Continuation.lean) 对可数轨道使用 Baire 定理和解析延拓。极化正定性与有界分母推出轨道有限。[`Geometry.compactify`](TateToHodge/CompactifiedCover.lean) 由纤维方块构造嵌入紧化的态射。[`Lift.of_generalized_inverse`](TateToHodge/FilteredSplitting.lean) 和 [`Lift.hodgeClassLift`](TateToHodge/Lift.lean) 将全 Betti 空间上的不变循环定理转为有理 Hodge 提升。

## 四、对象的建模约定

- [`Variety` 和 `Model`](TateToHodge/SmoothProjective.lean) 使用 mathlib 概形。射影性写成任意域扩张后到相应 Proj 的闭浸入，光滑性也在各基变换上记录。数域模型包含复纤维的笛卡尔方块。
- [`Variety.Chow`](TateToHodge/RationalEquivalence.lean) 使用余维由局部 Krull 维数刻画的素循环，以整闭子概形上非零有理函数的主循环生成有理等价。局部阶数由分子和分母的商模长度之差刻画。采用有限循环满足除子方程的关系式定义，证明了阶数与除子的唯一性。
- [`Variety.Betti`](TateToHodge/Betti.lean) 取复点解析拓扑上的有理奇异同调对偶。解析拓扑由开子概形的正则函数生成。[`F`](TateToHodge/HodgeFiltration.lean) 是比较同构下[总复形过滤](TateToHodge/FilteredComplex.lean)的逆像。[代数微分形式](TateToHodge/AlgebraicForms.lean)用生成元和关系呈示，[Čech 双复形](TateToHodge/CechForms.lean)在有限仿射覆盖上构造。次数 $2p$ 的有理类属于 $F^p$ 就是这里的 Hodge 条件。
- [`Etale.cohomology`](TateToHodge/EtaleSite.lean) 取大 étale 站点中从可表层生成的自由阿贝尔层到有限常系数层的 Ext。沿 $\mathbb Z/2^n$ [取逆极限](TateToHodge/EtaleLimit.lean)并扩张到 $\mathbb Q_2$。[几何纤维自同构](TateToHodge/GeometricAction.lean)诱导拉回，再乘以分圆特征的 $p$ 次幂，给出[扭转作用和固定空间](TateToHodge/EtaleTwist.lean)。

## 五、固定版本

| 资料 | SHA-256 |
|---|---|
| [上游 TeX](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex) | `B3D70D17B802EB158E6E4F5A8FE117853A721E7C0CAD6D3C40BF756B09C08332` |
| [Mon PDF](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf) | `8C873B401B704751DA9DF4A5EDC7367231C7DA4816BF3593F349388534ADB1E2` |

[审计脚本](scripts/Audit.lean) 检查关键声明是否出现在主证明的传递依赖中。该检查同时遍历类型、定义和证明项，不能代替对数学表述的审阅。
