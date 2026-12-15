# Tate 到 Hodge · 固定余维的主定理

这个 Lean 4 项目形式化了 Yutong Zhang、Yaoran Yang 论文 [*Period loci, Hodge classes and dyadic monodromy* 的定理 1.1](https://github.com/yutongzhang-scu/tate-to-hodge/blob/783af45847e36ded7ee6ef789ce6cea96b01a9af1ba46c09c07bc9d096e7e986/Period_Loci_and_Dyadic_Monodromy_AMS.tex#L64-L81) 的条件推导。范围限于这个主定理以及证明所需的引理和推论。

**结论**　固定 $p\in\mathbb N$。在文中 (A1)、(A2) 和[列明的几何与比较输入](INPUTS.md)下，若对每个数域 $E$ 和每个光滑射影簇 $Y/E$，下式在余维 $p$ 满射

$$
\mathbb Q_2\otimes_{\mathbb Z}\mathrm{CH}^p(Y)
\longrightarrow
H^{2p}_{\mathrm{\acute et}}(Y_{\overline E},\mathbb Q_2(p))^{\mathrm{Gal}(\overline E/E)},
$$

则对每个光滑射影复簇 $X$，下式也满射

$$
\mathbb Q\otimes_{\mathbb Z}\mathrm{CH}^p(X)
\longrightarrow H^{2p}(X,\mathbb Q)\cap H^{p,p}(X).
$$

两个映射使用同一个 $p$。标量因子按 mathlib 的约定置于左侧。证明只用素数 $2$，无需 (A3)、周期维数公式或所有余维同时成立的 Tate 猜想。

**核验边界**　Lean 检查从显式参数到结论的证明。论文的 Tate 满射是蕴含式的前提。项目保留了 Mon 的特化输入、经典几何定理以及它们在同一对象上的相容数据。项目没有从基础库构造这些输入的整套规范实例，也没有用 Lean 逐条证明原始文献表述足以提供所有字段。核验时请同时阅读[外部输入](INPUTS.md)和[证明对照](FORMALIZATION.md)。

## 入口

从 [MainTheorem.lean](TateToHodge/MainTheorem.lean) 阅读。以下名称均位于 `TateToHodge.Manuscript`。

| 声明 | 用途 |
|---|---|
| `theorem11_surjective` | 与原仓库 README 对应的 Chow 循环类映射满射版本 |
| `theorem11` | 逐类版本，任意有理 Hodge 类落在代数循环类的有理张成空间内 |
| `theorem11_support` | Hodge 子空间等于各个素子簇补集上限制映射的核之和 |
| `theorem11_cocycle` | 给定过滤中的 Čech–de Rham 闭上链，得到有限支撑的有理素循环 |
| `descend` | 同时给出数域模型、有限扩域、态射、Hodge 提升、不变性和同一组循环在拉回前后的等式 |
| `HLnumber`、`MS` | 推论 4.1 和 4.2，均在使用 Tate 满射之前证明 |

## 复核

安装 [elan](https://github.com/leanprover/elan) 和 Git，在包含 [lakefile.lean](lakefile.lean) 的目录运行以下命令。首次安装工具链和下载依赖需要联网。

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

[lean-toolchain](lean-toolchain) 固定 Lean 4.19.0，[lake-manifest.json](lake-manifest.json) 固定 mathlib 及其依赖。项目根模块仅导入 `TateToHodge.MainTheorem`。可在同一项目的 Lean 文件中查看完整类型。

```lean
import TateToHodge

#check TateToHodge.Manuscript.theorem11_surjective
#check TateToHodge.Manuscript.descend
#print axioms TateToHodge.Manuscript.theorem11
#print TateToHodge.Mon.Arithmetic
```

[审计脚本](scripts/Audit.lean) 检查模块覆盖、项目公理、所有定理的传递公理依赖和关键证明依赖。允许的基础公理为 `propext`、`Classical.choice`、`Quot.sound`。外部参数作为前提出现在定理类型中，不能通过公理清单判断其真伪。[GitHub Actions](.github/workflows/lean.yml) 在推送与拉取请求时运行构建和审计。

### 本版检查记录

2026 年 12 月 15 日在 Windows 上使用 Lean 4.19.0，从空的项目构建目录重建，复用了第三方依赖缓存。检查通过 101 个项目模块、2,071 个定理声明（含编译器生成的声明）。其中 100 个模块位于 `TateToHodge/`，另一个是根模块。审计脚本核对了满射版本中的 137 项必要依赖，并分别检查了支撑版本、闭上链版本和两条推论。参见[本地构建记录](verification/build.txt)和[审计原始输出](verification/audit.txt)。GitHub Actions 的远程执行取决于仓库上传后的运行环境。

## 来源和许可

依据 [原作者仓库](https://github.com/yutongzhang-scu/tate-to-hodge) 的 [CC BY 4.0 许可](LICENSE) 标示来源。这里的改编包括 Lean 定义、证明、审计脚本与中文说明。原论文作者为 Yutong Zhang 与 Yaoran Yang。本项目由 AI 辅助编写，独立于作者仓库。
