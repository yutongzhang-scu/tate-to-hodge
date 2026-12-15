import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TateToHodge.Comparison

/-!
# Scalar descent for finite systems of vanishing equations

The last step in the proof of Theorem `HL` compares, in each degree, the
linear equations vanishing on a Zariski-dense set of `k`-points with the
equations of its closure. This file formalizes the coefficient-field part of
that argument: a finite family of `k`-linear equations, after extension to
`K`, has exactly the scalar-extended common kernel. The geometric assertion
that the chosen points are dense, and the passage from all degree pieces to a
closed subscheme, are stated separately in the paper and are not proved here.
-/

namespace TateToHodge.FieldOfDefinition

open TensorProduct

variable {k K V ι : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V]

/-- Extend a finite family of `k`-linear equations to `K` and read its values
as a function `ι → K`. -/
noncomputable def extendEquationMap [Fintype ι] [DecidableEq ι]
    (f : V →ₗ[k] (ι → k)) :
    (K ⊗[k] V) →ₗ[K] (ι → K) :=
  (TensorProduct.piScalarRight k K K ι).toLinearMap.comp
    (AlgebraTensorModule.lTensor K K f)

/-- The scalar extension of a finite equation system's common solution space
is exactly the common solution space of the extended equations. -/
theorem kernel_extendEquationMap [Fintype ι] [DecidableEq ι]
    (f : V →ₗ[k] (ι → k)) :
    LinearMap.ker (extendEquationMap (k := k) (K := K) f) =
      (LinearMap.ker f).baseChange K := by
  ext x
  change (TensorProduct.piScalarRight k K K ι
      (AlgebraTensorModule.lTensor K K f x) = 0) ↔
        x ∈ (LinearMap.ker f).baseChange K
  rw [(TensorProduct.piScalarRight k K K ι).map_eq_zero_iff]
  change x ∈ LinearMap.ker (AlgebraTensorModule.lTensor K K f) ↔
    x ∈ (LinearMap.ker f).baseChange K
  rw [← Comparison.kernel_baseChange (K := k) (L := K) f]

/-- Membership in the descended solution space can be checked equation by
equation after scalar extension. -/
theorem mem_baseChange_kernel_iff [Fintype ι] [DecidableEq ι]
    (f : V →ₗ[k] (ι → k))
    (x : K ⊗[k] V) :
    x ∈ (LinearMap.ker f).baseChange K ↔
      ∀ i, extendEquationMap (k := k) (K := K) f x i = 0 := by
  rw [← kernel_extendEquationMap (k := k) (K := K) f]
  change extendEquationMap (k := k) (K := K) f x = 0 ↔
    ∀ i, extendEquationMap (k := k) (K := K) f x i = 0
  constructor
  · intro h i
    have hi := congrFun h i
    simpa using hi
  · intro h
    funext i
    exact h i

/-- On a simple tensor, the extended equations are evaluation of the original
equations followed by the coefficient embedding. -/
@[simp]
theorem extendEquationMap_tmul [Fintype ι] [DecidableEq ι]
    (f : V →ₗ[k] (ι → k)) (a : K) (v : V)
    (i : ι) :
    extendEquationMap (k := k) (K := K) f (a ⊗ₜ[k] v) i =
      a * algebraMap k K (f v i) := by
  simp [extendEquationMap, Algebra.smul_def, mul_comm]

/-! ### Arbitrary families of equations

For an infinite family of equations, tensor product does not commute with the
ambient product of all equation values. The common kernel nevertheless has a
finite description when the source is finite-dimensional. The proof selects
a basis for the span of the equations and applies the finite-family result
above. -/

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The scalar extension of one linear functional. -/
noncomputable def extendLinearFunctional (f : V →ₗ[k] k) :
    (K ⊗[k] V) →ₗ[K] K :=
  (AlgebraTensorModule.rid k K K).toLinearMap.comp
    (AlgebraTensorModule.lTensor K K f)

@[simp]
theorem extendLinearFunctional_tmul (f : V →ₗ[k] k) (a : K) (v : V) :
    extendLinearFunctional (k := k) (K := K) f (a ⊗ₜ[k] v) =
      a * algebraMap k K (f v) := by
  simp [extendLinearFunctional, Algebra.smul_def, mul_comm]

theorem extendLinearFunctional_add (f g : V →ₗ[k] k) :
    extendLinearFunctional (k := k) (K := K) (f + g) =
      extendLinearFunctional f + extendLinearFunctional g := by
  apply LinearMap.ext
  intro x
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro a v
    simp [extendLinearFunctional_tmul, map_add, mul_add]
  · intro x y hx hy
    simp only [map_add, hx, hy]

theorem extendLinearFunctional_smul (c : k) (f : V →ₗ[k] k) :
    extendLinearFunctional (k := k) (K := K) (c • f) =
      (algebraMap k K c) • extendLinearFunctional f := by
  apply LinearMap.ext
  intro x
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro a v
    simp [extendLinearFunctional_tmul, Algebra.smul_def, mul_assoc,
      mul_left_comm, mul_comm]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- Evaluation of the dual space at a fixed vector. -/
def dualEvaluation (v : V) : (V →ₗ[k] k) →ₗ[k] k where
  toFun q := q v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of scalar-extended functionals at a fixed tensor. -/
noncomputable def extendedDualEvaluation (x : K ⊗[k] V) :
    (V →ₗ[k] k) →ₗ[k] K where
  toFun q := extendLinearFunctional (k := k) (K := K) q x
  map_add' q r := by
    exact congrFun (congrArg DFunLike.coe
      (extendLinearFunctional_add (k := k) (K := K) q r)) x
  map_smul' c q := by
    rw [extendLinearFunctional_smul]
    simp [Algebra.smul_def, mul_comm]

@[simp]
theorem extendEquationMap_pi_apply [Fintype ι] [DecidableEq ι]
    (g : ι → V →ₗ[k] k)
    (x : K ⊗[k] V) (i : ι) :
    extendEquationMap (k := k) (K := K) (LinearMap.pi g) x i =
      extendLinearFunctional (k := k) (K := K) (g i) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [extendEquationMap, extendLinearFunctional]
  | tmul a v => simp [extendEquationMap_tmul, extendLinearFunctional_tmul]
  | add x y hx hy => simp [hx, hy, extendLinearFunctional_add]

/-- The common kernel of a possibly infinite family of functionals over `k`. -/
def commonKernel (f : ι → V →ₗ[k] k) : Submodule k V :=
  ⨅ i, LinearMap.ker (f i)

/-- The common kernel of the scalar-extended functionals. -/
noncomputable def extendedCommonKernel (f : ι → V →ₗ[k] k) : Submodule K (K ⊗[k] V) :=
  ⨅ i, LinearMap.ker (extendLinearFunctional (k := k) (K := K) (f i))

/-- Extending scalars commutes with the common kernel of any family of linear
functionals on a finite-dimensional vector space. In particular, no finiteness
assumption on the index type is required. -/
theorem commonKernel_baseChange [FiniteDimensional k V]
    (f : ι → V →ₗ[k] k) :
    (commonKernel (k := k) f).baseChange K =
      extendedCommonKernel (k := k) (K := K) f := by
  classical
  let P : Submodule k (V →ₗ[k] k) := Submodule.span k (Set.range f)
  letI : Module.Free k P := Module.Free.of_divisionRing k P
  let b : Basis (Fin (Module.finrank k P)) k P := Module.finBasis k P
  let g : Fin (Module.finrank k P) → V →ₗ[k] k := fun j => b j
  have hgspan : Submodule.span k (Set.range g) = P := by
    have hrange : Set.range g = P.subtype '' Set.range b := by
      ext q
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨b j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨q, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hrange, ← Submodule.map_span, b.span_eq]
    simp
  have hcommon : commonKernel (k := k) f =
      LinearMap.ker (LinearMap.pi g) := by
    ext v
    simp only [commonKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    change (∀ i, f i v = 0) ↔ (LinearMap.pi g) v = 0
    constructor
    · intro hv
      funext j
      let E := dualEvaluation (k := k) v
      have hP : P ≤ LinearMap.ker E := by
        apply Submodule.span_le.mpr
        rintro q ⟨i, rfl⟩
        exact LinearMap.mem_ker.mpr (hv i)
      exact LinearMap.mem_ker.mp (hP (b j).property)
    · intro hv i
      have hvj : ∀ j, g j v = 0 := fun j => by
        simpa only [LinearMap.pi_apply] using congrFun hv j
      let E := dualEvaluation (k := k) v
      have hP : Submodule.span k (Set.range g) ≤ LinearMap.ker E := by
        apply Submodule.span_le.mpr
        rintro q ⟨j, rfl⟩
        exact LinearMap.mem_ker.mpr (hvj j)
      have hi' : f i ∈ Submodule.span k (Set.range g) := by
        rw [hgspan]
        exact Submodule.subset_span ⟨i, rfl⟩
      exact LinearMap.mem_ker.mp (hP hi')
  have hext : extendedCommonKernel (k := k) (K := K) f =
      extendedCommonKernel (k := k) (K := K) g := by
    ext x
    simp only [extendedCommonKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · intro hx j
      let E : (V →ₗ[k] k) →ₗ[k] K :=
        extendedDualEvaluation (k := k) (K := K) x
      have hP : ∀ q ∈ P, E q = 0 := by
        intro q hq
        change q ∈ Submodule.span k (Set.range f) at hq
        induction hq using Submodule.span_induction with
        | mem q hq =>
            rcases hq with ⟨i, rfl⟩
            exact hx i
        | zero => simp [E, extendedDualEvaluation, extendLinearFunctional]
        | add q r hq hr ihq ihr =>
            simp only [map_add, ihq, ihr, add_zero]
        | smul c q hq ih =>
            change extendLinearFunctional (k := k) (K := K) (c • q) x = 0
            rw [extendLinearFunctional_smul]
            have ih' : extendLinearFunctional (k := k) (K := K) q x = 0 := by
              simpa [E, extendedDualEvaluation] using ih
            simp [ih']
      simpa [g, E, extendedDualEvaluation] using hP (b j) (b j).property
    · intro hx i
      have hxj : ∀ j, extendLinearFunctional (k := k) (K := K) (g j) x = 0 := hx
      let E : (V →ₗ[k] k) →ₗ[k] K :=
        extendedDualEvaluation (k := k) (K := K) x
      have hvan : ∀ q ∈ Submodule.span k (Set.range g),
          extendLinearFunctional (k := k) (K := K) q x = 0 := by
        intro q hq
        have hP : ∀ q ∈ Submodule.span k (Set.range g), E q = 0 := by
          intro q hq
          induction hq using Submodule.span_induction with
          | mem q hq =>
              rcases hq with ⟨j, rfl⟩
              exact hxj j
          | zero => simp [E, extendedDualEvaluation, extendLinearFunctional]
          | add q r hq hr ihq ihr =>
              simp only [map_add, ihq, ihr, add_zero]
          | smul c q hq ih =>
              change extendLinearFunctional (k := k) (K := K) (c • q) x = 0
              rw [extendLinearFunctional_smul]
              have ih' : extendLinearFunctional (k := k) (K := K) q x = 0 := by
                simpa [E, extendedDualEvaluation] using ih
              simp [ih']
        simpa [E, extendedDualEvaluation] using hP q hq
      have hi' : f i ∈ Submodule.span k (Set.range g) := by
        rw [hgspan]
        exact Submodule.subset_span ⟨i, rfl⟩
      exact hvan (f i) hi'
  have hfinite : extendedCommonKernel (k := k) (K := K) g =
      LinearMap.ker (extendEquationMap (k := k) (K := K) (LinearMap.pi g)) := by
    ext x
    simp only [extendedCommonKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    change (∀ j, extendLinearFunctional (k := k) (K := K) (g j) x = 0) ↔
      extendEquationMap (k := k) (K := K) (LinearMap.pi g) x = 0
    constructor
    · intro hx
      funext j
      simpa only [extendEquationMap_pi_apply] using hx j
    · intro hx j
      simpa only [extendEquationMap_pi_apply] using congrFun hx j
  rw [hcommon, ← kernel_extendEquationMap (k := k) (K := K) (LinearMap.pi g), hext, hfinite]

end TateToHodge.FieldOfDefinition
