import TateToHodge.Semilinear
import TateToHodge.Difference

/-!
# The quotient lower bound in Lemma HLlower

This file proves the finite-dimensional filtration calculation behind the
lower bound for a quotient by a conjugation-stable subspace contained in the
kernel of a nonzero row. The size formula itself is kept as a separate
definition, so the result can be applied to any packet construction satisfying
the paper's size identity.
-/

namespace TateToHodge.QuotientLowerBound

open Finset Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The two-step filtration associated to a linear functional. -/
def twoStep (e : V →ₗ[K] K) (j : ℤ) : Submodule K V :=
  if j ≤ 0 then ⊤ else if j = 1 then LinearMap.ker e else ⊥

@[simp] theorem twoStep_zero (e : V →ₗ[K] K) : twoStep e 0 = ⊤ := by
  simp [twoStep]

@[simp] theorem twoStep_one (e : V →ₗ[K] K) : twoStep e 1 = LinearMap.ker e := by
  simp [twoStep]

@[simp] theorem twoStep_two (e : V →ₗ[K] K) : twoStep e 2 = ⊥ := by
  simp [twoStep]

/-- After quotienting by a subspace in `ker e`, the image of the kernel has
codimension one in the quotient. -/
theorem quotient_kernel_finrank
    [FiniteDimensional K V]
    (e : V →ₗ[K] K) (he : e ≠ 0) (B : Submodule K V)
    (hB : B ≤ LinearMap.ker e) :
    finrank K ((LinearMap.ker e).map B.mkQ) + 1 = finrank K (V ⧸ B) := by
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero
    (K := K) (V₁ := V) (f := e) he
  have himage := Difference.image_dimension B (LinearMap.ker e)
  have hsup : LinearMap.ker e ⊔ B = LinearMap.ker e := sup_eq_left.mpr hB
  rw [hsup] at himage
  have hquot := B.finrank_quotient_add_finrank
  omega

/-- The active weighted index of the quotient two-step filtration is exactly
`q - 1`, where `q` is the quotient dimension. -/
theorem quotient_twoStep_index
    [FiniteDimensional K V]
    (e : V →ₗ[K] K) (he : e ≠ 0) (B : Submodule K V)
    (hB : B ≤ LinearMap.ker e) :
    Difference.indexOn {1} (fun j => (twoStep e j).map B.mkQ) =
      (finrank K (V ⧸ B) : ℝ) - 1 := by
  have hkernel := quotient_kernel_finrank e he B hB
  unfold Difference.indexOn
  simp only [Finset.sum_singleton]
  have hcast :
      (finrank K ((LinearMap.ker e).map B.mkQ) : ℝ) + 1 =
        (finrank K (V ⧸ B) : ℝ) := by exact_mod_cast hkernel
  rw [twoStep_one]
  rw [show (1 : ℤ) + 1 = 2 by norm_num]
  rw [twoStep_two]
  rw [Submodule.map_bot, finrank_bot]
  norm_num
  linarith

/-- The Hodge index of the image filtration is nonnegative on a quotient
stable under a semilinear involution. -/
theorem quotient_opposed_index_nonneg
    [FiniteDimensional K V]
    {σ : K →+* K} [RingHomSurjective σ]
    (c : V →ₛₗ[σ] V) (hc : Function.Involutive c)
    (B : Submodule K V) (hB : B ≤ B.comap c)
    (N : ℕ) (G : ℤ → Submodule K V)
    (hop : ∀ i ∈ range N,
      G ((i : ℤ) + 1) ⊔ (G (-(i : ℤ))).map c = ⊤) :
    0 ≤ (∑ j ∈ Icc (1 - (N : ℤ)) (N : ℤ),
        (finrank K ((G j).map B.mkQ) : ℝ)) -
      (N : ℝ) * (finrank K (V ⧸ B) : ℝ) := by
  exact Semilinear.imageIndex_nonneg c hc B hB N G hop

/-- The quotient size bound from Lemma HLlower, with its size identity
explicitly stated. The filtration and quotient-index parts are proved above.
The hypothesis `hsize` is the size formula supplied by the arithmetic
packet theory. -/
theorem size_lower_bound
    [FiniteDimensional K V]
    {σ : K →+* K} [RingHomSurjective σ]
    (c : V →ₛₗ[σ] V) (hc : Function.Involutive c)
    (B : Submodule K V) (hBstable : B ≤ B.comap c)
    (e : V →ₗ[K] K) (he : e ≠ 0) (hBker : B ≤ LinearMap.ker e)
    (N : ℕ) (G : ℤ → Submodule K V)
    (hop : ∀ i ∈ range N,
      G ((i : ℤ) + 1) ⊔ (G (-(i : ℤ))).map c = ⊤)
    (R η₀ η : ℝ)
    (hηlo : η₀ ≤ η) (hηhi : η ≤ 1)
    (size : ℝ)
    (hsize : size = Bands.measuredSize R η
      (finrank K (V ⧸ B) : ℝ)
      (Difference.indexOn {1} (fun j => (twoStep e j).map B.mkQ))
      ((∑ j ∈ Icc (1 - (N : ℤ)) (N : ℤ),
          (finrank K ((G j).map B.mkQ) : ℝ)) -
        (N : ℝ) * (finrank K (V ⧸ B) : ℝ))) :
    2 * R * (finrank K (V ⧸ B) : ℝ) +
      2 * η₀ * ((finrank K (V ⧸ B) : ℝ) - 1) ≤ size := by
  have hq : 1 ≤ finrank K (V ⧸ B) := by
    have h := quotient_kernel_finrank e he B hBker
    omega
  have hqR : (1 : ℝ) ≤ (finrank K (V ⧸ B) : ℝ) := by exact_mod_cast hq
  have hactive := quotient_twoStep_index e he B hBker
  have hdormant : 0 ≤
      (∑ j ∈ Icc (1 - (N : ℤ)) (N : ℤ),
          (finrank K ((G j).map B.mkQ) : ℝ)) -
        (N : ℝ) * (finrank K (V ⧸ B) : ℝ) :=
    quotient_opposed_index_nonneg c hc B hBstable N G hop
  rw [hsize, hactive]
  exact Bands.measuredSize_ge_geometric_bound R η₀ η _
    (finrank K (V ⧸ B)) hq hηlo hηhi hdormant

end TateToHodge.QuotientLowerBound
