import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Filtration indices and dimensions of images in a quotient -/

namespace TateToHodge.Difference

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]

/-- Rank-nullity for the quotient map restricted to one step of a flag. -/
theorem image_dimension (B P : Submodule K V) :
    finrank K (P.map B.mkQ) + finrank K B = finrank K ↥(P ⊔ B : Submodule K V) := by
  have h := LinearMap.finrank_range_add_finrank_ker (B.mkQ.comp P.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
      Submodule.ker_mkQ, ← Submodule.finrank_map_subtype_eq P (B.comap P.subtype),
      Submodule.map_comap_subtype] at h
  have h' := P.finrank_sup_add_finrank_inf_eq B
  omega

/-- Weighted sum of jumps. For a decreasing flag these are graded dimensions. -/
noncomputable def indexOn (J : Finset ℤ) (F : ℤ → Submodule K V) : ℝ :=
  ∑ j ∈ J, (j : ℝ) * ((finrank K (F j) : ℝ) - (finrank K (F (j + 1)) : ℝ))

/-- On a decreasing flag each difference really is a quotient dimension. -/
theorem indexOn_eq_graded (J : Finset ℤ) (F : ℤ → Submodule K V)
    (hF : Antitone F) :
    indexOn J F = ∑ j ∈ J, (j : ℝ) *
      (finrank K ((F j) ⧸ ((F (j + 1)).comap (F j).subtype)) : ℝ) := by
  apply Finset.sum_congr rfl
  intro j _
  have h := ((F (j + 1)).comap (F j).subtype).finrank_quotient_add_finrank
  rw [← Submodule.finrank_map_subtype_eq (F j) ((F (j + 1)).comap (F j).subtype),
      Submodule.map_comap_subtype, inf_eq_right.mpr (hF (by omega))] at h
  congr 1
  exact sub_eq_iff_eq_add.mpr (by exact_mod_cast h.symm)

end TateToHodge.Difference
