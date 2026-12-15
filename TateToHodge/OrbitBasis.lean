import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.PadicIntegers
import TateToHodge.Subsequence
import TateToHodge.MovingKernel
import TateToHodge.Marking

/-! # Choosing a basis of actual translated rows
The generating family need not be finite. Reduction modulo the maximal
ideal selects a basis from that family. Freeness and Nakayama lift it
without changing any of the chosen indices.
-/
namespace TateToHodge.OrbitBasis
open Module Submodule TensorProduct IsLocalRing

theorem choose_translates {R M ι : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (row : ι → M) (gen : span R (Set.range row) = ⊤)
    {q : ℕ} (dim : finrank R M = q) :
    ∃ a : Fin q → ι, ∃ b : Basis (Fin q) R M, ∀ i, b i = row (a i) := by
  let k := ResidueField R
  let reduce := TensorProduct.mk R k M 1
  have hspan : span k (Set.range (reduce ∘ row)) = ⊤ := by
    rw [Set.range_comp, show reduce = TensorProduct.mk R k M 1 from rfl,
      ← baseChange_span,gen,baseChange_top]
  obtain ⟨κ,a,_,ha,hi⟩ := exists_linearIndependent' k (reduce ∘ row)
  have h := ha.trans hspan
  letI := Module.finitePresentation_of_projective R M
  obtain ⟨b,hb⟩ := Module.exists_basis_of_basis_baseChange (R := R) (row ∘ a) hi h
    (Module.Flat.rTensor_preserves_injective_linearMap (maximalIdeal R).subtype
      (maximalIdeal R).subtype_injective)
  letI := Module.Finite.finite_basis b
  letI := Fintype.ofFinite κ
  let e : κ ≃ Fin q := Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans dim)
  exact ⟨a ∘ e.symm,b.reindex e,fun i => (b.reindex_apply e i).trans (hb _)⟩

/-- The application uses the ring of integers at two. -/
theorem dyadic {M ι : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M]
    (row : ι → M) (gen : span ℤ_[2] (Set.range row) = ⊤)
    {q : ℕ} (dim : finrank ℤ_[2] M = q) :
    ∃ a : Fin q → ι, ∃ b : Basis (Fin q) ℤ_[2] M, ∀ i, b i = row (a i) :=
  choose_translates row gen dim

end TateToHodge.OrbitBasis
