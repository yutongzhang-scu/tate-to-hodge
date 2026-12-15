import TateToHodge.NumberPackets
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # All lifts to fields recording finite measurements

The height is the height of the same affine point on the fixed spread.
It is computed once using a field of definition. Enlarging the field of
measurement labels only changes the set of embeddings used to read it.
-/
noncomputable section
namespace TateToHodge.NumberPackets
open Finset Module

structure Extension (F : Type) [Field F] [Algebra ℚ F] where
  L : Type
  [field : Field L]
  [rat : Algebra ℚ L]
  [embed : Algebra F L]
  [tower : IsScalarTower ℚ F L]
  [finite : FiniteDimensional F L]
  [absolute : FiniteDimensional ℚ L]

attribute [instance] Extension.field Extension.rat Extension.embed Extension.tower
  Extension.finite Extension.absolute

variable {F : Type} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
  {n : ℕ} {ι : Type} (s : ι → Finset (Emb F)) (z : Fin n → F)

namespace Extension
variable (u : Extension F)

def packet (i : ι) := lifts u.L (s i)

def coord (σ : Emb u.L) := fun j => σ (algebraMap F u.L (z j))

omit [FiniteDimensional ℚ F] in
theorem criterion (i : ι) (σ : Emb u.L) :
    σ ∈ u.packet s i ↔ σ.restrictDomain F ∈ s i :=
  mem_lifts _ _

omit [FiniteDimensional ℚ F] in
theorem preserved (i : ι) : mass (u.packet s i) = mass (s i) := mass_lifts (s i)

theorem populated (i : ι) (h : (s i).Nonempty) : (u.packet s i).Nonempty :=
  mass_pos.mp ((u.preserved s i).symm ▸ mass_pos.mpr h)

omit [FiniteDimensional ℚ F] in
theorem read (σ : Emb u.L) (j : Fin n) :
    u.coord z σ j = σ.restrictDomain F (z j) := rfl

/-- Returned labels restrict to the entire original packet. -/
theorem onto (i : ι) (σ : Emb F) (h : σ ∈ s i) :
    ∃ τ ∈ u.packet s i, τ.restrictDomain F = σ := by
  have hh := u.populated (fun _ : Unit => {σ}) () (Finset.singleton_nonempty _)
  obtain ⟨τ,hτ⟩ := hh
  have he := Finset.mem_singleton.mp ((u.criterion _ _ _).mp hτ)
  exact ⟨τ,(u.criterion s _ _).mpr (he.symm ▸ h),he⟩

end Extension

/-- All inequalities are quantified over arbitrary finite auxiliary
extensions. There is no dependence on their degrees. -/
def Ready (K α : ℝ) :=
  ∀ u : Extension F, ∀ i, (u.packet s i).Nonempty ∧
    1 + height z + Real.log K ≤ mass (u.packet s i) * K ^ α

theorem ready {K α : ℝ} (h : ∀ i, (s i).Nonempty)
    (b : ∀ i, 1 + height z + Real.log K ≤ mass (s i) * K ^ α) :
    Ready s z K α :=
  fun u i => ⟨u.populated s i (h i),by rw [u.preserved]; exact b i⟩

omit [FiniteDimensional ℚ F] in
theorem refined {P : ι → (Fin n → ℂ) → Prop}
    (h : ∀ i σ, σ ∈ s i → P i (fun j => σ (z j))) :
    ∀ u : Extension F, ∀ i τ, τ ∈ u.packet s i → P i (u.coord z τ) :=
  fun u i τ ht => h i _ ((u.criterion s i τ).mp ht)

end TateToHodge.NumberPackets
