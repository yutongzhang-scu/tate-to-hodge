import TateToHodge.Betti
import TateToHodge.CechForms
import TateToHodge.FilteredComplex

/-! # The Hodge filtration in a Betti marking

Use the total complex of a finite affine Čech cover. The external
comparison datum is the Betti-to-algebraic-de Rham isomorphism in the
chosen degree. The subspaces of its target are defined by the form
degree of an actual cocycle on that cover.
-/
noncomputable section
namespace TateToHodge.DeRham
open Geometry TensorProduct
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {X : Variety ℂ} {n : ℕ}

def Cover.totalComplex (c : Cover X) : DoubleComplex where
  M := c.C
  add := fun i j => inferInstanceAs (AddCommGroup (c.C i j))
  mod := fun i j => inferInstanceAs (Module ℂ (c.C i j))
  h := c.horizontal
  v := c.vertical
  hh := c.horizontal_square
  vv := c.vertical_square
  commute := c.commute

structure Realization (X : Variety ℂ) (n : ℕ) where
  cover : Cover X
  compare : ℂ ⊗[ℚ] X.Betti n ≃ₗ[ℂ] cover.totalComplex.H n

namespace Realization
variable (r : Realization X n)

def F (l : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] X.Betti n) :=
  (r.cover.totalComplex.filtration n l).comap r.compare.toLinearMap

theorem antitone : Antitone r.F :=
  fun _ _ hab => Submodule.comap_mono (r.cover.totalComplex.antitone n hab)

theorem exhaustive {l : ℤ} (hl : l ≤ 0) : r.F l = ⊤ := by
  rw [F, r.cover.totalComplex.exhaustive n hl, Submodule.comap_top]

theorem separated {l : ℤ} (hl : n < l) : r.F l = ⊥ := by
  rw [F, r.cover.totalComplex.separated n hl, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr r.compare.injective

/-- A complexified Betti class lies in F^l exactly when its comparison
image has a homogeneous total cocycle representative with no form
components in degrees below l. -/
theorem mem_iff (l : ℤ) (v : ℂ ⊗[ℚ] X.Betti n) :
    v ∈ r.F l ↔ ∃ z : r.cover.totalComplex.cycles n,
      (∀ i j : ℕ, (j:ℤ) < l → z.val i j = 0) ∧
      (r.cover.totalComplex.boundaries n).mkQ z = r.compare v := Iff.rfl

end Realization
end TateToHodge.DeRham
