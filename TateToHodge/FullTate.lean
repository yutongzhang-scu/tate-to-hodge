import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TateToHodge.ScalarReflection

/-!
# Full Betti-space Tate surjectivity

The scalar-descent step is independent of the Hodge subspace. We apply it
to cycles on a number-field model after a finite extension.
-/

namespace TateToHodge.FullTate

open scoped TensorProduct

universe u v

variable {L V : Type*} [Field L] [Algebra ℚ L]
  [AddCommGroup V] [Module ℚ V]

/-- The scalar extension of a rational cycle class. -/
noncomputable def scalarCycle (s : V) : TensorProduct ℚ L V :=
  (1 : L) ⊗ₜ[ℚ] s

/-- Surjectivity of the cycle map on the full Betti realization.

`cycles` is allowed to be any type of algebraic cycles, while `cycleClass`
records their rational Betti classes.  The target is the `L`-span of their
scalar extensions, exactly the linear-algebraic part of the Tate statement.
-/
def FullTateSurjective (Cycle : Type*) (cycleClass : Cycle → V)
    (invariant : TensorProduct ℚ L V → Prop) : Prop :=
  ∀ t, invariant t →
    t ∈ Submodule.span L
      (Set.range fun c : Cycle => scalarCycle (L := L) (cycleClass c))

/-- A rational Betti class that becomes Tate-invariant is already a rational
linear combination of cycle classes. -/
theorem rational_mem_cycle_span
    {v : V} (Cycle : Type*) (cycleClass : Cycle → V)
    (invariant : TensorProduct ℚ L V → Prop)
    (hTate : FullTateSurjective (L := L) (Cycle := Cycle) cycleClass invariant)
    (hInvariant : invariant (scalarCycle (L := L) v)) :
    v ∈ Submodule.span ℚ (Set.range cycleClass) := by
  let A : Submodule ℚ V := Submodule.span ℚ (Set.range cycleClass)
  have hGenerators :
      Set.range (fun c : Cycle => scalarCycle (L := L) (cycleClass c)) ⊆
        Set.range (fun a : A => scalarCycle (L := L) (a : V)) := by
    rintro _ ⟨c, rfl⟩
    refine ⟨⟨cycleClass c, Submodule.subset_span ⟨c, rfl⟩⟩, rfl⟩
  have hspan := hTate (scalarCycle (L := L) v) hInvariant
  have hmem : scalarCycle (L := L) v ∈
      Submodule.span L (Set.range fun a : A => scalarCycle (L := L) (a : V)) :=
    Submodule.span_mono hGenerators hspan
  exact ScalarReflection.tensorExtension_span_reflection A v (by simpa [scalarCycle] using hmem)

end TateToHodge.FullTate
