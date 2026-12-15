import TateToHodge.CycleRealization
import TateToHodge.FullTate

/-! # The transfer on smooth projective schemes

Here the cohomology for the Betti realization is singular cohomology.
The arithmetic comparison is expressed in that marking, including the
twist. We separate local families from the constant-system comparisons.
The displayed hypotheses are parameters in theorems throughout.
-/

noncomputable section
namespace TateToHodge.Geometry.Theory
open TensorProduct
variable {p : ℕ} (t : Theory p)

/-- The constant systems used over the components of (A1). -/
def Constants : Prop :=
  ∀ {X : Variety ℂ} (M : Model X),
    letI := t.action M
    ∀ v : t.hodge X, Nonempty (Transfer.Constant (L := Dyadic) (E := M.E) (K := Ω)
      (scalar p X v.val))

/-- Corollary HLnumber. The fixed space is for the base-changed model
and the field is an actual finite intermediate field. -/
theorem HLnumber (hc : t.Constants) {X : Variety ℂ} (M : Model X)
    (v : B p X) (hv : (1 : ℂ) ⊗ₜ[ℚ] v ∈ t.F X p) :
    ∃ (D : IntermediateField M.E Ω) (h : FiniteDimensional M.E D),
      ∀ σ, t.rho (M.extend D h) σ (scalar p X v) = scalar p X v := by
  letI := t.action M
  obtain ⟨c⟩ := hc M ⟨v,hv⟩
  obtain ⟨n,hn⟩ := c.HLnumber.exists
  exact ⟨c.D n, c.degree n, (t.invariant_iff _ _).mp
    ((t.extend_invariant M (c.D n) (c.degree n) _).mpr hn)⟩

/-- Corollary MS, retaining a model over a number field. -/
theorem MS (hf : Transfer.Families t.framework) {X : Variety ℂ}
    (v : B p X) (hv : (1 : ℂ) ⊗ₜ[ℚ] v ∈ t.F X p) :
    ∃ (Y : Variety ℂ) (_M : Model Y) (i : X.hom Y) (w : B p Y),
      (1 : ℂ) ⊗ₜ[ℚ] w ∈ t.F Y p ∧ Variety.pullbackBetti (2*p) i w = v := by
  obtain ⟨Y,M,i,w,hw⟩ := Lift.hodgeClassLift t.framework
    (Transfer.spread _ hf) X ⟨v,hv⟩
  exact ⟨Y,M,i,w.val,w.property,hw⟩

/-- Descent from a fixed vector to the rational span on this exact
number-field model. No enlargement of the field is made here. -/
theorem on_model {Y : Variety ℂ} (N : Model Y) (w : B p Y)
    (h : ∀ σ, t.rho N σ (scalar p Y w) = scalar p Y w)
    (surj : Function.Surjective (t.cycle2 N)) :
    w ∈ Submodule.span ℚ (Set.range fun z => t.cl Y (t.base N z)) :=
  FullTate.rational_mem_cycle_span (L := Dyadic) (v := w) (N.Y.Cycle p)
    (fun z => t.cl Y (t.base N z)) (fun u => u ∈ t.invariants N)
    ((t.surjective_iff N).mp surj) ((t.invariant_iff N _).mpr h)

/-- Pull back a finite rational sum of cycles from a single model.
The pullback of an individual cycle is a representative of its Chow class. -/
theorem pull_model {X Y : Variety ℂ} (N : Model Y) (i : X.hom Y)
    (c : N.Y.Cycle p →₀ ℚ) :
    Variety.pullbackBetti (2*p) i (c.sum fun z a => a • t.cl Y (t.base N z)) =
      c.sum fun z a => a • t.cl X (t.pull i (t.base N z)) := by
  simp only [Finsupp.sum, map_sum, map_smul, t.pull_class]

end TateToHodge.Geometry.Theory
