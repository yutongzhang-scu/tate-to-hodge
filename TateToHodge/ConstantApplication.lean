import TateToHodge.MonInputs
import TateToHodge.GeometricSpread

/-! # Applying the common comparison over a number field

The number field, lattice in singular Betti cohomology and comparison
matrices are fixed before the choice of vector. SGA 1 is used for the
whole fundamental group. The graph flag, its eligibility, the
denominator, and the corresponding marked return are constructed.
-/
noncomputable section
namespace TateToHodge.Geometry
open Module Mon TensorProduct PeriodField
variable {p : ℕ} {X : Variety ℂ} {L : Systems} {t : Theory p}

def affineLine (u : ℂ) : Focus Unit (Unit → ℂ) where
  a := id
  embedding := .id
  x _ := u
  neighbourhood := Set.univ
  openSet := isOpen_univ
  inside := Set.mem_univ _

/-- Finite field of definition, factorization and surjectivity in the
arithmetic fundamental group sequence of a geometrically integral
component over a number field containing M.E. -/
structure FieldOfComponent (M : Model X) {P : Type} [Group P] (φ : P →* M.Γ) where
  D : IntermediateField M.E Ω
  finite : FiniteDimensional M.E D
  over : ∀ g, φ g ∈ D.fixingSubgroup
  onto : ∀ g ∈ D.fixingSubgroup, ∃ x, φ x = g

namespace FieldOfComponent
variable {M : Model X} {P : Type} [Group P] {φ : P →* M.Γ} (a : FieldOfComponent M φ)

def mapTo : P →* a.D.fixingSubgroup := φ.codRestrict _ a.over

theorem surjective : Function.Surjective a.mapTo := by
  intro g
  obtain ⟨x,hx⟩ := a.onto g g.property
  exact ⟨x,Subtype.ext hx⟩

theorem comp : a.D.fixingSubgroup.subtype.comp a.mapTo = φ := by
  ext
  rfl

end FieldOfComponent

abbrev DualBetti (p : ℕ) (X : Variety ℂ) := Dual ℂ (ℂ ⊗[ℚ] B p X)

/-- Comparison for the cohomology of a constant smooth projective family
pulled back to the affine line. The only statement about a component is
the field and fundamental group assertion above. -/
structure ConstantCohomology (L : Systems) (t : Theory p) (M : Model X) where
  frame : letI := t.action M
          Mon.Frame M.Γ (V p X) (DualBetti p X)
  b : letI := t.action M
      B p X ≃ₗ[ℚ] (Fin frame.r → ℚ)
  complex : letI := t.action M
            ∀ v j, frame.b j ((1:ℂ) ⊗ₜ[ℚ] v) = (b v j : ℂ)
  dyadic : letI := t.action M
           ∀ v j, frame.dy.basis (scalar p X v) j = (b v j : Dyadic)
  duality : letI := t.action M
            ∀ j : ℤ, frame.hodge.F j = (t.F X ((p:ℤ) + 1 - j)).dualAnnihilator
  constant : letI := t.action M
             ∀ u : ℂ, L.Present (affineLine u) frame
  exactness : letI := t.action M
              ∀ u B s k Z z, L.Realizes (constant u) B s k Z z →
                FieldOfComponent M (s.hom k)

namespace ConstantCohomology
variable {M : Model X} (c : ConstantCohomology L t M)

theorem first : letI := t.action M
                c.frame.P = (t.F X p).dualAnnihilator := by
  letI := t.action M
  simpa [Mon.Frame.P] using c.duality 1

theorem integral (v : B p X) (hv : Theory.InLattice c.b v) :
    letI := t.action M
    Nonempty (c.frame.Integral (MarkedFlags.eval ((1:ℂ) ⊗ₜ[ℚ] v)) (scalar p X v)) := by
  letI := t.action M
  choose z hz using hv
  refine ⟨⟨z,?_,?_⟩⟩
  · intro j
    change c.frame.b j ((1:ℂ) ⊗ₜ[ℚ] v) = _
    rw [c.complex,hz]; norm_cast
  · intro j
    rw [c.dyadic,hz]; norm_cast

theorem apply (ar : Mon.Arithmetic L) (v : B p X) (hv : Theory.InLattice c.b v)
    (u : ℂ) (hu : Transcendental kbar u) :
    letI := t.action M
    Nonempty (t.ConstantSpread M v c.frame.C u) := by
  letI := t.action M
  obtain ⟨row⟩ := c.integral _ hv
  obtain ⟨A,⟨laws⟩⟩ := Mon.prepare ar (c.constant u) () hu row
  let K (k) := c.exactness u A.B A.s k (A.D k) (A.sheets k).z (A.geometric k)
  refine ⟨{ D := fun k => (K k).D
            degree := fun k => (K k).finite
            P := A.s.π
            group := A.s.group
            map := fun k => (K k).mapTo
            sga := fun k => (K k).surjective
            presentation := ?_ }⟩
  have he : (fun i => ((K i).D.fixingSubgroup.subtype.comp (K i).mapTo).range) = A.s.H := by
    funext i
    rw [(K i).comp]
    rfl
  rw [he,← c.first]
  exact laws.presentation

end ConstantCohomology

def ConstantTheory (L : Systems) (t : Theory p) : Prop :=
  ∀ {X : Variety ℂ} (M : Model X), Nonempty (ConstantCohomology L t M)

theorem constant_systems (ar : Mon.Arithmetic L) (ct : ConstantTheory L t) :
    t.ConstantSystems := by
  intro X M
  letI := t.action M
  obtain ⟨c⟩ := ct M
  refine ⟨c.frame.r,c.b,_,c.frame.C,fun v hv u hu => ?_⟩
  have ht := hu.restrictScalars (algebraMap (↥kbar)
    (periodField (MatrixPeriods.entries c.frame.C))).injective
  exact c.apply ar v hv u ht

end TateToHodge.Geometry
