import TateToHodge.AffineSpread
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Finite étale descent, the compactified family and the fiber map

We use the étale cover afforded by SGA 1, the resolution theorem
and the global invariant cycle theorem separately. The map from the
original variety to the complexification of the compactification is
constructed from the two fiber squares.
-/
noncomputable section
namespace TateToHodge.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PeriodField

variable {n p : ℕ} {X : Variety ℂ} {s : Spread X} {t : Theory p} (l : LocalSystem t s)

def ringPoint {x : Fin n → ℂ} (y : locus x) : coordinateRing x →ₐ[kbar] ℂ :=
  Ideal.Quotient.liftₐ (relations x) (evaluation y.val) (fun _ h => y.property _ h)

def atTuple {x : Fin n → ℂ} (y : locus x) : base ℂ ⟶ parameterSpace x :=
  Spec.map (CommRingCat.ofHom (ringPoint y).toRingHom)

theorem atTuple_start (x : Fin n → ℂ) :
    atTuple (⟨x,genericPoint x⟩ : locus x) = complexPoint x := by
  have he : ringPoint (⟨x,genericPoint x⟩ : locus x) = specializeRing x := by
    apply AlgHom.ext
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  rw [atTuple,he,complexPoint]

/-- Continuity of the marking in the analytic topology on complex points. -/
def AnalyticLift {D : Scheme.{0}} (f : l.U → (base ℂ ⟶ D)) : Prop :=
  ∀ (U : D.Opens) (a : Γ(D,U)) (A : Set ℂ), IsOpen A →
    IsOpen {u : l.U | ∃ h : ⊤ ≤ (f u) ⁻¹ᵁ U,
      (Scheme.ΓSpecIso (.of ℂ)).hom ((f u).appLE U ⊤ h a) ∈ A}

structure EtaleCover where
  D : Scheme.{0}
  π : D ⟶ parameterSpace s.x
  finite : IsFinite π
  etale : IsEtale π
  lift : l.U → (base ℂ ⟶ D)
  continuous : AnalyticLift l lift
  over : ∀ u, lift u ≫ π = atTuple (l.proj u)

variable {l}
namespace EtaleCover
variable (c : EtaleCover l)

abbrev total := pullback s.f c.π
abbrev toBase : c.total ⟶ base (↥kbar) := pullback.fst _ _ ≫ s.f ≫ structural s.x

def fixes (g : l.G) := c.lift (l.basePoint g) = c.lift l.start

theorem at_base : c.lift l.start ≫ c.π = complexPoint s.x := by
  rw [c.over,l.over,atTuple_start]

def fiber : X.scheme ⟶ c.total :=
  pullback.lift s.fiber (X.π ≫ c.lift l.start) (by
    rw [Category.assoc,c.at_base]; exact s.cartesian.w)

theorem fiber_over : c.fiber ≫ c.toBase = X.π ≫ spec (algebraMap (↥kbar) ℂ) := by
  rw [toBase,← Category.assoc, fiber,pullback.lift_fst,← Category.assoc,s.cartesian.w,
    Category.assoc,point_over]

structure Completion (c : EtaleCover l) where
  Y : Variety (↥kbar)
  j : c.total ⟶ Y.scheme
  immersion : IsOpenImmersion j
  dense : DenseRange j.base
  over : j ≫ Y.π = c.toBase

namespace Completion
variable {c} (a : Completion c)

abbrev complex := a.Y.baseChange (algebraMap (↥kbar) ℂ)

def inclusion : X.hom a.complex :=
  ⟨pullback.lift (c.fiber ≫ a.j) X.π (by rw [Category.assoc,a.over,c.fiber_over]),
    pullback.lift_snd _ _ _⟩

theorem on_total : a.inclusion.val ≫ pullback.fst a.Y.π (spec (algebraMap (↥kbar) ℂ)) =
    c.fiber ≫ a.j := pullback.lift_fst _ _ _

end Completion
end EtaleCover

/-- Riemann existence and invariance of the geometric fundamental group
over algebraically closed fields, expressed on the fiber of the cover. -/
def EtaleDescent (l : LocalSystem t s) : Prop :=
  ∀ H : Subgroup l.G, H.FiniteIndex → ∃ c : EtaleCover l, ∀ g, c.fixes g ↔ g ∈ H

def Resolution (l : LocalSystem t s) : Prop :=
  ∀ c : EtaleCover l, Nonempty c.Completion

def NumberFieldDescent : Prop :=
  ∀ Y : Variety (↥kbar), Nonempty (Model (Y.baseChange (algebraMap (↥kbar) ℂ)))

/-- The global invariant cycle theorem is for the unrestricted Betti
image. It makes no assertion about lifting a rational Hodge class. -/
def InvariantCycles (l : LocalSystem t s) : Prop :=
  ∀ (c : EtaleCover l) (a : c.Completion) (y : B p X),
  y ∈ LinearMap.range (Variety.pullbackBetti (2*p) a.inclusion) ↔
  ∀ g, c.fixes g → g • y = y

theorem compactify (et : EtaleDescent l) (res : Resolution l) (inv : InvariantCycles l)
    (nf : NumberFieldDescent) (hs : Semisimplicity t)
    (H : Subgroup l.G) (hH : H.FiniteIndex) : Nonempty (Compactification t X H) := by
  obtain ⟨c,hc⟩ := et H hH
  obtain ⟨a⟩ := res c
  obtain ⟨m⟩ := nf a.Y
  refine ⟨⟨a.complex,m,a.inclusion,?_,hs.complements t a.inclusion⟩⟩
  intro y
  rw [inv c a y]
  simp only [hc]

end TateToHodge.Geometry
