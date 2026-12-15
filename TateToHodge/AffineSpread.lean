import TateToHodge.ConstantApplication
import TateToHodge.FilteredSplitting
/-! # Spreading a smooth projective variety over the algebraic numbers

The base is the spectrum of the coordinate algebra of the selected
tuple. The fiber square at that tuple is cartesian. We keep both the
relative projective embedding and the map to the base.
-/
noncomputable section
namespace TateToHodge.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PeriodField
variable {n : ℕ} {X : Variety ℂ} (x : Fin n → ℂ)

def parameterSpace := Spec (CommRingCat.of (coordinateRing x))

def structural : parameterSpace x ⟶ base (↥kbar) :=
  Spec.map (CommRingCat.ofHom (algebraMap (↥kbar) (coordinateRing x)))

def specializeRing : coordinateRing x →ₐ[kbar] ℂ :=
  (Subalgebra.val _).comp (evaluationEquiv x).toAlgHom

def complexPoint : base ℂ ⟶ parameterSpace x :=
  Spec.map (CommRingCat.ofHom (specializeRing x).toRingHom)

theorem point_over : complexPoint x ≫ structural x = spec (algebraMap (↥kbar) ℂ) := by
  unfold complexPoint structural spec
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact (specializeRing x).commutes a

/-- An affine spread, with a projective embedding relative to its base. -/
structure Spread (X : Variety ℂ) where
  n : ℕ
  x : Fin n → ℂ
  regular : IsSmooth (structural x)
  Y : Scheme.{0}
  f : Y ⟶ parameterSpace x
  smooth : IsSmooth f
  projective : ∃ (m : ℕ) (j : Y ⟶ pullback (structureMap (↥kbar) m) (structural x)),
    IsClosedImmersion j ∧ j ≫ pullback.snd _ _ = f
  fiber : X.scheme ⟶ Y
  cartesian : IsPullback fiber X.π f (complexPoint x)

/-- Standard spreading out and shrinking over a finitely generated
extension of the ground field, applied before choosing any Hodge class. -/
def SpreadingOut : Prop := ∀ X : Variety ℂ, Nonempty (Spread X)

variable {p : ℕ} {t : Theory p}

/-- Local-system and polarization data for the full relative Betti
cohomology on the universal cover of a smooth affine base. -/
structure LocalSystem (t : Theory p) (s : Spread X) where
  G : Type
  [group : Group G]
  [action : MulAction G (B p X)]
  U : Type
  [top : TopologicalSpace U]
  [conn : PreconnectedSpace U]
  [baire : BaireSpace U]
  proj : U → ↥(locus s.x)
  cover : IsCoveringMap proj
  start : U
  over : proj start = ⟨s.x,genericPoint _⟩
  deck : G → U ≃ₜ U
  one : ∀ u, deck 1 u = u
  overBase : ∀ g u, proj (deck g u) = proj u
  transitive : ∀ u u', proj u = proj u' → ∃ g, deck g u = u'
  classes : U → Submodule ℚ (B p X)
  fiber : classes start = t.hodge X
  equivariant : ∀ g u w, w ∈ classes (deck g u) ↔ g • w ∈ classes u
  analytic : ∀ w, Continuation.Equations {u | w ∈ classes u}
  r : ℕ
  b : B p X ≃ₗ[ℚ] (Fin r → ℚ)
  rational : ∀ g : G, ∀ c : ℚ, ∀ y : B p X, g • (c • y) = c • (g • y)
  integral : ∀ g : G, ∀ y : B p X, Theory.InLattice b y → Theory.InLattice b (g • y)
  form : B p X → ℝ
  invariant : ∀ g : G, ∀ y : B p X, form (g • y) = form y
  positive : Continuation.Positive b (LinearMap.range (t.hodge X).subtype) form

attribute [instance] LocalSystem.group LocalSystem.action LocalSystem.top
    LocalSystem.conn LocalSystem.baire

namespace LocalSystem
variable {s : Spread X} (l : LocalSystem t s)

def basePoint (g : l.G) := l.deck g l.start

theorem base_one : l.basePoint 1 = l.start := l.one _

theorem marked (g : l.G) : l.proj (l.basePoint g) = ⟨s.x,genericPoint _⟩ :=
  (l.overBase g _).trans l.over

theorem change (u u' : l.U) (h : l.proj u = l.proj u') :
    ∃ g : l.G, ∀ w, w ∈ l.classes u' ↔ g • w ∈ l.classes u := by
  obtain ⟨g,rfl⟩ := l.transitive _ _ h
  exact ⟨g,l.equivariant g u⟩

theorem monodromy (g : l.G) (w : B p X) :
    w ∈ l.classes (l.basePoint g) ↔ g • w ∈ t.hodge X := by
  rw [basePoint,l.equivariant,l.fiber]

end LocalSystem
end TateToHodge.Geometry
