import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.AlgebraicGeometry.Pullbacks
import TateToHodge.PeriodField
import Mathlib.FieldTheory.Galois.Infinite

/-! # The bases, smooth projective schemes and number-field models

We use geometric projectivity explicitly, requiring a closed immersion
into projective space after any extension, including the identity.
The local Krull dimension specifies the codimension of each prime cycle.
A model includes a cartesian square, so it remembers the identification
of the complex fiber. The same square is constructed after any finite
extension by the pullback pasting lemma.
-/
noncomputable section
namespace TateToHodge.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev base (k : Type) [Field k] := Spec (CommRingCat.of k)
abbrev grading (k : Type) [Field k] (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n+1)) k
def projectiveSpace (k : Type) [Field k] (n : ℕ) := Proj (grading k n)

def structureMap (k : Type) [Field k] (n : ℕ) : projectiveSpace k n ⟶ base k :=
  Proj.toSpecZero (grading k n) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (grading k n 0)))

variable {k l L : Type} [Field k] [Field l] [Field L]

def spec (u : k →+* l) : base l ⟶ base k := Spec.map (CommRingCat.ofHom u)

theorem spec_comp (i : k →+* l) (j : l →+* L) : spec j ≫ spec i = spec (j.comp i) :=
  (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom j)).symm

def Embedded {X : Scheme} (π : X ⟶ base k) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace k n), IsClosedImmersion i ∧ i ≫ structureMap k n = π

structure Variety (k : Type) [Field k] where
  scheme : Scheme.{0}
  π : scheme ⟶ base k
  geometric : ∀ {l : Type} [Field l] (u : k →+* l) {Y : Scheme}
    (f : Y ⟶ scheme) (g : Y ⟶ base l), IsPullback f g π (spec u) → IsSmooth g ∧ Embedded g

namespace Variety
variable (X : Variety k)

theorem self : IsSmooth X.π ∧ Embedded X.π := by
  apply X.geometric (RingHom.id k) (𝟙 _)
  have he : spec (RingHom.id k) = 𝟙 (base k) := Spec.map_id _
  rw [he]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

def baseChange (u : k →+* l) : Variety l where
  scheme := pullback X.π (spec u)
  π := pullback.snd _ _
  geometric := by
    intro l' inst j Z f g hg
    apply X.geometric (j.comp u) (f ≫ pullback.fst X.π (spec u))
    rw [← spec_comp]
    exact hg.paste_horiz (IsPullback.of_hasPullback _ _)

def hom (Y : Variety k) := {f : X.scheme ⟶ Y.scheme // f ≫ Y.π = X.π}

/-- Generic points of integral closed subvarieties of codimension p. -/
def PrimeCycle (p : ℕ) := {x : X.scheme | ringKrullDim (X.scheme.presheaf.stalk x) = p}

abbrev Cycle (p : ℕ) := X.PrimeCycle p →₀ ℤ

end Variety

/-- A single algebraic closure in the chosen complex embedding. -/
abbrev Ω := ↥(algebraicClosure ℚ ℂ)

instance : IsAlgClosed Ω := PeriodField.closed_kbar

structure Model (X : Variety ℂ) where
  E : Type
  [field : Field E]
  [zero : CharZero E]
  [finite : FiniteDimensional ℚ E]
  [incl : Algebra E Ω]
  Y : Variety E
  projection : X.scheme ⟶ Y.scheme
  cartesian : IsPullback projection X.π Y.π
    (spec ((algebraMap Ω ℂ).comp (algebraMap E Ω)))

attribute [instance] Model.field Model.zero Model.finite Model.incl

namespace Model
variable {X : Variety ℂ} (M : Model X)

abbrev Γ := Ω ≃ₐ[M.E] Ω

theorem galois : IsGalois M.E Ω := by
  exact IsGalois.tower_top_of_isGalois ℚ M.E Ω

def Extends (N : Model X) : Prop :=
  ∃ (u : M.E →+* N.E) (f : N.Y.scheme ⟶ M.Y.scheme),
    (algebraMap N.E Ω).comp u = algebraMap M.E Ω ∧
    IsPullback f N.Y.π M.Y.π (spec u) ∧ N.projection ≫ f = M.projection

variable (D : IntermediateField M.E Ω)

theorem compose_embedding :
    ((algebraMap Ω ℂ).comp (algebraMap D Ω)).comp (algebraMap M.E D) =
      (algebraMap Ω ℂ).comp (algebraMap M.E Ω) := by
  ext t
  rfl

def toExtension : X.scheme ⟶ (M.Y.baseChange (algebraMap M.E D)).scheme :=
  pullback.lift M.projection (X.π ≫ spec ((algebraMap Ω ℂ).comp (algebraMap D Ω))) (by
    rw [Category.assoc,spec_comp,M.compose_embedding]
    exact M.cartesian.w)

theorem toExtension_fst :
    M.toExtension D ≫ pullback.fst M.Y.π (spec (algebraMap M.E D)) = M.projection :=
  pullback.lift_fst _ _ _

theorem toExtension_snd :
    M.toExtension D ≫ pullback.snd M.Y.π (spec (algebraMap M.E D)) =
      X.π ≫ spec ((algebraMap Ω ℂ).comp (algebraMap D Ω)) :=
  pullback.lift_snd _ _ _

theorem toExtension_cartesian :
    IsPullback (M.toExtension D) X.π (M.Y.baseChange (algebraMap M.E D)).π
      (spec ((algebraMap Ω ℂ).comp (algebraMap D Ω))) := by
  apply IsPullback.of_right _ (M.toExtension_snd D) (IsPullback.of_hasPullback _ _)
  rw [M.toExtension_fst,spec_comp,M.compose_embedding]
  exact M.cartesian

def extend (h : FiniteDimensional M.E D) : Model X where
  E := D
  finite := FiniteDimensional.trans ℚ M.E D
  Y := M.Y.baseChange (algebraMap M.E D)
  projection := M.toExtension D
  cartesian := M.toExtension_cartesian D

theorem extendsModel (h : FiniteDimensional M.E D) : M.Extends (M.extend D h) :=
  ⟨algebraMap M.E D, pullback.fst _ _, rfl, IsPullback.of_hasPullback _ _,M.toExtension_fst D⟩

end Model
end TateToHodge.Geometry
