import TateToHodge.SmoothProjective
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # Complex points, their analytic topology and rational Betti groups
The subbasis tests regular functions on open subvarieties against
Euclidean open sets. On any affine chart this is the topology induced
by all affine coordinates. We take the rational dual of singular
homology, using the field-coefficient universal coefficient convention.
-/
noncomputable section
namespace TateToHodge.Geometry.Variety
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology

variable (X : Variety ℂ)

/-- Complex points over the given field. -/
def Points := {x : base ℂ ⟶ X.scheme // x ≫ X.π = 𝟙 (base ℂ)}

/-- Restrict the section to the complex point and identify the global
sections of the spectrum of C with C. -/
def tube (U : X.scheme.Opens) (s : Γ(X.scheme, U)) (A : Set ℂ) : Set X.Points :=
  {x | ∃ h : ⊤ ≤ x.val ⁻¹ᵁ U,
    (Scheme.ΓSpecIso (.of ℂ)).hom (x.val.appLE U ⊤ h s) ∈ A}

def subbasis : Set (Set X.Points) := {S | ∃ U s A, IsOpen A ∧ S = X.tube U s A}

instance analyticTopology : TopologicalSpace X.Points := TopologicalSpace.generateFrom X.subbasis

variable {X} {Y Z : Variety ℂ}

def mapPoints (f : X.hom Y) (x : X.Points) : Y.Points :=
  ⟨x.val ≫ f.val,by rw [Category.assoc,f.property,x.property]⟩

theorem preimage_tube (f : X.hom Y) (U : Y.scheme.Opens) (s : Γ(Y.scheme, U)) (A : Set ℂ) :
    mapPoints f ⁻¹' Y.tube U s A = X.tube (f.val ⁻¹ᵁ U) (f.val.app U s) A := by
  ext x
  constructor
  · rintro ⟨h,hx⟩
    refine ⟨h,?_⟩
    change (Scheme.ΓSpecIso (.of ℂ)).hom ((x.val ≫ f.val).appLE U ⊤ h s) ∈ A at hx
    rw [Scheme.comp_appLE] at hx
    exact hx
  · rintro ⟨h,hx⟩
    refine ⟨h,?_⟩
    change (Scheme.ΓSpecIso (.of ℂ)).hom ((x.val ≫ f.val).appLE U ⊤ h s) ∈ A
    rw [Scheme.comp_appLE]
    exact hx

theorem continuous_map (f : X.hom Y) : Continuous (mapPoints f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U,s,A,hA,rfl⟩
  rw [preimage_tube]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨_,_,_,hA,rfl⟩

def topMap (f : X.hom Y) : TopCat.of X.Points ⟶ TopCat.of Y.Points :=
  TopCat.ofHom ⟨mapPoints f,continuous_map f⟩

def singular (a : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) a).obj (ModuleCat.of ℚ ℚ)

abbrev Betti (X : Variety ℂ) (a : ℕ) :=
  Module.Dual ℚ ((singular a).obj (TopCat.of X.Points))

def pullbackBetti (a : ℕ) (f : X.hom Y) : Y.Betti a →ₗ[ℚ] X.Betti a :=
  ((singular a).map (topMap f)).hom.dualMap

def comp (f : X.hom Y) (g : Y.hom Z) : X.hom Z :=
  ⟨f.val ≫ g.val,by rw [Category.assoc,g.property,f.property]⟩

theorem topMap_comp (f : X.hom Y) (g : Y.hom Z) : topMap (comp f g) = topMap f ≫ topMap g := by
  ext x
  exact Subtype.ext (Category.assoc x.val f.val g.val).symm

theorem pullback_comp (a : ℕ) (f : X.hom Y) (g : Y.hom Z) :
    pullbackBetti a (comp f g) = (pullbackBetti a f).comp (pullbackBetti a g) := by
  unfold pullbackBetti
  rw [topMap_comp,Functor.map_comp]
  rfl

theorem pullback_id (a : ℕ) :
    pullbackBetti a (⟨𝟙 _,Category.id_comp _⟩ : X.hom X) = LinearMap.id := by
  have he : topMap (⟨𝟙 _,Category.id_comp _⟩ : X.hom X) = 𝟙 _ := by
    ext x
    exact Subtype.ext (Category.comp_id x.val)
  unfold pullbackBetti
  rw [he,(singular a).map_id]
  rfl

end TateToHodge.Geometry.Variety
