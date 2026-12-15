import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Colimits
import TateToHodge.EtaleLimit

/-! # Étale cohomology with finite constant coefficients

We use the big étale site and compute sections over X as Ext from
the free abelian sheaf on X. This is the construction of mathlib's
cohomology presheaf, with the values of the Yoneda presheaf lifted
one universe so that sheafification exists on this large site.
-/
noncomputable section
namespace TateToHodge.Etale
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite

abbrev site := Scheme.etaleTopology.{0}
abbrev Ab := Sheaf site AddCommGrp.{1}

local instance : HasExt.{2} Ab := HasExt.standard Ab

def represented : Scheme.{0} ⥤ Ab :=
  yoneda ⋙ (whiskeringRight _ _ _).obj (uliftFunctor.{1} ⋙ AddCommGrp.free) ⋙
    presheafToSheaf site AddCommGrp.{1}

/-- Étale cohomology, contravariant in the scheme and covariant in
the constant coefficient group. -/
def cohomology (j : ℕ) : Scheme.{0}ᵒᵖ ⥤ AddCommGrp.{1} ⥤ AddCommGrp.{2} :=
  represented.op ⋙ extFunctor j ⋙
    (whiskeringLeft _ _ _).obj (constantSheaf site AddCommGrp.{1})

local instance const_additive :
    (Functor.const Scheme.{0}ᵒᵖ : AddCommGrp.{1} ⥤ Scheme.{0}ᵒᵖ ⥤ AddCommGrp.{1}).Additive where
  map_add := by intros; rfl

local instance ext_additive (X : Ab) (j : ℕ) : (extFunctorObj X j).Additive where
  map_add {A B f g} := by
    apply AddCommGrp.hom_ext
    apply AddMonoidHom.ext
    intro x
    change Ext.comp x (Ext.mk₀ (f+g)) (add_zero j) =
      Ext.comp x (Ext.mk₀ f) (add_zero j) + Ext.comp x (Ext.mk₀ g) (add_zero j)
    rw [Ext.mk₀_add,Ext.comp_add]

instance coeff_additive (X : Scheme.{0}) (j : ℕ) :
    ((cohomology j).obj (op X)).Additive := by
  change (constantSheaf site AddCommGrp.{1} ⋙ extFunctorObj (represented.obj X) j).Additive
  unfold constantSheaf
  infer_instance

abbrev finite (X : Scheme.{0}) (j n : ℕ) :=
  ((cohomology j).obj (op X)).obj (coefficients n)

end TateToHodge.Etale
