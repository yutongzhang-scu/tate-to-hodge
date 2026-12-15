import TateToHodge.AlgebraicForms
import TateToHodge.SmoothProjective
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Čech cochains of algebraic forms
The cosimplicial object is formed from all ordered tuples, allowing
repetitions. The coface differential is mathlib's alternating sum.
-/
noncomputable section
namespace TateToHodge.DeRham
open Geometry AlgebraicGeometry CategoryTheory AlgebraicTopology Opposite Simplicial

variable {X : Variety ℂ} (U : X.scheme.Opens)

def constants : ℂ →+* Γ(X.scheme,U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.π.appLE ⊤ U (by simp)).hom

abbrev RingAt (X : Variety ℂ) (U : X.scheme.Opens) := ↥Γ(X.scheme,U)
instance (X : Variety ℂ) (U : X.scheme.Opens) : Algebra ℂ (RingAt X U) :=
  (constants (X := X) U).toAlgebra

def restrict {U V : X.scheme.Opens} (h : V ≤ U) : RingAt X U →ₐ[ℂ] RingAt X V where
  __ := (X.scheme.presheaf.map (homOfLE h).op).hom
  commutes' c := by
    change (X.scheme.presheaf.map (homOfLE h).op) (constants (X := X) U c) = constants (X := X) V c
    unfold constants
    rw [← CommRingCat.comp_apply,Category.assoc,Scheme.Hom.appLE_map]

structure Cover (X : Variety ℂ) where
  count : ℕ
  chart : Fin count → X.scheme.Opens
  covers : ⨆ i, chart i = ⊤
  affine : ∀ (i : ℕ) (a : Fin (i+1) → Fin count), IsAffineOpen (⨅ k, chart (a k))

namespace Cover
variable (c : Cover X)

abbrev Tuple (i : ℕ) := Fin (i+1) → Fin c.count
def patch {i} (a : c.Tuple i) := ⨅ k, c.chart (a k)
abbrev C (i j : ℕ) := ∀ a : c.Tuple i, Form (RingAt X (c.patch a)) j

theorem smaller {i k : ℕ} (a : c.Tuple k) (f : Fin (i+1) → Fin (k+1)) :
    c.patch a ≤ c.patch (a ∘ f) := le_iInf fun b => iInf_le _ (f b)

def pull {i k : ℕ} (j : ℕ) (f : Fin (i+1) → Fin (k+1)) : c.C i j →ₗ[ℂ] c.C k j :=
  LinearMap.pi fun a => (res (restrict (X := X) (c.smaller a f)) j).comp (LinearMap.proj (a ∘ f))

theorem identity (i j : ℕ) (z : c.C i j) : c.pull j (id : Fin (i+1) → _) z = z := by
  funext a
  have h : restrict (X := X) (c.smaller a (id : Fin (i+1) → _)) =
      AlgHom.id ℂ (RingAt X (c.patch a)) := by
    apply AlgHom.ext
    intro v
    change (X.scheme.presheaf.map (𝟙 (op (c.patch a)))) v = v
    rw [X.scheme.presheaf.map_id]; rfl
  change res (restrict (X := X) (c.smaller a (id : Fin (i+1) → _))) j (z a) = z a
  rw [h]
  exact res_id (z a)

theorem composition {i k m : ℕ} (j : ℕ) (f : Fin (i+1) → Fin (k+1))
    (g : Fin (k+1) → Fin (m+1)) (z : c.C i j) :
    c.pull j g (c.pull j f z) = c.pull j (g ∘ f) z := by
  funext a
  let r := restrict (X := X) (c.smaller (a ∘ g) f)
  let s := restrict (X := X) (c.smaller a g)
  have h : s.comp r = restrict (X := X) (c.smaller a (g ∘ f)) := by
    apply AlgHom.ext
    intro v
    let u := (homOfLE (c.smaller (a ∘ g) f)).op
    let w := (homOfLE (c.smaller a g)).op
    change (X.scheme.presheaf.map u ≫ X.scheme.presheaf.map w) v =
      (X.scheme.presheaf.map (u ≫ w)) v
    rw [X.scheme.presheaf.map_comp]
  change res s j (res r j (z (a ∘ (g ∘ f)))) = res _ j (z (a ∘ (g ∘ f)))
  rw [res_comp,h]
  rfl

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

def sectionModule (i j : ℕ) : ModuleCat.{0} ℂ :=
  @ModuleCat.of ℂ _ (c.C i j) (inferInstanceAs (AddCommGroup (c.C i j)))
    (inferInstanceAs (Module ℂ (c.C i j)))

def arrow {i j k l : ℕ} (f : c.C i j →ₗ[ℂ] c.C k l) :
    c.sectionModule i j ⟶ c.sectionModule k l :=
  @ModuleCat.ofHom ℂ _ (c.C i j) (c.C k l)
    (inferInstanceAs (AddCommGroup (c.C i j))) (inferInstanceAs (Module ℂ (c.C i j)))
    (inferInstanceAs (AddCommGroup (c.C k l))) (inferInstanceAs (Module ℂ (c.C k l))) f

def nerve (j : ℕ) : CosimplicialObject (ModuleCat.{0} ℂ) where
  obj i := c.sectionModule i.len j
  map f := c.arrow (c.pull j f.toOrderHom)
  map_id i := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (c.identity i.len j)
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun z => (c.composition j f.toOrderHom g.toOrderHom z).symm)

def vertical (i j : ℕ) : c.C i j →ₗ[ℂ] c.C i (j+1) :=
  LinearMap.pi fun a => (d j).comp (LinearMap.proj a)

def horizontal (i j : ℕ) : c.C i j →ₗ[ℂ] c.C (i+1) j :=
  (AlternatingCofaceMapComplex.objD (c.nerve j) i).hom

def derivation (j : ℕ) : c.nerve j ⟶ c.nerve (j+1) where
  app i := c.arrow (c.vertical i.len j)
  naturality i k f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext a
    exact (natural (restrict (X := X) (c.smaller a f.toOrderHom)) (z _)).symm

theorem vertical_square (i j : ℕ) (z : c.C i j) :
    c.vertical i (j+1) (c.vertical i j z) = 0 :=
  funext fun a => square (z a)

theorem horizontal_square (i j : ℕ) (z : c.C i j) :
    c.horizontal (i+1) j (c.horizontal i j z) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (AlternatingCofaceMapComplex.d_squared (c.nerve j) i)) z

theorem commute (i j : ℕ) (z : c.C i j) :
    c.horizontal i (j+1) (c.vertical i j z) = c.vertical (i+1) j (c.horizontal i j z) := by
  have h := (AlternatingCofaceMapComplex.map (c.derivation j)).comm i (i+1)
  simp only [AlternatingCofaceMapComplex.obj,CochainComplex.of_d,AlternatingCofaceMapComplex.map, CochainComplex.ofHom_f] at h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z

end Cover
end TateToHodge.DeRham
