import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # The inverse limit of finite coefficient groups

An additive functor of coefficients gives a tower at the powers of 2.
At each level the action of a 2-adic integer is induced by multiplication
by its residue. Naturality gives linear maps on the inverse limits.
-/
noncomputable section
namespace TateToHodge.Etale
open CategoryTheory

abbrev coefficients (n : ℕ) := AddCommGrp.of (ULift.{1} (ZMod (2^n)))

def reduce (n : ℕ) : coefficients (n+1) ⟶ coefficients n :=
  AddCommGrp.ofHom
    { toFun := fun x => ULift.up (ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2^n)) x.down)
      map_zero' := by apply ULift.ext; exact map_zero (ZMod.castHom _ _)
      map_add' := fun x y => by apply ULift.ext; exact map_add (ZMod.castHom _ _) _ _ }

def mult (n : ℕ) (a : ℤ_[2]) : coefficients n ⟶ coefficients n :=
  AddCommGrp.ofHom
    { toFun := fun x => ULift.up (PadicInt.toZModPow n a * x.down)
      map_zero' := by apply ULift.ext; exact mul_zero _
      map_add' := fun _ _ => by apply ULift.ext; exact mul_add _ _ _ }

theorem mult_one (n : ℕ) : mult n 1 = 𝟙 (coefficients n) := by
  apply AddCommGrp.hom_ext
  apply AddMonoidHom.ext
  intro x
  exact congrArg ULift.up (by rw [map_one,one_mul] :
    PadicInt.toZModPow n (1 : ℤ_[2]) * x.down = x.down)

theorem mult_zero (n : ℕ) : mult n 0 = 0 := by
  apply AddCommGrp.hom_ext
  apply AddMonoidHom.ext
  intro x
  change ULift.up.{1} (PadicInt.toZModPow n (0 : ℤ_[2]) * x.down) = ULift.up 0
  rw [map_zero,zero_mul]

theorem mult_mul (n : ℕ) (a b : ℤ_[2]) : mult n (a*b) = mult n b ≫ mult n a := by
  apply AddCommGrp.hom_ext
  apply AddMonoidHom.ext
  intro x
  change ULift.up.{1} (PadicInt.toZModPow n (a*b) * x.down) =
    ULift.up (PadicInt.toZModPow n a * (PadicInt.toZModPow n b * x.down))
  rw [map_mul,mul_assoc]

theorem mult_add (n : ℕ) (a b : ℤ_[2]) : mult n (a+b) = mult n a + mult n b := by
  apply AddCommGrp.hom_ext
  apply AddMonoidHom.ext
  intro x
  change ULift.up.{1} (PadicInt.toZModPow n (a+b) * x.down) =
    ULift.up (PadicInt.toZModPow n a * x.down + PadicInt.toZModPow n b * x.down)
  rw [map_add,add_mul]

theorem mult_reduce (n : ℕ) (a : ℤ_[2]) : mult (n+1) a ≫ reduce n = reduce n ≫ mult n a := by
  apply AddCommGrp.hom_ext
  apply AddMonoidHom.ext
  intro x
  let r := ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2^n))
  change ULift.up.{1} (r (PadicInt.toZModPow (n+1) a * x.down)) =
    ULift.up (PadicInt.toZModPow n a * r x.down)
  rw [map_mul,show r (PadicInt.toZModPow (n+1) a) = PadicInt.toZModPow n a from
    PadicInt.cast_toZModPow n (n+1) n.le_succ a]

abbrev CoeffFunctor := AddCommGrp.{1} ⥤ AddCommGrp.{2}
variable (F : CoeffFunctor)

def Level (F : CoeffFunctor) (n : ℕ) := ↥(F.obj (coefficients n))

instance (n : ℕ) : AddCommGroup (Level F n) := inferInstanceAs (AddCommGroup (F.obj (coefficients n)))

variable [F.Additive]

instance (n : ℕ) : Module ℤ_[2] (Level F n) where
  smul a x := F.map (mult n a) x
  one_smul x := by change F.map (mult n 1) x = x; rw [mult_one,F.map_id]; rfl
  mul_smul a b x := by change F.map (mult n (a*b)) x = _; rw [mult_mul,F.map_comp]; rfl
  smul_zero a := map_zero (F.map (mult n a)).hom
  smul_add a x y := map_add (F.map (mult n a)).hom x y
  zero_smul x := by change F.map (mult n 0) x = _; rw [mult_zero,F.map_zero]; rfl
  add_smul a b x := by change F.map (mult n (a+b)) x = _; rw [mult_add,F.map_add]; rfl

def transition (n : ℕ) : Level F (n+1) →ₗ[ℤ_[2]] Level F n where
  toFun := F.map (reduce n)
  map_add' := map_add (F.map (reduce n)).hom
  map_smul' a x := by
    exact DFunLike.congr_fun (congrArg AddCommGrp.Hom.hom
      (show F.map (mult (n+1) a) ≫ F.map (reduce n) = F.map (reduce n) ≫ F.map (mult n a)
        by rw [← F.map_comp,← F.map_comp,mult_reduce])) x

def integral : Submodule ℤ_[2] (∀ n, Level F n) where
  carrier := {x | ∀ n, transition F n (x (n+1)) = x n}
  zero_mem' n := map_zero _
  add_mem' hx hy n := by simp only [Pi.add_apply,map_add,hx n,hy n]
  smul_mem' a _ hx n := by simp only [Pi.smul_apply,map_smul,hx n]

variable {F} {G J : CoeffFunctor} [G.Additive] [J.Additive]

def mapLevel (u : F ⟶ G) (n : ℕ) : Level F n →ₗ[ℤ_[2]] Level G n where
  toFun := u.app (coefficients n)
  map_add' := map_add (u.app (coefficients n)).hom
  map_smul' a x := DFunLike.congr_fun (congrArg AddCommGrp.Hom.hom (u.naturality (mult n a))) x

def mapIntegral (u : F ⟶ G) : integral F →ₗ[ℤ_[2]] integral G where
  toFun x := ⟨fun n => mapLevel u n (x.val n), fun n => by
    change transition G n (mapLevel u (n+1) (x.val (n+1))) = mapLevel u n (x.val n)
    rw [← x.property n]
    exact DFunLike.congr_fun (congrArg AddCommGrp.Hom.hom (u.naturality (reduce n)).symm)
      (x.val (n+1))⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (mapLevel u n) _ _)
  map_smul' a x := Subtype.ext (funext fun n => map_smul (mapLevel u n) _ _)

theorem mapIntegral_id (x : integral F) : mapIntegral (𝟙 F) x = x := rfl

theorem mapIntegral_comp (u : F ⟶ G) (v : G ⟶ J) (x : integral F) :
    mapIntegral (u ≫ v) x = mapIntegral v (mapIntegral u x) := rfl

end TateToHodge.Etale
