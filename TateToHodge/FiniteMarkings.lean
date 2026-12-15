import TateToHodge.Saturation
import TateToHodge.MarkingCover

/-! # Finite markings from a single dyadic representation

Take the contragredient action on forms. Restricting a form to the
saturation of the orbit is surjective at the same depth by the
splitting over the PID. Lower the depth by reducing its values.
-/
noncomputable section
namespace TateToHodge.DyadicReduction
open Module WireRows Saturation
variable {L : Type} [AddCommGroup L] [Module ℤ_[2] L]
  {r q j m : ℕ} {H : Type*} [Group H]

def lower (h : j ≤ m) : ZMod (2^m) →ₗ[ℤ_[2]] ZMod (2^j) where
  toFun := ZMod.castHom (pow_dvd_pow 2 h) _
  map_add' := map_add _
  map_smul' c x := by
    change _ = c • _
    rw [scalar,scalar,map_mul,ZMod.castHom_apply,PadicInt.cast_toZModPow j m h]

theorem lower_onto (h : j ≤ m) : Function.Surjective (lower h) := by
  intro x
  refine ⟨x.val,?_⟩
  change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^j)) (x.val : ZMod (2^m)) = _
  rw [map_natCast,ZMod.natCast_zmod_val]

variable (b : Basis (Fin r) ℤ_[2] L) (ρ : H →* (L ≃ₗ[ℤ_[2]] L))

def act (m : ℕ) (g : H) : Wire r m →+ Wire r m where
  toFun x := (chart b m).symm ((chart b m x).comp (ρ g⁻¹).toLinearMap)
  map_zero' := by simp
  map_add' x y := by simp [LinearMap.add_comp]

theorem translate (g : H) (x : Wire r m) (v : L) :
    chart b m (act b ρ m g x) v = chart b m x (ρ g⁻¹ v) := by
  change chart b m ((chart b m).symm _) v = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem act_one (x : Wire r m) : act b ρ m 1 x = x := by
  apply (chart b m).injective
  ext v
  rw [translate,inv_one,map_one]
  rfl

theorem act_mul (g h : H) (x : Wire r m) :
    act b ρ m (g*h) x = act b ρ m g (act b ρ m h x) := by
  apply (chart b m).injective
  ext v
  rw [translate,translate,translate,mul_inv_rev,map_mul]
  rfl

def representation (m : ℕ) : H →* (Wire r m ≃ₗ[ZMod (2^m)] Wire r m) where
  toFun g := {
    (act b ρ m g).toZModLinearMap (2^m) with
    invFun := act b ρ m g⁻¹
    left_inv x := by
      change act b ρ m g⁻¹ (act b ρ m g x) = x
      rw [← act_mul,inv_mul_cancel,act_one]
    right_inv x := by
      change act b ρ m g (act b ρ m g⁻¹ x) = x
      rw [← act_mul,mul_inv_cancel,act_one] }
  map_one' := LinearEquiv.ext (act_one b ρ)
  map_mul' g h := LinearEquiv.ext (act_mul b ρ g h)

def action (e : L) (m : ℕ) : Action H r m where
  rho := {
    toFun g := (representation b ρ m g).toEquiv
    map_one' := Equiv.ext (act_one b ρ)
    map_mul' g h := Equiv.ext (act_mul b ρ g h) }
  additive g := map_add (act b ρ m g)
  e := {
    toFun x := chart b m x e
    map_zero' := by simp
    map_add' x y := by simp }

theorem row (e : L) (g : H) (x : Wire r m) :
    (action b ρ e m).row g x = chart b m x (ρ g⁻¹ e) :=
  translate b ρ g x e

variable (M : Submodule ℤ_[2] L) (c : Basis (Fin q) ℤ_[2] (sat M))

def project (h : j ≤ m) : Wire r m →+ Wire q j where
  toFun x := (chart c j).symm ((lower h).comp ((chart b m x).comp (sat M).subtype))
  map_zero' := by simp
  map_add' x y := by simp [LinearMap.add_comp,LinearMap.comp_add]

theorem evaluate (h : j ≤ m) (x : Wire r m) (v : sat M) :
    chart c j (project b M c h x) v = lower h (chart b m x v.val) := by
  change chart c j ((chart c j).symm _) v = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem project_onto (h : j ≤ m) : Function.Surjective (project b M c h) := by
  letI : Module.Finite ℤ_[2] L := Module.Finite.of_basis b
  intro y
  choose z hz using fun i => lower_onto h (y i)
  obtain ⟨s,hs⟩ := split M
  refine ⟨(chart b m).symm ((chart c m z).comp s),?_⟩
  apply (chart c j).injective
  apply c.ext
  intro i
  rw [evaluate,LinearEquiv.apply_symm_apply,LinearMap.comp_apply,hs,
    chart_basis,chart_basis,hz]

def eSat (e : L) : sat (moduleOf ρ e) := ⟨e,le _ (base ρ e)⟩

def level (e : L) (a : Basis (Fin q) ℤ_[2] (sat (moduleOf ρ e))) (m : ℕ) :
    Marking.Level (action a (Saturation.restrict ρ e) (eSat ρ e)) r m where
  rep := representation b ρ m
  project _ h := project b _ a h
  onto _ h := project_onto b _ a h
  equivariant j h g x := by
    apply (chart a j).injective
    ext v
    change chart a j (project b _ a h (act b ρ m g x)) v =
      chart a j (act a (Saturation.restrict ρ e) j g (project b _ a h x)) v
    rw [evaluate,translate,translate,evaluate]
    rfl

end TateToHodge.DyadicReduction
