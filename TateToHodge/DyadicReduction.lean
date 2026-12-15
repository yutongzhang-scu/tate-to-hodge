import TateToHodge.WireRows
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Reduction of the dual of a saturated dyadic lattice

For a basis b of a lattice L, the wire at depth j is the space of
linear forms on L with values in ℤ/2^j expressed in b-coordinates.
This convention makes the column map restriction of forms. -/
noncomputable section
namespace TateToHodge.DyadicReduction
open Module Submodule WireRows

scoped instance modTwo (j : ℕ) : Module ℤ_[2] (ZMod (2^j)) :=
  Module.compHom _ (PadicInt.toZModPow (p := 2) j)

variable {r q j m : ℕ} {L : Type} [AddCommGroup L] [Module ℤ_[2] L]

theorem scalar (c : ℤ_[2]) (x : ZMod (2^j)) :
    c • x = PadicInt.toZModPow j c * x := rfl

def chart (b : Basis (Fin q) ℤ_[2] L) (j : ℕ) :
    Wire q j ≃ₗ[ℤ_[2]] (L →ₗ[ℤ_[2]] ZMod (2^j)) :=
  b.constr ℤ_[2]

@[simp] theorem chart_basis (b : Basis (Fin q) ℤ_[2] L) (x : Wire q j) (i : Fin q) :
    chart b j x (b i) = x i := b.constr_basis _ _ _

theorem read (b : Basis (Fin q) ℤ_[2] L) (x : L →ₗ[ℤ_[2]] ZMod (2^j)) (i : Fin q) :
    (chart b j).symm x i = x (b i) := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (chart_basis b ((chart b j).symm x) i).symm

theorem quotient_size (x : ℤ_[2]) (hx : x ≠ 0) :
    Nat.card (ℤ_[2] ⧸ Ideal.span {x}) = 2^x.valuation := by
  have e : Ideal.span {x} = RingHom.ker (PadicInt.toZModPow x.valuation (p := 2)) := by
    rw [PadicInt.ker_toZModPow,Nat.cast_ofNat]
    nth_rewrite 1 [PadicInt.unitCoeff_spec hx]
    exact Ideal.span_singleton_mul_left_unit (Units.isUnit _) _
  have hs : Function.Surjective (PadicInt.toZModPow x.valuation (p := 2)) := by
    intro y
    exact ⟨y.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  rw [e,Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]

variable (N : Submodule ℤ_[2] L) (b : Basis (Fin q) ℤ_[2] L)
  (h : finrank ℤ_[2] N = finrank ℤ_[2] L)

def exponents (h : finrank ℤ_[2] N = finrank ℤ_[2] L) (i : Fin q) :=
  (smithNormalFormCoeffs b h i).valuation

theorem index :
    2^(∑ i, exponents N b h i) = Nat.card (L ⧸ N) := by
  rw [Nat.card_congr (N.quotientEquivPiSpan b h).toEquiv,Nat.card_pi,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ =>
    (quotient_size _ (smithNormalFormCoeffs_ne_zero b h i)).symm

def column (a : Basis (Fin q) ℤ_[2] N) (x : Wire q j) : Wire q j :=
  fun i => chart b j x (a i).val

def unit (i : Fin q) (j : ℕ) : (ZMod (2^j))ˣ :=
  Units.map (PadicInt.toZModPow (p := 2) j).toMonoidHom
    (PadicInt.unitCoeff (smithNormalFormCoeffs_ne_zero b h i))

def diagonal (a : Basis (Fin q) ℤ_[2] N) (j : ℕ) :
    Smith (exponents N b h) (column N b (j := j) a) where
  input := ((chart b j).trans (chart (smithNormalFormTopBasis b h) j).symm).toEquiv.trans
    (Equiv.piCongrRight fun i => (unit N b h i j).mulLeft)
  output := ((chart a j).trans (chart (smithNormalFormBotBasis b h) j).symm).toEquiv
  zero := map_zero ((chart a j).trans (chart (smithNormalFormBotBasis b h) j).symm)
  diagonal x i := by
    change (chart (smithNormalFormBotBasis b h) j).symm (chart a j (column N b a x)) i =
      _ * ((unit N b h i j : ZMod (2^j)) *
        (chart (smithNormalFormTopBasis b h) j).symm (chart b j x) i)
    have he : chart a j (column N b a x) = (chart b j x).comp N.subtype := by
      apply a.ext
      intro k
      rw [chart_basis]
      rfl
    rw [he,read,read,LinearMap.comp_apply,Submodule.subtype_apply,
      smithNormalFormBotBasis_def,map_smul,scalar]
    let c := smithNormalFormCoeffs b h i
    have hc : PadicInt.toZModPow j c = (unit N b h i j : ZMod (2^j)) * 2^(exponents N b h i) := by
      have h' := congrArg (PadicInt.toZModPow j (p := 2))
        (PadicInt.unitCoeff_spec (smithNormalFormCoeffs_ne_zero b h i))
      rw [map_mul,map_pow,map_natCast,Nat.cast_ofNat] at h'
      exact h'
    rw [hc,mul_comm (unit N b h i j : ZMod (2^j)),mul_assoc]

end TateToHodge.DyadicReduction
