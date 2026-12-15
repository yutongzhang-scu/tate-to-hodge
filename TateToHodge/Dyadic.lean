import TateToHodge.PacketRates
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Binary marking covers and joint kernels in Smith coordinates -/

namespace TateToHodge.Dyadic
open Finset Filter Real

abbrev RowKernel (a j : ℕ) := {x : ZMod (2^j) // 2^a * x = 0}

/-- The diagonal entry 2^a kills precisely the multiples of 2^(j-a). -/
theorem killed_iff (a j : ℕ) (x : ZMod (2^j)) :
    (2 : ZMod (2^j))^a * x = 0 ↔ 2^(j-a) ∣ x.val := by
  have h : (2 : ZMod (2^j))^a * x = 0 ↔ 2^j ∣ 2^a * x.val := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
    simp
  rw [h]
  rcases le_total a j with ha | ha
  · conv_lhs => lhs; rw [show j = a+(j-a) by omega, pow_add]
    exact mul_dvd_mul_iff_left (by positivity : (2:ℕ)^a ≠ 0)
  · have hd : (2:ℕ)^j ∣ 2^a := pow_dvd_pow _ ha
    simp [Nat.sub_eq_zero_of_le ha, dvd_mul_of_dvd_left hd x.val]

theorem split (a j : ℕ) : (2:ℕ)^(j-a) * 2^min j a = 2^j := by
  rw [← pow_add,show j-a+min j a = j by omega]

def encode (a j : ℕ) (x : RowKernel a j) : Fin (2^min j a) :=
  ⟨x.val.val / 2^(j-a), by
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,split]
    exact x.val.val_lt⟩

def decode (a j : ℕ) (x : Fin (2^min j a)) : RowKernel a j :=
  ⟨↑(2^(j-a) * x.val : ℕ), by
    have h := Nat.mul_lt_mul_of_pos_left x.isLt (by positivity : 0 < (2:ℕ)^(j-a))
    rw [split] at h
    rw [killed_iff,ZMod.val_natCast,Nat.mod_eq_of_lt h]
    exact dvd_mul_right _ _⟩

def kernelEquiv (a j : ℕ) : RowKernel a j ≃ Fin (2^min j a) where
  toFun := encode a j
  invFun := decode a j
  left_inv x := by
    apply Subtype.ext
    change ((↑(2^(j-a)*(x.val.val / 2^(j-a)) : ℕ) : ZMod (2^j))) = x.val
    rw [Nat.mul_div_cancel' ((killed_iff a j _).mp x.property),ZMod.natCast_zmod_val]
  right_inv x := by
    have h := Nat.mul_lt_mul_of_pos_left x.isLt (by positivity : 0 < (2:ℕ)^(j-a))
    rw [split] at h
    apply Fin.ext
    simp only [encode,decode,ZMod.val_natCast,Nat.mod_eq_of_lt h]
    rw [Nat.mul_div_cancel_left _ (by positivity)]

abbrev Joint {q : ℕ} (a : Fin q → ℕ) (j : ℕ) :=
  Fin 2 → (i : Fin q) → RowKernel (a i) j

theorem card_joint {q : ℕ} (a : Fin q → ℕ) (j : ℕ) :
    Fintype.card (Joint a j) = (2:ℕ)^(2 * ∑ i, min j (a i)) := by
  have h (i : Fin q) : Fintype.card (RowKernel (a i) j) = 2^min j (a i) :=
    (Fintype.card_congr (kernelEquiv _ _)).trans (Fintype.card_fin _)
  unfold Joint
  rw [Fintype.card_fun, Fintype.card_pi, Fintype.card_fin]
  simp_rw [h]
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm]

theorem cover {T : Type*} [Fintype T] (r m : ℕ)
    (marking : T → Fin r → Fin r → ZMod (2^m)) (inj : Function.Injective marking) :
    Fintype.card T ≤ (2:ℕ)^(m*r^2) := by
  apply (Fintype.card_le_of_injective marking inj).trans_eq
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul,← pow_mul]
  ring_nf

def Subpower (K : ℕ → ℝ) (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (f n : ℝ) ≤ K n ^ ε

theorem subpower_joint {q : ℕ} {K : ℕ → ℝ} (hK : ∀ n, 0 < K n)
    (a : ℕ → Fin q → ℕ) (low : Subpower K (fun n => 2^(∑ i, a n i))) (j : ℕ → ℕ) :
    Subpower K (fun n => Fintype.card (Joint (a n) (j n))) := by
  intro ε hε
  filter_upwards [low (ε/2) (half_pos hε)] with n hn
  rw [card_joint]
  have h : (2:ℕ)^(2 * ∑ i, min (j n) (a n i)) ≤ (2^(∑ i, a n i) : ℕ)^2 := by
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
      (sum_le_sum fun _ _ => min_le_right _ _))
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2).trans_eq (by
    rw [sq, ← rpow_add (hK n),add_halves])

end TateToHodge.Dyadic
