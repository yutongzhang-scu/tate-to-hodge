import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace TateToHodge.PacketRates
open Filter Topology Real

/-- The marking cover costs at most a power strictly below one. -/
theorem exponents (a r : ℝ) (ha : 0 < a) (hu : a < 1) :
    ∃ ε α lo hi : ℝ, 0 < ε ∧ a + ε * r^2 < α ∧ 0 < α ∧ α < 1 ∧
      max (7/10) ((1+α)/2) < lo ∧ lo < hi ∧ hi < 1 := by
  let α := (a+1)/2
  have h : a < α := by unfold α; linarith
  have hu' : α < 1 := by unfold α; linarith
  have ht : 0 < r^2+1 := by positivity
  let ε := (α-a)/(r^2+1)
  have he : 0 < ε := div_pos (by linarith) ht
  have he' : ε*(r^2+1) = α-a := div_mul_cancel₀ _ ht.ne'
  let b := max (7/10 : ℝ) ((1+α)/2)
  have hb : b < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨ε, α, (b+1)/2, (b+3)/4, he, ?_, ha.trans h, hu', ?_, ?_, ?_⟩
  · linarith
  · change b < _
    linarith
  · linarith
  · linarith

theorem diagonal_exponents (ξ₀ : ℝ) (hx : 0 < ξ₀) :
    ∃ ξ θ l α : ℝ, 0 < θ ∧ θ < ξ ∧ ξ < min ξ₀ (1/2) ∧
      1-θ < l ∧ l < 1 ∧ 0 < α ∧ α < 1 ∧ 1-θ < l * α := by
  let ξ := min ξ₀ (1/2) / 2
  have h : 0 < min ξ₀ (1/2) := lt_min hx (by norm_num)
  have hi : ξ < min ξ₀ (1/2) := by unfold ξ; linarith
  have hξ := hi.trans_le (min_le_right _ _)
  have hp : 0 < ξ := by unfold ξ; linarith
  refine ⟨ξ, ξ/2, 1-ξ/8, 1-ξ/8, ?_, ?_, hi, ?_, ?_, ?_, ?_, ?_⟩
  all_goals nlinarith [sq_nonneg ξ]

/-- A1 return cost after the loss from a finite marking cover. -/
theorem marking (K H δ D a ε r α : ℝ) (hK : 1 ≤ K) (hδ : 0 < δ)
    (ret : (1+H+log K)/δ ≤ D*K^a) (cover : D ≤ K^(ε*r^2))
    (gap : a + ε*r^2 < α) : 1+H+log K ≤ δ*K^α := by
  rw [mul_comm δ, ← div_le_iff₀ hδ]
  apply ret.trans
  have h : 0 < K := by linarith
  apply (mul_le_mul_of_nonneg_right cover (rpow_nonneg h.le a)).trans
  rw [← rpow_add h, add_comm]
  exact rpow_le_rpow_of_exponent_le hK gap.le

/-- 'D' absorbs the factor 4 times the cover and base degrees. -/
theorem height (K C D T ρ δ h w α : ℝ) (hk : 1 ≤ K) (hc : 0 ≤ C)
    (hD : 0 < D) (hw : 0 ≤ w) (hT : 0 ≤ T) (hr : 0 < ρ)
    (mass : ρ / D ≤ δ) (base : 1+w ≤ T*ρ) (lift : 1+h ≤ C*(1+w))
    (growth : D*(C+log K)*T ≤ K^α) :
    1+h+log K ≤ δ*K^α := by
  have hlog := log_nonneg hk
  have hK : 0 ≤ K := by linarith
  calc
    _ ≤ (C+log K)*(1+w) := by nlinarith [mul_nonneg hlog hw]
    _ ≤ (C+log K)*(T*ρ) := mul_le_mul_of_nonneg_left base (by positivity)
    _ = ρ/D * (D*(C+log K)*T) := by field_simp; ring
    _ ≤ _ := mul_le_mul mass growth (by positivity) (le_trans (by positivity) mass)

/-- Exclusion of the norm polynomial with degree bound 4D. -/
theorem exclude_norm (D A B C U V coeff sup : ℝ) (hd : 0 < D)
    (h₁ : 2*A+C ≤ 4*U) (h₂ : 4*V+A+C ≤ B)
    (hc : coeff ≤ 2*D*A+C*D) (hs : sup ≤ -D*B+D*A+C*D)
    (exclusion : coeff ≤ 4*D*U → ¬ sup ≤ -(4*D)*V) : False :=
  exclusion (by nlinarith [mul_le_mul_of_nonneg_left h₁ hd.le])
    (by nlinarith [mul_le_mul_of_nonneg_left h₂ hd.le])

theorem separated {X : Type*} [PseudoMetricSpace X] (x y z : X) (K err : ℝ)
    (near : dist y z ≤ err)
    (small : max err (1/log K) < dist x y / 2) :
    1/log K < dist x z ∧ dist x z ≤ dist x y + err := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp small
  constructor
  · linarith [dist_triangle x z y, dist_comm y z]
  · exact (dist_triangle x y z).trans (by linarith)

end TateToHodge.PacketRates
