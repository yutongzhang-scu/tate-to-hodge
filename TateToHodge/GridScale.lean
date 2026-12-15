import TateToHodge.Diagonal

/-! # One exponent sequence for simultaneous comparison

The interval is chosen before any measurements and is tied to the
height exponent. The sequence chosen by [Mon, Theorem 5.5] is common
to every grid for those measurements. The estimates below apply to any
such sequence, without using genericity of the limiting exponent.
-/
noncomputable section
namespace TateToHodge
open Real Filter Topology

structure Window where
  α : ℝ
  lo : ℝ
  hi : ℝ
  pos : 0 < α
  small : α < 1
  left : max (7/10) ((1+α)/2) < lo
  gap : lo < hi
  right : hi < 1

theorem Window.exists_of {α : ℝ} (hp : 0 < α) (hs : α < 1) : ∃ w : Window, w.α = α := by
  have h : max (7/10 : ℝ) ((1+α)/2) < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨lo,hl,hu⟩ := exists_between h
  obtain ⟨hi,hg,hr⟩ := exists_between hu
  exact ⟨⟨α,lo,hi,hp,hs,hl,hg,hr⟩,rfl⟩

structure GridScale (w : Window) where
  β : ℕ → ℝ
  between : ∀ n, β n ∈ Set.Icc w.lo w.hi
  star : ℝ
  inside : star ∈ Set.Ioo w.lo w.hi
  limit : Tendsto β atTop (𝓝 star)

namespace GridScale
variable {w : Window} (s : GridScale w)

theorem upper (i : ℕ) : s.β i ≤ 1 := (s.between i).2.trans w.right.le

theorem lower (i : ℕ) : (7 : ℝ)/10 ≤ s.β i :=
  ((le_max_left _ _).trans w.left.le).trans (s.between i).1

def t (K : ℕ → ℝ) (i : ℕ) := exp (-(K i ^ s.β i))

theorem positive (K : ℕ → ℝ) (i : ℕ) : 0 < s.t K i := exp_pos _

/-- Polynomial distortion of any fixed order, including arbitrary
constant and logarithmic losses, is absorbed by a single inverse power
of the fine scale. -/
theorem absorb {K : ℕ → ℝ} (hg : Tendsto K atTop atTop) (C m : ℝ) :
    ∀ᶠ n in atTop, K n ^ m * (C * log (K n)) ≤ (s.t K n)⁻¹ := by
  let a := |m| + 1
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [hg.eventually (eventually_ge_atTop 1),
    hg.eventually (PacketRates.growth 0 (|C|+1) 0 1 (by positivity) zero_lt_one),
    hg.eventually (PacketRates.growth 0 a 0 (7/10) ha (by norm_num))] with n h1 hc hb
  have hp : 0 < K n := zero_lt_one.trans_le h1
  simp only [rpow_zero, rpow_one, zero_add, mul_one] at hc hb
  have hl : C * log (K n) ≤ K n := (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (log_nonneg h1)).trans hc
  calc
    _ ≤ K n ^ m * K n := mul_le_mul_of_nonneg_left hl (rpow_nonneg hp.le _)
    _ = K n ^ (m + 1) := (rpow_add_one hp.ne' _).symm
    _ ≤ K n ^ a := rpow_le_rpow_of_exponent_le h1 (add_le_add_right (le_abs_self m) _)
    _ = exp (a * log (K n)) := by rw [rpow_def_of_pos hp,mul_comm]
    _ ≤ exp (K n ^ s.β n) := exp_le_exp.mpr
      (hb.trans (rpow_le_rpow_of_exponent_le h1 (s.lower n)))
    _ = (s.t K n)⁻¹ := by rw [t,exp_neg,inv_inv]

/-- Test a coefficient in every polynomially rescaled system of
coordinates. This includes a dyadic diagonal change and its inverse. -/
def Tempered (K : ℕ → ℝ) (x : ℕ → ℂ) : Prop :=
  ∀ m : ℝ, ∀ᶠ n in atTop, K n ^ m * ‖x n‖ ≤ (s.t K n)⁻¹

theorem of_log {K : ℕ → ℝ} (hg : Tendsto K atTop atTop) {x : ℕ → ℂ}
    (C : ℝ) (hc : ∀ᶠ n in atTop, ‖x n‖ ≤ C * log (K n)) : s.Tempered K x := by
  intro m
  filter_upwards [hg.eventually (eventually_ge_atTop 0),hc,s.absorb hg C m] with n hp h b
  exact (mul_le_mul_of_nonneg_left h (rpow_nonneg hp _)).trans b

theorem of_bounded {K : ℕ → ℝ} (hg : Tendsto K atTop atTop) {x : ℕ → ℂ}
    (C : ℝ) (hc : ∀ᶠ n in atTop, ‖x n‖ ≤ C) : s.Tempered K x := by
  apply s.of_log hg C
  filter_upwards [hc,(tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)] with n h k
  exact h.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h) k)

theorem change {K : ℕ → ℝ} {x d : ℕ → ℂ} (hx : s.Tempered K x)
    (m : ℝ) (hd : ∀ᶠ n in atTop, ‖d n‖ ≤ K n ^ m) :
    ∀ᶠ n in atTop, ‖d n * x n‖ ≤ (s.t K n)⁻¹ := by
  filter_upwards [hx m,hd] with n h k
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right k (norm_nonneg _)).trans h

end GridScale
end TateToHodge
