import TateToHodge.PacketRates

namespace TateToHodge.PacketRates
open Filter Topology Real

/-- A uniform polynomial margin absorbs a fixed chart constant and a logarithm. -/
theorem growth (C D b a : ℝ) (hd : 0 < D) (gap : b < a) :
    ∀ᶠ K : ℝ in atTop, D*(C+log K)*K^b ≤ K^a := by
  have hp : 0 < a-b := by linarith
  have hl := (isLittleO_log_rpow_atTop hp).bound (show 0 < 1/(2*D) by positivity)
  filter_upwards [hl, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (2*D*C))] with K h hk ht
  have hK : 0 < K := by linarith
  have hr := rpow_nonneg hK.le (a-b)
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hk), abs_of_nonneg hr] at h
  have h' : log K * (2*D) ≤ K^(a-b) := by
    rw [← le_div_iff₀ (by positivity : 0 < 2*D)]
    simpa [div_eq_mul_inv, mul_comm] using h
  have hb : D*(C+log K) ≤ K^(a-b) := by linarith
  exact (mul_le_mul_of_nonneg_right hb (rpow_nonneg hK.le b)).trans_eq
    (by rw [← rpow_add hK, sub_add_cancel])

/-- With K the rounded scale, K dominates M^l. -/
theorem rounded (l b a C D : ℝ) (hl : 0 < l) (hb : 0 ≤ b)
    (hd : 0 < D) (gap : b < l*a) :
    ∀ᶠ M : ℝ in atTop, let K := (⌈M^l⌉₊ : ℝ)
                       D*(C+log K)*M^b ≤ K^a := by
  have hlim : Tendsto (fun M : ℝ => (⌈M^l⌉₊ : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_ceil _) (tendsto_rpow_atTop hl)
  have hba : b/l < a := (div_lt_iff₀ hl).mpr (by linarith)
  filter_upwards [hlim.eventually (growth C D _ _ hd hba),
    eventually_gt_atTop (0 : ℝ), hlim.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hlim).eventually (eventually_ge_atTop (-C))] with M h hm hk hu
  let K := (⌈M^l⌉₊ : ℝ)
  change -C ≤ log K at hu
  have hr : M^b ≤ K^(b/l) := by
    have ht := rpow_le_rpow (rpow_nonneg hm.le l) (Nat.le_ceil (M^l)) (div_nonneg hb hl.le)
    rwa [← rpow_mul hm.le, mul_div_cancel₀ _ hl.ne'] at ht
  exact (mul_le_mul_of_nonneg_left hr (mul_nonneg hd.le (by linarith : 0 ≤ C+log K))).trans h

theorem choose_increasing {P : ℕ → ℕ → Prop}
    (large : ∀ j N, ∃ K > N, P j K) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ ∀ j, P j (K j) := by
  choose f h using large
  let K : ℕ → ℕ := Nat.rec (f 0 0) (fun j prev => f (j+1) prev)
  refine ⟨K, strictMono_nat_of_lt_succ (fun i => (h (i+1) (K i)).1), ?_⟩
  rintro (_|j)
  · exact (h 0 0).2
  · exact (h (j+1) (K j)).2

/-- A diagonal half-error bound is little-o of every fixed exponential. -/
theorem fast {M K err : ℕ → ℝ}
    (hk : Tendsto K atTop atTop) (hm : Tendsto (fun j => M j / K j) atTop atTop)
    (hn : ∀ j, 0 ≤ err j) (he : ∀ j, err j ≤ exp (-(M j)/2)) (c : ℝ) :
    Tendsto (fun j => err j / exp (-c * K j)) atTop (𝓝 0) := by
  have lim := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hk)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun j => div_nonneg (hn j) (exp_pos _).le) ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_ge_atTop (2*(c+1)))] with j h hj
  have h' := (le_div_iff₀ h).mp hj
  exact (div_le_div_of_nonneg_right (he j) (exp_pos _).le).trans (by
    rw [← exp_sub]
    exact exp_le_exp.mpr (by simp only [Function.comp_apply]; linarith))

theorem ratio (l : ℝ) (hl : 0 < l) (hu : l < 1) :
    Tendsto (fun M : ℝ => M / (⌈M^l⌉₊ : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < 1-l by linarith)).eventually
      (eventually_ge_atTop (2 * max b 0))] with M h hm
  have hp : 0 < M := by linarith
  have hr := one_le_rpow h hl.le
  have hc := Nat.le_ceil (M^l)
  have hc' := Nat.ceil_lt_add_one (show 0 ≤ M^l by positivity)
  apply (le_max_left b 0).trans
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < ⌈M^l⌉₊)]
  calc
    _ ≤ max b 0 * (2*M^l) := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    _ = 2 * max b 0 * M^l := by ring
    _ ≤ M^(1-l) * M^l := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = M := by rw [← rpow_add hp, sub_add_cancel, rpow_one]

end TateToHodge.PacketRates
