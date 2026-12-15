import TateToHodge.PacketRates

/-! # Fine-sheet error and the two stability thresholds
The decay input is uniform on the whole sheet. The chart constant may
depend on a fixed spread, and the generic exponent may vary with scale.
-/
namespace TateToHodge.FineSheet
open Real Filter Topology

def Fast (K err : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun i => err i / exp (-c * K i)) atTop (𝓝 0)

variable {K err : ℕ → ℝ}

theorem Fast.scaled (h : Fast K err) (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in atTop, C * err i ≤ exp (-c * K i) := by
  have ht : Tendsto (fun i => C * (err i / exp (-c * K i))) atTop (𝓝 0) := by
    simpa using (h c hc).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with i hi
  rw [← mul_div_assoc,div_lt_one (exp_pos _)] at hi
  exact hi.le

theorem Fast.tendsto (h : Fast K err) (hk : Tendsto K atTop atTop) :
    Tendsto err atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hk)
  have hl := (h 1 zero_lt_one).mul ht
  simp only [Function.comp_def,neg_one_mul,zero_mul] at hl
  exact hl.congr' (Eventually.of_forall fun i => div_mul_cancel₀ (err i) (exp_pos (-K i)).ne')

def Close (K β F G : ℕ → ℝ) (C₀ ε : ℝ) : Prop :=
  ∀ᶠ i in atTop, F i ≤ exp (-C₀ * K i) ∧ G i ≤ exp (-ε * K i ^ β i)

theorem Fast.close (h : Fast K err) (hk : Tendsto K atTop atTop)
    {β F G : ℕ → ℝ} (hb : ∀ᶠ i in atTop, β i ≤ 1)
    {C : ℝ} (bound : ∀ᶠ i in atTop, F i ≤ C * err i ∧ G i ≤ C * err i)
    {C₀ ε : ℝ} (hc : 0 < C₀) (he : 0 < ε) : Close K β F G C₀ ε := by
  filter_upwards [hk.eventually (eventually_ge_atTop 1),hb,bound,
    h.scaled C C₀ hc,h.scaled C ε he] with i hi hβ hfg hf hg
  refine ⟨hfg.1.trans hf,hfg.2.trans (hg.trans (exp_le_exp.mpr ?_))⟩
  have hpow := rpow_le_rpow_of_exponent_le hi hβ
  rw [rpow_one] at hpow
  exact mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr he.le)

theorem Fast.restrict (h : Fast K err) {s : ℕ → ℕ} (hs : StrictMono s) :
    Fast (K ∘ s) (err ∘ s) := fun c hc => (h c hc).comp hs.tendsto_atTop

end TateToHodge.FineSheet
