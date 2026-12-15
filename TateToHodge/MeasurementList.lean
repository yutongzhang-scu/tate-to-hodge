import TateToHodge.WireKernel

/-! # Finite measurement lists and bounded band endpoints

Every instruction in the list is a quotient on the full band, the
residue on a chosen subband, and an additive row on that subband.
Its domain, the digit limits and the two-copy action are checked here.
-/
noncomputable section
namespace TateToHodge.WireComparison.Plan
open Module Filter Topology WireRows Marking Real
variable {G : Type*} [Group G] {H : ℕ → Subgroup G} {n q r : ℕ}
    (p : Plan H q n) (R : ℝ)

def position (s j : ℕ) := -R + j * Real.log 2 / Real.log (p.t.K s)
def right (s : ℕ) := p.position R s (p.width s)
def cut (s i : ℕ) := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), p.t.digits j s

theorem cut_step (s : ℕ) (j : Fin n) :
    p.cut s (j.val+1) = p.cut s j.val + p.t.digits j s := by
  have he : Finset.univ.filter (fun i : Fin n => i.val < j.val+1) =
      insert j (Finset.univ.filter fun i => i.val < j.val) := by
    ext i
    simp [Fin.ext_iff]
    omega
  rw [cut,he,Finset.sum_insert (by simp),add_comm]
  rfl

theorem cut_le (s j : ℕ) : p.cut s j ≤ p.width s :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem edges (s : ℕ) : p.cut s 0 = 0 ∧ p.cut s n = p.width s := by
  simp [cut,width,Fin.isLt]

theorem last (hR : 0 < R) (h : ∀ i, p.width i = depth (2*R) (p.t.K i)) :
    ∀ᶠ s in atTop, p.right R s ≤ R ∧ R - p.right R s ≤ log 2 / log (p.t.K s) := by
  filter_upwards [p.t.tends.eventually (eventually_gt_atTop 1)] with s hs
  have hk := Real.log_pos hs
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have lo := (le_div_iff₀ h2).mp
    (Nat.floor_le (show 0 ≤ 2*R * log (p.t.K s) / log 2 by positivity))
  have hi := (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one (2*R * log (p.t.K s) / log 2))
  change ((depth (2*R) (p.t.K s):ℝ) * log 2) ≤ _ at lo
  change _ < ((depth (2*R) (p.t.K s):ℝ) + 1) * log 2 at hi
  rw [right,position,h]
  constructor
  · have t := (div_le_iff₀ hk).mpr lo
    linarith
  · have t := (lt_div_iff₀ hk).mpr hi
    rw [add_mul,one_mul,add_div] at t
    linarith

theorem limit (hR : 0 < R) (h : ∀ i, p.width i = depth (2*R) (p.t.K i)) :
    Tendsto (p.right R) atTop (𝓝 R) := by
  have hg : Tendsto (fun s => log 2 / log (p.t.K s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp p.t.tends)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [p.last R hR h,hg.eventually (gt_mem_nhds he)] with s hs he'
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
  exact hs.2.trans_lt he'

theorem bounded (hR : 0 < R) (h : ∀ i, p.width i = depth (2*R) (p.t.K i)) :
    ∀ᶠ s in atTop, ∀ j, p.position R s (p.cut s j) ∈ Set.Icc (-R) R := by
  filter_upwards [p.last R hR h] with s hs j
  have hk := Real.log_nonneg (p.t.large s)
  have h2 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  constructor
  · unfold position; exact le_add_of_nonneg_right (by positivity)
  · exact le_trans (add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.cut_le s j)) h2) hk) (-R)) hs.1

/-- Finite list of arbitrary additive rows. The tag type and band count
are independent of the scale. -/
structure Batch where
  Tag : Type
  [finite : Fintype Tag]
  band : Tag → Fin n
  read : ∀ a, p.Instruction (band a)
  additive : ∀ a s x y, read a s (x+y) = read a s x + read a s y

attribute [instance] Batch.finite

def prescribed : p.Batch where
  Tag := Fin q × Fin n
  band := Prod.snd
  read z := p.initial z.1 z.2
  additive z s x y := by simp only [initial,Action.row,Action.additive,map_add]

theorem length : Fintype.card p.prescribed.Tag = q*n := by
  change Fintype.card (Fin q × Fin n) = _
  simp

variable {p}
def copies {V W : Type} (f : V → W) (x : Fin 2 → V) : Fin 2 → W := f ∘ x

structure Legal (p : Plan H q n) (u : p.QuotientMaps r) (R₀ R : ℝ) : Prop where
  limit : Tendsto (p.right R) atTop (𝓝 R)
  covers : ∀ᶠ s in atTop, Set.Icc (-R₀) R₀ ⊆ Set.Icc (-R) (p.right R s)
  endpoints : ∀ᶠ s in atTop, ∀ j, p.position R s (p.cut s j) ∈ Set.Icc (-R) R
  total : ∀ s, p.cut s 0 = 0 ∧ p.cut s n = p.width s
  subbands : ∀ s (j : Fin n), p.cut s (j.val+1) = p.cut s j.val + p.t.digits j s ∧
    p.t.digits j s ≤ depth p.t.ε (p.t.K s)
  onto : ∀ s, Function.Surjective (copies (u.projection s))
  stable : ∀ s (g : H s) x,
    copies (u.projection s) (copies ((u.level s (p.width s)).rep g) x) =
      copies ((p.action s (p.width s)).rho g) (copies (u.projection s) x)

theorem legal (u : p.QuotientMaps r) {R₀ : ℝ} (hR : 0 < R) (hr : R₀ < R)
    (h : ∀ i, p.width i = depth (2*R) (p.t.K i)) : p.Legal u R₀ R := by
  refine ⟨p.limit R hR h,?_,p.bounded R hR h,p.edges,
    fun s j => ⟨p.cut_step s j,p.t.bounded j s⟩,?_,?_⟩
  · filter_upwards [(p.limit R hR h).eventually (lt_mem_nhds hr)] with s hs
    exact Set.Icc_subset_Icc (neg_le_neg hr.le) (le_of_lt hs)
  · intro s y
    choose x hx using fun i => (u.level s (p.width s)).onto _ le_rfl (y i)
    exact ⟨x,funext hx⟩
  · intro s g x
    exact funext fun i => (u.level s (p.width s)).equivariant _ le_rfl g (x i)

end TateToHodge.WireComparison.Plan
