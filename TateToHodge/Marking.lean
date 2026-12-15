import TateToHodge.Dyadic
import TateToHodge.Bands

/-! # From the marking cover and return estimate to admissible measurements
The fine-sheet return in (A1) concerns the absolute, not the relative,
mass. The number of sheets is estimated from the action on the finite
lattice. Tests are simultaneous over all prescribed rows.
-/
namespace TateToHodge.Marking
open Real Filter Dyadic Bands

noncomputable def depth (ε K : ℝ) : ℕ := ⌊ε * log K / log 2⌋₊

theorem cost (K ε : ℝ) (r : ℕ) (hk : 1 ≤ K) (he : 0 < ε) :
    (2:ℝ)^(depth ε K*r^2) ≤ K^(ε*(r:ℝ)^2) := by
  have hp : 0 < K := by linarith
  have ht : 0 < log 2 := log_pos (by norm_num)
  have h := Nat.floor_le (show 0 ≤ ε * log K / log 2 from
    div_nonneg (mul_nonneg he.le (log_nonneg hk)) ht.le)
  have hm : (depth ε K : ℝ) * log 2 ≤ ε * log K := (le_div_iff₀ ht).mp h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_rpow hp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (r:ℝ))]

structure Return (K ε α₀ : ℝ) (r : ℕ) where
  Cover : Type
  [finite : Fintype Cover]
  lifts : Cover → Fin r → Fin r → ZMod (2 ^ depth ε K)
  faithful : Function.Injective lifts
  degree : ℕ
  packet : Cover → Finset (Fin degree)
  distance : Fin degree → ℝ
  nonneg : ∀ σ, 0 ≤ distance σ
  height : ℝ
  δ : ℝ
  mass : ∀ m, δ ≤ ((packet m).card : ℝ) / degree
  positive : 0 < δ
  bound : (1 + height + log K) / δ ≤ (Fintype.card Cover : ℝ)*K^α₀

/-- Positive absolute mass implies at least one embedding at each lift. -/
theorem Return.populated {K ε α₀ : ℝ} {r : ℕ} (m : Return K ε α₀ r)
    (l : m.Cover) : (m.packet l).Nonempty := by
  have hp := m.positive.trans_le (m.mass l)
  by_contra hn
  simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hp

/-- Heights in (5.4) can be tested against each prescribed packet. -/
theorem admissible {K ε α₀ α : ℝ} {r : ℕ}
    (m : Return K ε α₀ r) (hk : 1 ≤ K) (he : 0 < ε)
    (gap : α₀ + ε*(r:ℝ)^2 < α) :
    1 + m.height + log K ≤ m.δ * K^α := by
  letI := m.finite
  refine PacketRates.marking _ _ _ _ _ _ _ _ hk m.positive m.bound ?_ gap
  apply le_trans _ (cost K ε r hk he)
  exact_mod_cast cover r _ m.lifts m.faithful

structure Schedule (q n : ℕ) where
  K : ℕ → ℝ
  tends : Tendsto K atTop atTop
  large : ∀ s, 1 ≤ K s
  r : ℕ
  α₀ : ℝ
  pos : 0 < α₀
  lt : α₀ < 1
  ε : ℝ
  eps : 0 < ε
  budget : α₀ + ε*(r:ℝ)^2 < 1
  points : ∀ s, Return (K s) ε α₀ r
  divisors : ℕ → Fin q → ℕ
  index : Subpower K (fun s => 2^(∑ i, divisors s i))
  digits : Fin n → ℕ → ℕ
  bounded : ∀ j s, digits j s ≤ depth ε (K s)

variable {q n : ℕ}

def Ready (t : Schedule q n) : Prop :=
  ∃ α lo hi : ℝ, 0 < α ∧ α < 1 ∧ max (7/10) ((1+α)/2) < lo ∧ lo < hi ∧ hi < 1 ∧
    ∀ s, 1 + (t.points s).height + log (t.K s) ≤ (t.points s).δ * t.K s ^ α

theorem ready (t : Schedule q n) : Ready t := by
  let a := t.α₀ + t.ε*(t.r:ℝ)^2
  have ha : 0 < a := add_pos_of_pos_of_nonneg t.pos (mul_nonneg t.eps.le (sq_nonneg _))
  obtain ⟨ε,α,l,h,_,hg,hl,hu,hlo,hm,hhi⟩ := PacketRates.exponents a 0 ha t.budget
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hg
  exact ⟨α,l,h,hl,hu,hlo,hm,hhi,fun s => admissible _ (t.large s) t.eps hg⟩

theorem small (t : Schedule q n) (j : Fin n) :
    Subpower t.K (fun s => Fintype.card (Joint (t.divisors s) (t.digits j s))) :=
  subpower_joint (fun s => lt_of_lt_of_le zero_lt_one (t.large s)) _ t.index _

end TateToHodge.Marking
