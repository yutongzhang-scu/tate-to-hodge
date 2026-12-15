import TateToHodge.OrbitBasis

/-! # Rows on a marked finite quotient

The maps in Smith coordinates and the instruction at the corresponding
lift are kept separate. Both copies of the wire use the very same map.
-/

namespace TateToHodge.WireRows
open Dyadic Filter Module

abbrev Wire (q j : ℕ) := Fin q → ZMod (2^j)

variable {q j : ℕ} {H : Type*} [Group H]

/-- The Smith theorem supplies separate changes of bases on the input and
the output of the column of row maps. -/
structure Smith (a : Fin q → ℕ) (rows : Wire q j → Wire q j) where
  input : Equiv.Perm (Wire q j)
  output : Equiv.Perm (Wire q j)
  zero : output 0 = 0
  diagonal : ∀ x i, output (rows x) i = 2^(a i) * input x i

def Null (rows : Wire q j → Wire q j) :=
  {x : Fin 2 → Wire q j // ∀ c, rows (x c) = 0}

namespace Smith
variable {a : Fin q → ℕ} {rows : Wire q j → Wire q j} (d : Smith a rows)

theorem kills (x : Wire q j) : rows x = 0 ↔ ∀ i, 2^(a i) * d.input x i = 0 := by
  rw [← d.output.injective.eq_iff, d.zero, funext_iff]
  simp only [d.diagonal,Pi.zero_apply]

def equiv : Null rows ≃ Joint a j where
  toFun x c i := ⟨d.input (x.val c) i, (d.kills _).mp (x.property c) i⟩
  invFun z := ⟨fun c => d.input.symm (fun i => (z c i).val), by
    intro c
    rw [d.kills,d.input.apply_symm_apply]
    exact fun i => (z c i).property⟩
  left_inv x := Subtype.ext (funext (fun c => d.input.symm_apply_apply (x.val c)))
  right_inv z := by
    funext c i
    apply Subtype.ext
    exact congrFun (d.input.apply_symm_apply (fun i => (z c i).val)) i

include d in
theorem count : Nat.card (Null rows) = Fintype.card (Joint a j) :=
  (Nat.card_congr d.equiv).trans Nat.card_eq_fintype_card

end Smith

/-- Finite transport is evaluated at the specific translate chosen by
Nakayama. The row acts in the contragredient convention of Section 3. -/
structure Action (H : Type*) [Group H] (q j : ℕ) where
  rho : H →* Equiv.Perm (Wire q j)
  additive : ∀ g x y, rho g (x+y) = rho g x + rho g y
  e : Wire q j →+ ZMod (2^j)

namespace Action
variable (w : Action H q j)

def row (g : H) (x : Wire q j) : ZMod (2^j) := w.e (w.rho g x)

def column (g : Fin q → H) (x : Wire q j) : Wire q j := fun i => w.row (g i) x

def transported (f : Wire q j → ZMod (2^j)) (g : H) : Wire q j → ZMod (2^j) :=
  f ∘ (w.rho g).symm

theorem transport (g : H) : w.transported (w.row g) g = w.e := by
  funext x
  exact congrArg w.e ((w.rho g).apply_symm_apply x)

end Action

/-- Split a symmetric band into a fixed number of pieces of equal width.
Rounding each cut from an integer multiple of the common width changes
each endpoint by o(1) in macroscopic coordinates. -/
noncomputable def width (R : ℝ) (n : ℕ) (K : ℝ) : ℕ := Marking.depth (R / (n:ℝ)) K

theorem subdivision (R ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ K : ℝ, 1 ≤ K → width R n K ≤ Marking.depth ε K := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (R/ε))
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hn
  have he : R/(n:ℝ) ≤ ε :=
    (div_le_iff₀ h₀).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp h₁).le)
  refine ⟨n,by exact_mod_cast h₀,?_⟩
  intro K hK
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Real.log_nonneg hK)) (Real.log_nonneg (by norm_num)))

theorem partition_digits (n m D : ℕ) (h : D ≤ n*m) :
    ∃ w : Fin n → ℕ, (∀ j, w j ≤ m) ∧ ∑ j, w j = D := by
  induction n generalizing D with
  | zero =>
    simp at h
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp [h]⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨w,hw,hs⟩ := ih (D-m) (by omega)
    refine ⟨Fin.cons (min D m) w,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simp
      | succ j => simpa using hw j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,hs]
      omega

theorem exact_subdivision (R ε : ℝ) (hr : 0 < R) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ K : ℝ in atTop,
      ∃ w : Fin n → ℕ, (∀ j, w j ≤ Marking.depth ε K) ∧ ∑ j, w j = Marking.depth R K := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*R/ε)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hg := (div_lt_iff₀ he).mp hn
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨n,by exact_mod_cast hn',?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*Real.log 2/ε)),
    eventually_ge_atTop (1:ℝ)] with K hk hk'
  apply partition_digits
  have hl := Real.log_nonneg hk'
  have h₁ := Nat.floor_le (show 0 ≤ R * Real.log K / Real.log 2 by positivity)
  have h₂ := Nat.lt_floor_add_one (ε * Real.log K / Real.log 2)
  have h₃ : 2 ≤ ε * Real.log K / Real.log 2 :=
    (le_div_iff₀ ht).mpr (by rw [mul_comm ε]; exact (div_le_iff₀ he).mp hk)
  have h₄ : R * Real.log K / Real.log 2 ≤ (n:ℝ) * (ε * Real.log K / Real.log 2 / 2) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_right_comm]
    apply div_le_div_of_nonneg_right _ ht.le
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hg.le hl]
  unfold Marking.depth
  exact_mod_cast h₁.trans (h₄.trans (mul_le_mul_of_nonneg_left
    (show ε * Real.log K / Real.log 2 / 2 ≤ (⌊ε * Real.log K / Real.log 2⌋₊:ℝ) by linarith) hn'.le))

theorem restriction {K : ℕ → ℝ} {f : ℕ → ℕ} (h : Subpower K f)
    {s : ℕ → ℕ} (hs : StrictMono s) : Subpower (K ∘ s) (f ∘ s) :=
  fun ε hε => hs.tendsto_atTop.eventually (h ε hε)

end TateToHodge.WireRows
