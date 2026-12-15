import Mathlib.Data.Complex.Basic
import TateToHodge.Semilinear

/-! # Ranges, Tate twists and transversality of auxiliary flags

The connection is tested after contraction with each tangent direction.
Every such derivative sends the zero section to zero. In this form the
one-step check is valid on every open set and after any base change.
-/
noncomputable section
namespace TateToHodge.GenericFrame
variable {U : Type*} [AddCommGroup U] [Module ℂ U]

def step (P : Submodule ℂ U) (j : ℤ) : Submodule ℂ U :=
  if j ≤ 0 then ⊤ else if j = 1 then P else ⊥

theorem decreasing (P : Submodule ℂ U) : Antitone (step P) := by
  intro i j h
  unfold step
  split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega

/-- Griffiths transversality at a one-step filtration. The connection
is evaluated on sections. Only the derivative of the zero section is
needed at filtration levels at least two. -/
theorem transverse {S : Type*} (F : S → Submodule ℂ U)
    (nabla : (S → U) → S → U) (h0 : nabla 0 = 0) (j : ℤ)
    (s : S → U) (hs : ∀ z, s z ∈ step (F z) j) (x : S) :
    nabla s x ∈ step (F x) (j-1) := by
  by_cases h : j-1 ≤ 0
  · simp [step,h]
  have he : s = 0 := by
    funext z
    simpa [step,show ¬j ≤ 0 by omega,show j ≠ 1 by omega] using hs z
  rw [he,h0]
  exact Submodule.zero_mem _

def Range (F : ℤ → Submodule ℂ U) (l r : ℤ) :=
  Antitone F ∧ (∀ j ≤ l, F j = ⊤) ∧ (∀ j > r, F j = ⊥)

def Twist (F : ℤ → Submodule ℂ U) (N : ℕ) (j : ℤ) := F (j - N)

theorem twist {F : ℤ → Submodule ℂ U} {N : ℕ} (h : Range F (-(N:ℤ)) N) :
    Range (Twist F N) 0 (2*(N:ℤ)) := by
  exact ⟨fun _ _ h' => h.1 (by omega),
    fun _ hj => h.2.1 _ (by omega),fun _ hj => h.2.2 _ (by omega)⟩

theorem twist_indices {F : ℤ → Submodule ℂ U} {N : ℕ} (h : Range F (-(N:ℤ)) N)
    {j : ℤ} (hj : Twist F N j ≠ Twist F N (j+1)) : 0 ≤ j ∧ j ≤ 2*(N:ℤ) := by
  have a := twist h
  constructor
  · by_contra hn
    exact hj ((a.2.1 _ (by omega)).trans (a.2.1 _ (by omega)).symm)
  · by_contra hn
    exact hj ((a.2.2 _ (by omega)).trans (a.2.2 _ (by omega)).symm)

variable {S : Type*}

/-- Includes all restrictions along maps from test domains. -/
structure Transverse (F : S → ℤ → Submodule ℂ U) : Prop where
  range : ∀ x, Range (F x) 0 1
  griffiths : ∀ {T : Type} (b : T → S) (nabla : (T → U) → T → U), nabla 0 = 0 →
    ∀ j s, (∀ z, s z ∈ F (b z) j) → ∀ x, nabla s x ∈ F (b x) (j-1)

theorem oneStep (F : S → Submodule ℂ U) : Transverse (fun x => step (F x)) where
  range x := ⟨decreasing _,fun j hj => by simp [step,hj],
    fun j hj => by simp [step,show ¬ j ≤ 0 by omega,show j ≠ 1 by omega]⟩
  griffiths b nabla h := transverse (F ∘ b) nabla h

end TateToHodge.GenericFrame
