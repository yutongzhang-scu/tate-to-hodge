import TateToHodge.MeasurementList
import TateToHodge.KernelHeight

/-! # The filtered integral arrow and its restrictions to digit bands

For a fixed integral row the full-depth map in lattice coordinates is
its reduction at every scale. On the quotient the same dyadic row at
each depth gives precisely the maps induced by grading the full arrow.
This verifies the hypotheses of [Mon, (5.2) and Theorem 5.2(3)].
-/
noncomputable section
namespace TateToHodge.WireComparison
open Module WireRows DyadicReduction Filter Topology

variable {G : Type*} [Group G] {q n r : ℕ}
    {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The filtration of a weight-zero line of type (0,0). -/
def unitFlag (j : ℤ) : Submodule ℂ ℂ := if j ≤ 0 then ⊤ else ⊥

def Preserves (F : ℤ → Submodule ℂ W) (g : W →ₗ[ℂ] ℂ) :=
  ∀ j, (F j).map g ≤ unitFlag j

theorem preserves {F : ℤ → Submodule ℂ W} (hf : Antitone F) (g : W →ₗ[ℂ] ℂ)
    (h : F 1 ≤ LinearMap.ker g) : Preserves F g := by
  intro j
  by_cases hj : j ≤ 0
  · simp [unitFlag,hj]
  rw [unitFlag, if_neg hj]
  rintro _ ⟨x,hx,rfl⟩
  exact LinearMap.mem_ker.mp (h (hf (by omega : 1 ≤ j) hx))

/-- Reduction commutes with evaluation on an arbitrary dyadic vector,
in the same basis on both bands. -/
theorem lower_eval {L : Type} [AddCommGroup L] [Module ℤ_[2] L]
    (b : Basis (Fin q) ℤ_[2] L) {m j : ℕ} (hj : j ≤ m) (x : Wire q m) (l : L) :
    chart b j (fun i => lower hj (x i)) l = lower hj (chart b m x l) := by
  have h : chart b j (fun i => lower hj (x i)) = (lower hj).comp (chart b m x) := by
    apply b.ext
    intro i
    rw [chart_basis,LinearMap.comp_apply,chart_basis]
  rw [h]; rfl

namespace Plan
variable {H : ℕ → Subgroup G} {p : Plan H q n}

theorem digits_le (p : Plan H q n) (s : ℕ) (j : Fin n) : p.t.digits j s ≤ p.width s :=
  Finset.single_le_sum (f := fun i => p.t.digits i s) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

/-- Commutation with reduction to each of the graded wires. -/
def Reduces (a : p.Rows q) (g : ∀ j, p.Instruction j) : Prop :=
  ∀ j s x, g j s (fun i => lower (p.digits_le s j) (x i)) =
    lower (p.digits_le s j) (a s x)

theorem original_reduces (d : ∀ s, Integral (H s) r)
    (h : ∀ s, ∃ hq : finrank ℚ_[2] (d s).space = q,
      ∀ j, p.action s j = (d s).reduce hq j) :
    Reduces (QuotientMaps.reduced p) p.original := by
  intro j s x
  obtain ⟨hq,he⟩ := h s
  simp only [original,QuotientMaps.reduced,he]
  exact lower_eval ((d s).basis hq) (p.digits_le s j) x (eSat (d s).rho (d s).e)

/-- An integral arrow of subpower size, on the same marked lattice.
On each wire it acts by reduction of its integral coefficients. -/
def SmallReduction (b : Basis (Fin r) ℂ W) (g : W →ₗ[ℂ] ℂ) (a : p.Rows r) : Prop :=
  ∃ (z : Fin r → ℤ) (A : ℕ → ℕ), Dyadic.Subpower p.t.K A ∧
    (∀ s i, |z i| ≤ (A s:ℤ)) ∧ (∀ i, g (b i) = (z i:ℂ)) ∧
    ∀ s x, a s x = ∑ i, x i * (z i : ZMod (2^(p.width s)))

theorem original_small (d : ∀ s, Integral (H s) r)
    (h : ∀ s, ∃ hq : finrank ℚ_[2] (d s).space = q,
      ∀ j, p.action s j = (d s).reduce hq j)
    (b : Basis (Fin r) ℂ W) (g : W →ₗ[ℂ] ℂ)
    (hint : ∀ i, ∃ z : ℤ, g (b i) = (z:ℂ) ∧
      ∀ s, (d s).marking.coord i (d s).e = (z:ℤ_[2])) :
    SmallReduction b g (QuotientMaps.fromIntegral (p := p) d h).original := by
  choose z hz he using hint
  let A := Finset.univ.sup (fun j => (z j).natAbs)
  refine ⟨z, fun _ => A, KernelHeight.constant p.t.tends A, ?_, hz, ?_⟩
  · intro s i
    have hle : (z i).natAbs ≤ A := Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)
    simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hle
  · intro s x
    change chart (d s).marking _ x (d s).e = _
    rw [(d s).on_wire]
    apply Finset.sum_congr rfl
    intro i _
    rw [he,map_intCast]

end Plan
end TateToHodge.WireComparison
