import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 0

/-! # Filtration sums, the size gap and normalized one-dimensional orbits -/

universe u v w z

namespace TateToHodge
namespace Bands

open Finset
open BigOperators

/-! ## Reindexing the finite filtration sum -/

/-- Reindex the symmetric interval `1-N,…,N` by the pairs `i+1` and `-i`.

This is the finite summation-by-pairs identity used in the paper's summation
by parts formula. Its proof adds the two new endpoints at each successor.
-/
theorem sum_Icc_eq_sum_range_pairs (f : ℤ → ℝ) (N : ℕ) :
    (∑ j ∈ Icc (1 - (N : ℤ)) (N : ℤ), f j) =
      ∑ i ∈ range N, (f ((i : ℤ) + 1) + f (-(i : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hleft :
          Icc (1 - ((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
            insert (-(N : ℤ))
              (insert ((N + 1 : ℕ) : ℤ) (Icc (1 - (N : ℤ)) (N : ℤ))) := by
        ext j
        simp only [mem_Icc, mem_insert]
        omega
      have hright : range (N + 1) = insert N (range N) := by
        ext i
        simp only [mem_range, mem_insert]
        omega
      have hbot :
          (-(N : ℤ)) ∉ insert ((N + 1 : ℕ) : ℤ)
            (Icc (1 - (N : ℤ)) (N : ℤ)) := by
        simp only [mem_insert, mem_Icc, not_or]
        constructor <;> omega
      have htop :
          ((N + 1 : ℕ) : ℤ) ∉ Icc (1 - (N : ℤ)) (N : ℤ) := by
        simp only [mem_Icc]
        omega
      have hlast : N ∉ range N := by simp
      rw [hleft, sum_insert hbot, sum_insert htop, ih, hright, sum_insert hlast]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

/-! ## Size formula and its geometric lower bound -/

/-- The size formula from the band estimate, with the two filtration indices
left explicit. -/
def measuredSize (R eta q hF hG : ℝ) : ℝ :=
  2 * R * q + 2 * eta * hF + 2 * (1 - eta) * hG

/-- The opposed-filtration term and the two-step functional term imply the
lower bound used in the orbit argument. -/
theorem measuredSize_ge_geometric_bound
    (R eta₀ eta hG : ℝ) (q : ℕ)
    (hq : 1 ≤ q)
    (heta : eta₀ ≤ eta) (heta_top : eta ≤ 1)
    (hG_nonneg : 0 ≤ hG) :
    2 * R * (q : ℝ) + 2 * eta₀ * ((q : ℝ) - 1) ≤
      measuredSize R eta (q : ℝ) ((q : ℝ) - 1) hG := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdrop : 0 ≤ (q : ℝ) - 1 := by linarith
  have hEtaDrop := mul_nonneg (sub_nonneg.mpr heta) hdrop
  have hEtaTopG := mul_nonneg (sub_nonneg.mpr heta_top) hG_nonneg
  unfold measuredSize
  nlinarith

/-! ## The dimension-gap contradiction -/

/-- The strict surplus `2 η₀ (q-1)` forces `q=1` when the arithmetic
estimate has upper bound `2 R q`. -/
theorem rank_eq_one_of_size_gap
    (R eta₀ total : ℝ) (q : ℕ)
    (hq : 1 ≤ q) (heta₀ : 0 < eta₀)
    (hlower : 2 * R * (q : ℝ) + 2 * eta₀ * ((q : ℝ) - 1) ≤ total)
    (hupper : total ≤ 2 * R * (q : ℝ)) : q = 1 := by
  by_contra hne
  have hq₂ : 2 ≤ q := by omega
  have hq₂R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq₂
  have hdrop : 0 < (q : ℝ) - 1 := by linarith
  have hgap : 0 < 2 * eta₀ * ((q : ℝ) - 1) := by positivity
  linarith

/-! ## One-dimensional affine orbit fixedness -/

/-- In a one-dimensional orbit span, a coordinate normalized to `1` removes
the remaining scalar ambiguity. -/
theorem rank_one_orbit_fixed
    {K : Type u} [Field K]
    {G : Type v} {W : Type w} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]
    (orbit : G → W) (e : W) (coordinate : W →ₗ[K] K)
    (horbit_rank : Module.finrank K (Submodule.span K (Set.range orbit)) = 1)
    (he : ∃ g₀, orbit g₀ = e)
    (he_coordinate : coordinate e = 1)
    (horbit_coordinate : ∀ g, coordinate (orbit g) = 1) :
    ∀ g, orbit g = e := by
  let M : Submodule K W := Submodule.span K (Set.range orbit)
  have heM : e ∈ M := by
    rcases he with ⟨g₀, hg₀⟩
    rw [← hg₀]
    exact Submodule.subset_span ⟨g₀, rfl⟩
  have heM_ne : (⟨e, heM⟩ : M) ≠ 0 := by
    intro hz
    have he0 : e = 0 := congrArg Subtype.val hz
    have hc := congrArg coordinate he0
    simp [he_coordinate] at hc
  intro g
  have hmem : orbit g ∈ M := Submodule.subset_span ⟨g, rfl⟩
  obtain ⟨c, hc⟩ :=
    exists_smul_eq_of_finrank_eq_one horbit_rank heM_ne ⟨orbit g, hmem⟩
  have hcoord : c = 1 := by
    have h := congrArg (fun x : M => coordinate x.1) hc
    simpa [he_coordinate, horbit_coordinate g] using h
  have hc' : (⟨orbit g, hmem⟩ : M) = ⟨e, heM⟩ := by
    calc
      (⟨orbit g, hmem⟩ : M) = c • ⟨e, heM⟩ := by simpa using hc.symm
      _ = ⟨e, heM⟩ := by rw [hcoord, one_smul]
  exact congrArg Subtype.val hc'

end Bands
end TateToHodge
