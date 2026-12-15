import TateToHodge.Bands
import Mathlib.Topology.Sequences

/-! # Extracting a subsequence of fixed rank -/
namespace TateToHodge.PacketOrbit
open Filter Topology

theorem constant_subsequence {d : ℕ} (q : ℕ → ℕ) (bound : ∀ i, q i ≤ d) :
    ∃ r : ℕ, ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, q (s i) = r := by
  let f : ℕ → Fin (d+1) := fun i => ⟨q i,Nat.lt_succ_of_le (bound i)⟩
  obtain ⟨a,s,hs,hl⟩ := CompactSpace.tendsto_subseq f
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (isOpen_discrete {a} |>.mem_nhds
    (Set.mem_singleton a)))
  refine ⟨a.val,fun i => s (i+N),hs.comp (strictMono_nat_of_lt_succ fun i => by simp),?_⟩
  intro i
  exact congrArg Fin.val (show f (s (i+N)) = a from hN _ (Nat.le_add_left _ _))

end TateToHodge.PacketOrbit
