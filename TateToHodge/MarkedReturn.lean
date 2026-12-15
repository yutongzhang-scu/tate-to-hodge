import TateToHodge.WireRows
import TateToHodge.FineSheet

/-! # Returning embeddings and their marked transports
An embedding has a label in the finite cover, not a specified lift of an
element of the finite image to the full arithmetic group. We factor the
quotient action through the label at each permitted depth. -/

namespace TateToHodge.Marking
open WireRows Filter Topology

variable {H : Type*} [Group H] {q r : ℕ} {K ε α₀ err : ℝ}

structure Fiber (A : ∀ j, Action H q j) (point : Return K ε α₀ r) (err : ℝ) where
  label : H → point.Cover
  onto : Function.Surjective label
  near : ∀ l σ, σ ∈ point.packet l → point.distance σ ≤ err
  reduce : ∀ j, j ≤ depth ε K → point.Cover → Equiv.Perm (Wire q j)
  commutes : ∀ j (hj : j ≤ depth ε K) g, reduce j hj (label g) = (A j).rho g

structure Marked (A : ∀ j, Action H q j) (K ε α₀ : ℝ) (r : ℕ) (err : ℝ) where
  point : Return K ε α₀ r
  fiber : Fiber A point err

variable {A : ∀ j, Action H q j} {m : Return K ε α₀ r} (d : Fiber A m err)

namespace Fiber

/-- The two embeddings are chosen on the original sheet and its requested
translate. The path acting on quotient instructions is an arithmetic path
whose action on the marking is determined by the chosen lifts. -/
structure Pair (a : H) where
  source : Fin m.degree
  target : Fin m.degree
  start : source ∈ m.packet (d.label 1)
  finish : target ∈ m.packet (d.label a)
  path : H
  lift : d.label path = d.label a

theorem reduce_eq {a : H} (x : d.Pair a) {j : ℕ} (hj : j ≤ depth ε K) :
    (A j).rho x.path = (A j).rho a := by
  rw [← d.commutes j hj,← d.commutes j hj,x.lift]

theorem transfer {a : H} (x : d.Pair a) {j : ℕ} (hj : j ≤ depth ε K) :
    (A j).transported ((A j).row a) x.path = (A j).e := by
  unfold Action.transported
  rw [d.reduce_eq x hj]
  exact (A j).transport a

theorem error {a : H} (x : d.Pair a) :
    m.distance x.source ≤ err ∧ m.distance x.target ≤ err :=
  ⟨d.near _ _ x.start,d.near _ _ x.finish⟩

end Fiber

end TateToHodge.Marking
