import TateToHodge.Lift
import TateToHodge.AffineDescent
import TateToHodge.ArithmeticOrbit

/-! # Transfer from slice charts and row comparisons
This route uses neither a descent field in the local family nor a
precomputed inequality between the two global measurements.
-/

namespace TateToHodge.Transfer
open SliceDescent MulAction

variable (F : Framework)

/-- The algebraicity input is over the large field. The same affine
embedding is used throughout the slice and generic-point arguments. -/
structure Affine {X : Type*} (c : Lift.Coordinates X) (Y : Set X) where
  algebraic : AffineDescent.ZariskiClosedPoints (c.embedding '' Y)
  chart : Chart (c.embedding '' Y)

theorem branch {X : Type*} {c : Lift.Coordinates X} {Y : Set X} (a : Affine c Y) :
    c.ClosedOver Y := by
  obtain ⟨S,hS⟩ := AffineDescent.zeroSet (AffineDescent.descend a.algebraic (descent a.chart))
  exact ⟨S,fun x => (c.injective.mem_set_image (s := Y) (a := x)).symm.trans (hS (c.embedding x))⟩

def Families : Prop :=
  ∀ (Z : F.complexVariety) (v : (F.hodgeSpace Z).carrier),
    ∃ (G : Type) (_g : Group G) (_a : MulAction G (F.bettiSpace Z).carrier)
      (s : Lift.LocalFamily F Z v G), Nonempty (Affine s.affine s.image)

theorem spread (families : Families F) : Lift.Spreading F := by
  intro Z v
  obtain ⟨G,g,a,s,⟨c⟩⟩ := families Z v
  exact ⟨G,g,a,⟨⟨s,branch c⟩⟩⟩

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- Arithmetic fundamental groups for a constant system on the components
of (A1). The surjection is SGA 1, IX 6.1. Factorization only concerns
the action on the chosen constant system. -/
structure Constant {E K V : Type*} [Field E] [Field K] [Algebra E K]
    [AddCommGroup V] [Module L V] [MulAction (K ≃ₐ[E] K) V] (v : V) where
  D : ℕ → IntermediateField E K
  degree : ∀ n, FiniteDimensional E (D n)
  P : ℕ → Type
  [group : ∀ n, Group (P n)]
  map : ∀ n, P n →* (D n).fixingSubgroup
  onto : ∀ n, Function.Surjective (map n)
  G : Type
  [ambient : Group G]
  [action : MulAction G V]
  rho : ∀ n, P n →* G
  factor : ∀ n (g : P n) (y : V), rho n g • y = (map n g : K ≃ₐ[E] K) • y
  multiplier : L
  nonzero : multiplier ≠ 0
  linear : ∀ g : G, g • (multiplier • v) = multiplier • (g • v)
  data : ArithmeticOrbit.Inputs L (fun n => (rho n).range) (multiplier • v)

omit [Algebra ℚ L] in
theorem remove_denominator {G V : Type*} [Group G] [AddCommGroup V] [Module L V]
    [MulAction G V] {v : V} {c : L} (hc : c ≠ 0)
    (comm : ∀ g : G, g • (c • v) = c • (g • v)) (H : Subgroup G)
    (h : H ≤ stabilizer G (c • v)) : H ≤ stabilizer G v := by
  intro g hg
  have he : g • (c • v) = c • v := h hg
  rw [comm] at he
  exact (smul_right_injective _ hc) he

theorem Constant.HLnumber {E K V : Type*} [Field E] [Field K] [Algebra E K]
    [AddCommGroup V] [Module L V]
    [MulAction (K ≃ₐ[E] K) V] {v : V} (c : Constant (L := L) (E := E) (K := K) v) :
    ∀ᶠ n in Filter.atTop, Monodromy.FixedOver v (c.D n) := by
  letI := c.ambient
  letI := c.action
  filter_upwards [ArithmeticOrbit.fixed c.data] with n hn
  letI := c.group n
  exact Monodromy.fixedOver_of_surjective v (c.D n) (c.map n) (c.onto n) (by
    intro g
    rw [← c.factor]
    exact remove_denominator c.nonzero c.linear _ hn
      (show c.rho n g ∈ (c.rho n).range from ⟨g,rfl⟩))

end TateToHodge.Transfer
