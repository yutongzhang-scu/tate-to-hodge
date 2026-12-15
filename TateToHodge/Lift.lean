import TateToHodge.Main
import TateToHodge.Continuation
import TateToHodge.Monodromy
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.RingTheory.MvPolynomial

/-!
# Spreading and invariant-cycle lifting (Corollary `cor:MS`)

The geometric inputs describe a spread at a generic point, the descent of the
image of a Hodge branch, local equations on the cover, polarization and
lattice data. A separate input for finite-index subgroups supplies a compactified
total space, the invariant-cycle identity and a number-field model.
Semisimplicity is used in the form of compatible complements to the spaces of
rational Hodge classes. The orbit argument and the linear lift are proved below.
-/

namespace TateToHodge.Lift

open MulAction

section Linear

variable {A B U V : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup U] [AddCommGroup V] [Module ℚ A] [Module ℚ B]
  [Module ℚ U] [Module ℚ V]

/-- For a map of semisimple Hodge structures, isolate the trivial summands
and assume the remaining summands map into one another. -/
structure CompatibleComplements (a : A →ₗ[ℚ] U) (b : B →ₗ[ℚ] V)
    (f : U →ₗ[ℚ] V) where
  source : Submodule ℚ U
  target : Submodule ℚ V
  source_split : IsCompl (LinearMap.range a) source
  target_split : IsCompl (LinearMap.range b) target
  preserves : ∀ w, f (a w) ∈ LinearMap.range b
  maps_other : ∀ u ∈ source, f u ∈ target

/-- Split the surjection onto the full Betti image by linear algebra, then
project to the Hodge summand. On the Hodge part of the image the projection
still gives a right inverse. -/
theorem projected_section (a : A →ₗ[ℚ] U) (b : B →ₗ[ℚ] V) (f : U →ₗ[ℚ] V)
    (ha : Function.Injective a) (h : CompatibleComplements a b f) :
    ∃ s : LinearMap.range f →ₗ[ℚ] A,
      ∀ y : LinearMap.range f, (y : V) ∈ LinearMap.range b → f (a (s y)) = y := by
  obtain ⟨t, ht⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let p := LinearMap.linearProjOfIsCompl h.source a ha h.source_split
  refine ⟨p.comp t, ?_⟩
  intro y hy
  have ht' : f (t y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun ht y)
  obtain ⟨z, u, hzu, _⟩ := Submodule.existsUnique_add_of_isCompl h.source_split (t y)
  obtain ⟨w, hw⟩ := z.property
  have he : a w + (u : U) = t y := by rw [hw, hzu]
  have hproj : p (u : U) = 0 := by
    simp [p, LinearMap.linearProjOfIsCompl,
      Submodule.linearProjOfIsCompl_apply_right h.source_split]
  have hf : f (a w) + f (u : U) = y := by rw [← map_add, he, ht']
  have hu : f (u : U) ∈ LinearMap.range b := by
    rw [show f (u : U) = (y : V) - f (a w) by
      rw [← hf, add_sub_cancel_left]]
    exact (LinearMap.range b).sub_mem hy (h.preserves w)
  have hz := Submodule.disjoint_def.mp h.target_split.disjoint _ hu (h.maps_other _ u.property)
  rw [hz, add_zero] at hf
  rw [LinearMap.comp_apply, ← he, map_add, hproj, add_zero]
  simpa [p] using hf

end Linear

section Orbit

variable {G V : Type*} [Group G] [MulAction G V]

/-- In coordinates scaled by a common denominator, an orbit contained in
a bounded integer box is finite. No discreteness of the ambient space is
required. -/
theorem finite_orbit_of_integral_bounds (x : V) {n : ℕ}
    (c : V → Fin n → ℚ) (hc : Function.Injective c)
    (integral : ∀ g : G, ∀ j, ∃ m : ℤ, c (g • x) j = m)
    (B : ℤ) (bound : ∀ g : G, ∀ j, -(B : ℚ) ≤ c (g • x) j ∧ c (g • x) j ≤ B) :
    (orbit G x).Finite := by
  have hex (y : orbit G x) (j : Fin n) :
      ∃ m : Set.Icc (-B) B, c y j = (m.val : ℚ) := by
    obtain ⟨g, hg⟩ := y.property
    rw [← hg]
    obtain ⟨m, hm⟩ := integral g j
    have hb := bound g j
    rw [hm] at hb
    refine ⟨⟨m, ?_⟩, hm⟩
    change -B ≤ m ∧ m ≤ B
    exact_mod_cast hb
  choose code hcode using hex
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro y z hyz
  apply Subtype.ext
  apply hc
  funext j
  rw [hcode y j, hcode z j, hyz]

end Orbit

/-- A fixed affine chart, used for both the generic point and the descended
branch over the algebraic numbers in ℂ. -/
structure Coordinates (X : Type*) where
  n : ℕ
  embedding : X → Fin n → ℂ
  injective : Function.Injective embedding

namespace Coordinates
variable {X : Type*} (a : Coordinates X)


def Vanishes (x : X) (p : MvPolynomial (Fin a.n) kbar) : Prop :=
  (MvPolynomial.aeval (a.embedding x) : MvPolynomial (Fin a.n) kbar →ₐ[kbar] ℂ) p = 0

def ClosedOver (Y : Set X) : Prop :=
  ∃ S : Set (MvPolynomial (Fin a.n) kbar), ∀ x, x ∈ Y ↔ ∀ p ∈ S, a.Vanishes x p

def Generic (x : X) : Prop :=
  ∀ p, a.Vanishes x p → ∀ y, a.Vanishes y p

theorem eq_univ {x : X} {Y : Set X} (h : a.Generic x) (hd : a.ClosedOver Y)
    (hx : x ∈ Y) : Y = Set.univ := by
  obtain ⟨S,hS⟩ := hd
  exact Set.eq_univ_of_forall fun y => (hS y).mpr fun p hp => h p ((hS x).mp hx p hp) y

end Coordinates

variable (F : Framework)
  (X : F.complexVariety)

/-- Geometric data for the finite cover associated to H. The invariant
cycle theorem is required for the full Betti space, without any Hodge lift. -/
structure Cover {G : Type u} [Group G] [MulAction G (F.bettiSpace X).carrier]
    (H : Subgroup G) where
  Y : F.complexVariety
  model : F.numberFieldModel Y
  inclusion : F.morphism X Y
  invariant_cycles : ∀ y, y ∈ LinearMap.range (F.pullbackBetti inclusion) ↔
    ∀ g : G, g ∈ H → g • y = y
  semisimple : CompatibleComplements (F.toBetti Y) (F.toBetti X) (F.pullbackBetti inclusion)

/-- One spread for a class. The image is the image of a Hodge branch through
the base point. In the marking the Hodge condition is locally analytic.
The integral monodromy preserves the lattice and the polarization. -/
structure LocalFamily (v : (F.hodgeSpace X).carrier) (G : Type u) [Group G]
    [MulAction G (F.bettiSpace X).carrier] where
  base : Type u
  point : base
  affine : Coordinates base
  generic : affine.Generic point
  image : Set base
  through_point : point ∈ image

  marking : Continuation.Marking G (F.toBetti X v) (LinearMap.range (F.toBetti X)) image
  n : ℕ
  coord : (F.bettiSpace X).carrier →ₗ[ℚ] (Fin n → ℚ)
  faithful : Function.Injective coord
  scalar : ∀ g : G, ∀ a : ℚ, ∀ y : (F.bettiSpace X).carrier, g • (a • y) = a • (g • y)
  integral : ∀ g : G, ∀ y : (F.bettiSpace X).carrier, (∀ i, ∃ m : ℤ, coord y i = m) →
    ∀ j, ∃ m : ℤ, coord (g • y) j = m
  form : (F.bettiSpace X).carrier → ℝ
  invariant : ∀ g : G, ∀ y : (F.bettiSpace X).carrier, form (g • y) = form y
  positive : Continuation.Positive coord (LinearMap.range (F.toBetti X)) form
  compactification : ∀ H : Subgroup G, H.FiniteIndex → Cover F X H

/-- A family whose branch has descended. -/
structure Spread (v : (F.hodgeSpace X).carrier) (G : Type u) [Group G]
    [MulAction G (F.bettiSpace X).carrier] extends LocalFamily F X v G where
  locus_descent : affine.ClosedOver image

/-- The spread and its monodromy group may depend on the class. -/
def Spreading : Prop :=
  ∀ (Z : F.complexVariety) (v : (F.hodgeSpace Z).carrier),
    ∃ (G : Type) (_g : Group G) (_a : MulAction G (F.bettiSpace Z).carrier),
      Nonempty (Spread F Z v G)

/-- A descended branch through the generic point controls the monodromy
orbit. Finiteness follows from the bounded integral coordinates. -/
theorem finite_stabilizer_index (v : (F.hodgeSpace X).carrier) {G : Type*}
    [Group G] [MulAction G (F.bettiSpace X).carrier] (S : Spread F X v G) :
    (stabilizer G (F.toBetti X v)).FiniteIndex := by
  have hfull := S.affine.eq_univ S.generic S.locus_descent S.through_point
  apply (Monodromy.finite_orbit_iff_finite_index (F.toBetti X v)).mp
  letI : Countable (F.bettiSpace X).carrier := S.faithful.countable
  have hall := S.marking.continue_orbit hfull
  let x := F.toBetti X v
  obtain ⟨N,hN,hint⟩ := Continuation.denominators (S.coord x)
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨B,hB⟩ := S.positive.bounded ⟨x,LinearMap.mem_range_self _ _⟩ N
  refine finite_orbit_of_integral_bounds x (fun y j => (N:ℚ) * S.coord y j)
    (fun y z he => S.faithful (funext fun j => mul_left_cancel₀ hn (congrFun he j)))
    ?_ B (fun g => hB _ (hall g) (S.invariant g _))
  intro g j
  have hi : ∀ i, ∃ m : ℤ, S.coord ((N:ℚ) • x) i = m := by
    simpa only [map_smul, Pi.smul_apply,smul_eq_mul] using hint
  simpa only [S.scalar, map_smul, Pi.smul_apply,smul_eq_mul] using S.integral g _ hi j

/-- Corollary `cor:MS` given the external inputs in `Spreading`. -/
theorem hodgeClassLift (sp : Spreading F) : HodgeClassLift F := by
  intro Z v
  obtain ⟨G, groupG, actionG, ⟨S⟩⟩ := sp Z v
  let C := S.compactification _ (finite_stabilizer_index F Z v S)
  have hmem : F.toBetti Z v ∈ LinearMap.range (F.pullbackBetti C.inclusion) :=
    (C.invariant_cycles _).mpr fun _ hg => hg
  obtain ⟨s, hs⟩ := projected_section _ _ _ (F.toBetti_injective C.Y) C.semisimple
  exact ⟨C.Y, C.model, C.inclusion, s ⟨_, hmem⟩,
    hs ⟨_, hmem⟩ (LinearMap.mem_range_self _ _)⟩

end TateToHodge.Lift
