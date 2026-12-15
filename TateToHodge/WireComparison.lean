import TateToHodge.ResidueGrid
import TateToHodge.IntegralOrbit

/-! # The upper measurement bound in Section 3

A single list of q times n row measurements is prescribed. The cover
budget, the joint kernel hypothesis for (5.1), and the instructions in
(5.2) are checked here. The three state laws and the simultaneous
comparison are the indicated external results of [Mon].
-/
namespace TateToHodge.WireComparison
open Module Finset Filter Topology WireRows Dyadic ResidueGrid
open scoped TensorProduct

variable {G : Type*} [Group G] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {q n : ℕ} {R : ℝ}

noncomputable section
namespace Integral
open Saturation DyadicReduction
variable {H : Subgroup G} {r : ℕ} (d : Integral H r) (h : finrank ℚ_[2] d.space = q)

def basis (h : finrank ℚ_[2] d.space = q) : Basis (Fin q) ℤ_[2] (sat d.M) :=
  Module.finBasisOfFinrankEq _ _ ((Saturation.rank d.M).symm.trans (d.rank.trans h))

def reduce (h : finrank ℚ_[2] d.space = q) : ∀ j, Action H q j :=
  action (d.basis h) (Saturation.restrict d.rho d.e) (eSat d.rho d.e)

def level (h : finrank ℚ_[2] d.space = q) (m : ℕ) : Marking.Level (d.reduce h) r m :=
  DyadicReduction.level d.marking d.rho d.e (d.basis h) m

def translate (g : H) : d.M :=
  ⟨d.rho g⁻¹ d.e,Submodule.subset_span ⟨g⁻¹,rfl⟩⟩

theorem generates : Submodule.span ℤ_[2] (Set.range d.translate) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  let S := Submodule.span ℤ_[2] (Set.range d.translate)
  have hs : d.M ≤ S.map d.M.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨d.translate g⁻¹,Submodule.subset_span ⟨_,rfl⟩,by
      change d.rho g⁻¹⁻¹ d.e = d.rho g d.e
      rw [inv_inv]⟩
  obtain ⟨y,hy,he⟩ := hs x.property
  exact (Subtype.ext he : y = x) ▸ hy

theorem row_eq (g : H) {j : ℕ} (x : Wire q j) :
    (d.reduce h j).row g x =
      chart (d.basis h) j x ((iso d.M) (d.translate g)).val :=
  DyadicReduction.row (d.basis h) (Saturation.restrict d.rho d.e) (eSat d.rho d.e) g x

theorem select (h : finrank ℚ_[2] d.space = q) :
    ∃ a : Fin q → H, ∃ v : Fin q → ℕ, 2^(∑ i, v i) = d.index ∧
      ∀ j, Nonempty (Smith v ((d.reduce h j).column a)) := by
  obtain ⟨a,b,hb⟩ := OrbitBasis.dyadic d.translate d.generates (d.rank.trans h)
  let N := inside d.M
  let c := d.basis h
  let u := b.map (iso d.M)
  have hz := full_rank d.M
  refine ⟨a,exponents N c hz,DyadicReduction.index N c hz,fun j => ?_⟩
  have he : (d.reduce h j).column a = column N c (j := j) u := by
    funext x i
    change (d.reduce h j).row (a i) x = chart c j x ((iso d.M) (b i)).val
    rw [hb]
    exact d.row_eq h _ _
  rw [he]
  exact ⟨diagonal N c hz u j⟩

end Integral
end

structure Plan (H : ℕ → Subgroup G) (q n : ℕ) where
  t : Marking.Schedule q n
  action : ∀ s j, Action (H s) q j
  a : ∀ s, Fin q → H s
  normal : ∀ s j, Nonempty (Smith (t.divisors s) ((action s j).column (a s)))

namespace Plan
variable {H : ℕ → Subgroup G} (p : Plan H q n)

abbrev Instruction (j : Fin n) :=
  (s : ℕ) → Wire q (p.t.digits j s) → ZMod (2^(p.t.digits j s))

def initial (i : Fin q) (j : Fin n) : p.Instruction j :=
  fun s => (p.action s _).row (p.a s i)

def original (j : Fin n) : p.Instruction j := fun s => (p.action s _).e

def move (i : Fin q) (j : Fin n) (f : p.Instruction j) : p.Instruction j :=
  fun s => (p.action s _).transported (f s) (p.a s i)

theorem cancels (i : Fin q) (j : Fin n) :
    p.move i j (p.initial i j) = p.original j :=
  funext (fun s => (p.action s _).transport (p.a s i))

theorem small (j : Fin n) : Subpower p.t.K
    (fun s => Nat.card (Null ((p.action s (p.t.digits j s)).column (p.a s)))) := by
  have he (s : ℕ) := (p.normal s (p.t.digits j s)).some.count
  simp_rw [he]
  exact Marking.small p.t j

/-- The row target is a weight-zero line. At the chosen scale the active
and dormant filtration tests are ordinary inclusions of submodules. -/
structure Measurements (f : Flag W) (e : W →ₗ[ℂ] ℂ) (R : ℝ)
    (E : ℕ → Submodule ℂ W) where
  grid : Grid E e f.depth q R
  part : Fin n → ℝ
  atBase : ∀ j, p.Instruction j → ℝ
  atLift : Fin q → ∀ j, p.Instruction j → ℝ
  grading : grid.value f.filtration = ∑ j, part j
  column : ∀ j, Subpower p.t.K (fun s =>
    Nat.card (Null ((p.action s (p.t.digits j s)).column (p.a s)))) →
      part j ≤ ∑ i, atBase j (p.initial i j)
  simultaneous : ∀ i j, atBase j (p.initial i j) =
    atLift i j (p.move i j (p.initial i j))
  S : Type
  [order : PartialOrder S]
  size : S → ℝ
  mono : Monotone size
  row : Fin q → S
  line : Fin q → S
  restriction : ∀ i, (∑ j, atLift i j (p.original j)) ≤ size (row i)
  push : QuotientLowerBound.twoStep e 1 ≤ LinearMap.ker e →
    f.filtration 1 ≤ LinearMap.ker e → ∀ i, row i ≤ line i
  η : Fin q → ℝ
  formula : ∀ i, size (line i) = Bands.measuredSize R (η i) 1 0 0

variable {p} {f : Flag W} {e : W →ₗ[ℂ] ℂ} {E : ℕ → Submodule ℂ W}

omit [FiniteDimensional ℂ W] in
theorem Measurements.upper (m : p.Measurements f e R E)
    (hodge : f.filtration 1 ≤ LinearMap.ker e) :
    m.grid.value f.filtration ≤ 2 * R * (q : ℝ) := by
  letI := m.order
  calc
    _ = ∑ j, m.part j := m.grading
    _ ≤ ∑ j, ∑ i, m.atBase j (p.initial i j) :=
      sum_le_sum fun j _ => m.column j (p.small j)
    _ = ∑ i, ∑ j, m.atLift i j (p.original j) := by
      simp_rw [m.simultaneous,p.cancels]
      rw [sum_comm]
    _ ≤ ∑ i, m.size (m.row i) := sum_le_sum fun i _ => m.restriction i
    _ ≤ ∑ i, m.size (m.line i) := sum_le_sum fun i _ =>
      m.mono (m.push (by simp) hodge i)
    _ = _ := by simp [m.formula,Bands.measuredSize,mul_comm]

end Plan
end TateToHodge.WireComparison
