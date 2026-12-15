import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Ground field and analytic propagation on the smooth locus -/
namespace TateToHodge

/-- The algebraic numbers in the specified complex embedding. -/
noncomputable abbrev kbar : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield

theorem mem_kbar {z : ℂ} : z ∈ kbar ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

theorem dense_of_I {k : Subfield ℂ} (hI : Complex.I ∈ k) : Dense (k : Set ℂ) := by
  letI : IsTopologicalDivisionRing ℂ := IsTopologicalDivisionRing.mk
  have ht : k.topologicalClosure = ⊤ := by
    refine (Complex.subfield_eq_of_closed k.isClosed_topologicalClosure).resolve_left ?_
    intro he
    have hi := k.le_topologicalClosure hI
    rw [he] at hi
    obtain ⟨x,hx⟩ := hi
    have h := congrArg Complex.im (show (x:ℂ) = Complex.I from hx)
    simp at h
  intro z
  change z ∈ k.topologicalClosure
  rw [ht]
  trivial

theorem dense_kbar : DenseRange (algebraMap kbar ℂ) := by
  have h := dense_of_I (k := kbar) (mem_kbar.mpr Complex.isIntegral_rat_I.isAlgebraic)
  exact h.mono (fun z hz => ⟨⟨z,hz⟩,rfl⟩)

theorem dense_tuples (n : ℕ) :
    DenseRange (fun a : Fin n → kbar => fun i => algebraMap kbar ℂ (a i)) :=
  DenseRange.piMap (f := fun _ : Fin n => (algebraMap kbar ℂ : kbar → ℂ)) (fun _ => dense_kbar)

namespace Ground
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X]

/-- Every point has an open neighbourhood parameterized by a connected
complex domain. The pullbacks of the functions under consideration
are analytic in local coordinates. -/
structure Atlas (X : Type*) [TopologicalSpace X] where
  dim : ℕ
  domain : X → Set (Fin dim → ℂ)
  op : ∀ x, IsOpen (domain x)
  connected : ∀ x, IsPreconnected (domain x)
  map : X → (Fin dim → ℂ) → X
  continuous : ∀ x, ContinuousOn (map x) (domain x)
  cover : ∀ x, map x '' domain x ∈ 𝓝 x

/-- The set where the germ vanishes is open by definition and closed by
analytic uniqueness on each connected parameter domain. -/
theorem identity [PreconnectedSpace X] (a : Atlas X) (f : X → ℂ)
    (analytic : ∀ x, AnalyticOnNhd ℂ (f ∘ a.map x) (a.domain x))
    {x₀ : X} (hv : ∀ᶠ y in 𝓝 x₀, f y = 0) : ∀ x, f x = 0 := by
  let Z := {x | f x = 0}
  have hopen : IsOpen (interior Z) := isOpen_interior
  have hclosed : IsClosed (interior Z) := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := mem_closure_iff_nhds.mp hx _ (a.cover x)
    have hmap := (a.continuous x).continuousAt ((a.op x).mem_nhds hz)
    have hg : f ∘ a.map x =ᶠ[𝓝 z] (fun _ => (0:ℂ)) :=
      hmap.eventually (mem_interior_iff_mem_nhds.mp hz')
    have he := (analytic x).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (a.connected x) hz hg
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (a.cover x) ?_
    rintro _ ⟨y,hy,rfl⟩
    exact he hy
  have ht := IsClopen.eq_univ (s := interior Z) ⟨hclosed,hopen⟩
    ⟨x₀,mem_interior_iff_mem_nhds.mpr hv⟩
  intro x
  change x ∈ Z
  exact interior_subset (show x ∈ interior Z by rw [ht]; trivial)

end Ground
end TateToHodge
