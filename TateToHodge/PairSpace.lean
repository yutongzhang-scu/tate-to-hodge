import TateToHodge.RegularPatch
import TateToHodge.AffineSpread

/-! # The space of pairs and the projected Hodge germ

The CDK input is over C. We work with a regular point of a finite
map which belongs to only one component of the source. Openness there,
flatness of the tautological section and continuity of the local graphs
identify a nonempty relatively open patch of the image with the local
Hodge equations.
-/
noncomputable section
namespace TateToHodge.CDK
open Geometry Module Set Filter Topology PeriodField
variable {p : ℕ} {X : Variety ℂ} {t : Theory p} {s : Spread X}
    {L : Mon.Systems} (l : LocalSystem t s)

def pointOf (u : l.U) : ambient s.x := ⟨_,mem_univ _,(l.proj u).property⟩

/-- Local trivialization of the variation and its dual, for all
integral rows. No assertion about algebraicity is part of this input. -/
def Markings (L : Mon.Systems) (l : LocalSystem t s) : Prop :=
  ∀ (u : l.U) (w : B p X), Theory.InLattice l.b w → ∃ m : Marking L s.x,
    ∀ᶠ v in 𝓝 u, pointOf l v ∈ m.d.chart ∧
      (w ∈ l.classes v ↔ m.d.first (pointOf l v) ≤ LinearMap.ker m.e)

/-- The bounded pair space in local trivializations. Its complex
algebraicity, finiteness and decomposition into irreducible components
are used in the form of the last fields. The regular-point condition
is the usual generic openness of a finite morphism onto its image. -/
structure Pairs (l : LocalSystem t s) (bound : ℝ) where
  A : Type
  [top : TopologicalSpace A]
  π : A → ↥(locus s.x)
  continuous : Continuous π
  finite : ∀ z, (π ⁻¹' {z}).Finite
  taut : PairCover.Fiber π l.proj → B p X
  flat : IsLocallyConstant taut
  hodge : ∀ q, taut q ∈ l.classes q.val.2
  lattice : ∀ q, Theory.InLattice l.b (taut q)
  bounded : ∀ q, l.form (taut q) ≤ bound
  localPair : ∀ (w : B p X), Theory.InLattice l.b w → l.form w ≤ bound →
    ∃ f : {u : l.U // w ∈ l.classes u} → A, Continuous f ∧
      (∀ u, π (f u) = l.proj u.val) ∧
      (∀ u (h : π (f u) = l.proj u.val), taut ⟨(f u,u.val),h⟩ = w) ∧
      ∀ u a (h : π a = l.proj u.val), taut ⟨(a,u.val),h⟩ = w → f u = a
  I : Type
  [components : Fintype I]
  part : I → Set A
  cover : ∀ a, ∃ i, a ∈ part i
  paths : ∀ i, PathConnectedSpace ↥(part i)
  image : ∀ i, Algebraic (Subtype.val '' (π '' (part i)))
  regular : ∀ i, ∃ a : A, ∃ u : l.U, π a = l.proj u ∧ part i ∈ 𝓝 a ∧
    ∀ V ∈ 𝓝 a, π '' V ∈ 𝓝[π '' (part i)] (π a)

attribute [instance] Pairs.top Pairs.components

def Algebraicity (l : LocalSystem t s) : Prop :=
  ∀ bound : ℝ, 0 ≤ bound → Nonempty (Pairs l bound)

namespace Pairs
variable {l} {bound : ℝ} (a : Pairs l bound)

def Y (i : a.I) := Subtype.val '' (a.π '' (a.part i))

theorem sub (i : a.I) : a.Y i ⊆ locus s.x := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem mem (i : a.I) (u : l.U) :
    (pointOf l u).val ∈ a.Y i ↔ l.proj u ∈ a.π '' (a.part i) :=
  Subtype.val_injective.mem_set_image

/-- A flat-marked graph through a point meeting only one component
stays on that component in a neighbourhood of the point. -/
theorem forward (i : a.I) (x : a.A) (u : l.U) (h : a.π x = l.proj u)
    (ho : a.part i ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 u, a.taut ⟨(x,u),h⟩ ∈ l.classes v → l.proj v ∈ a.π '' a.part i := by
  let z : PairCover.Fiber a.π l.proj := ⟨(x,u),h⟩
  obtain ⟨f,hf,proj,_,unique⟩ := a.localPair _ (a.lattice z) (a.bounded z)
  let u₀ : {v : l.U // a.taut z ∈ l.classes v} := ⟨u,a.hodge z⟩
  have hx : f u₀ = x := unique u₀ _ h rfl
  have H : f ⁻¹' a.part i ∈ 𝓝 u₀ :=
    hf.continuousAt.preimage_mem_nhds (by rwa [hx])
  rw [nhds_subtype,mem_comap] at H
  obtain ⟨V,hV,hv⟩ := H
  filter_upwards [hV] with v h' hv'
  exact ⟨f ⟨v,hv'⟩,hv (a := ⟨v,hv'⟩) h',proj _⟩

/-- Openness of the finite projection on its regular part gives the
other inclusion of germs. -/
theorem backward (i : a.I) (x : a.A) (u : l.U) (h : a.π x = l.proj u)
    (ho : ∀ V ∈ 𝓝 x, a.π '' V ∈ 𝓝[a.π '' a.part i] (a.π x)) :
    ∀ᶠ v in 𝓝 u, l.proj v ∈ a.π '' a.part i → a.taut ⟨(x,u),h⟩ ∈ l.classes v := by
  let z : PairCover.Fiber a.π l.proj := ⟨(x,u),h⟩
  have H : {y | a.taut y = a.taut z} ∈ 𝓝 z := a.flat.eventually_eq z
  rw [nhds_subtype,mem_comap] at H
  obtain ⟨V,hV,hv⟩ := H
  obtain ⟨W,hW,N,hN,hsub⟩ := mem_nhds_prod_iff.mp (show V ∈ 𝓝 (x,u) from hV)
  have M := ho W hW
  rw [h,mem_nhdsWithin_iff_exists_mem_nhds_inter] at M
  obtain ⟨B,hB,hb⟩ := M
  filter_upwards [hN,l.cover.continuous.continuousAt.preimage_mem_nhds hB] with v h1 h2 h3
  obtain ⟨y,hy,he⟩ := hb ⟨h2,h3⟩
  let z' : PairCover.Fiber a.π l.proj := ⟨(y,v),he⟩
  have eq : a.taut z' = a.taut z := hv (a := z') (hsub ⟨hy,h1⟩)
  exact eq ▸ a.hodge z'

theorem patch (c : Markings L l) (i : a.I) : Nonempty (Patch L s.x (a.Y i)) := by
  obtain ⟨x,u,h,ho,hopen⟩ := a.regular i
  obtain ⟨m,hm⟩ := c u _ (a.lattice ⟨(x,u),h⟩)
  let P : ambient s.x → Prop := fun z => z ∈ m.d.chart ∧
    (z.val ∈ a.Y i ↔ m.d.first z ≤ LinearMap.ker m.e)
  have hh : ∀ᶠ v in 𝓝 u, P (pointOf l v) := by
    filter_upwards [hm,a.forward i x u h ho,a.backward i x u h hopen] with v hv f g
    exact ⟨hv.1,(a.mem i v).trans ((Iff.intro g f).trans hv.2)⟩
  have H := l.cover.isOpenMap.image_mem_nhds hh
  rw [nhds_subtype,mem_comap] at H
  obtain ⟨D,hD,hsub⟩ := H
  obtain ⟨O,hO,op,hu⟩ := mem_nhds_iff.mp hD
  have prop (z : ambient s.x) (hz : z.val ∈ O) : P z := by
    let q : locus s.x := ⟨z.val,z.property.2⟩
    obtain ⟨v,hv,he⟩ := hsub (a := q) (hO hz)
    have eq : pointOf l v = z := Subtype.ext (congrArg (fun y : locus s.x => y.val) he)
    exact eq ▸ (show P (pointOf l v) from hv)
  have mem : (pointOf l u).val ∈ a.Y i :=
    (a.mem i u).mpr ⟨x,mem_of_mem_nhds ho,h⟩
  exact ⟨m,O,op,⟨_,mem,hu⟩,fun z hz => (prop z hz).1,fun z hz => (prop z hz).2⟩

end Pairs
end TateToHodge.CDK
