import TateToHodge.CompactifiedCover
import TateToHodge.RelativeComparison
/-! # Construction of the moving family for a rational Hodge class

We clear denominators before using CDK. A single component containing
the original integral pair is retained. The open patch for descent may
be taken elsewhere on the same component. The tautological row at the
initial point is recovered by restriction of the pair-space section.
-/
noncomputable section
namespace TateToHodge
open Set Filter Topology PeriodField Geometry
variable {p : ℕ} {X : Variety ℂ} {t : Theory p} {s : Spread X} {l : LocalSystem t s}
    {L : Mon.Systems}

namespace CDK.Pairs
variable {bound : ℝ} (a : Pairs l bound) (i : a.I)

def projection : a.part i → ↥(locus s.x) := fun z => a.π z.val

theorem image_eq : Subtype.val '' range (a.projection i) = a.Y i := by
  have h : range (a.projection i) = a.π '' a.part i := by
    ext x
    exact ⟨fun ⟨z,hz⟩ => ⟨z,z.property,hz⟩,fun ⟨y,hy,he⟩ => ⟨⟨y,hy⟩,he⟩⟩
  exact congrArg (Set.image Subtype.val) h

def includePair (q : PairCover.Fiber (a.projection i) l.proj) :
    PairCover.Fiber a.π l.proj := ⟨(q.val.1.val,q.val.2),q.property⟩

def restriction := a.taut ∘ a.includePair i

theorem flat_restriction : IsLocallyConstant (a.restriction i) := by
  apply a.flat.comp_continuous
  exact (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp
    continuous_subtype_val).subtype_mk _

theorem chart (ar : Mon.Arithmetic L) (m : CDK.Markings L l) (sm : CDK.SmoothLoci) :
    ∃ q : ProjectedLocus.Piece (Subtype.val '' range (a.projection i)), Nonempty q.Slices := by
  rw [a.image_eq]
  obtain ⟨u⟩ := a.patch m i
  exact CDK.chart_of_patch sm ar (a.sub i) (a.image i) u

end CDK.Pairs

namespace Geometry

/-- The cohomology of a smooth projective family, CDK over C, and
the cohomological results for finite covers. These inputs precede the
choice of a class and the construction of the comparison graph. -/
structure VariationTheorems (L : Mon.Systems) (l : LocalSystem t s) : Prop where
  relative : Nonempty (Relative L l)
  cdk : CDK.Algebraicity l
  etale : EtaleDescent l
  resolution : Resolution l
  invariant : InvariantCycles l

def Variations (L : Mon.Systems) (t : Theory p) : Prop :=
  ∀ {X : Variety ℂ} (s : Spread X), ∃ l : LocalSystem t s, VariationTheorems L l

theorem apply_cdk (ar : Mon.Arithmetic L) (vhs : VariationTheorems L l)
    (sm : CDK.SmoothLoci) (nf : NumberFieldDescent) (hs : Semisimplicity t)
    (v : t.hodge X) : Nonempty (Family t X v) := by
  obtain ⟨N,hN,hi⟩ := Theory.integral_multiple l.b v.val
  let w := (N:ℚ) • v.val
  have hw : w ∈ l.classes (l.basePoint 1) := by
    rw [l.base_one,l.fiber]
    exact (t.hodge X).smul_mem _ v.property
  obtain ⟨a⟩ := vhs.cdk |l.form w| (abs_nonneg _)
  obtain ⟨f,_,hp,ht,_⟩ := a.localPair w hi (le_abs_self _)
  let u : {y : l.U // w ∈ l.classes y} := ⟨_,hw⟩
  obtain ⟨i,hi'⟩ := a.cover (f u)
  let z : a.part i := ⟨_,hi'⟩
  have hπ : a.projection i z = l.proj (l.basePoint 1) := hp u
  obtain ⟨rel⟩ := vhs.relative
  obtain ⟨q,⟨r⟩⟩ := a.chart i ar rel.marked sm
  refine ⟨{ n := s.n
            x := s.x
            A := a.part i
            topA := inferInstance
            connA := a.paths i
            π := a.projection i
            regular := a.continuous.comp continuous_subtype_val
            initial := z
            marked := hπ.trans (l.marked 1)
            piece := q
            slices := r
            G := l.G
            U := l.U
            proj := l.proj
            cover := l.cover
            base := l.basePoint
            hodge := fun y => {b | y ∈ l.classes b}
            analytic := l.analytic
            start := hπ
            taut := a.restriction i
            flat := a.flat_restriction i
            multiple := N
            nonzero := hN
            origin := ht u hπ
            linear := fun b => ⟨l.classes b,fun _ => Iff.rfl⟩
            pairs := fun y => a.hodge (a.includePair i y)
            changeLift := l.change
            monodromy := l.monodromy
            r := l.r
            b := l.b
            rational := l.rational
            integral := l.integral
            form := l.form
            invariant := l.invariant
            positive := l.positive
            compactify := fun H h =>
              (compactify vhs.etale vhs.resolution vhs.invariant nf hs H h).some }⟩

theorem moving_systems (ar : Mon.Arithmetic L) (spread : SpreadingOut)
    (var : Variations L t) (sm : CDK.SmoothLoci)
    (nf : NumberFieldDescent) (hs : Semisimplicity t) : t.Families := by
  intro X v
  obtain ⟨s⟩ := spread X
  obtain ⟨l,hl⟩ := var s
  exact apply_cdk ar hl sm nf hs v

end Geometry
end TateToHodge
