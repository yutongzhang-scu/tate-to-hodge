import TateToHodge.RestrictSlice
/-! # The smooth patch of a complex algebraic component

At a smooth point of the component, a nonvanishing minor of an
affine embedding gives local coordinates. We restrict the coordinate
domain to a prescribed open set and derive the local germ needed for
the slice argument. The coordinate functions are defined over Q.
-/
noncomputable section
namespace TateToHodge.CDK
open Module Set Filter Topology PeriodField ProjectedLocus MvPolynomial
variable {n : ℕ} {Y : Set (Fin n → ℂ)} {x : Fin n → ℂ}

structure Algebraic (Y : Set (Fin n → ℂ)) : Prop where
  nonempty : Y.Nonempty
  closed : ∃ I : Set (MvPolynomial (Fin n) ℂ), ∀ y, y ∈ Y ↔ ∀ p ∈ I, eval y p = 0
  irreducible : ∀ p q : MvPolynomial (Fin n) ℂ, (∀ y ∈ Y, eval y (p*q) = 0) →
    (∀ y ∈ Y, eval y p = 0) ∨ (∀ y ∈ Y, eval y q = 0)

/-- Local inverse to a coordinate projection on the smooth locus,
connectedness, density and regularity. The open-image property is
relative to the algebraic set. -/
structure SmoothAtlas (Y : Set (Fin n → ℂ)) where
  smooth : Set (Fin n → ℂ)
  sub : smooth ⊆ Y
  connected : IsPreconnected smooth
  dense : Y ⊆ closure smooth
  atlas : Ground.Atlas smooth
  regular : ∀ (p : MvPolynomial (Fin n) ℂ) u,
    AnalyticOnNhd ℂ (fun z => eval (atlas.map u z).val p) (atlas.domain u)
  j : smooth → Fin atlas.dim → Fin n
  coordinates : ∀ u z, z ∈ atlas.domain u → (atlas.map u z).val ∘ j u = z
  image : ∀ u z, z ∈ atlas.domain u →
    ∀ᶠ y in 𝓝 (atlas.map u z).val, y ∈ Y →
      ∃ w ∈ atlas.domain u, (atlas.map u w).val = y

def SmoothLoci : Prop :=
  ∀ {n : ℕ} (Y : Set (Fin n → ℂ)), Algebraic Y → Nonempty (SmoothAtlas Y)

abbrev ambient (x : Fin n → ℂ) := {z : Fin n → ℂ | z ∈ (univ : Set (Fin n → ℂ)) ∧
    ∀ f ∈ (relations x : Set _), evaluation z f = 0}

namespace SmoothAtlas
variable (a : SmoothAtlas Y) (u : a.smooth) (O : Set (Fin n → ℂ))

def chart (z : Fin a.atlas.dim → ℂ) := (a.atlas.map u z).val
def disk := a.atlas.domain u ∩ (a.chart u) ⁻¹' O
def point (z : a.disk u O) := a.chart u z.val

theorem cont : ContinuousOn (a.chart u) (a.atlas.domain u) :=
  continuous_subtype_val.comp_continuousOn (a.atlas.continuous u)

theorem op (hO : IsOpen O) : IsOpen (a.disk u O) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem ((a.atlas.op u).mem_nhds hz.1)
    (((a.cont u).continuousAt ((a.atlas.op u).mem_nhds hz.1)).preimage_mem_nhds
      (hO.mem_nhds hz.2))

theorem patch (hO : IsOpen O) (hu : u.val ∈ O) :
    ∀ᶠ y in 𝓝 u, y.val ∈ range (a.point u O) := by
  filter_upwards [a.atlas.cover u,continuous_subtype_val.continuousAt.preimage_mem_nhds
    (hO.mem_nhds hu)] with y hy ho
  obtain ⟨z,hz,hy⟩ := hy
  subst y
  exact ⟨⟨z,hz,ho⟩,rfl⟩

theorem germ (hO : IsOpen O) (z : a.disk u O) :
    ∀ᶠ y in 𝓝 (a.point u O z), y ∈ Y → y ∈ range (a.point u O) := by
  filter_upwards [a.image u _ z.property.1, hO.mem_nhds z.property.2] with y hy ho
  intro h
  obtain ⟨w,hw,he⟩ := hy h
  exact ⟨⟨w,hw,show a.chart u w ∈ O by rw [chart,he]; exact ho⟩,he⟩

def piece (ha : Algebraic Y) (sub : Y ⊆ locus x) (hO : IsOpen O) (hu : u.val ∈ O) :
    Piece Y where
  equations := ha.closed.choose
  cdk := ha.closed.choose_spec
  smooth := a.smooth
  connected := a.connected
  dense := a.dense
  atlas := a.atlas
  regular := a.regular
  m := a.atlas.dim
  j := a.j u
  disk := a.disk u O
  op := a.op u O hO
  point := a.point u O
  inverse z := a.coordinates u _ z.property.1
  continuous := continuousOn_iff_continuous_restrict.mp
    ((a.cont u).mono inter_subset_left)
  lands z := a.sub (a.atlas.map u z.val).property
  patch := ⟨u,a.patch u O hO hu⟩
  base := (relations x : Set (Poly (Fin n)))
  onBase z p hp := sub (a.sub (a.atlas.map u z.val).property) p hp
  regularOpen := univ
  openLocus := isOpen_univ
  rank _ := mem_univ _

end SmoothAtlas

variable (L : Mon.Systems) (x : Fin n → ℂ) (Y : Set (Fin n → ℂ))

/-- A marked Betti chart for the dual of one geometric variation.
Its restriction data are required at points of the chart, independently
of any algebraic subset, coordinate projection or slice. -/
structure Marking where
  U : Type
  [add : AddCommGroup U]
  [mod : Module ℂ U]
  e : Dual ℂ U
  d : WeightZero.Mark (ambient x) U e
  comparison : ∀ z (h : z ∈ d.chart), Nonempty (Mon.Geometric L
    (X := ↥(ambient x)) (n := n) {
      a := Subtype.val
      embedding := IsEmbedding.subtypeVal
      x := z
      neighbourhood := d.chart
      openSet := d.op
      inside := h } d)

attribute [instance] Marking.add Marking.mod

structure Patch (L : Mon.Systems) (x : Fin n → ℂ) (Y : Set (Fin n → ℂ)) where
  m : Marking L x
  O : Set (Fin n → ℂ)
  op : IsOpen O
  meets : (Y ∩ O).Nonempty
  inside : ∀ y : ambient x, y.val ∈ O → y ∈ m.d.chart
  localEq : ∀ y : ambient x, y.val ∈ O →
    (y.val ∈ Y ↔ m.d.first y ≤ LinearMap.ker m.e)

variable {L x Y}

theorem chart_of_patch (smooth : SmoothLoci) (ar : Mon.Arithmetic L) (sub : Y ⊆ locus x)
    (ha : Algebraic Y) (m : Patch L x Y) :
    ∃ a : Piece Y, Nonempty a.Slices := by
  obtain ⟨a⟩ := smooth _ ha
  obtain ⟨y,hY,hO⟩ := m.meets
  obtain ⟨z,hz,hs⟩ := mem_closure_iff.mp (a.dense hY) m.O m.op hO
  let u : a.smooth := ⟨z,hs⟩
  let P := a.piece u m.O ha sub m.op hz
  have hpoint (v : P.disk) : P.point v ∈ m.O := v.property.2
  let r : P.Branch := {
    U := m.m.U
    e := m.m.e
    d := m.m.d
    inside := fun v => m.inside _ (hpoint v)
    hodge := fun v => (m.localEq _ (hpoint v)).mp (P.lands v)
    localGerm := by
      intro v
      have h : Tendsto (fun q : P.ambient => q.val) (𝓝 (P.atPoint v)) (𝓝 (P.point v)) :=
        continuous_subtype_val.continuousAt
      filter_upwards [h.eventually (m.op.mem_nhds (hpoint v)),
        h.eventually (a.germ u m.O m.op v)] with q hq hq'
      exact fun h' => hq' ((m.localEq q hq).mpr h') }
  exact ⟨P,⟨Piece.slices r ar m.m.comparison⟩⟩

end TateToHodge.CDK
