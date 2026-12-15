import TateToHodge.MovingApplication
import TateToHodge.EtaleCycles

/-! # Theorem 1.1 in a fixed codimension

The two applications of the arithmetic hypotheses use the same interface
on compatible systems. The other theorem parameters are the geometric
and cohomological background. No family with a slice comparison or
constant system carrying the orbit estimates is supplied by the caller.
-/
noncomputable section
namespace TateToHodge.Manuscript
open Geometry TensorProduct
variable {p : ℕ} {X : Variety ℂ} (t : Theory p) {L : Mon.Systems}

/-- Corollary 4.1, without the Tate hypothesis. -/
theorem HLnumber (ar : Mon.Arithmetic L) (constant : ConstantTheory L t)
    (M : Model X) (v : t.hodge X) :
    ∃ (D : IntermediateField M.E Ω) (h : FiniteDimensional M.E D),
      ∀ σ, t.rho (M.extend D h) σ (scalar p X v.val) = scalar p X v.val :=
  t.HLnumber (t.constants (constant_systems ar constant)) M v.val v.property

/-- Corollary 4.2, without Tate or the constant-family comparison. -/
theorem MS (ar : Mon.Arithmetic L) (spread : SpreadingOut) (smooth : CDK.SmoothLoci)
    (models : NumberFieldDescent) (split : Semisimplicity t)
    (relative : Variations L t) (v : t.hodge X) :
    ∃ (Y : Variety ℂ) (_M : Model Y) (i : X.hom Y) (w : B p Y), w ∈ t.hodge Y ∧
      Variety.pullbackBetti (2*p) i w = v.val :=
  t.MS (t.families (moving_systems ar spread relative smooth models split)) _ v.property

/-- The explicit descent witness. We retain the map, the Hodge
lift, the field extension, its Galois fixedness and the finite rational
combination on that same base-changed model. -/
theorem descend (ar : Mon.Arithmetic L) (spread : SpreadingOut) (smooth : CDK.SmoothLoci)
    (models : NumberFieldDescent) (split : Semisimplicity t)
    (relative : Variations L t) (constant : ConstantTheory L t)
    (tate : ∀ {Y : Variety ℂ} (m : Model Y), Function.Surjective (t.cycle2 m))
    (X : Variety ℂ) (v : t.hodge X) :
    ∃ (Y : Variety ℂ) (M : Model Y) (i : X.hom Y) (w : t.hodge Y)
      (D : IntermediateField M.E Ω) (h : FiniteDimensional M.E D)
      (c : (M.extend D h).Y.Cycle p →₀ ℚ),
      Variety.pullbackBetti (2*p) i w.val = v.val ∧
      (∀ σ, t.rho (M.extend D h) σ (scalar p Y w.val) = scalar p Y w.val) ∧
      (c.sum fun z a => a • t.cl Y (t.base (M.extend D h) z)) = w.val ∧
      (c.sum fun z a => a • t.cl X (t.pull i (t.base (M.extend D h) z))) = v.val := by
  obtain ⟨Y,M,i,u,hu,hi⟩ := MS t ar spread smooth models split relative v
  let w : t.hodge Y := ⟨u,hu⟩
  obtain ⟨D,h,hfix⟩ := HLnumber t ar constant M w
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (t.on_model (M.extend D h) w.val hfix (tate (M.extend D h)))
  refine ⟨Y,M,i,w,D,h,c,hi,hfix,hc,?_⟩
  rw [← t.pull_model, hc]
  exact hi

/-- Fixed-codimension Tate surjectivity implies algebraicity of each
rational Hodge class. The Chow and Betti maps use the same codimension. -/
theorem mainH (ar : Mon.Arithmetic L) (spread : SpreadingOut) (smooth : CDK.SmoothLoci)
    (models : NumberFieldDescent) (split : Semisimplicity t)
    (relative : Variations L t) (constant : ConstantTheory L t)
    (tate : ∀ {Y : Variety ℂ} (m : Model Y), Function.Surjective (t.cycle2 m))
    (X : Variety ℂ) (v : X.Betti (2*p)) (h : (1:ℂ) ⊗ₜ[ℚ] v ∈ t.F X p) :
    v ∈ Submodule.span ℚ (Set.range (t.cl X)) := by
  obtain ⟨Y,M,i,w,D,hD,c,_,_,_,hc⟩ :=
    descend t ar spread smooth models split relative constant tate X ⟨v,h⟩
  change (c.sum fun z a => a • t.cl X (t.pull i (t.base (M.extend D hD) z))) = v at hc
  rw [← hc]
  unfold Finsupp.sum
  apply Submodule.sum_mem
  intro z _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

/-- The surjectivity formulation of Theorem 1.1. The result holds for
every relation killed by the Betti cycle class, including ordinary
rational equivalence. -/
theorem mainH_surjective (ar : Mon.Arithmetic L) (spread : SpreadingOut)
    (smooth : CDK.SmoothLoci) (models : NumberFieldDescent) (split : Semisimplicity t)
    (relative : Variations L t) (constant : ConstantTheory L t)
    (tate : ∀ {Y : Variety ℂ} (m : Model Y), Function.Surjective (t.cycle2 m))
    (X : Variety ℂ) (R : Submodule ℤ (X.Cycle p)) (hR : R ≤ LinearMap.ker (t.cl X)) :
    Function.Surjective (t.bettiCycle X R hR) :=
  (t.betti_surjective_iff X R hR).mpr
    (mainH t ar spread smooth models split relative constant tate X)

/-- Theorem 1.1, with the hypothesis quantified over all number fields
in the chosen algebraic closure and every smooth projective variety over
such a field. The target of the Tate map is the fixed subspace of twisted
dyadic étale cohomology, constructed on the big étale site. -/
theorem theorem11 {a : Etale.Classes p} (b : Etale.Comparison t a)
    (ar : Mon.Arithmetic L) (spread : SpreadingOut) (smooth : CDK.SmoothLoci)
    (models : NumberFieldDescent) (split : Semisimplicity t)
    (relative : Variations L t) (constant : ConstantTheory L t)
    (tate : ∀ {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [Algebra K Ω]
      (Y : Variety K), Function.Surjective (b.cycle Y))
    (X : Variety ℂ) (v : X.Betti (2*p)) (h : (1:ℂ) ⊗ₜ[ℚ] v ∈ t.F X p) :
    v ∈ Submodule.span ℚ (Set.range (t.cl X)) :=
  mainH t ar spread smooth models split relative constant (b.tate_iff.mp tate) X v h

/-- The equivalent Chow-surjectivity conclusion. Both Chow groups
are quotients by the submodules generated by principal cycles. -/
theorem theorem11_surjective {a : Etale.Classes p} (b : Etale.Comparison t a)
    (ar : Mon.Arithmetic L) (spread : SpreadingOut) (smooth : CDK.SmoothLoci)
    (models : NumberFieldDescent) (split : Semisimplicity t)
    (relative : Variations L t) (constant : ConstantTheory L t)
    (tate : ∀ {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [Algebra K Ω]
      (Y : Variety K), Function.Surjective (b.cycle Y))
    (X : Variety ℂ) :
    Function.Surjective (t.bettiCycle X (X.rationalEquivalence p) (t.vanishes X)) :=
  (t.betti_surjective_iff X _ (t.vanishes X)).mpr
    (theorem11 t b ar spread smooth models split relative constant tate X)

/-- The geometric conclusion with the cycle class map eliminated from
the conclusion. Each summand in algebraicSpace is a restriction kernel. -/
theorem theorem11_support {a : Etale.Classes p} (b : Etale.Comparison t a)
    (ar : Mon.Arithmetic L) (spread : SpreadingOut) (smooth : CDK.SmoothLoci)
    (models : NumberFieldDescent) (split : Semisimplicity t)
    (relative : Variations L t) (constant : ConstantTheory L t)
    (tate : ∀ {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [Algebra K Ω]
      (Y : Variety K), Function.Surjective (b.cycle Y))
    (X : Variety ℂ) : t.hodge X = X.algebraicSpace p := by
  refine le_antisymm ?_ (t.algebraic_le X)
  rw [← t.algebraic_space X]
  exact fun v hv => theorem11 t b ar spread smooth models split relative constant tate X v hv

/-- Expanded formulation. The comparison image has a closed Čech
representative with all form degrees at least p. The rational cycle
in the conclusion has finite support among prime subvarieties. -/
theorem theorem11_cocycle {a : Etale.Classes p} (b : Etale.Comparison t a)
    (ar : Mon.Arithmetic L) (spread : SpreadingOut) (smooth : CDK.SmoothLoci)
    (models : NumberFieldDescent) (split : Semisimplicity t)
    (relative : Variations L t) (constant : ConstantTheory L t)
    (tate : ∀ {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [Algebra K Ω]
      (Y : Variety K), Function.Surjective (b.cycle Y))
    (X : Variety ℂ) (v : X.Betti (2*p))
    (z : (t.deRham X).cover.totalComplex.cycles (2*p))
    (hz : ∀ i j : ℕ, j < p → z.val i j = 0)
    (image : ((t.deRham X).cover.totalComplex.boundaries (2*p)).mkQ z =
      (t.deRham X).compare ((1:ℂ) ⊗ₜ[ℚ] v)) :
    ∃ c : X.PrimeCycle p →₀ ℚ, (c.sum fun u a => a • t.prime X u) = v := by
  apply (Variety.rational_cycle_iff _ _).mp
  apply theorem11 t b ar spread smooth models split relative constant tate X
  apply ((t.deRham X).mem_iff _ _).mpr
  exact ⟨z,fun i j h => hz i j (by omega),image⟩

theorem HLTate (ar : Mon.Arithmetic L) (spread : SpreadingOut) (smooth : CDK.SmoothLoci)
    (models : NumberFieldDescent) (split : Semisimplicity t)
    (relative : Variations L t) (constant : ConstantTheory L t) :
    t.Tate → t.Hodge := fun ht => mainH t ar spread smooth models split relative constant ht

end TateToHodge.Manuscript
