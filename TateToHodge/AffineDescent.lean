import TateToHodge.SliceDescent
import TateToHodge.PolynomialDescent

/-! # Descent of the affine Zariski closure
For each degree, the equations form a finite-dimensional coefficient space.
The dense chart identifies their scalar extension. The common zero set
then descends coefficient-by-coefficient.
-/

namespace TateToHodge.AffineDescent
open SliceDescent PolynomialDescent FieldOfDefinition TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}

noncomputable def baseEval (d : ℕ) (y : Fin n → K) :
    PolynomialPiece (k := k) n d →ₗ[k] K :=
  (evaluationOver K n d y).restrictScalars k |>.comp
    ((polynomialPieceBaseChangeEquiv (k := k) (K := K) n d).toLinearMap.restrictScalars k |>.comp
      (TensorProduct.mk k K (PolynomialPiece (k := k) n d) 1))

theorem baseEval_eq (d : ℕ) (y : Fin n → K) :
    baseEval (k := k) d y =
    (MvPolynomial.aeval y : MvPolynomial (Fin n) k →ₐ[k] K).toLinearMap.comp
      (PolynomialPiece (k := k) n d).subtype := by
  apply Basis.ext (b := polynomialPieceBasis k n d)
  intro m
  simp [baseEval, evaluationOver, MvPolynomial.aeval_monomial]

noncomputable def evalAfter (d : ℕ) (y : Fin n → K) :
    (K ⊗[k] PolynomialPiece (k := k) n d) →ₗ[K] K :=
  (evaluationOver K n d y).comp
    (polynomialPieceBaseChangeEquiv (k := k) (K := K) n d).toLinearMap

theorem evalAfter_tmul (d : ℕ) (y : Fin n → K) (c : K)
    (p : PolynomialPiece (k := k) n d) :
    evalAfter d y (c ⊗ₜ[k] p) = c * baseEval d y p := by
  rw [show c ⊗ₜ[k] p = c • ((1 : K) ⊗ₜ[k] p) by
    rw [TensorProduct.smul_tmul']
    simp]
  simp [evalAfter, baseEval, Algebra.smul_def]

theorem evalAfter_baseChange_eq_zero (d : ℕ) (S : Set (Fin n → k))
    (y : Fin n → K) (h : ∀ p ∈ vanishingEquations (k := k) n d S,
      baseEval d y p = 0) :
    ∀ t ∈ (vanishingEquations (k := k) n d S).baseChange K,
      evalAfter d y t = 0 := by
  let E := vanishingEquations (k := k) n d S
  have hs : E = Submodule.span k {p | p ∈ E} := by
    apply le_antisymm
    · intro p hp
      exact Submodule.subset_span hp
    · apply Submodule.span_le.mpr
      intro p hp
      exact hp
  change ∀ t ∈ E.baseChange K, evalAfter d y t = 0
  rw [hs, Submodule.baseChange_span]
  intro t ht
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
  · intro x hx
    rcases hx with ⟨p,hp,rfl⟩
    change evalAfter d y ((1 : K) ⊗ₜ[k] p) = 0
    rw [evalAfter_tmul]
    simp [h p (by simpa using hp)]
  · simp
  · intro x z _ _ hx hz
    simp only [map_add, hx, hz, zero_add]
  · intro c x _ hx
    simp only [map_smul, hx, smul_zero]

/-- A closed affine set is its full vanishing locus. -/
def ZariskiClosedPoints (Y : Set (Fin n → K)) : Prop :=
  ∀ y, (∀ d f, f ∈ SliceDescent.equations (n := n) (d := d) Y →
      evaluationOver K n d y f = 0) → y ∈ Y

/-- A common zero set is defined over k by equations with coefficients in k. -/
def DefinedOverK (Y : Set (Fin n → K)) : Prop :=
  ∃ S : Set (Fin n → k), ∀ y,
    (y ∈ Y ↔ ∀ d p, p ∈ vanishingEquations (k := k) n d S →
      baseEval (k := k) (K := K) d y p = 0)

theorem descend {Y : Set (Fin n → K)} (hclosed : ZariskiClosedPoints (n := n) Y)
    (hdesc : SliceDescent.Descends k Y) : DefinedOverK (k := k) Y := by
  refine ⟨SliceDescent.rationalPoints k Y, fun y => ?_⟩
  constructor
  · intro hy d p hp
    have ht : (1 : K) ⊗ₜ[k] p ∈
        (vanishingEquations (k := k) n d
          (SliceDescent.rationalPoints k Y)).baseChange K :=
      Submodule.tmul_mem_baseChange_of_mem (p := vanishingEquations (k := k) n d
        (SliceDescent.rationalPoints k Y)) (m := p) 1 hp
    have heq := (hdesc d).symm
    have hm : polynomialPieceBaseChangeEquiv (k := k) (K := K) n d
        ((1 : K) ⊗ₜ[k] p) ∈ SliceDescent.equations (n := n) (d := d) Y := by
      rw [← heq]
      exact Submodule.mem_map.mpr ⟨_,ht,rfl⟩
    have hmeq := hm
    simp only [SliceDescent.equations, FieldOfDefinition.commonKernel,
      Submodule.mem_iInf, LinearMap.mem_ker] at hmeq
    have hf : evaluationOver K n d y
        (polynomialPieceBaseChangeEquiv (k := k) (K := K) n d
          ((1 : K) ⊗ₜ[k] p)) = 0 := hmeq ⟨y,hy⟩
    have hv : evalAfter d y ((1 : K) ⊗ₜ[k] p) = 0 := hf
    rw [evalAfter_tmul] at hv
    simpa using hv
  · intro hy
    apply hclosed y
    intro d f hf
    obtain ⟨t,ht,rfl⟩ := Submodule.mem_map.mp ((hdesc d).symm ▸ hf)
    exact evalAfter_baseChange_eq_zero d (SliceDescent.rationalPoints k Y) y
      (fun p hp => hy d p hp) t ht

theorem zeroSet {Y : Set (Fin n → K)} (h : DefinedOverK (k := k) Y) :
    ∃ S : Set (MvPolynomial (Fin n) k), ∀ y, y ∈ Y ↔
      ∀ p ∈ S, (MvPolynomial.aeval y : MvPolynomial (Fin n) k →ₐ[k] K) p = 0 := by
  obtain ⟨T,hT⟩ := h
  refine ⟨{p | ∃ d, ∃ q ∈ vanishingEquations n d T, q.val = p}, ?_⟩
  intro y
  rw [hT]
  constructor
  · rintro h _ ⟨d,q,hq,rfl⟩
    have hv := h d q hq
    rw [baseEval_eq] at hv
    exact hv
  · intro h d p hp
    rw [baseEval_eq]
    exact h p.val ⟨d,p,hp,rfl⟩

end TateToHodge.AffineDescent
