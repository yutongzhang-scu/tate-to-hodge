import Mathlib.RingTheory.MvPolynomial
import TateToHodge.FieldOfDefinition

/-!
# Descent of bounded-degree polynomial vanishing equations

The last paragraph of the proof of Theorem `HL` descends the equations of a
closed locus degree by degree, using its Zariski-dense set of `k`-points. This
file proves the finite-dimensional coefficient-field step for actual
multivariate polynomials. The density assertion and its geometric application
remain separate inputs.
-/

namespace TateToHodge.PolynomialDescent

open MvPolynomial
open TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The bounded-degree polynomial piece over an arbitrary coefficient field. -/
abbrev PolynomialPieceOver (R : Type*) [Field R] (n d : ℕ) :=
  MvPolynomial.restrictTotalDegree (Fin n) R d

def boundedMonomials (n d : ℕ) : Set (Fin n →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}

/-- The monomial basis of the bounded-degree polynomial piece. -/
noncomputable def polynomialPieceBasis (R : Type*) [Field R] (n d : ℕ) :
    Basis (boundedMonomials n d) R (PolynomialPieceOver R n d) := by
  unfold PolynomialPieceOver MvPolynomial.restrictTotalDegree
  exact MvPolynomial.basisRestrictSupport (R := R) (boundedMonomials n d)

@[simp]
theorem polynomialPieceBasis_apply_coe (R : Type*) [Field R]
    (n d : ℕ) (m : boundedMonomials n d) :
    ((polynomialPieceBasis R n d m : PolynomialPieceOver R n d) :
      MvPolynomial (Fin n) R) = MvPolynomial.monomial m.1 1 := by
  change Submodule.subtype (MvPolynomial.restrictSupport R
      (boundedMonomials n d))
      ((Finsupp.supportedEquivFinsupp (M := R) (R := R)
        (boundedMonomials n d)).symm (Finsupp.single m 1)) =
    MvPolynomial.monomial m.1 1
  classical
  simp only [Submodule.subtype_apply,
    Finsupp.supportedEquivFinsupp_symm_apply_coe]
  rw [Finsupp.extendDomain_eq_embDomain_subtype,
    Finsupp.embDomain_single]
  rfl

/-- Bounded-degree polynomials commute with scalar extension. This is the
finite-dimensional bridge between the k-equation space in the previous
theorem and actual polynomials with coefficients in K. -/
noncomputable def polynomialPieceBaseChangeEquiv (n d : ℕ) :
    K ⊗[k] PolynomialPieceOver k n d ≃ₗ[K] PolynomialPieceOver K n d := by
  exact (polynomialPieceBasis k n d).baseChange K |>.equiv
    (polynomialPieceBasis K n d) (Equiv.refl (boundedMonomials n d))

@[simp]
theorem polynomialPieceBaseChangeEquiv_tmul_monomial
    (n d : ℕ) (m : boundedMonomials n d) (c : K) :
    polynomialPieceBaseChangeEquiv (k := k) (K := K) n d
      (c ⊗ₜ[k] (polynomialPieceBasis k n d) m) =
        c • (polynomialPieceBasis K n d) m := by
  calc
    polynomialPieceBaseChangeEquiv (k := k) (K := K) n d
        (c ⊗ₜ[k] (polynomialPieceBasis k n d) m) =
      polynomialPieceBaseChangeEquiv (k := k) (K := K) n d
        (c • ((1 : K) ⊗ₜ[k] (polynomialPieceBasis k n d) m)) := by
          congr 1
          change c ⊗ₜ[k] (polynomialPieceBasis k n d) m =
            c • ((1 : K) ⊗ₜ[k] (polynomialPieceBasis k n d) m)
          rw [TensorProduct.smul_tmul']
          simp
    _ = c • (polynomialPieceBasis K n d) m := by
          rw [map_smul]
          congr 1
          simpa only [Basis.baseChange_apply] using
            (Basis.equiv_apply
              (b := (polynomialPieceBasis k n d).baseChange K)
              (b' := polynomialPieceBasis K n d)
              (e := Equiv.refl (boundedMonomials n d)) m)

@[simp]
theorem polynomialPieceBaseChangeEquiv_baseChangeBasis
    (n d : ℕ) (m : boundedMonomials n d) :
    polynomialPieceBaseChangeEquiv (k := k) (K := K) n d
      ((polynomialPieceBasis k n d).baseChange K m) =
        (polynomialPieceBasis K n d) m := by
  simp [Basis.baseChange_apply]

/-- Evaluation on the bounded-degree polynomial space over any coefficient
field. -/
noncomputable def evaluationOver (R : Type*) [Field R]
    (n d : ℕ) (a : Fin n → R) :
    PolynomialPieceOver R n d →ₗ[R] R :=
  (MvPolynomial.aeval a).toLinearMap.comp
    (MvPolynomial.restrictTotalDegree (Fin n) R d).subtype

/-- The finite-dimensional space of polynomials in `n` variables of total
degree at most `d`. -/
abbrev PolynomialPiece (n d : ℕ) :=
  MvPolynomial.restrictTotalDegree (Fin n) k d

/-- Evaluation at a `k`-rational point, restricted to the degree-bounded
polynomial space. -/
noncomputable def evaluation (n d : ℕ) (a : Fin n → k) :
    PolynomialPiece (k := k) n d →ₗ[k] k :=
  evaluationOver k n d a

/-- Evaluation after extending both polynomial coefficients and the
coordinates of a rational point from `k` to `K`. -/
noncomputable def evaluationAfterBaseChange (n d : ℕ) (a : Fin n → k) :
    (K ⊗[k] PolynomialPiece (k := k) n d) →ₗ[K] K :=
  (evaluationOver K n d (fun i => algebraMap k K (a i))).comp
    (polynomialPieceBaseChangeEquiv (k := k) (K := K) n d).toLinearMap

/-- The actual polynomial evaluation on the extended coefficient space is
exactly the scalar extension of evaluation at the original rational point. -/
theorem evaluationAfterBaseChange_eq_extended (n d : ℕ) (a : Fin n → k) :
    evaluationAfterBaseChange (k := k) (K := K) n d a =
      FieldOfDefinition.extendLinearFunctional (k := k) (K := K)
        (evaluation (k := k) n d a) := by
  apply Basis.ext (b := (polynomialPieceBasis k n d).baseChange K)
  intro m
  simp [evaluationAfterBaseChange, evaluation, evaluationOver,
    FieldOfDefinition.extendLinearFunctional]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [← map_pow]
  rw [← map_finsuppProd (algebraMap k K) m.1 (fun i e => a i ^ e)]
  simp only [RingHom.id_apply, map_one, one_mul]
  rw [← Algebra.algebraMap_eq_smul_one (R := k) (A := K)]

/-- Polynomials in the degree-`d` piece that vanish on every point of `S`. -/
noncomputable def vanishingEquations (n d : ℕ) (S : Set (Fin n → k)) :
    Submodule k (PolynomialPiece (k := k) n d) :=
  FieldOfDefinition.commonKernel (fun a : S =>
    evaluation (k := k) n d a.1)

/-- The polynomial ideal of a family of rational points. This is the
intersection of the kernels of their evaluation homomorphisms. -/
def vanishingIdeal (n : ℕ) (S : Set (Fin n → k)) :
    Ideal (MvPolynomial (Fin n) k) :=
  ⨅ a : S, RingHom.ker (MvPolynomial.aeval a.1)

/-- Restricting the vanishing ideal to the finite-dimensional degree-`d`
piece recovers exactly the linear equation space used for coefficient
descent. -/
theorem vanishingEquations_eq_ideal_comap (n d : ℕ) (S : Set (Fin n → k)) :
    vanishingEquations (k := k) n d S =
      Submodule.comap
        (MvPolynomial.restrictTotalDegree (Fin n) k d).subtype
        ((vanishingIdeal (k := k) n S).restrictScalars k) := by
  classical
  ext p
  simp [vanishingEquations, FieldOfDefinition.commonKernel,
    Submodule.mem_iInf, LinearMap.mem_ker, evaluation, evaluationOver, vanishingIdeal,
    Ideal.mem_iInf, RingHom.mem_ker, Submodule.mem_comap,
    Submodule.restrictScalars_mem]

/-- Extending scalars commutes with the equations of vanishing on any family
of rational points, in each bounded degree. This is the algebraic coefficient
descent step used after Zariski density in Theorem `HL`. -/
theorem vanishingEquations_baseChange (n d : ℕ) (S : Set (Fin n → k)) :
    (vanishingEquations (k := k) n d S).baseChange K =
      FieldOfDefinition.extendedCommonKernel (k := k) (K := K)
        (fun a : S => evaluation (k := k) n d a.1) := by
  classical
  letI : FiniteDimensional k (PolynomialPiece (k := k) n d) := by
    unfold PolynomialPiece
    infer_instance
  exact FieldOfDefinition.commonKernel_baseChange
    (k := k) (K := K) (fun a : S => evaluation (k := k) n d a.1)

/-- An element of the scalar-extended equation space is exactly a tensor
annihilated by every scalar-extended evaluation equation. -/
theorem mem_vanishingEquations_baseChange_iff
    (n d : ℕ) (S : Set (Fin n → k))
    (x : K ⊗[k] (PolynomialPiece (k := k) n d)) :
    x ∈ (vanishingEquations (k := k) n d S).baseChange K ↔
      ∀ a : S,
        FieldOfDefinition.extendLinearFunctional (k := k) (K := K)
          (evaluation (k := k) n d a.1) x = 0 := by
  rw [vanishingEquations_baseChange (k := k) (K := K) n d S]
  simp only [FieldOfDefinition.extendedCommonKernel, Submodule.mem_iInf,
    LinearMap.mem_ker]

/-- On a simple tensor, a rational vanishing equation extends by applying the
coefficient embedding to its value. -/
@[simp]
theorem extended_evaluation_tmul (n d : ℕ) (S : Set (Fin n → k))
    (a : S) (c : K) (p : PolynomialPiece (k := k) n d) :
    FieldOfDefinition.extendLinearFunctional (k := k) (K := K)
      (evaluation (k := k) n d a.1) (c ⊗ₜ[k] p) =
        c * algebraMap k K (evaluation (k := k) n d a.1 p) := by
  exact FieldOfDefinition.extendLinearFunctional_tmul
    (k := k) (K := K) (evaluation (k := k) n d a.1) c p

end TateToHodge.PolynomialDescent
