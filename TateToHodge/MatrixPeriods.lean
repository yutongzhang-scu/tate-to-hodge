import TateToHodge.PeriodField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Coordinates of the actual group of invertible complex matrices
We use every matrix entry exactly once. The open condition is det ≠ 0.
No variables for the inverse entries are added to the field of periods.
-/
noncomputable section
namespace TateToHodge.MatrixPeriods
open PeriodField Matrix MvPolynomial

abbrev GroupOf (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ
variable {n : ℕ}

def index (n : ℕ) : (Fin n × Fin n) ≃ Fin (n*n) :=
  Fintype.equivFinOfCardEq (by simp)

def entries (A : GroupOf n) (i : Fin (n*n)) :=
  A ((index n).symm i).1 ((index n).symm i).2

@[simp] theorem entry (A : GroupOf n) (i j : Fin n) : entries A (index n (i,j)) = A i j := by
  simp [entries]

def matrix (z : Fin (n*n) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => z (index n (i,j))

theorem matrix_entries (A : GroupOf n) : matrix (entries A) = A.val := by
  ext i j
  exact entry A i j

theorem injective : Function.Injective (entries (n := n)) := by
  intro A B he
  exact Units.ext ((matrix_entries A).symm.trans ((congrArg matrix he).trans (matrix_entries B)))

def determinant (n : ℕ) : Poly (Fin (n*n)) :=
  Matrix.det (Matrix.of fun (i j : Fin n) => (X (index n (i,j)) : Poly (Fin (n*n))))

theorem determinant_eval (z : Fin (n*n) → ℂ) :
    evaluation z (determinant n) = (matrix z).det := by
  unfold determinant
  rw [AlgHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact aeval_X _ _

theorem det_ne (g : GroupOf n) : evaluation (entries g) (determinant n) ≠ 0 := by
  rw [determinant_eval,matrix_entries]
  exact (Matrix.GeneralLinearGroup.det g).ne_zero

theorem realize (z : Fin (n*n) → ℂ) (h : evaluation z (determinant n) ≠ 0) :
    ∃ g : GroupOf n, entries g = z := by
  rw [determinant_eval] at h
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (matrix z) h,?_⟩
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := (index n).surjective i
  rw [entry]
  rfl

end TateToHodge.MatrixPeriods
