import TateToHodge.RegularFlag

/-! # The comparison matrix with the unit adjoined

As a function of the original matrix it is block diagonal. We use an
actual unit in the matrix ring and evaluate on both types of columns.
-/
noncomputable section
namespace TateToHodge.Augment
open MatrixPeriods Matrix
variable {r : ℕ}

def block (A : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin (r+1)) (Fin (r+1)) ℂ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))

theorem block_mul (A B : Matrix (Fin r) (Fin r) ℂ) : block (A*B) = block A * block B := by
  unfold block
  let e : Fin r ⊕ Fin 1 ≃ Fin (r+1) := finSumFinEquiv
  let a := fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let b := fromBlocks B 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  refine Eq.trans ?_ (Matrix.reindexLinearEquiv_mul ℂ ℂ e e e a b).symm
  change _ = reindex e e (a*b)
  simp [a,b,fromBlocks_multiply,e]

theorem block_one (r : ℕ) : block (1 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  unfold block
  rw [fromBlocks_one]
  ext i j
  simp [Matrix.one_apply]

def unit (g : GroupOf r) : GroupOf (r+1) where
  val := block g.val
  inv := block g.inv
  val_inv := by rw [← block_mul,g.val_inv,block_one]
  inv_val := by rw [← block_mul,g.inv_val,block_one]

theorem unit_apply (g : GroupOf r) (i j : Fin r ⊕ Fin 1) :
    unit g (finSumFinEquiv i) (finSumFinEquiv j) =
      fromBlocks g.val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) i j := by
  change block g.val _ _ = _
  simp [block]

theorem final (g : GroupOf r) (j : Fin 1) :
    unit g (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inr j)) = 1 := by
  rw [unit_apply]
  simp

theorem upper (g : GroupOf r) (i j : Fin r) :
    unit g (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = g i j := by
  rw [unit_apply]
  rfl

end TateToHodge.Augment
