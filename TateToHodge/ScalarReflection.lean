import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Descent from an extended field

The finite-dimensional linear-algebra step used at the end of the Tate-to-Hodge
argument is valid for arbitrary vector spaces: if a rational vector becomes a
linear combination of vectors from a rational subspace after extending scalars
to a field, it was already in that subspace. The proof is by applying the
quotient map and using faithful flatness of a field extension.
-/

namespace TateToHodge.ScalarReflection

open scoped TensorProduct

variable {K L V : Type*}
variable [Field K] [Field L] [Algebra K L]
variable [AddCommGroup V] [Module K V]

/-- Scalar extension to `L` reflects membership in a `K`-subspace.

The tensor factors are ordered as `L ⊗[K] V`, so the scalar extension of `x`
is `1 ⊗ₜ x`. The generators `1 ⊗ₜ a` for `a ∈ A` span the scalar extension
of `A` over `L`.
-/
theorem tensorExtension_span_reflection (A : Submodule K V) (x : V)
    (hx : (1 : L) ⊗ₜ[K] x ∈
      Submodule.span L (Set.range fun a : A => (1 : L) ⊗ₜ[K] (a : V))) :
    x ∈ A := by
  letI : Module.Flat K L := inferInstance
  letI : IsLocalHom (algebraMap K L) := by
    constructor
    intro a ha
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    exact ha.ne_zero (by simp [hzero])
  letI : Module.FaithfullyFlat K L :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom

  let quotientMap : L ⊗[K] V →ₗ[L] L ⊗[K] (V ⧸ A) :=
    TensorProduct.AlgebraTensorModule.lTensor L L A.mkQ

  have hspan :
      Submodule.span L (Set.range fun a : A => (1 : L) ⊗ₜ[K] (a : V)) ≤
        LinearMap.ker quotientMap := by
    apply Submodule.span_le.2
    rintro _ ⟨a, rfl⟩
    simp [quotientMap]

  have hquotientZero : quotientMap ((1 : L) ⊗ₜ[K] x) = 0 :=
    LinearMap.mem_ker.mp (hspan hx)

  have hTensorZero : (1 : L) ⊗ₜ[K] A.mkQ x = 0 := by
    simpa [quotientMap] using hquotientZero

  have hMkInjective :
      Function.Injective (TensorProduct.mk K L (V ⧸ A) (1 : L)) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (M := V ⧸ A)
  have hClassZero : A.mkQ x = 0 := by
    apply hMkInjective
    simpa using hTensorZero

  rw [← Submodule.ker_mkQ (p := A)]
  exact LinearMap.mem_ker.mpr hClassZero

end TateToHodge.ScalarReflection
