import Mathlib.LinearAlgebra.Prod

/-! # Normalized graph hyperplanes

The final coefficient of the augmented linear form is 1. -/
namespace TateToHodge.Graph

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The row on `W × K` obtained by adjoining the normalized last coordinate. -/
def normalizedRow (e : W →ₗ[K] K) : W × K →ₗ[K] K :=
  e.comp (LinearMap.fst K W K) + LinearMap.snd K W K

end TateToHodge.Graph
