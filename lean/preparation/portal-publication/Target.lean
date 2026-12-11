import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand

def wishpool_target_prop : Prop := by
  classical
  let rueppel : PowerSeries ℤ :=
    PowerSeries.mk fun m => if ∃ k : ℕ, m = 2 ^ k - 1 then 1 else 0
  let reciprocalAtSquare : PowerSeries ℤ :=
    PowerSeries.subst (PowerSeries.X ^ 2) (PowerSeries.invOfUnit rueppel 1)
  let series : PowerSeries ℤ := 1 - PowerSeries.X + PowerSeries.X ^ 2 * reciprocalAtSquare
  exact ∀ n : ℕ,
    (Matrix.of (fun i j : Fin (n + 1) =>
      PowerSeries.coeff (i.val + j.val) series)).det % 2 =
      if n % 8 = 1 ∨ n % 8 = 6 then 0 else 1
