import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Basic

/-- The Motzkin path weight polynomial (M_{n,k}(t)), using recurrence (1.1).
Horizontal steps at every height have weight X. -/
noncomputable def CiglerConj14.motzkin : ℕ → ℕ → Polynomial ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => Polynomial.X * motzkin n 0 + motzkin n 1
  | n + 1, k + 1 =>
      motzkin n k + Polynomial.X * motzkin n (k + 1) + motzkin n (k + 2)

/-- The shift-two Hankel determinant in equation (1.4). -/
noncomputable def CiglerConj14.hankel (k n : ℕ) : Polynomial ℤ :=
  (Matrix.of fun i j : Fin n => motzkin (2 + i.val + j.val) k).det

/-- arXiv:2204.09910v4, Conjecture 1.4, the vanishing clause after (1.33). -/
def wishpool_target_prop : Prop :=
  ∀ k n : ℕ, 0 < k →
    n % (k + 1) ≠ 0 → n % (k + 1) ≠ k - 1 → n % (k + 1) ≠ k →
    CiglerConj14.hankel k n = 0
