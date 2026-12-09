import Target
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring

open Polynomial
open CiglerConj14

private abbrev R := Polynomial ℤ

private noncomputable def p : ℕ → Polynomial R
  | 0 => 1
  | 1 => X - C (X : R)
  | a + 2 => (X - C (X : R)) * p (a + 1) - p a

private theorem p_monic_degree (a : ℕ) : (p a).Monic ∧ (p a).natDegree = a := by
  induction a using Nat.twoStepInduction with
  | zero => simp [p]
  | one => exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | more a ha hb =>
    let u : Polynomial R := X - C (X : R)
    have hu : u.Monic := monic_X_sub_C _
    have degree : (u * p (a + 1)).natDegree = a + 2 := by
      rw [hu.natDegree_mul hb.1, hb.2, natDegree_X_sub_C]
      omega
    have lt : (p a).natDegree < (u * p (a + 1)).natDegree := by
      rw [ha.2, degree]
      omega
    have after : (u * p (a + 1) - p a).natDegree = a + 2 :=
      (natDegree_sub_eq_left_of_natDegree_lt lt).trans degree
    change (u * p (a + 1) - p a).Monic ∧ (u * p (a + 1) - p a).natDegree = a + 2
    refine ⟨?_, after⟩
    change (u * p (a + 1) - p a).coeff
      (u * p (a + 1) - p a).natDegree = 1
    rw [after, coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega : (p a).natDegree < a + 2),
      sub_zero, ← degree]
    exact (hu.mul hb.1).coeff_natDegree

private theorem p_add (a b : ℕ) :
    p (a + b + 2) = p (a + 1) * p (b + 1) - p a * p b := by
  induction b using Nat.twoStepInduction with
  | zero =>
    simp only [p]
    ring
  | one =>
    rw [show a + 1 + 2 = (a + 1) + 2 by rfl, p]
    change (X - C (X : R)) * p (a + 2) - p (a + 1) =
      p (a + 1) * p 2 - p a * p 1
    rw [show p (a + 2) = (X - C (X : R)) * p (a + 1) - p a from rfl]
    simp only [p]
    ring
  | more b hb hb' =>
    rw [show a + (b + 2) + 2 = (a + b + 2) + 2 by omega, p]
    rw [show a + b + 2 + 1 = a + (b + 1) + 2 by omega, hb', hb]
    rw [show p (b + 2 + 1) = (X - C (X : R)) * p (b + 2) - p (b + 1) from rfl,
      show p (b + 2) = (X - C (X : R)) * p (b + 1) - p b from rfl]
    ring

private theorem p_dvd (k a : ℕ) (hk : 0 < k) : p k ∣ p (a * (k + 1) + k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    let j := a * (k + 1) + k
    have hj : j - 1 + 1 = j := by dsimp [j]; omega
    have index : (a + 1) * (k + 1) + k = (j - 1) + k + 2 := by
      rw [Nat.add_mul]
      dsimp [j]
      omega
    rw [index, p_add, hj]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right (dvd_refl _) _)

private noncomputable def moment : Polynomial R →ₗ[R] R :=
  Polynomial.lsum (fun d => LinearMap.mulRight R (motzkin d 0))

private theorem moment_monomial (d : ℕ) (c : R) :
    moment (Polynomial.monomial d c) = c * motzkin d 0 := by
  change (Polynomial.monomial d c).sum
    (fun n coefficient => coefficient * motzkin n 0) = _
  exact Polynomial.sum_monomial_index c (fun n coefficient => coefficient * motzkin n 0)
    (zero_mul _)

private theorem moment_power (n : ℕ) : moment (X ^ n) = motzkin n 0 := by
  rw [X_pow_eq_monomial, moment_monomial, one_mul]

private theorem moment_C_mul (c : R) (f : Polynomial R) :
    moment (C c * f) = c * moment f := by
  simpa only [smul_eq_C_mul, smul_eq_mul] using moment.map_smul c f

private theorem moment_column (k n : ℕ) : moment (X ^ n * p k) = motzkin n k := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => simpa only [p, mul_one] using moment_power n
  | one =>
    rw [show X ^ n * p 1 = X ^ (n + 1) - C (X : R) * X ^ n by
      rw [p, pow_succ]; ring, map_sub, moment_C_mul, moment_power, moment_power]
    rw [motzkin]
    ring
  | more k ha hb =>
    rw [show X ^ n * p (k + 2) =
        X ^ (n + 1) * p (k + 1) - C (X : R) * (X ^ n * p (k + 1)) -
          X ^ n * p k by rw [p, pow_succ]; ring,
      map_sub, map_sub, moment_C_mul, ha, hb, hb]
    rw [motzkin]
    ring

private theorem motzkin_above (n k : ℕ) (h : n < k) : motzkin n k = 0 := by
  induction n generalizing k with
  | zero => simp [motzkin, show k ≠ 0 by omega]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [motzkin, ih k (by omega), ih (k + 1) (by omega),
        ih (k + 2) (by omega), mul_zero, add_zero]

/-- A monic quotient of orthogonal polynomials supplies a Hankel kernel vector. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro k n hk hr0 hr₁ hr₂
  classical
  let q := k + 1
  let r := n % q
  let a := n / q
  let j := a * q + k
  have modBound : r < q := Nat.mod_lt _ (by dsimp [q]; omega)
  have splitIndex : r + a * q = n := by simpa [r, a, Nat.mul_comm] using Nat.mod_add_div n q
  have jLower : n + 2 ≤ j := by
    change r ≠ 0 at hr0
    change r ≠ k - 1 at hr₁
    change r ≠ k at hr₂
    dsimp [j, q] at *
    omega
  have jUpper : j < n + k := by
    change r ≠ 0 at hr0
    dsimp [j]
    omega
  obtain ⟨f, hf⟩ := p_dvd k a hk
  change p j = p k * f at hf
  have fNe : f ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at hf
    exact (p_monic_degree j).1.ne_zero hf
  have fDegree : f.natDegree < n := by
    have degree := (p_monic_degree k).1.natDegree_mul' fNe
    rw [← hf, (p_monic_degree j).2, (p_monic_degree k).2] at degree
    omega
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i c => motzkin (2 + i.val + c.val) k
  let vector (c : Fin n) : R := f.coeff c.val
  let col : Fin n := ⟨f.natDegree, fDegree⟩
  have expand : f = ∑ c : Fin n, C (vector c) * X ^ c.val := by
    rw [Polynomial.sum_fin (fun d coefficient => C coefficient * X ^ d) (by simp)
      (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast fDegree))]
    simpa only [C_mul_X_pow_eq_monomial] using f.sum_monomial_eq.symm
  have kernel (i : Fin n) : ∑ c : Fin n, vector c • M i c = 0 := by
    have zero : moment (X ^ (2 + i.val) * (p k * f)) = 0 := by
      rw [← hf, moment_column, motzkin_above]
      have := i.isLt
      omega
    conv at zero =>
      lhs
      rw [expand, Finset.mul_sum, Finset.mul_sum, map_sum]
    simpa only [M, Matrix.of_apply, smul_eq_mul,
      show ∀ c : Fin n, X ^ (2 + i.val) * (p k * (C (vector c) * X ^ c.val)) =
          C (vector c) * (X ^ (2 + i.val + c.val) * p k) by
        intro c
        rw [pow_add]
        ring,
      moment_C_mul, moment_column] using zero
  have detRelation := Matrix.det_updateCol_sum M col vector
  have zeroColumn : (fun i => ∑ c : Fin n, vector c • M i c) = 0 := funext kernel
  have detZero : (M.updateCol col 0).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero col (by intro i; simp)
  rw [zeroColumn, detZero, smul_eq_mul] at detRelation
  change M.det = 0
  exact (mul_eq_zero.mp detRelation.symm).resolve_left
    (by simpa [vector, col] using leadingCoeff_ne_zero.mpr fNe)
