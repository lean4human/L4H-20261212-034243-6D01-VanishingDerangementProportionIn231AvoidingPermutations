import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Der231

theorem cat_step (n : ℕ) :
    (2 * (n : ℝ) + 4) * ((catalan (n+1) : ℝ) / 4^(n+1)) =
      (2 * (n : ℝ) + 1) * ((catalan n : ℝ) / 4^n) := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have e : (n + 1 + 1 : ℕ) * catalan (n+1) = 2 * (2*n+1) * catalan n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 from Nat.succ_pos n)
    exact h.trans (by ring)
  have e' : ((n : ℝ)+1+1) * catalan (n+1) = 2 * (2*(n : ℝ)+1) * catalan n := by
    exact_mod_cast e
  rw [pow_succ]
  field_simp
  linarith only [e']

theorem cat_partial (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (catalan i : ℝ) / 4^i) =
      2 - (2 * (n : ℝ) + 1) * ((catalan n : ℝ) / 4^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    linarith only [cat_step n]

private theorem cat_lower_aux (n : ℕ) :
    1 ≤ (4 * (n : ℝ) + 1) * (((n : ℝ)+1) * ((catalan n : ℝ) / 4^n))^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    have e : ((n : ℝ)+1+1) * ((catalan (n+1) : ℝ) / 4^(n+1)) =
        ((n : ℝ)+1/2) * ((catalan n : ℝ) / 4^n) := by
      linarith only [cat_step n]
    rw [e]
    linarith only [ih, sq_nonneg ((catalan n : ℝ) / 4^n)]

theorem cat_lower (n : ℕ) :
    1 ≤ 16 * ((n : ℝ)+1)^3 * ((catalan n : ℝ) / 4^n)^2 := by
  refine (cat_lower_aux n).trans ?_
  rw [mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [pow_succ' ((n : ℝ)+1) 2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _)

end Der231
