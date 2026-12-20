import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Der231
open Finset
noncomputable section

def mom (k N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (N+1), (i : ℝ)^k * f i

private theorem triangle (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ range N, ∑ i ∈ range (n+1), F i (n-i)) =
      ∑ i ∈ range N, ∑ j ∈ range (N-i), F i j := by
  induction N generalizing F with
  | zero => simp
  | succ N ih =>
    have h (n : ℕ) :
        (∑ i ∈ range (n+1), F i (n-i)) =
        (∑ i ∈ range n, F (i+1) (n-(i+1))) + F 0 n := by
      rw [sum_range_succ']
      simp
    simp_rw [h]
    rw [sum_add_distrib, sum_range_succ' (fun n => ∑ i ∈ range n, F (i+1) (n-(i+1))),
      sum_range_succ' (fun i => ∑ j ∈ range (N+1-i), F i j)]
    simpa using congrArg (· + ∑ j ∈ range (N+1), F 0 j) (ih (fun i j => F (i+1) j))

variable {f a b : ℕ → ℝ}

private theorem mom_aux (k N : ℕ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h0 : f 0 = 1) (hs : ∀ n, f (n+1) = (∑ i ∈ range (n+1), a i * b (n-i)) / 4) :
    mom k (N+1) f ≤
      (∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
        (((i : ℝ) + j + 1)^k * (a i * b j))) / 4 + (0 : ℝ)^k := by
  let F (i j : ℕ) := ((i : ℝ) + j + 1)^k * (a i * b j)
  have h (n : ℕ) : (((n+1 : ℕ) : ℝ)^k * f (n+1)) =
      (∑ i ∈ range (n+1), F i (n-i)) / 4 := by
    rw [hs,← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have he : (i : ℝ) + ((n-i : ℕ) : ℝ) + 1 = ((n+1 : ℕ) : ℝ) := by
      rw [← Nat.cast_add,Nat.add_sub_of_le hi',Nat.cast_add,Nat.cast_one]
    simp only [F,he]
  rw [mom,sum_range_succ',h0, Nat.cast_zero, mul_one]
  simp_rw [h]
  simp only [div_eq_mul_inv]
  rw [← sum_mul,triangle]
  refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr
    (show (0 : ℝ) ≤ 4 by norm_num))) _
  refine sum_le_sum (fun i _ => sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le _ _)) ?_)
  intro j _ _
  exact mul_nonneg (pow_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) zero_le_one) _) (mul_nonneg (ha i) (hb j))

private theorem pairMom (i j N : ℕ) (a b : ℕ → ℝ) :
    (∑ s ∈ range (N+1), ∑ t ∈ range (N+1),
       ((s : ℝ)^i * a s) * ((t : ℝ)^j * b t)) = mom i N a * mom j N b := by
  rw [mom,mom,sum_mul]
  simp only [mul_sum]

theorem mom0_le (N : ℕ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h0 : f 0 = 1) (hs : ∀ n, f (n+1) = (∑ i ∈ range (n+1), a i * b (n-i)) / 4) :
    mom 0 (N+1) f ≤ 1 + mom 0 N a * mom 0 N b / 4 := by
  refine (mom_aux 0 N ha hb h0 hs).trans_eq ?_
  rw [← pairMom]
  simp [add_comm]

theorem mom1_le (N : ℕ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h0 : f 0 = 1) (hs : ∀ n, f (n+1) = (∑ i ∈ range (n+1), a i * b (n-i)) / 4) :
    mom 1 (N+1) f ≤ (mom 0 N a * mom 0 N b + mom 1 N a * mom 0 N b +
      mom 0 N a * mom 1 N b) / 4 := by
  refine (mom_aux 1 N ha hb h0 hs).trans_eq ?_
  rw [zero_pow (by decide : 1 ≠ 0),add_zero]
  simp only [← pairMom, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem mom2_le (N : ℕ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h0 : f 0 = 1) (hs : ∀ n, f (n+1) = (∑ i ∈ range (n+1), a i * b (n-i)) / 4) :
    mom 2 (N+1) f ≤ (mom 0 N a * mom 0 N b + 2 * mom 1 N a * mom 0 N b +
      2 * mom 0 N a * mom 1 N b + mom 2 N a * mom 0 N b +
      mom 0 N a * mom 2 N b + 2 * mom 1 N a * mom 1 N b) / 4 := by
  refine (mom_aux 2 N ha hb h0 hs).trans_eq ?_
  rw [zero_pow (by decide : 2 ≠ 0),add_zero]
  simp only [mul_assoc (2 : ℝ)]
  simp only [two_mul, ← pairMom, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end
end Der231
