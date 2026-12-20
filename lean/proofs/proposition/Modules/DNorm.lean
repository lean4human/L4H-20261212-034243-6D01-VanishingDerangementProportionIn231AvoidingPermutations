import DAvoid
import DCat
import Mathlib.Algebra.BigOperators.Fin

namespace Der231
open Finset
noncomputable section

def weight (d n : ℕ) : ℝ := (count d n : ℝ) / 4^n

def cut (d i : ℕ) : ℝ := if i = d then 0 else weight (d+1) i

def Rec : Prop := ∀ d n : ℕ, count d (n+1) =
  ∑ i ∈ range (n+1), count d i * (if n-i = d then 0 else count (d+1) (n-i))

theorem weight_zero (d : ℕ) : weight d 0 = 1 := by
  simp [weight,count_zero]

theorem weight_nonneg (d n : ℕ) : 0 ≤ weight d n := by
  unfold weight
  positivity

theorem cut_nonneg (d i : ℕ) : 0 ≤ cut d i := by
  unfold cut
  split
  · exact le_rfl
  · exact weight_nonneg _ _

theorem weight_succ (h : Rec) (d n : ℕ) :
    weight d (n+1) = (∑ i ∈ range (n+1), weight d i * cut d (n-i)) / 4 := by
  rw [weight,h d n,Nat.cast_sum,pow_succ,← div_div]
  congr 1
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases he : n-i = d
  · simp [cut,he]
  · rw [ite_eq_right he,Nat.cast_mul,cut,ite_eq_right he,weight,weight,div_mul_div_comm,
      ← pow_add,Nat.add_sub_of_le hle,div_eq_mul_inv]

theorem av_eq (h : Rec) (n : ℕ) : (av n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [av_count,count_zero,catalan_zero]
    | succ n =>
      rw [av_count,h (n+1) n,catalan_succ,
        Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n-i))]
      apply sum_congr rfl
      intro i hi
      have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [ite_eq_right (show n-i ≠ n+1 by omega),count_ge _ _ (by omega),
        count_ge _ _ (by omega),ih i (by omega),ih (n-i) (by omega)]

end
end Der231
