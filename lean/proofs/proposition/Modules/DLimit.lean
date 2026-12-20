import DNorm
import DBounds
import DCatRatio

namespace Der231
open Filter Topology Finset
open scoped Classical

theorem count_bound (h : Rec) (n : ℕ) :
    (n : ℝ)^2 * ((count 0 n : ℝ) / 4^n) ≤ (scale 0)^3 := by
  have hc (d i : ℕ) (hi : i ≤ d) : weight d i = (catalan i : ℝ) / 4^i := by
    rw [weight, count_ge d i hi, av_eq h]
  have hm := (moment_control weight cut weight_nonneg cut_nonneg weight_zero
    (weight_succ h) hc (fun _ _ => rfl) n 0).2.2
  refine le_trans ?_ hm
  exact single_le_sum (f := fun i : ℕ => (i : ℝ)^2 * weight 0 i)
    (fun i _ => mul_nonneg (sq_nonneg _) (weight_nonneg 0 i)) (mem_range.mpr (Nat.lt_succ_self n))

theorem der_card (n : ℕ) :
    ((av n).filter fun π => ∀ i, π i ≠ i).card = count 0 n := by
  unfold count good
  congr 1
  ext π
  simp only [mem_filter, Nat.add_zero, ne_eq, Fin.val_inj]

theorem limit (h : Rec) :
    Tendsto (fun n => (((av n).filter fun π => ∀ i, π i ≠ i).card : ℝ) /
      ((av n).card : ℝ)) atTop (𝓝 0) := by
  simp only [der_card, av_eq h]
  exact ratio_zero (count 0) ((scale 0)^3) (count_bound h)

end Der231
