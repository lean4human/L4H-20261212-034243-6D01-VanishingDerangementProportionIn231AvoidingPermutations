import DCat
import Mathlib.Analysis.SpecificLimits.Basic

namespace Der231
open Filter Topology

private theorem ratio_bound (x d c K : ℝ) (hx : 1 ≤ x) (hd : 0 ≤ d)
    (hc : 1 ≤ 16 * (x+1)^3 * c^2) (h : x^2 * d ≤ K) :
    (d / c)^2 ≤ 128 * K^2 / x := by
  have hx' : 0 < x := by linarith
  have hc' : c ≠ 0 := by
    intro e
    simp [e] at hc
    exact (not_le_of_gt one_pos) hc
  have ha : 1 ≤ 128 * x^3 * c^2 := by
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hu := pow_le_pow_left₀ (show 0 ≤ x+1 by positivity) (show x+1 ≤ 2*x by linarith) 3
    linarith only [hu]
  have hb := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_ne_zero hc') hx').mpr
  calc
    d^2 * x ≤ d^2 * x * (128*x^3*c^2) := le_mul_of_one_le_right (by positivity) ha
    _ = (x^2*d)^2 * (128*c^2) := by ring
    _ ≤ K^2 * (128*c^2) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

theorem ratio_zero (D : ℕ → ℕ) (K : ℝ)
    (h : ∀ n : ℕ, (n : ℝ)^2 * ((D n : ℝ) / 4^n) ≤ K) :
    Tendsto (fun n => (D n : ℝ) / (catalan n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun n => ?_), ?_⟩
  · exact ha.trans_le (by positivity)
  intro b hb
  have ht := tendsto_const_div_atTop_nhds_zero_nat (128*K^2)
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds (pow_pos hb 2))] with n hn he
  have hr := ratio_bound n _ _ K (by exact_mod_cast hn) (by positivity) (cat_lower n) (h n)
  rw [div_div_div_cancel_right₀ (by positivity : (4:ℝ)^n ≠ 0)] at hr
  exact lt_of_not_ge fun hge => (hr.trans_lt he).not_ge (pow_le_pow_left₀ hb.le hge 2)

end Der231
