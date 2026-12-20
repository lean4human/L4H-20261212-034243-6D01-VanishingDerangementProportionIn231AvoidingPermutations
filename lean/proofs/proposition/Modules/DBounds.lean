import DMom
import DAlgebra
import DCat

namespace Der231

open Finset

theorem mom_pos {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (k n : ℕ) :
    0 ≤ mom k n f := by
  exact sum_nonneg fun i _ => mul_nonneg (by positivity) (hf i)

theorem mom_comp {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (k n : ℕ) :
    mom k n f ≤ mom k n g := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)

theorem moment_control (f g : ℕ → ℕ → ℝ)
    (hf : ∀ d i, 0 ≤ f d i) (hg : ∀ d i, 0 ≤ g d i)
    (hf0 : ∀ d, f d 0 = 1)
    (hs : ∀ d n, f d (n+1) =
      (∑ i ∈ range (n+1), f d i * g d (n-i)) / 4)
    (hc : ∀ d i, i ≤ d → f d i = (catalan i : ℝ) / 4^i)
    (he : ∀ d i, g d i = if i = d then 0 else f (d+1) i)
    (n d : ℕ) :
    mom 0 n (f d) ≤ 2 - 16 / scale d ∧
    mom 1 n (f d) ≤ scale d ∧ mom 2 n (f d) ≤ (scale d)^3 := by
  induction n generalizing d with
  | zero =>
    have h := scale_ge d
    have hp : 0 < scale d := by linarith
    have hh : 16 / scale d ≤ 1 := by rw [div_le_iff₀ hp]; linarith
    simp only [mom, Nat.zero_add, range_one, sum_singleton, Nat.cast_zero, pow_zero, zero_pow
      (by decide : 1 ≠ 0), zero_pow (by decide : 2 ≠ 0), hf0, mul_one]
    exact ⟨by linarith,hp.le,by positivity⟩
  | succ n ih =>
    obtain ⟨a,u,p⟩ := ih d
    obtain ⟨b,v,r⟩ := ih (d+1)
    rw [scale_next] at b v r
    have hfg : ∀ i, g d i ≤ f (d+1) i := by
      intro i
      rw [he]
      split
      · exact hf _ _
      · exact le_rfl
    have hb := (mom_comp hfg 0 n).trans b
    have hv := (mom_comp hfg 1 n).trans v
    have hr := (mom_comp hfg 2 n).trans r
    have hb' : mom 0 n (g d) ≤ 2 :=
      hb.trans (sub_le_self _ (div_nonneg (by norm_num) (by linarith [scale_ge d])))
    have hz := mom_pos (hg d) 0 n
    have ho := mom_pos (hg d) 1 n
    have ht := mom_pos (hg d) 2 n
    refine ⟨?_,(mom1_le n (hf d) (hg d) (hf0 d) (hs d)).trans
        (bound_one (scale_ge d) hz ho a hb' u hv),
      (mom2_le n (hf d) (hg d) (hf0 d) (hs d)).trans
        (bound_two (scale_ge d) hz ho ht a hb' u hv p hr)⟩
    by_cases hd : d ≤ n
    · apply (mom0_le n (hf d) (hg d) (hf0 d) (hs d)).trans
      apply bound_zero (scale_ge d) hz a
      have e : mom 0 n (f (d+1)) =
          mom 0 n (g d) + (catalan d : ℝ) / 4^d := by
        have hsum : (∑ i ∈ range (n+1),
            if i = d then (catalan d : ℝ) / 4^d else 0) = (catalan d : ℝ) / 4^d := by
          simp [show d < n + 1 by omega]
        rw [← hsum, mom, mom, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hi : i = d
        · subst i
          simp [he, hc (d+1) d (by omega)]
        · simp [he, hi]
      have h := (cat_bounds d (by positivity) (cat_lower d)).1
      linarith
    · have hle : n+1 ≤ d := by omega
      have e : mom 0 (n+1) (f d) =
          ∑ i ∈ range (n+1+1), (catalan i : ℝ) / 4^i := by
        apply sum_congr rfl
        intro i hi
        simp [hc d i (by have := mem_range.mp hi; omega)]
      rw [e, cat_partial]
      apply sub_le_sub_left
      apply le_trans _ (cat_bounds (n+1) (by positivity) (cat_lower (n+1))).2
      exact div_le_div_of_nonneg_left (by norm_num)
        (by linarith [scale_ge (n+1)]) (by unfold scale; linarith [show ((n+1 : ℕ) : ℝ) ≤ (d : ℝ) from Nat.cast_le.mpr hle])

end Der231
