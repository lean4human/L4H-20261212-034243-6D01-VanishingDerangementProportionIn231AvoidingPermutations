import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Der231

theorem bound_zero {x a b : ℝ} (hx : 100 ≤ x) (hb : 0 ≤ b)
    (ha : a ≤ 2 - 16 / x)
    (hc : b ≤ 2 - 16 / (x+1) - 512 / x^2) :
    1 + a * b / 4 ≤ 2 - 16 / x := by
  have xp : 0 < x := by linarith
  have t : 0 ≤ 2 - 16 / x := by
    rw [sub_nonneg, div_le_iff₀ xp]
    linarith
  have u : b ≤ 2 - 16 / x - 256 / x^2 := by
    apply hc.trans
    field_simp
    linarith
  have h := mul_le_mul ha u hb t
  suffices 1 + (2 - 16 / x) * (2 - 16 / x - 256 / x^2) / 4 ≤ 2 - 16 / x by
    linarith
  field_simp
  linarith

theorem bound_one {x a b u v : ℝ} (hx : 100 ≤ x) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (ha : a ≤ 2 - 16 / x) (hc : b ≤ 2) (hu : u ≤ x) (hw : v ≤ x+1) :
    (a*b + u*b + a*v)/4 ≤ x := by
  have xp : 0 < x := by linarith
  have ha' : a ≤ 2 := by linarith [show 0 < 16 / x by positivity]
  have t : 0 ≤ 2 - 16 / x := by
    rw [sub_nonneg, div_le_iff₀ xp]
    linarith
  have e : (2 - 16 / x) * (x+1) ≤ 2*x-14 := by
    field_simp
    linarith
  linarith [mul_le_mul ha' hc hb (by norm_num), mul_le_mul hu hc hb xp.le,
    mul_le_mul ha hw hv t]

theorem bound_two {x a b u v p r : ℝ} (hx : 100 ≤ x)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (ha : a ≤ 2 - 16 / x) (hc : b ≤ 2) (hu : u ≤ x) (hw : v ≤ x+1)
    (hp : p ≤ x^3) (hs : r ≤ (x+1)^3) :
    (a*b + 2*u*b + 2*a*v + p*b + a*r + 2*u*v)/4 ≤ x^3 := by
  have xp : 0 < x := by linarith
  have ha' : a ≤ 2 := by linarith [show 0 < 16 / x by positivity]
  have t : 0 ≤ 2 - 16 / x := by
    rw [sub_nonneg, div_le_iff₀ xp]
    linarith
  have e : (2 - 16 / x) * (x+1)^3 ≤ 2*x^3 - 10*x^2 - 42*x - 46 := by
    field_simp
    linarith
  linarith [mul_le_mul ha' hc hb (by norm_num), mul_le_mul hu hc hb xp.le,
    mul_le_mul ha' hw hv (by norm_num), mul_le_mul hp hc hb (by positivity),
    mul_le_mul ha hs hr t, mul_le_mul hu hw hv xp.le, sq_nonneg x]

def scale (d : ℕ) : ℝ := d + 10000000

theorem scale_ge (d : ℕ) : 100 ≤ scale d := by
  unfold scale
  linarith [Nat.cast_nonneg (α := ℝ) d]

theorem scale_next (d : ℕ) : scale (d+1) = scale d + 1 := by
  simp only [scale, Nat.cast_add, Nat.cast_one]
  ring

theorem cat_bounds (d : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hc : 1 ≤ 16 * ((d : ℝ)+1)^3 * r^2) :
    512 / (scale d)^2 ≤ r ∧ 16 / scale d ≤ (2 * (d : ℝ) + 1) * r := by
  let x := scale d
  let y := (d : ℝ) + 1
  have hy : 0 < y := by unfold y; positivity
  have hx : 4194304 ≤ x := by
    unfold x scale
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hx' : 0 < x := by linarith
  have hyx : y ≤ x := by unfold y x scale; linarith
  have h : 1 ≤ 16 * y^3 * r^2 := hc
  constructor
  · change 512 / x^2 ≤ r
    rw [div_le_iff₀ (by positivity : 0 < x^2)]
    have e : 512^2 ≤ (r * x^2)^2 := by
      calc
        (512:ℝ)^2 ≤ 512^2 * (16*y^3*r^2) := le_mul_of_one_le_right (by norm_num) h
        _ = (4194304 * y^3) * r^2 := by ring
        _ ≤ (x*x^3) * r^2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hx (pow_le_pow_left₀ hy.le hyx 3) (by positivity) hx'.le) (by positivity)
        _ = _ := by ring
    nlinarith [show 0 ≤ r * x^2 by positivity]
  · change 16 / x ≤ _
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show y ≤ 2 * (d : ℝ) + 1 by unfold y; linarith [Nat.cast_nonneg (α := ℝ) d]) hr)
    rw [div_le_iff₀ hx']
    have e : 16^2 ≤ (y * r * x)^2 := by
      calc
        (16:ℝ)^2 ≤ 16^2 * (16*y^3*r^2) := le_mul_of_one_le_right (by norm_num) h
        _ = (4096 * y) * (y^2 * r^2) := by ring
        _ ≤ (x*x) * (y^2 * r^2) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hyx hy.le hx'.le)
            (by positivity)
        _ = _ := by ring
    nlinarith [show 0 ≤ y * r * x by positivity]

end Der231
