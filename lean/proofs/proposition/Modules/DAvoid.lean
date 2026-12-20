import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

namespace Der231
open scoped Classical
noncomputable section

def av (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π =>
    ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ π k < π i ∧ π i < π j

def good (d n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (av n).filter fun π => ∀ i, (π i).val ≠ i.val + d

def count (d n : ℕ) : ℕ := (good d n).card

theorem count_ge (d n : ℕ) (h : n ≤ d) : count d n = (av n).card := by
  unfold count good
  rw [Finset.filter_true_of_mem]
  intro π _ i
  omega

theorem av_count (n : ℕ) : (av n).card = count n n :=
  (count_ge n n (Nat.le_refl _)).symm

theorem count_zero (d : ℕ) : count d 0 = 1 := by
  rw [count_ge d 0 (Nat.zero_le _)]
  have h : av 0 = {Equiv.refl _} := by
    apply Finset.ext
    intro p
    rw [av,Finset.mem_filter,Finset.mem_singleton]
    exact iff_of_true ⟨Finset.mem_univ _,fun ⟨i,_⟩ => Fin.elim0 i⟩
      (Equiv.ext fun i => Fin.elim0 i)
  rw [h,Finset.card_singleton]

theorem mem_av {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ av n ↔ ∀ x y z : Fin n, x < y → y < z → π z < π x → π x < π y → False := by
  simp only [av,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h x y z a b c d => h ⟨x,y,z,a,b,c,d⟩
  · exact fun h ⟨x,y,z,a,b,c,d⟩ => h x y z a b c d

theorem mem_good {n d : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ good d n ↔ π ∈ av n ∧ ∀ i, (π i).val ≠ i.val + d := Finset.mem_filter

end
end Der231
