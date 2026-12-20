import DAvoidGood
import DAvoidCut

namespace Der231
open scoped Classical
noncomputable section
variable {n i : ℕ}

def maxPos (π : Equiv.Perm (Fin (n+1))) := (π.symm (Fin.last n)).val

theorem maxPos_iff (hi : i ≤ n) (π : Equiv.Perm (Fin (n+1))) :
    maxPos π = i ↔ π (mid hi) = Fin.last n := by
  constructor
  · intro h
    rw [show mid hi = π.symm (Fin.last n) from Fin.ext h.symm,π.apply_symm_apply]
  · intro h
    exact congrArg Fin.val (show π.symm (Fin.last n) = mid hi by rw [← h,π.symm_apply_apply])

theorem join_pair_inj (hi : i ≤ n) :
    Function.Injective (fun p : Equiv.Perm (Fin i) × Equiv.Perm (Fin (n-i)) =>
      join hi p.1 p.2) := by
  rintro ⟨l,r⟩ ⟨l',r'⟩ h
  change join hi l r = join hi l' r' at h
  apply Prod.ext
  · apply Equiv.ext
    intro a
    apply Fin.ext
    change (l a).val = (l' a).val
    rw [← join_L hi l r a,h,join_L]
  · apply Equiv.ext
    intro b
    apply Fin.ext
    change (r b).val = (r' b).val
    apply Nat.add_left_cancel (n := i)
    rw [← join_R hi l r b,h,join_R]

theorem card_fiber (d : ℕ) (hi : i ≤ n) :
    ((good d (n+1)).filter fun π => maxPos π = i).card =
      count d i * (if n-i = d then 0 else count (d+1) (n-i)) := by
  by_cases hd : n-i = d
  · rw [ite_eq_left hd,Nat.mul_zero,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro π h
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp h
    have hf := (mem_good.mp hp).2 (mid hi)
    rw [(maxPos_iff hi π).mp he,Fin.val_last] at hf
    simp only [mid] at hf
    omega
  · rw [ite_eq_right hd,count,count,← Finset.card_product]
    symm
    apply Finset.card_bij (fun p _ => join hi p.1 p.2)
    · intro p hp
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨(join_good hi _ _ d).mpr ⟨hl,hr,hd⟩,
        (maxPos_iff hi _).mpr (join_mid hi _ _)⟩
    · exact fun _ _ _ _ h => join_pair_inj hi h
    · intro π hp
      obtain ⟨hg,he⟩ := Finset.mem_filter.mp hp
      obtain ⟨l,r,hj⟩ := exists_join hi (mem_good.mp hg).1 ((maxPos_iff hi π).mp he)
      rw [← hj] at hg
      obtain ⟨hl,hr,_⟩ := (join_good hi l r d).mp hg
      exact ⟨(l,r),Finset.mem_product.mpr ⟨hl,hr⟩,hj⟩

theorem count_succ (d n : ℕ) :
    count d (n+1) = ∑ i ∈ Finset.range (n+1),
      count d i * (if n-i = d then 0 else count (d+1) (n-i)) := by
  have h : Set.MapsTo maxPos (↑(good d (n+1))) (↑(Finset.range (n+1))) :=
    fun π _ => Finset.mem_range.mpr (π.symm (Fin.last n)).isLt
  rw [count,Finset.card_eq_sum_card_fiberwise h]
  exact Finset.sum_congr rfl fun _ hi => card_fiber d (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

end
end Der231
