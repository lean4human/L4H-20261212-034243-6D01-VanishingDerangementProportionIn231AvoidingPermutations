import DAvoidJoin

namespace Der231
variable {n i : ℕ} {π : Equiv.Perm (Fin (n+1))} (hi : i ≤ n)

theorem away_max (hm : π (mid hi) = Fin.last n)
    {x : Fin (n+1)} (hx : x.val ≠ i) : (π x).val < n := by
  have h : (π x).val ≠ n := fun e =>
    hx (congrArg Fin.val (π.injective ((Fin.ext e : π x = Fin.last n).trans hm.symm)))
  omega

theorem left_lt (ha : π ∈ av (n+1)) (hm : π (mid hi) = Fin.last n)
    (a : Fin i) : (π (atL hi a)).val < i := by
  by_contra h
  have hsmall : ∀ b : Fin i, (π.symm (atL hi b)).val < i := by
    intro b
    let z := π.symm (atL hi b)
    have hz : π z = atL hi b := π.apply_symm_apply _
    have he : z.val ≠ i := by
      intro he
      rw [show z = mid hi from Fin.ext he,hm] at hz
      have hv := congrArg Fin.val hz
      simp only [atL,Fin.val_last] at hv
      omega
    have hx := away_max hi hm (x := atL hi a) (Nat.ne_of_lt a.isLt)
    by_contra hf
    apply mem_av.mp ha (atL hi a) (mid hi) z a.isLt
    · change i < z.val
      change ¬ z.val < i at hf
      omega
    · rw [hz]
      exact Nat.lt_of_lt_of_le b.isLt (Nat.le_of_not_lt h)
    · rw [hm]
      exact hx
  let φ : Fin i → Fin i := fun b => ⟨_,hsmall b⟩
  have hinj : Function.Injective φ := by
    intro b c he
    have hh : π.symm (atL hi b) = π.symm (atL hi c) := Fin.ext (congrArg (@Fin.val i) he)
    exact Fin.ext (congrArg (@Fin.val (n+1)) (π.symm.injective hh))
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hinj a
  have he : π.symm (atL hi b) = atL hi a := Fin.ext (congrArg (@Fin.val i) hb)
  have hp : π (atL hi a) = atL hi b := by rw [← he,π.apply_symm_apply]
  exact h (by rw [hp]; exact b.isLt)

theorem exists_join (ha : π ∈ av (n+1)) (hm : π (mid hi) = Fin.last n) :
    ∃ L R, join hi L R = π := by
  let l : Fin i → Fin i := fun a => ⟨_,left_lt hi ha hm a⟩
  have hli : Function.Injective l := by
    intro a b he
    have hh : π (atL hi a) = π (atL hi b) := Fin.ext (congrArg (@Fin.val i) he)
    exact Fin.ext (congrArg (@Fin.val (n+1)) (π.injective hh))
  let L := Equiv.ofBijective l ⟨hli,Finite.surjective_of_injective hli⟩
  have hr : ∀ b : Fin (n-i), i ≤ (π (atR b)).val := by
    intro b
    by_contra h
    obtain ⟨a,he⟩ := L.surjective ⟨_,Nat.lt_of_not_ge h⟩
    have hh : π (atL hi a) = π (atR b) := Fin.ext (congrArg (@Fin.val i) he)
    have h' := congrArg Fin.val (π.injective hh)
    simp only [atL,atR] at h'
    omega
  have ht : ∀ b : Fin (n-i), (π (atR b)).val < n :=
    fun b => away_max hi hm (x := atR b) (by simp only [atR]; omega)
  let r : Fin (n-i) → Fin (n-i) := fun b =>
    ⟨(π (atR b)).val - i,by have := ht b; have := hr b; omega⟩
  have hri : Function.Injective r := by
    intro a b he
    have hv := congrArg Fin.val he
    simp only [r] at hv
    have ha' := hr a
    have hb' := hr b
    have hh : π (atR a) = π (atR b) := Fin.ext (by omega)
    have hv' := congrArg Fin.val (π.injective hh)
    simp only [atR] at hv'
    exact Fin.ext (Nat.add_left_cancel hv')
  let R := Equiv.ofBijective r ⟨hri,Finite.surjective_of_injective hri⟩
  refine ⟨L,R,Equiv.ext fun x => ?_⟩
  rcases cases_at hi x with ⟨a,rfl⟩ | rfl | ⟨b,rfl⟩
  · exact Fin.ext (join_L hi L R a)
  · exact (join_mid hi L R).trans hm.symm
  · apply Fin.ext
    rw [join_R]
    exact Nat.add_sub_of_le (hr b)

end Der231
