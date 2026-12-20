import DAvoid

namespace Der231
open scoped Classical
noncomputable section

variable {n i : ℕ}

def atL (hi : i ≤ n) (a : Fin i) : Fin (n+1) := ⟨a.val,by omega⟩
def atR (b : Fin (n-i)) : Fin (n+1) := ⟨i + 1 + b.val,by omega⟩
def mid (hi : i ≤ n) : Fin (n+1) := ⟨i,by omega⟩

def joinVal (hi : i ≤ n) (L : Equiv.Perm (Fin i)) (R : Equiv.Perm (Fin (n-i))) (x : Fin (n+1)) : Fin (n+1) :=
  if h : x.val < i then
    ⟨(L ⟨x.val,h⟩).val,by omega⟩
  else if g : i < x.val then
    ⟨i + (R ⟨x.val-i-1,by omega⟩).val,by omega⟩
  else Fin.last n

variable (hi : i ≤ n) (L : Equiv.Perm (Fin i)) (R : Equiv.Perm (Fin (n-i)))

theorem joinVal_L (a : Fin i) :
    (joinVal hi L R (atL hi a)).val = (L a).val := by
  simp [joinVal,atL]

theorem joinVal_R (b : Fin (n-i)) :
    (joinVal hi L R (atR b)).val = i + (R b).val := by
  have h : ¬ i + 1 + b.val < i := by omega
  have h' : i < i + 1 + b.val := by omega
  simp [joinVal,atR,h,h',show i + 1 + b.val - i - 1 = b.val by omega]

theorem joinVal_mid : joinVal hi L R (mid hi) = Fin.last n := by
  simp [joinVal,mid]

theorem cases_at (x : Fin (n+1)) :
    (∃ a, x = atL hi a) ∨ x = mid hi ∨ ∃ b, x = atR (i := i) b := by
  by_cases h : x.val < i
  · exact .inl ⟨⟨_,h⟩,Fin.ext rfl⟩
  by_cases g : i < x.val
  · refine .inr (.inr ⟨⟨x.val-i-1,by omega⟩,Fin.ext ?_⟩)
    simp only [atR]
    omega
  · exact .inr (.inl (Fin.ext (show x.val = i by omega)))

theorem joinInj : Function.Injective (joinVal hi L R) := by
  intro x y h
  have hv := congrArg Fin.val h
  rcases cases_at hi x with ⟨a,rfl⟩ | rfl | ⟨a,rfl⟩ <;>
    rcases cases_at hi y with ⟨b,rfl⟩ | rfl | ⟨b,rfl⟩ <;>
    simp only [joinVal_L,joinVal_mid,joinVal_R,Fin.val_last] at hv
  · exact congrArg (atL hi) (L.injective (Fin.ext hv))
  · omega
  · omega
  · omega
  · rfl
  · omega
  · omega
  · omega
  · exact congrArg atR (R.injective (Fin.ext (Nat.add_left_cancel hv)))

def join := Equiv.ofBijective (joinVal hi L R)
  ⟨joinInj hi L R,Finite.surjective_of_injective (joinInj hi L R)⟩

theorem join_L (a : Fin i) :
    (join hi L R (atL hi a)).val = (L a).val := joinVal_L hi L R a

theorem join_R (b : Fin (n-i)) :
    (join hi L R (atR b)).val = i + (R b).val := joinVal_R hi L R b

theorem join_mid : join hi L R (mid hi) = Fin.last n := joinVal_mid hi L R

end
end Der231
