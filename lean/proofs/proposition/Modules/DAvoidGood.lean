import DAvoidJoin

namespace Der231
variable {n i : ℕ} (hi : i ≤ n) (L : Equiv.Perm (Fin i)) (R : Equiv.Perm (Fin (n-i)))

theorem join_av : join hi L R ∈ av (n+1) ↔ L ∈ av i ∧ R ∈ av (n-i) := by
  simp only [mem_av,Fin.lt_def]
  constructor
  · intro h
    constructor
    · intro x y z h1 h2 h3 h4
      apply h (atL hi x) (atL hi y) (atL hi z) h1 h2
      · rwa [join_L,join_L]
      · rwa [join_L,join_L]
    · intro x y z h1 h2 h3 h4
      apply h (atR x) (atR y) (atR z)
      · exact Nat.add_lt_add_left h1 _
      · exact Nat.add_lt_add_left h2 _
      · rw [join_R,join_R]; omega
      · rw [join_R,join_R]; omega
  · rintro ⟨hl,hr⟩ x y z h1 h2 h3 h4
    rcases cases_at hi x with ⟨a,rfl⟩ | rfl | ⟨a,rfl⟩
    · rw [join_L] at h3 h4
      rcases cases_at hi z with ⟨c,rfl⟩ | rfl | ⟨c,rfl⟩
      · have h : y.val < i := Nat.lt_trans h2 c.isLt
        have he : y = atL hi ⟨y.val,h⟩ := Fin.ext rfl
        rw [join_L] at h3
        rw [he,join_L] at h4
        exact hl a ⟨y.val,h⟩ c h1 h2 h3 h4
      · rw [join_mid,Fin.val_last] at h3
        omega
      · rw [join_R] at h3
        omega
    · rw [join_mid,Fin.val_last] at h4
      omega
    · rcases cases_at hi y with ⟨b,rfl⟩ | rfl | ⟨b,rfl⟩
      · simp only [atL,atR] at h1
        omega
      · simp only [mid,atR] at h1
        omega
      · rcases cases_at hi z with ⟨c,rfl⟩ | rfl | ⟨c,rfl⟩
        · simp only [atL,atR] at h2
          omega
        · simp only [mid,atR] at h2
          omega
        · simp only [atR] at h1 h2
          simp only [join_R] at h3 h4
          exact hr a b c (by omega) (by omega) (by omega) (by omega)

theorem join_good (d : ℕ) : join hi L R ∈ good d (n+1) ↔
    L ∈ good d i ∧ R ∈ good (d+1) (n-i) ∧ n-i ≠ d := by
  simp only [mem_good,join_av]
  constructor
  · rintro ⟨⟨hl,hr⟩,h⟩
    refine ⟨⟨hl,?_⟩,⟨hr,?_⟩,?_⟩
    · intro x
      have h' := h (atL hi x)
      rw [join_L] at h'
      exact h'
    · intro x
      have h' := h (atR x)
      rw [join_R] at h'
      simp only [atR] at h'
      omega
    · have h' := h (mid hi)
      rw [join_mid,Fin.val_last] at h'
      simp only [mid] at h'
      omega
  · rintro ⟨⟨hl,hl'⟩,⟨hr,hr'⟩,hd⟩
    refine ⟨⟨hl,hr⟩,?_⟩
    intro x
    rcases cases_at hi x with ⟨a,rfl⟩ | rfl | ⟨a,rfl⟩
    · rw [join_L]
      exact hl' a
    · rw [join_mid,Fin.val_last]
      simp only [mid]
      omega
    · rw [join_R]
      simp only [atR]
      have := hr' a
      omega

end Der231
