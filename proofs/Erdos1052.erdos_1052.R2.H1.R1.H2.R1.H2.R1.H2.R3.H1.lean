import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R3
-- Credit: @mburv
-- H1 := ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨h, m, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h, pow_succ, pow_mul, Nat.mul_mod,
      Nat.pow_mod]
    norm_num
  · rintro (h | ⟨h, m, rfl⟩)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h, one_pow]
      norm_num
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h, ← two_mul, pow_mul, Nat.pow_mod]
      norm_num

