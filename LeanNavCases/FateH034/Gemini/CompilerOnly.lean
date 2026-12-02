import Mathlib

open Polynomial

theorem LeanNavCases.FateH034.Gemini.CompilerOnly.not_irreducible_iff_finrank_lt {E E': Type} [Field E] [CharZero E] [Field E'] [Algebra E E'] {q : ℕ}
    [Fact q.Prime] {b : E} (hb : b ≠ 0) (not_pow : ∀ c : E, c ^ q ≠ b) {a : E'}
    (ha : a ^ q = algebraMap E E' b) (haE : ⊤ = IntermediateField.adjoin E {a}) :
    ¬ Irreducible (X ^ q - C b) ↔ Module.finrank E E' < q := by
  have hq_pos : 0 < q := Nat.Prime.pos Fact.out

  have h_deg_X : (X ^ q : E[X]).degree = q := degree_X_pow q

  have hf_monic : (X ^ q - C b : E[X]).Monic := by
    apply Monic.sub_of_left (monic_X_pow q)
    rw [h_deg_X]
    apply lt_of_le_of_lt degree_C_le
    exact_mod_cast hq_pos

  have h_deg_f : (X ^ q - C b : E[X]).natDegree = q := by
    have h_deg : (X ^ q - C b : E[X]).degree = q := by
      rw [degree_sub_eq_left_of_degree_lt]
      · exact h_deg_X
      · rw [h_deg_X]
        apply lt_of_le_of_lt degree_C_le
        exact_mod_cast hq_pos
    exact natDegree_eq_of_degree_eq_some h_deg

  have haeval : aeval a (X ^ q - C b : E[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, ha, sub_self]

  have h_alg : IsIntegral E a := ⟨X ^ q - C b, hf_monic, haeval⟩

  have h_div : minpoly E a ∣ X ^ q - C b := minpoly.dvd E a haeval

  have h_irr_minpoly : Irreducible (minpoly E a) := minpoly.irreducible h_alg

  have h_deg : Module.finrank E E' = (minpoly E a).natDegree := by
    have eq1 := IntermediateField.adjoin.finrank h_alg
    rw [← haE] at eq1
    let e : (⊤ : IntermediateField E E') ≃ₗ[E] E' := IntermediateField.topEquiv.toLinearEquiv
    exact (LinearEquiv.finrank_eq e).symm.trans eq1

  rw [h_deg]
  constructor
  · intro h_not_irr
    by_contra h_ge
    push_neg at h_ge
    rcases h_div with ⟨c, hc⟩
    have h_f_ne_zero : (X ^ q - C b : E[X]) ≠ 0 := hf_monic.ne_zero
    have h_m_ne_zero : minpoly E a ≠ 0 := (minpoly.monic h_alg).ne_zero
    have hc_ne_zero : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact h_f_ne_zero hc
    have h_deg_sum : (minpoly E a).natDegree + c.natDegree = q := by
      calc (minpoly E a).natDegree + c.natDegree = (minpoly E a * c).natDegree := (natDegree_mul h_m_ne_zero hc_ne_zero).symm
        _ = (X ^ q - C b : E[X]).natDegree := by rw [← hc]
        _ = q := h_deg_f
    have h_c_deg : c.natDegree = 0 := by omega
    have h_c_lead : c.leadingCoeff = 1 := by
      have h_lead_f : (X ^ q - C b : E[X]).leadingCoeff = 1 := hf_monic
      have h_lead_m : (minpoly E a).leadingCoeff = 1 := minpoly.monic h_alg
      have h_lead_mul : (minpoly E a * c).leadingCoeff = (minpoly E a).leadingCoeff * c.leadingCoeff := leadingCoeff_mul (minpoly E a) c
      rw [← hc] at h_lead_mul
      rw [h_lead_f] at h_lead_mul
      rw [h_lead_m] at h_lead_mul
      rw [one_mul] at h_lead_mul
      exact h_lead_mul.symm
    have hc_one : c = 1 := by
      have h_c_eq : c = C (c.coeff 0) := eq_C_of_natDegree_eq_zero h_c_deg
      have h_c_lead_eq : c.leadingCoeff = c.coeff 0 := by
        calc c.leadingCoeff = c.coeff c.natDegree := rfl
          _ = c.coeff 0 := by rw [h_c_deg]
      rw [← h_c_lead_eq] at h_c_eq
      rw [h_c_lead] at h_c_eq
      rw [C_1] at h_c_eq
      exact h_c_eq
    have h_m_eq_f : minpoly E a = X ^ q - C b := by
      rw [hc, hc_one, mul_one]
    exact h_not_irr (h_m_eq_f ▸ h_irr_minpoly)
  · intro h_lt h_irr
    rcases h_div with ⟨c, hc⟩
    have h_m_ne_zero : minpoly E a ≠ 0 := (minpoly.monic h_alg).ne_zero
    have h_f_ne_zero : (X ^ q - C b : E[X]) ≠ 0 := hf_monic.ne_zero
    have hc_ne_zero : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact h_f_ne_zero hc
    have h_c_unit : IsUnit c := by
      have h_or := h_irr.isUnit_or_isUnit hc
      cases h_or with
      | inl h_m_unit =>
        exact False.elim (h_irr_minpoly.1 h_m_unit)
      | inr h_c_unit =>
        exact h_c_unit
    have h_c_div_one : c ∣ 1 := isUnit_iff_dvd_one.mp h_c_unit
    have h_c_le : c.natDegree ≤ (1 : E[X]).natDegree := natDegree_le_of_dvd h_c_div_one one_ne_zero
    rw [natDegree_one] at h_c_le
    have h_c_deg : c.natDegree = 0 := by omega
    have h_deg_sum : (minpoly E a).natDegree + c.natDegree = q := by
      calc (minpoly E a).natDegree + c.natDegree = (minpoly E a * c).natDegree := (natDegree_mul h_m_ne_zero hc_ne_zero).symm
        _ = (X ^ q - C b : E[X]).natDegree := by rw [← hc]
        _ = q := h_deg_f
    omega
