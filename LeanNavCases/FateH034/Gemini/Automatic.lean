import Mathlib

open Polynomial

theorem LeanNavCases.FateH034.Gemini.Automatic.not_irreducible_iff_finrank_lt {E E': Type} [Field E] [CharZero E] [Field E'] [Algebra E E'] {q : ℕ}
    [Fact q.Prime] {b : E} (hb : b ≠ 0) (not_pow : ∀ c : E, c ^ q ≠ b) {a : E'}
    (ha : a ^ q = algebraMap E E' b) (haE : ⊤ = IntermediateField.adjoin E {a}) :
    ¬ Irreducible (X ^ q - C b) ↔ Module.finrank E E' < q := by
  have hq : 0 < q := Fact.out (p := q.Prime) |>.pos
  set P := (X ^ q - C b : E[X])

  have hP_deg : natDegree P = q := by
    have h1 : P = X ^ q + - C b := sub_eq_add_neg _ _
    rw [h1, natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow q
    · rw [Polynomial.natDegree_X_pow q, natDegree_neg, natDegree_C]
      exact hq

  have hP_monic : Monic P := by
    rw [Monic, leadingCoeff, hP_deg]
    change coeff (X ^ q - C b) q = 1
    rw [coeff_sub, coeff_X_pow, if_pos rfl]
    have h_lt : natDegree (C b) < q := by
      rw [natDegree_C]
      exact hq
    rw [coeff_eq_zero_of_natDegree_lt h_lt, sub_zero]

  have hP_ne : P ≠ 0 := hP_monic.ne_zero

  have haP : aeval a P = 0 := by
    change aeval a (X ^ q - C b) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, ha, sub_self]

  have hint : IsIntegral E a := ⟨P, hP_monic, haP⟩
  have h_dvd : minpoly E a ∣ P := minpoly.dvd E a haP

  set M := minpoly E a
  have h_deg_le : natDegree M ≤ q := by
    rw [← hP_deg]
    exact natDegree_le_of_dvd h_dvd hP_ne

  have hM_irr : Irreducible M := minpoly.irreducible hint

  have h_finrank : Module.finrank E E' = natDegree M := by
    have eq1 : Module.finrank E E' = Module.finrank E (⊤ : IntermediateField E E') :=
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq.symm
    rw [eq1, haE, IntermediateField.adjoin.finrank hint]

  rw [h_finrank]
  constructor
  · intro h_not_irr
    by_contra h_ge
    push_neg at h_ge
    have h_eq : natDegree M = q := le_antisymm h_deg_le h_ge
    have h_eq_P : M = P := by
      rcases h_dvd with ⟨Q, hQ⟩
      have hQ_deg : natDegree Q = 0 := by
        have h_add : natDegree P = natDegree M + natDegree Q := by
          rw [hQ, natDegree_mul (minpoly.ne_zero hint)]
          rintro rfl
          rw [mul_zero] at hQ
          exact hP_ne hQ
        linarith [hP_deg, h_eq]
      have hQ_monic : Monic Q := by
        have h_lead : leadingCoeff P = leadingCoeff (M * Q) := by rw [hQ]
        rw [leadingCoeff_mul, hP_monic.leadingCoeff, (minpoly.monic hint).leadingCoeff, one_mul] at h_lead
        exact h_lead.symm
      have hQ_eq_one : Q = 1 := by
        ext n
        cases n
        · have h_lead_Q : leadingCoeff Q = coeff Q 0 := by rw [leadingCoeff, hQ_deg]
          rw [Polynomial.coeff_one_zero, ← h_lead_Q, hQ_monic.leadingCoeff]
        · rw [coeff_eq_zero_of_natDegree_lt]
          · rw [Polynomial.coeff_one, if_neg (Nat.succ_ne_zero _)]
          · rw [hQ_deg]
            exact Nat.succ_pos _
      calc M = M * 1 := (mul_one M).symm
           _ = M * Q := by rw [hQ_eq_one]
           _ = P := hQ.symm
    rw [← h_eq_P] at h_not_irr
    exact h_not_irr hM_irr

  · intro h_lt h_irr
    have h_eq_P : P = M := by
      rcases h_dvd with ⟨Q, hQ⟩
      have h_unit : IsUnit M ∨ IsUnit Q := (irreducible_iff.mp h_irr).2 hQ
      cases h_unit with
      | inl hM =>
        exfalso
        exact (irreducible_iff.mp hM_irr).1 hM
      | inr hQ_unit =>
        have hQ_deg : natDegree Q = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQ_unit
        have h_lead : leadingCoeff P = leadingCoeff (M * Q) := by rw [hQ]
        rw [leadingCoeff_mul, hP_monic.leadingCoeff, (minpoly.monic hint).leadingCoeff, one_mul] at h_lead
        have hQ_monic : Monic Q := h_lead.symm
        have hQ_eq_one : Q = 1 := by
          ext n
          cases n
          · have h_lead_Q : leadingCoeff Q = coeff Q 0 := by rw [leadingCoeff, hQ_deg]
            rw [Polynomial.coeff_one_zero, ← h_lead_Q, hQ_monic.leadingCoeff]
          · rw [coeff_eq_zero_of_natDegree_lt]
            · rw [Polynomial.coeff_one, if_neg (Nat.succ_ne_zero _)]
            · rw [hQ_deg]
              exact Nat.succ_pos _
        calc P = M * Q := hQ
             _ = M * 1 := by rw [hQ_eq_one]
             _ = M := mul_one M
    have h_deg_eq : natDegree P = natDegree M := by rw [h_eq_P]
    rw [hP_deg] at h_deg_eq
    linarith [h_deg_eq]
