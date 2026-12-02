import Mathlib

open Polynomial

theorem LeanNavCases.FateH034.Gemini.Interactive.not_irreducible_iff_finrank_lt {E E': Type} [Field E] [CharZero E] [Field E'] [Algebra E E'] {q : ℕ}
    [Fact q.Prime] {b : E} (hb : b ≠ 0) (not_pow : ∀ c : E, c ^ q ≠ b) {a : E'}
    (ha : a ^ q = algebraMap E E' b) (haE : ⊤ = IntermediateField.adjoin E {a}) :
    ¬ Irreducible (X ^ q - C b) ↔ Module.finrank E E' < q := by
  have hf_eval : aeval a (X ^ q - C b : E[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr ha
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hf_monic : (X ^ q - C b : E[X]).Monic := Polynomial.monic_X_pow_sub_C b hq_ne
  have hf_ne : (X ^ q - C b : E[X]) ≠ 0 := hf_monic.ne_zero
  have hf_deg : (X ^ q - C b : E[X]).natDegree = q := Polynomial.natDegree_X_pow_sub_C
  have h_integral : IsIntegral E a := ⟨X ^ q - C b, hf_monic, hf_eval⟩
  have hg_irr : Irreducible (minpoly E a) := minpoly.irreducible h_integral
  have hg_dvd : minpoly E a ∣ X ^ q - C b := minpoly.dvd E a hf_eval

  have h1 : Module.finrank E (⊤ : IntermediateField E E') = Module.finrank E E' :=
    LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  have h2 : Module.finrank E (IntermediateField.adjoin E {a}) = (minpoly E a).natDegree :=
    IntermediateField.adjoin.finrank h_integral
  have h_fin : Module.finrank E E' = (minpoly E a).natDegree := by
    calc Module.finrank E E' = Module.finrank E (⊤ : IntermediateField E E') := h1.symm
      _ = Module.finrank E (IntermediateField.adjoin E {a}) := by rw [haE]
      _ = (minpoly E a).natDegree := h2

  constructor
  · intro h_not_irr
    rw [h_fin, ← hf_deg]
    rcases hg_dvd with ⟨c, hc⟩
    have hg_ne : minpoly E a ≠ 0 := minpoly.ne_zero h_integral
    have hc_ne : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact hf_ne hc
    have h_deg_eq : (X ^ q - C b : E[X]).natDegree = (minpoly E a).natDegree + c.natDegree := by
      rw [hc, Polynomial.natDegree_mul hg_ne hc_ne]
    have hc_deg_pos : 0 < c.natDegree := by
      by_contra h_c_deg
      have h_c_deg_eq_zero : c.natDegree = 0 := by omega
      have hc_eq : c = C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h_c_deg_eq_zero
      have h_lead : (X ^ q - C b : E[X]).leadingCoeff = 1 := hf_monic
      rw [hc, hc_eq, Polynomial.leadingCoeff_mul] at h_lead
      have hg_lead : (minpoly E a).leadingCoeff = 1 := minpoly.monic h_integral
      rw [hg_lead, one_mul, Polynomial.leadingCoeff_C] at h_lead
      have hc_eq_one : c = 1 := by rw [hc_eq, h_lead, map_one]
      rw [hc_eq_one, mul_one] at hc
      rw [hc] at h_not_irr
      exact h_not_irr hg_irr
    omega

  · intro h_lt h_irr
    rw [h_fin, ← hf_deg] at h_lt
    rcases hg_dvd with ⟨c, hc⟩
    have h_unit_or := h_irr.isUnit_or_isUnit hc
    cases h_unit_or with
    | inl hg_unit => exact hg_irr.not_isUnit hg_unit
    | inr hc_unit =>
      have hc_ne : c ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hc
        exact hf_ne hc
      have hc_deg : c.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hc_unit
      have hg_ne : minpoly E a ≠ 0 := minpoly.ne_zero h_integral
      have hf_deg_eq : (X ^ q - C b : E[X]).natDegree = (minpoly E a).natDegree + c.natDegree := by
        rw [hc, Polynomial.natDegree_mul hg_ne hc_ne]
      omega
