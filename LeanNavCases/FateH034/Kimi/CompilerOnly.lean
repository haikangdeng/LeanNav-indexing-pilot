import Mathlib

open Polynomial

theorem LeanNavCases.FateH034.Kimi.CompilerOnly.not_irreducible_iff_finrank_lt {E E': Type} [Field E] [CharZero E] [Field E'] [Algebra E E'] {q : ℕ}
    [Fact q.Prime] {b : E} (hb : b ≠ 0) (not_pow : ∀ c : E, c ^ q ≠ b) {a : E'}
    (ha : a ^ q = algebraMap E E' b) (haE : ⊤ = IntermediateField.adjoin E {a}) :
    ¬ Irreducible (X ^ q - C b) ↔ Module.finrank E E' < q := by
  classical
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have hd : (C b : E[X]).degree < (X ^ q : E[X]).degree := by
    rw [degree_C hb, degree_X_pow]
    exact_mod_cast hqpos
  have hPmonic : (X ^ q - C b : E[X]).Monic := (monic_X_pow q).sub_of_left hd
  have hP0 : (X ^ q - C b : E[X]) ≠ 0 := hPmonic.ne_zero
  have hPdeg : (X ^ q - C b : E[X]).natDegree = q :=
    natDegree_eq_of_degree_eq_some (by rw [degree_sub_eq_left_of_degree_lt hd, degree_X_pow])
  have hroot : Polynomial.aeval a (X ^ q - C b : E[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, ha, sub_self]
  have haint : IsIntegral E a := ⟨X ^ q - C b, hPmonic, hroot⟩
  have hfin : Module.finrank E E' = (minpoly E a).natDegree := by
    rw [← IntermediateField.topEquiv.toLinearEquiv.finrank_eq, haE]
    exact IntermediateField.adjoin.finrank haint
  constructor
  · intro hnot
    have hdiv : minpoly E a ∣ X ^ q - C b :=
      minpoly.dvd (A := E) (B := E') (x := a) (p := X ^ q - C b) (hp := hroot)
    have hle : (minpoly E a).natDegree ≤ q :=
      (Polynomial.natDegree_le_of_dvd hdiv hP0).trans_eq hPdeg
    have hne : (minpoly E a).natDegree ≠ q := by
      intro hdegm
      obtain ⟨g, hg⟩ := hdiv
      have hm0 : minpoly E a ≠ 0 := (minpoly.monic haint).ne_zero
      have hg0 : g ≠ 0 := fun h0 => hP0 (by rw [hg, h0, mul_zero])
      have hdeg : (X ^ q - C b : E[X]).natDegree = (minpoly E a).natDegree + g.natDegree := by
        rw [hg, natDegree_mul hm0 hg0]
      rw [hPdeg, hdegm] at hdeg
      have hgdeg : g.natDegree = 0 := by omega
      have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hgdeg
      have hlc : (X ^ q - C b : E[X]).leadingCoeff =
          (minpoly E a).leadingCoeff * g.leadingCoeff := by
        rw [hg, leadingCoeff_mul]
      have h1 : (X ^ q - C b : E[X]).leadingCoeff = 1 := hPmonic
      have h2 : (minpoly E a).leadingCoeff = 1 := minpoly.monic haint
      rw [h1, h2, one_mul] at hlc
      have hg1 : g = 1 := by
        have hc0 : g.coeff 0 = 1 := by rw [← hgdeg, coeff_natDegree, hlc.symm]
        rw [hgC, hc0, map_one]
      have hEq : X ^ q - C b = minpoly E a := by rw [hg, hg1, mul_one]
      have hIr : Irreducible (X ^ q - C b : E[X]) := by
        rw [hEq]
        exact minpoly.irreducible haint
      exact hnot hIr
    rw [hfin]
    exact lt_of_le_of_ne hle hne
  · intro hlt hIrr
    have hmin_eq : X ^ q - C b = minpoly E a :=
      minpoly.eq_of_irreducible_of_monic hIrr hroot hPmonic
    rw [hfin, ← hmin_eq, hPdeg] at hlt
    exact (Nat.lt_irrefl q) hlt
