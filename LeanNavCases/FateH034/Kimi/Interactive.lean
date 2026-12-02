import Mathlib

open Polynomial

theorem LeanNavCases.FateH034.Kimi.Interactive.not_irreducible_iff_finrank_lt {E E': Type} [Field E] [CharZero E] [Field E'] [Algebra E E'] {q : ℕ}
    [Fact q.Prime] {b : E} (hb : b ≠ 0) (not_pow : ∀ c : E, c ^ q ≠ b) {a : E'}
    (ha : a ^ q = algebraMap E E' b) (haE : ⊤ = IntermediateField.adjoin E {a}) :
    ¬ Irreducible (X ^ q - C b) ↔ Module.finrank E E' < q := by
  have hq0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hmonic : (Polynomial.X ^ q - Polynomial.C b : Polynomial E).Monic :=
    Polynomial.monic_X_pow_sub_C b hq0
  have haeval : Polynomial.aeval a (Polynomial.X ^ q - Polynomial.C b) = 0 := by
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, ha, sub_self]
  have hint : IsIntegral E a := ⟨Polynomial.X ^ q - Polynomial.C b, hmonic, haeval⟩
  have hfr : Module.finrank E E' = (minpoly E a).natDegree := by
    have h1 : Module.finrank E ↥(⊤ : IntermediateField E E') = Module.finrank E E' :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [haE] at h1
    rw [← h1]
    exact IntermediateField.adjoin.finrank hint
  constructor
  · intro hred
    rw [hfr]
    have hm := minpoly.monic hint
    have hdvd : minpoly E a ∣ Polynomial.X ^ q - Polynomial.C b := minpoly.dvd E a haeval
    have hle : (minpoly E a).natDegree ≤ q := by
      have h := Polynomial.natDegree_le_of_dvd hdvd hmonic.ne_zero
      rwa [Polynomial.natDegree_X_pow_sub_C] at h
    have hne : (minpoly E a).natDegree ≠ q := by
      intro hdeg
      have hle' : (Polynomial.X ^ q - Polynomial.C b : Polynomial E).natDegree ≤
          (minpoly E a).natDegree :=
        le_of_eq (by rw [Polynomial.natDegree_X_pow_sub_C, hdeg])
      have hassoc : Associated (minpoly E a) (Polynomial.X ^ q - Polynomial.C b) :=
        Polynomial.associated_of_dvd_of_natDegree_le hdvd hmonic.ne_zero hle'
      have heq : minpoly E a = Polynomial.X ^ q - Polynomial.C b :=
        Polynomial.eq_of_monic_of_associated hm hmonic hassoc
      have hirr := minpoly.irreducible hint
      rw [heq] at hirr
      exact hred hirr
    exact lt_of_le_of_ne hle hne
  · intro hlt hirr
    rw [hfr] at hlt
    have heq : Polynomial.X ^ q - Polynomial.C b = minpoly E a :=
      minpoly.eq_of_irreducible_of_monic hirr haeval hmonic
    have hdeg : (minpoly E a).natDegree = q := by
      rw [← heq]
      exact Polynomial.natDegree_X_pow_sub_C
    omega
