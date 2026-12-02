import Mathlib

open Polynomial

theorem LeanNavCases.FateH034.Kimi.Automatic.not_irreducible_iff_finrank_lt {E E': Type} [Field E] [CharZero E] [Field E'] [Algebra E E'] {q : ℕ}
    [Fact q.Prime] {b : E} (hb : b ≠ 0) (not_pow : ∀ c : E, c ^ q ≠ b) {a : E'}
    (ha : a ^ q = algebraMap E E' b) (haE : ⊤ = IntermediateField.adjoin E {a}) :
    ¬ Irreducible (X ^ q - C b) ↔ Module.finrank E E' < q := by
  have hq0 : q ≠ 0 := (Fact.out : q.Prime).pos.ne'
  have hroot : Polynomial.aeval a (X ^ q - C b : E[X]) = 0 := by
    simp [ha]
  have h_irred : Irreducible (X ^ q - C b : E[X]) :=
    X_pow_sub_C_irreducible_of_prime (Fact.out : q.Prime) not_pow
  have hmonic : (X ^ q - C b : E[X]).Monic :=
    Polynomial.monic_X_pow_sub_C b hq0
  have hmin : minpoly E a = (X ^ q - C b : E[X]) :=
    (minpoly.eq_of_irreducible_of_monic h_irred hroot hmonic).symm
  have hintegral : IsIntegral E a := ⟨X ^ q - C b, hmonic, hroot⟩
  have hdim : Module.finrank E E' = (minpoly E a).natDegree := by
    rw [← IntermediateField.finrank_top', haE]
    exact IntermediateField.adjoin.finrank hintegral
  have hfin : Module.finrank E E' = q := by
    rw [hdim, hmin, Polynomial.natDegree_X_pow_sub_C]
  constructor
  · intro h
    exact False.elim (h h_irred)
  · intro hlt
    rw [hfin] at hlt
    exact False.elim (Nat.lt_irrefl q hlt)
