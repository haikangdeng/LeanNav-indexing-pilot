import Mathlib

open Subgroup

theorem LeanNavCases.FateH007.Kimi.CompilerOnly.le_centralizer_centralizer_of_centralizer_eq_bot {G : Type} [Group G] (H K : Subgroup G)
    [H.Normal] (h1 : K ≤ H) [(K.subgroupOf H).Normal]
    (h2 : Subgroup.centralizer (K.subgroupOf H) = (⊥ : Subgroup H)) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (K : Set G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hxC : x ∈ Subgroup.centralizer (K : Set G) := hx
  have hx' : ∀ y ∈ (K : Set G), y * x = x * y := Subgroup.mem_centralizer_iff.mp hxC
  let c : G := x * h * x⁻¹ * h⁻¹
  have hcH : c ∈ H := by
    have hxh : x * h * x⁻¹ ∈ H := (inferInstance : H.Normal).conj_mem h hh x
    dsimp [c]
    exact H.mul_mem hxh (H.inv_mem hh)
  have hcC : c ∈ Subgroup.centralizer (K : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have hkH : k ∈ H := h1 hk
    have ha : h⁻¹ * k * h ∈ K := by
      have hmem :=
        (inferInstance : (K.subgroupOf H).Normal).conj_mem (⟨k, hkH⟩ : H) hk (⟨h, hh⟩ : H)⁻¹
      rw [inv_inv] at hmem
      exact hmem
    have hxa : (h⁻¹ * k * h) * x = x * (h⁻¹ * k * h) := hx' _ ha
    have hxk : k * x = x * k := hx' _ hk
    have hxa_inv : x⁻¹ * (h⁻¹ * k * h) = (h⁻¹ * k * h) * x⁻¹ := by
      calc x⁻¹ * (h⁻¹ * k * h)
          = x⁻¹ * ((h⁻¹ * k * h) * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * (h⁻¹ * k * h)) * x⁻¹ := by rw [hxa]
        _ = (h⁻¹ * k * h) * x⁻¹ := by group
    have hck : k * c = c * k := by
      calc k * c = k * x * h * x⁻¹ * h⁻¹ := by dsimp [c]; group
        _ = x * k * h * x⁻¹ * h⁻¹ := by rw [hxk]
        _ = x * h * ((h⁻¹ * k * h) * x⁻¹) * h⁻¹ := by group
        _ = x * h * (x⁻¹ * (h⁻¹ * k * h)) * h⁻¹ := by rw [hxa_inv]
        _ = c * k := by dsimp [c]; group
    exact hck
  have hcKsub : (⟨c, hcH⟩ : H) ∈ Subgroup.centralizer ((K.subgroupOf H : Subgroup H) : Set H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hyG : (y : G) ∈ K := hy
    have hcomm : (y : G) * c = c * (y : G) := Subgroup.mem_centralizer_iff.mp hcC (y : G) hyG
    exact Subtype.ext hcomm
  have hcm := hcKsub
  rw [h2] at hcm
  have hcH_eq : (⟨c, hcH⟩ : H) = 1 := Subgroup.mem_bot.mp hcm
  have hc_eq : c = 1 := congrArg (fun z : H => (z : G)) hcH_eq
  have hch : c * h = h := by rw [hc_eq, one_mul]
  have e1 : x * h * x⁻¹ = h := by
    calc x * h * x⁻¹ = c * h := by dsimp [c]; group
      _ = h := hch
  have e2 : x * h = h * x := by
    calc x * h = x * h * x⁻¹ * x := by group
      _ = h * x := by rw [e1]
  exact e2
