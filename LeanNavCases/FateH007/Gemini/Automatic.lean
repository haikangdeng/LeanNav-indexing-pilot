import Mathlib

open Subgroup

theorem LeanNavCases.FateH007.Gemini.Automatic.le_centralizer_centralizer_of_centralizer_eq_bot {G : Type} [Group G] (H K : Subgroup G)
    [H.Normal] (h1 : K ≤ H) [(K.subgroupOf H).Normal]
    (h2 : Subgroup.centralizer (K.subgroupOf H) = (⊥ : Subgroup H)) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (K : Set G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  have hc : h⁻¹ * g⁻¹ * h * g ∈ H := by
    have h1 : g⁻¹ * h * g ∈ H := by
      have h_norm : H.Normal := inferInstance
      have := h_norm.conj_mem h hh g⁻¹
      rwa [inv_inv] at this
    have h2 : h⁻¹ ∈ H := H.inv_mem hh
    have h3 : h⁻¹ * (g⁻¹ * h * g) ∈ H := H.mul_mem h2 h1
    have eq : h⁻¹ * (g⁻¹ * h * g) = h⁻¹ * g⁻¹ * h * g := by group
    rwa [eq] at h3
  let c : H := ⟨h⁻¹ * g⁻¹ * h * g, hc⟩
  have hc_cent : c ∈ Subgroup.centralizer (K.subgroupOf H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have hk_K : (k : G) ∈ K := hk
    have h_normK_mem : (⟨h, hh⟩ : H) * k * (⟨h, hh⟩ : H)⁻¹ ∈ K.subgroupOf H :=
      (inferInstance : (K.subgroupOf H).Normal).conj_mem k hk ⟨h, hh⟩
    have h_normK : h * (k : G) * h⁻¹ ∈ K := by
      change ((⟨h, hh⟩ : H) * k * (⟨h, hh⟩ : H)⁻¹ : G) ∈ K
      exact h_normK_mem
    have hg_inv : g⁻¹ ∈ Subgroup.centralizer (K : Set G) :=
      (Subgroup.centralizer (K : Set G)).inv_mem hg
    have hg1 : (k : G) * g = g * (k : G) := Subgroup.mem_centralizer_iff.mp hg (k : G) hk_K
    have hg1_inv : (k : G) * g⁻¹ = g⁻¹ * (k : G) := Subgroup.mem_centralizer_iff.mp hg_inv (k : G) hk_K
    have hg2_inv : (h * (k : G) * h⁻¹) * g⁻¹ = g⁻¹ * (h * (k : G) * h⁻¹) :=
      Subgroup.mem_centralizer_iff.mp hg_inv (h * (k : G) * h⁻¹) h_normK
    apply Subtype.ext
    change (k : G) * (h⁻¹ * g⁻¹ * h * g) = (h⁻¹ * g⁻¹ * h * g) * (k : G)
    calc (k : G) * (h⁻¹ * g⁻¹ * h * g)
      _ = h⁻¹ * (h * (k : G) * h⁻¹) * g⁻¹ * h * g := by group
      _ = h⁻¹ * ((h * (k : G) * h⁻¹) * g⁻¹) * h * g := by group
      _ = h⁻¹ * (g⁻¹ * (h * (k : G) * h⁻¹)) * h * g := by rw [hg2_inv]
      _ = h⁻¹ * g⁻¹ * h * (k : G) * h⁻¹ * h * g := by group
      _ = h⁻¹ * g⁻¹ * h * ((k : G) * g) := by group
      _ = h⁻¹ * g⁻¹ * h * (g * (k : G)) := by rw [hg1]
      _ = (h⁻¹ * g⁻¹ * h * g) * (k : G) := by group
  have c_eq_one : c = 1 := by
    have hc_bot : c ∈ (⊥ : Subgroup H) := by
      rw [← h2]
      exact hc_cent
    exact Subgroup.mem_bot.mp hc_bot
  have c_val_eq_one : h⁻¹ * g⁻¹ * h * g = 1 := by
    calc h⁻¹ * g⁻¹ * h * g = (c : G) := rfl
      _ = ((1 : H) : G) := congr_arg Subtype.val c_eq_one
      _ = 1 := rfl
  calc g * h
    _ = g * h * 1 := by group
    _ = g * h * (h⁻¹ * g⁻¹ * h * g) := by rw [← c_val_eq_one]
    _ = h * g := by group
