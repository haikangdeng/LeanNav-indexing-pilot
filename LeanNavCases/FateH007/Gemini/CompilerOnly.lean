import Mathlib

open Subgroup

theorem LeanNavCases.FateH007.Gemini.CompilerOnly.le_centralizer_centralizer_of_centralizer_eq_bot {G : Type} [Group G] (H K : Subgroup G)
    [H.Normal] (h1 : K ≤ H) [(K.subgroupOf H).Normal]
    (h2 : Subgroup.centralizer (K.subgroupOf H) = (⊥ : Subgroup H)) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (K : Set G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro c hc
  have h_inv_in_H : h⁻¹ ∈ H := inv_mem hh
  have hc_eq : ∀ x ∈ K, x * c = c * x := by
    intro x hx
    have h_mem : x ∈ (K : Set G) := hx
    have eq_mem := Subgroup.mem_centralizer_iff.mp hc x h_mem
    first | exact eq_mem | exact eq_mem.symm
  have hcinv_eq : ∀ x ∈ K, x * c⁻¹ = c⁻¹ * x := by
    intro x hx
    have hx_c : x * c = c * x := hc_eq x hx
    calc
      x * c⁻¹ = c⁻¹ * (c * x) * c⁻¹ := by group
      _       = c⁻¹ * (x * c) * c⁻¹ := by rw [← hx_c]
      _       = c⁻¹ * x := by group
  have calc1 : ∀ k ∈ K, h * c * h⁻¹ * c⁻¹ * k = k * (h * c * h⁻¹ * c⁻¹) := by
    intro k hk
    have h_comm_k_c : k * c⁻¹ = c⁻¹ * k := hcinv_eq k hk
    have hkx : h⁻¹ * k * (h⁻¹)⁻¹ ∈ K := by
      let n : H := ⟨k, h1 hk⟩
      let g : H := ⟨h⁻¹, h_inv_in_H⟩
      have h_conj : g * n * g⁻¹ ∈ K.subgroupOf H := by
        apply Subgroup.Normal.conj_mem
        try exact inferInstance
        exact hk
      exact h_conj
    have h_comm_x_c : (h⁻¹ * k * (h⁻¹)⁻¹) * c = c * (h⁻¹ * k * (h⁻¹)⁻¹) := by
      exact hc_eq (h⁻¹ * k * (h⁻¹)⁻¹) hkx
    calc
      h * c * h⁻¹ * c⁻¹ * k
        = h * c * h⁻¹ * (c⁻¹ * k) := by group
      _ = h * c * h⁻¹ * (k * c⁻¹) := by rw [← h_comm_k_c]
      _ = h * c * (h⁻¹ * k * (h⁻¹)⁻¹) * h⁻¹ * c⁻¹ := by group
      _ = h * (c * (h⁻¹ * k * (h⁻¹)⁻¹)) * h⁻¹ * c⁻¹ := by group
      _ = h * ((h⁻¹ * k * (h⁻¹)⁻¹) * c) * h⁻¹ * c⁻¹ := by rw [← h_comm_x_c]
      _ = k * (h * c * h⁻¹ * c⁻¹) := by group
  have hx2 : c * h⁻¹ * c⁻¹ ∈ H := by
    apply Subgroup.Normal.conj_mem
    try exact inferInstance
    exact h_inv_in_H
  have hx : h * c * h⁻¹ * c⁻¹ ∈ H := by
    have h_mul : h * (c * h⁻¹ * c⁻¹) ∈ H := mul_mem hh hx2
    have eq : h * (c * h⁻¹ * c⁻¹) = h * c * h⁻¹ * c⁻¹ := by group
    rw [← eq]
    exact h_mul
  have hx_cent : (⟨h * c * h⁻¹ * c⁻¹, hx⟩ : H) ∈ Subgroup.centralizer (K.subgroupOf H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k_H hk_H
    have eq : h * c * h⁻¹ * c⁻¹ * k_H.1 = k_H.1 * (h * c * h⁻¹ * c⁻¹) := calc1 k_H.1 hk_H
    have eq2 : (⟨h * c * h⁻¹ * c⁻¹, hx⟩ : H) * k_H = k_H * (⟨h * c * h⁻¹ * c⁻¹, hx⟩ : H) := by
      apply Subtype.ext
      exact eq
    first | exact eq2 | exact eq2.symm
  have hx_bot : (⟨h * c * h⁻¹ * c⁻¹, hx⟩ : H) = 1 := by
    have h_in_bot : (⟨h * c * h⁻¹ * c⁻¹, hx⟩ : H) ∈ (⊥ : Subgroup H) := by
      rw [← h2]
      exact hx_cent
    exact Subgroup.mem_bot.mp h_in_bot
  have hx_eq : h * c * h⁻¹ * c⁻¹ = 1 := by
    have := congrArg Subtype.val hx_bot
    exact this
  have final_eq : h * c = c * h :=
    calc
      h * c = h * c * h⁻¹ * c⁻¹ * c * h := by group
      _     = 1 * c * h := by rw [hx_eq]
      _     = c * h := by group
  first | exact final_eq | exact final_eq.symm
