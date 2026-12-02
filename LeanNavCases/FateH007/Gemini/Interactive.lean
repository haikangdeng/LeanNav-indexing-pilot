import Mathlib

open Subgroup

theorem LeanNavCases.FateH007.Gemini.Interactive.le_centralizer_centralizer_of_centralizer_eq_bot {G : Type} [Group G] (H K : Subgroup G)
    [H.Normal] (h1 : K ≤ H) [(K.subgroupOf H).Normal]
    (h2 : Subgroup.centralizer (K.subgroupOf H) = (⊥ : Subgroup H)) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (K : Set G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro c hc
  have hc_comm : ∀ x ∈ K, x * c = c * x := Subgroup.mem_centralizer_iff.mp hc
  have hc_inv_comm : ∀ x ∈ K, x * c⁻¹ = c⁻¹ * x := by
    intro x hx
    calc
      x * c⁻¹ = c⁻¹ * (c * x) * c⁻¹ := by group
      _ = c⁻¹ * (x * c) * c⁻¹ := by rw [← hc_comm x hx]
      _ = c⁻¹ * x := by group
  have h_inv : h⁻¹ ∈ H := inv_mem hh
  have step1 : c * h⁻¹ * c⁻¹ ∈ H := Subgroup.Normal.conj_mem inferInstance h⁻¹ h_inv c
  have step2 : h * (c * h⁻¹ * c⁻¹) ∈ H := mul_mem hh step1
  have hy : h * c * h⁻¹ * c⁻¹ ∈ H := by
    have eq : h * (c * h⁻¹ * c⁻¹) = h * c * h⁻¹ * c⁻¹ := by group
    rwa [eq] at step2
  have hyK : ∀ k ∈ K, (h * c * h⁻¹ * c⁻¹) * k = k * (h * c * h⁻¹ * c⁻¹) := by
    intro k hk
    have h_normal : ∀ k' h', k' ∈ K → h' ∈ H → h' * k' * h'⁻¹ ∈ K :=
      (Subgroup.normal_subgroupOf_iff h1).mp inferInstance
    have h_inv_k_h_mem : h⁻¹ * k * h⁻¹⁻¹ ∈ K := h_normal k h⁻¹ hk h_inv
    have h_inv_k_h : h⁻¹ * k * h ∈ K := by
      have eq : h⁻¹ * k * h⁻¹⁻¹ = h⁻¹ * k * h := by group
      rwa [← eq]
    calc
      (h * c * h⁻¹ * c⁻¹) * k
        = h * c * h⁻¹ * (c⁻¹ * k) := by group
      _ = h * c * h⁻¹ * (k * c⁻¹) := by rw [← hc_inv_comm k hk]
      _ = h * (c * (h⁻¹ * k * h)) * h⁻¹ * c⁻¹ := by group
      _ = h * ((h⁻¹ * k * h) * c) * h⁻¹ * c⁻¹ := by rw [← hc_comm (h⁻¹ * k * h) h_inv_k_h]
      _ = k * (h * c * h⁻¹ * c⁻¹) := by group
  have h_in_cent : (⟨h * c * h⁻¹ * c⁻¹, hy⟩ : H) ∈ Subgroup.centralizer (K.subgroupOf H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have hk_K : (k : G) ∈ K := Subgroup.mem_subgroupOf.mp hk
    apply Subtype.ext
    change (k : G) * (h * c * h⁻¹ * c⁻¹) = (h * c * h⁻¹ * c⁻¹) * (k : G)
    exact (hyK (k : G) hk_K).symm
  have h_bot : (⟨h * c * h⁻¹ * c⁻¹, hy⟩ : H) ∈ (⊥ : Subgroup H) := h2 ▸ h_in_cent
  have h_bot_eq : (⟨h * c * h⁻¹ * c⁻¹, hy⟩ : H) = 1 := Subgroup.mem_bot.mp h_bot
  have hy_eq_one : h * c * h⁻¹ * c⁻¹ = 1 := by
    have h_val := congrArg (fun x : H => (x : G)) h_bot_eq
    exact h_val
  calc
    c * h = 1 * (c * h) := by group
    _ = (h * c * h⁻¹ * c⁻¹) * (c * h) := by rw [← hy_eq_one]
    _ = h * c := by group
