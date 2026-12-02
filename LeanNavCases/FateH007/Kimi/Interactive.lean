import Mathlib

open Subgroup

theorem LeanNavCases.FateH007.Kimi.Interactive.le_centralizer_centralizer_of_centralizer_eq_bot {G : Type} [Group G] (H K : Subgroup G)
    [H.Normal] (h1 : K ≤ H) [(K.subgroupOf H).Normal]
    (h2 : Subgroup.centralizer (K.subgroupOf H) = (⊥ : Subgroup H)) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (K : Set G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro g hg0
  have hgC : g ∈ Subgroup.centralizer (K : Set G) := hg0
  have hg : ∀ x ∈ (K : Set G), x * g = g * x := Subgroup.mem_centralizer_iff.mp hgC
  have hcg : g⁻¹ * h⁻¹ * g ∈ H :=
    Subgroup.Normal.conj_mem' inferInstance h⁻¹ (H.inv_mem hh) g
  have hcH : g⁻¹ * h⁻¹ * g * h ∈ H := H.mul_mem hcg hh
  have hmem : (⟨g⁻¹ * h⁻¹ * g * h, hcH⟩ : H) ∈
      Subgroup.centralizer (K.subgroupOf H : Set H) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro ⟨k, hk⟩ hkk
    have kK : k ∈ (K : Set G) := Subgroup.mem_subgroupOf.mp hkk
    have hkh : h * k * h⁻¹ ∈ K := by
      have htmp :=
        Subgroup.Normal.conj_mem (G := H) (H := K.subgroupOf H) inferInstance ⟨k, hk⟩ hkk ⟨h, hh⟩
      have htmp2 := Subgroup.mem_subgroupOf.mp htmp
      simpa using htmp2
    have hg1 : (h * k * h⁻¹) * g = g * (h * k * h⁻¹) := hg _ hkh
    have hg2 : k * g = g * k := hg k kK
    have hg3 : k * g⁻¹ = g⁻¹ * k := by
      calc k * g⁻¹ = g⁻¹ * (g * k) * g⁻¹ := by group
        _ = g⁻¹ * (k * g) * g⁻¹ := by rw [← hg2]
        _ = g⁻¹ * k := by group
    have E : h⁻¹ * g * h * k = k * (h⁻¹ * g * h) := by
      calc h⁻¹ * g * h * k = h⁻¹ * (g * (h * k * h⁻¹)) * h := by group
        _ = h⁻¹ * ((h * k * h⁻¹) * g) * h := by rw [← hg1]
        _ = k * (h⁻¹ * g * h) := by group
    apply Subtype.ext
    show k * (g⁻¹ * h⁻¹ * g * h) = (g⁻¹ * h⁻¹ * g * h) * k
    calc k * (g⁻¹ * h⁻¹ * g * h) = (k * g⁻¹) * (h⁻¹ * g * h) := by group
      _ = (g⁻¹ * k) * (h⁻¹ * g * h) := by rw [hg3]
      _ = g⁻¹ * (k * (h⁻¹ * g * h)) := by group
      _ = g⁻¹ * ((h⁻¹ * g * h) * k) := by rw [← E]
      _ = (g⁻¹ * h⁻¹ * g * h) * k := by group
  rw [h2] at hmem
  have cG : g⁻¹ * h⁻¹ * g * h = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
  calc g * h = (h * g) * (g⁻¹ * h⁻¹ * g * h) := by group
    _ = (h * g) * 1 := by rw [cG]
    _ = h * g := by group
