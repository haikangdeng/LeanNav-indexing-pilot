import Mathlib

open Subgroup

theorem LeanNavCases.FateH007.Kimi.Automatic.le_centralizer_centralizer_of_centralizer_eq_bot {G : Type} [Group G] (H K : Subgroup G)
    [H.Normal] (h1 : K ≤ H) [(K.subgroupOf H).Normal]
    (h2 : Subgroup.centralizer (K.subgroupOf H) = (⊥ : Subgroup H)) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (K : Set G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro c hc
  change c ∈ Subgroup.centralizer (K : Set G) at hc
  have hch_mem : h * c * h⁻¹ ∈ Subgroup.centralizer (K : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    change k ∈ K at hk
    let k' := h⁻¹ * k * h
    have hkh : h⁻¹ ∈ H := H.inv_mem hh
    have hk' : k' ∈ K := by
      dsimp [k']
      have hnorm := (Subgroup.normal_subgroupOf_iff h1).mp
        (inferInstance : (K.subgroupOf H).Normal)
      have hk'' := hnorm k (h⁻¹) hk hkh
      simpa using hk''
    have hk_eq : k = h * k' * h⁻¹ := by
      dsimp [k']
      group
    have hcomm : k' * c = c * k' :=
      (Subgroup.mem_centralizer_iff.mp hc) k' hk'
    calc
      k * (h * c * h⁻¹)
          = (h * k' * h⁻¹) * (h * c * h⁻¹) := by
            rw [hk_eq]
      _ = h * k' * c * h⁻¹ := by group
      _ = h * (k' * c) * h⁻¹ := by rw [mul_assoc h k' c]
      _ = h * (c * k') * h⁻¹ := by rw [hcomm]
      _ = h * c * k' * h⁻¹ := by rw [← mul_assoc h c k']
      _ = (h * c * h⁻¹) * k := by
            rw [hk_eq]
            group
  have hc_inv : c⁻¹ ∈ Subgroup.centralizer (K : Set G) :=
    (Subgroup.centralizer (K : Set G)).inv_mem hc
  have hd_centralizer :
      h * c * h⁻¹ * c⁻¹ ∈ Subgroup.centralizer (K : Set G) :=
    (Subgroup.centralizer (K : Set G)).mul_mem hch_mem hc_inv
  have hkh : h⁻¹ ∈ H := H.inv_mem hh
  have hconjH : c * h⁻¹ * c⁻¹ ∈ H :=
    Subgroup.Normal.conj_mem (inferInstance : H.Normal) (h⁻¹) hkh c
  have hdH : h * c * h⁻¹ * c⁻¹ ∈ H := by
    have hmem := H.mul_mem hh hconjH
    simpa [mul_assoc] using hmem
  let d : H := ⟨h * c * h⁻¹ * c⁻¹, hdH⟩
  have hdHcentral : d ∈ Subgroup.centralizer (K.subgroupOf H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    change k ∈ K.subgroupOf H at hk
    have hkG : (k : G) ∈ K := Subgroup.mem_subgroupOf.mp hk
    have hcomm :=
      (Subgroup.mem_centralizer_iff.mp hd_centralizer) (k : G) hkG
    apply Subtype.ext
    simpa [d] using hcomm
  have hd_bot : d ∈ (⊥ : Subgroup H) := by
    rwa [h2] at hdHcentral
  have hd_one : d = 1 := by
    simpa using hd_bot
  have hdG : h * c * h⁻¹ * c⁻¹ = 1 := by
    have := congrArg Subtype.val hd_one
    simpa [d] using this
  have hconj_eq : h * c * h⁻¹ = c := by
    calc
      h * c * h⁻¹ = (h * c * h⁻¹ * c⁻¹) * c := by group
      _ = 1 * c := by rw [hdG]
      _ = c := by rw [one_mul]
  calc
    c * h = (h * c * h⁻¹) * h := by rw [hconj_eq]
    _ = h * c := by group
