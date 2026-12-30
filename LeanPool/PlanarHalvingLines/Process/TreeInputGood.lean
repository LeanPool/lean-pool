/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop38.Hyp

/-! # Good points and local mass in the segment process -/

@[expose] public section

noncomputable section


namespace Halving
namespace TreeInput

open Finset Process SlopeTree Forks Segments

variable {M : TreeModel} {σ : SegPar}

open Classical in
theorem mem_filter_any {α : Type*} {p : α → Prop} (inst : DecidablePred p) {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

open Classical in
theorem good_at_dpt {l : ℕ} {g : M.Φ}
    (hS : (pth M σ g).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam (dpt M σ (l + 1) g)) :
    M.flagTree.GoodAt M.pt σ.lam0 σ.α σ.γ σ.r0 (dpt M σ (l + 1) g) g := hS.2.1

open Classical in
theorem u_bounds (d : ℕ) (k : ℤ) (r : ℕ) (f : M.Φ) {kF : ℤ}
    (hF : M.flagTree.key (d + 1 + r) f = kF) :
    (kF : ℝ) / 2 ^ (r + 1) - k ≤ (M.F.flagSlope f.val - scA M (d, k)) / wcA (d, k) ∧
      (M.F.flagSlope f.val - scA M (d, k)) / wcA (d, k) < ((kF : ℝ) + 1) / 2 ^ (r + 1) - k := by
  have e : (M.F.flagSlope f.val - M.θ) / cw (d + 1 + r) =
      ((M.F.flagSlope f.val - scA M (d, k)) / wcA (d, k) + k) * 2 ^ (r + 1) := by
    unfold cw scA wcA
    dsimp only
    rw [show d + 1 + r = d + (r + 1) by omega, pow_add]
    field_simp
    ring
  have h : cidx M.θ (d + 1 + r) (M.F.flagSlope f.val) = kF := hF
  rw [cidx, Int.floor_eq_iff, e] at h
  have hP : (0 : ℝ) < 2 ^ (r + 1) := by positivity
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hP]; linarith
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hP]; linarith

open Classical in
theorem mass_bound {l : ℕ} {g : M.Φ} {a : ℝ} (U : Set ℝ) (t : Finset M.Φ)
    (hm : a * M.flagTree.cmP M.pt (dpt M σ (l + 1) g) g ≤ M.flagTree.mass t)
    (ht : ∀ f ∈ t, f ∈ M.flagTree.cellP M.pt (dpt M σ (l + 1) g) g ∧
      (M.F.flagSlope f.val - scA M (cF M σ (l + 1) g)) / wcA (cF M σ (l + 1) g) ∈ U)
    (s1 s2 : Finset M.Φ)
    (h1 : ∀ f, f ∈ s1 ↔
      (M.pt f = M.pt g ∧ cellA M σ (l + 1) (M.F.flagSlope f.val) = cF M σ (l + 1) g))
    (h2 : ∀ f, (M.pt f = M.pt g ∧ cellA M σ (l + 1) (M.F.flagSlope f.val) = cF M σ (l + 1) g ∧
      (M.F.flagSlope f.val - scA M (cF M σ (l + 1) g)) / wcA (cF M σ (l + 1) g) ∈ U) → f ∈ s2) :
    a * ∑ f ∈ s1, (treeInput M σ).μ f ≤ ∑ f ∈ s2, (treeInput M σ).μ f := by
  have hcell : ∀ f, f ∈ M.flagTree.cellP M.pt (dpt M σ (l + 1) g) g ↔
      (M.pt f = M.pt g ∧ cellA M σ (l + 1) (M.F.flagSlope f.val) = cF M σ (l + 1) g) := by
    intro f
    rw [M.flagTree.mem_cellP M.pt, cellA_flag, cF_eq_iff_key]
  have e1 : ∑ f ∈ s1, (treeInput M σ).μ f = M.flagTree.cmP M.pt (dpt M σ (l + 1) g) g := by
    unfold FlagTree.cmP FlagTree.mass
    refine Finset.sum_congr ?_ (fun f _ => rfl)
    ext f
    rw [h1 f, hcell f]
  have e2 : ∑ f ∈ s2, (treeInput M σ).μ f = ∑ f ∈ s2, M.flagTree.μ f := rfl
  rw [e1, e2]
  refine hm.trans ?_
  unfold FlagTree.mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    obtain ⟨hc, hu⟩ := ht f hf
    obtain ⟨hp, hcl⟩ := (hcell f).1 hc
    exact h2 f ⟨hp, hcl, hu⟩
  · intro f _ _
    exact (M.flagTree.μ_pos f).le

open Classical in
theorem hGood_holds : Prop38.HGood := by
  intro lam0 α γ r0 hl0 hl1 hα hγ
  refine ⟨min α 1, γ, lt_min hα one_pos, min_le_right _ _, hγ, ?_⟩
  intro M σ e1 e2 e3 e4 l p c hsel
  have hsel' : selA M σ (l + 1) p c = true := hsel
  rw [selA, decide_eq_true_iff] at hsel'
  obtain ⟨-, g, rfl, rfl, hS⟩ := hsel'
  have hgood := good_at_dpt hS
  rw [e2, e3, e4] at hgood
  obtain ⟨-, kL, kR, hkL, hkR, hmL, hmR, hgap⟩ := hgood
  obtain ⟨k, hk⟩ : ∃ k, M.flagTree.key (dpt M σ (l + 1) g) g = k := ⟨_, rfl⟩
  rw [hk] at hkL hkR
  have hc : cF M σ (l + 1) g = (dpt M σ (l + 1) g, k) := by
    exact congrArg (Prod.mk (dpt M σ (l + 1) g)) hk
  have hP : (0 : ℝ) < 2 ^ r0 := by positivity
  have hP2 : (2 : ℝ) ^ (r0 + 1) = 2 * 2 ^ r0 := by rw [pow_succ]; ring
  have h2r : (0 : ℤ) < 2 ^ r0 := by positivity
  obtain ⟨hL1, hL2⟩ := Segments.int_div_bounds h2r hkL
  obtain ⟨hR1, hR2⟩ := Segments.int_div_bounds h2r hkR
  have hL1' : 2 * (k : ℝ) * 2 ^ r0 ≤ kL := by exact_mod_cast hL1
  have hL2' : (kL : ℝ) + 1 ≤ 2 * (k : ℝ) * 2 ^ r0 + 2 ^ r0 := by
    exact_mod_cast Int.add_one_le_iff.mpr hL2
  have hR1' : (2 * (k : ℝ) + 1) * 2 ^ r0 ≤ kR := by exact_mod_cast hR1
  have hR2' : (kR : ℝ) + 1 ≤ (2 * (k : ℝ) + 1) * 2 ^ r0 + 2 ^ r0 := by
    exact_mod_cast Int.add_one_le_iff.mpr hR2
  obtain ⟨U1, hU1⟩ : ∃ U : Set ℝ,
      U = Set.Icc ((kL : ℝ) / 2 ^ (r0 + 1) - k) (((kL : ℝ) + 1) / 2 ^ (r0 + 1) - k) := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U : Set ℝ,
      U = Set.Icc ((kR : ℝ) / 2 ^ (r0 + 1) - k) (((kR : ℝ) + 1) / 2 ^ (r0 + 1) - k) := ⟨_, rfl⟩
  have hcm : 0 ≤ M.flagTree.cmP M.pt (dpt M σ (l + 1) g) g := (M.flagTree.cmP_pos M.pt _ g).le
  refine ⟨U1, U2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU1]
    rintro u ⟨hu1, hu2⟩
    rw [hP2] at hu1 hu2
    have a1 : (k : ℝ) ≤ kL / (2 * 2 ^ r0) := by rw [le_div_iff₀ (by positivity)]; linarith
    have a2 : ((kL : ℝ) + 1) / (2 * 2 ^ r0) ≤ k + 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    constructor <;> linarith
  · rw [hU2]
    rintro u ⟨hu1, hu2⟩
    rw [hP2] at hu1 hu2
    have a1 : (k : ℝ) ≤ kR / (2 * 2 ^ r0) := by rw [le_div_iff₀ (by positivity)]; linarith
    have a2 : ((kR : ℝ) + 1) / (2 * 2 ^ r0) ≤ k + 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    constructor <;> linarith
  · rw [hU1, hU2]
    rintro u ⟨-, hu2⟩ v ⟨hv1, -⟩
    have hg : γ ≤ ((kR : ℝ) - kL - 1) / 2 ^ (r0 + 1) := by
      rw [le_div_iff₀ (by positivity)]; exact hgap
    have e : ((kR : ℝ) - kL - 1) / 2 ^ (r0 + 1) =
        ((kR : ℝ) / 2 ^ (r0 + 1) - k) - (((kL : ℝ) + 1) / 2 ^ (r0 + 1) - k) := by ring
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · refine mass_bound U1 _ ((mul_le_mul_of_nonneg_right (min_le_left α 1) hcm).trans hmL)
      ?_ _ _ ?_ ?_
    · intro f hf
      rw [mem_filter_any] at hf
      refine ⟨hf.1, ?_⟩
      rw [hc, hU1]
      obtain ⟨b1, b2⟩ := u_bounds (dpt M σ (l + 1) g) k r0 f hf.2
      exact ⟨b1, b2.le⟩
    · intro f
      rw [mem_filter_any]
      simp only [Finset.mem_univ, true_and]
      exact Iff.rfl
    · intro f hf
      rw [mem_filter_any]
      exact ⟨Finset.mem_univ f, hf⟩
  · refine mass_bound U2 _ ((mul_le_mul_of_nonneg_right (min_le_left α 1) hcm).trans hmR)
      ?_ _ _ ?_ ?_
    · intro f hf
      rw [mem_filter_any] at hf
      refine ⟨hf.1, ?_⟩
      rw [hc, hU2]
      obtain ⟨b1, b2⟩ := u_bounds (dpt M σ (l + 1) g) k r0 f hf.2
      exact ⟨b1, b2.le⟩
    · intro f
      rw [mem_filter_any]
      simp only [Finset.mem_univ, true_and]
      exact Iff.rfl
    · intro f hf
      rw [mem_filter_any]
      exact ⟨Finset.mem_univ f, hf⟩

end TreeInput
end Halving
