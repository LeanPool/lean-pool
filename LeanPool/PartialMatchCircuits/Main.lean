/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.PartialMatchCircuits.Defs
public import LeanPool.PartialMatchCircuits.Preliminaries
public import LeanPool.PartialMatchCircuits.BaseCircuits
public import LeanPool.PartialMatchCircuits.Rebalancing
public import LeanPool.PartialMatchCircuits.RationalCert
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact `{-1, 0, +1}` Linear Circuits for Partial Match Below the Fredman–Volper Exponent

This file proves the strict exponent inequality in Question 12.28 of Lixi Ye,
`arXiv:2612.05835v1`, Section 12.7, from the bound in the companion note’s Theorem 1:
`Γ_δ(P₁; EXACT_ℤ) ≤ 47 / 160 = 0.29375 < 1469 / 5000 = 0.2938 < γ_FV`.

## Proof Architecture
- `Preliminaries`: binary entropy `h(u, v)`, `λ_s(r)`, binomial-entropy bounds,
  probabilistic covering (Stein–Lovász union bound), calculus of `ψ`, `λ_s(r)`, `h(u, v)`,
  and the weighted discrete Hölder inequality.
- `BaseCircuits`: `PM1` circuits, colored `τ`-volume `Υ`, signed Fredman–Volper degree bounds
  from **Lemma 2**, and **Proposition 3** (mirror-triangle `(A + 1)`-color `PM1`
  circuit with deterministic rarer-symbol routing and Hölder weights `(1/12, 8)`).
- `Rebalancing`: **Lemma 4** (uniform mixed-slice rebalancing via the finite-sum Gaussian
  potential `Φ(λ)`) and **Lemma 5** (random-permutation block balancing).
- `RationalCert`: **Lemma 6** (kernel-verified rational certificate for all ten strict
  transcendental inequalities).
- `Main` (this module): assembly of all query slices at block length `k = 2_000_000`
  for `N = k · d`, asymptotic `N`-th root bound `Γ_δ(P₁; EXACT_ℤ) ≤ 47/160 < γ_FV`, and
  closing definitions `answer` and `main_target`.
-/

@[expose] public section

namespace Ye2612

/-! ## Slice Concatenation across `K = 0, …, N` -/

private abbrev ConcatGate (N : ℕ)
    (C_slice : ∀ K : Fin (N + 1), PM1Circuit (sliceMat N K.val)) : Type :=
  Σ K : Fin (N + 1), Fin (C_slice K).sub.m

private def concatSlicesL (N : ℕ)
    (C_slice : ∀ K : Fin (N + 1), PM1Circuit (sliceMat N K.val)) :
    Matrix (BinStr N) (ConcatGate N C_slice) ℤ :=
  Matrix.of fun x g => (C_slice g.1).sub.L x g.2

private def concatSlicesR (N : ℕ)
    (C_slice : ∀ K : Fin (N + 1), PM1Circuit (sliceMat N K.val)) :
    Matrix (ConcatGate N C_slice) (Query N) ℤ :=
  Matrix.of fun g y =>
    if h : (specSet y).card = g.1.val then (C_slice g.1).sub.R g.2 ⟨y, h⟩ else 0

private lemma concatSlicesL_pm1 (N : ℕ)
    (C_slice : ∀ K : Fin (N + 1), PM1Circuit (sliceMat N K.val)) :
    ∀ x g, |concatSlicesL N C_slice x g| ≤ 1 := fun x g => by
  dsimp only [concatSlicesL, Matrix.of_apply]
  exact (C_slice g.1).sub.L_pm1 x g.2

private lemma concatSlicesR_pm1 (N : ℕ)
    (C_slice : ∀ K : Fin (N + 1), PM1Circuit (sliceMat N K.val)) :
    ∀ g y, |concatSlicesR N C_slice g y| ≤ 1 := fun g y => by
  dsimp only [concatSlicesR, Matrix.of_apply]
  split_ifs
  · exact (C_slice g.1).sub.R_pm1 _ _
  · norm_num

/-- Concatenate `PM1` circuits `C_slice K` across all `N + 1` disjoint query slices
`𝒴_{N, 0}, …, 𝒴_{N, N}` to obtain a `PM1` circuit computing the full Kronecker power
`P₁^{\otimes N}` with `maxDeg ≤ (N + 1) · max_K maxDeg(C_slice K)`. -/
private noncomputable def concatSlices (N : ℕ)
    (C_slice : ∀ K : Fin (N + 1), PM1Circuit (sliceMat N K.val)) :
    PM1Circuit (partialMatchKron N) :=
  { sub :=
      PM1Subcircuit.ofFintype
        (concatSlicesL N C_slice) (concatSlicesR N C_slice)
        (concatSlicesL_pm1 N C_slice) (concatSlicesR_pm1 N C_slice)
    mul_eq := by
      refine (PM1Subcircuit.ofFintype_mul
        (concatSlicesL N C_slice) (concatSlicesR N C_slice)
        (concatSlicesL_pm1 N C_slice) (concatSlicesR_pm1 N C_slice)).trans ?_
      ext x y
      simp only [Matrix.mul_apply, concatSlicesL, concatSlicesR, Matrix.of_apply]
      rw [Fintype.sum_sigma]
      let K_y : Fin (N + 1) := ⟨(specSet y).card, Nat.lt_succ_of_le (by
        calc (specSet y).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
          _ = N := by simp)⟩
      rw [Finset.sum_eq_single K_y]
      · simp only [K_y, dite_true]
        have hmul := congr_fun (congr_fun (C_slice K_y).mul_eq x) ⟨y, rfl⟩
        rw [Matrix.mul_apply] at hmul
        exact hmul
      · intro K _ hne
        apply Finset.sum_eq_zero
        intro j _
        have hneq : (specSet y).card ≠ K.val := fun h => hne (Fin.ext h.symm)
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ K_y) h }

private lemma concatSlices_maxDeg_le {N : ℕ}
    (C_slice : ∀ K : Fin (N + 1), PM1Circuit (sliceMat N K.val))
    {D : ℝ} (hD_nn : 0 ≤ D) (hD : ∀ K : Fin (N + 1), ((C_slice K).maxDeg : ℝ) ≤ D) :
    ((concatSlices N C_slice).maxDeg : ℝ) ≤ ((N : ℝ) + 1) * D := by
  classical
  have hL : ((concatSlices N C_slice).maxDegL : ℝ) ≤ ((N : ℝ) + 1) * D := by
    have hnat : ∀ x : BinStr N,
        ((concatSlices N C_slice).sub.degL x : ℝ) ≤ ((N : ℝ) + 1) * D := by
      intro x
      have hdeg := PM1Subcircuit.ofFintype_degL
        (concatSlicesL N C_slice) (concatSlicesR N C_slice)
        (concatSlicesL_pm1 N C_slice) (concatSlicesR_pm1 N C_slice) x
      change ((PM1Subcircuit.ofFintype (concatSlicesL N C_slice) (concatSlicesR N C_slice)
        (concatSlicesL_pm1 N C_slice) (concatSlicesR_pm1 N C_slice)).degL x : ℝ) ≤ _
      rw [hdeg, Finset.card_filter]
      have hcongr : (∑ g : ConcatGate N C_slice,
          if concatSlicesL N C_slice x g ≠ 0 then 1 else 0) =
          ∑ g : ConcatGate N C_slice,
          if (C_slice g.1).sub.L x g.2 ≠ 0 then 1 else 0 :=
        Finset.sum_congr rfl fun g _ => by
          by_cases h : (C_slice g.1).sub.L x g.2 ≠ 0 <;> simp [concatSlicesL, Matrix.of_apply, h]
      rw [hcongr, Fintype.sum_sigma]
      push_cast
      calc ∑ K : Fin (N + 1), ∑ j : Fin (C_slice K).sub.m,
              (if (C_slice K).sub.L x j ≠ 0 then (1 : ℝ) else 0)
          = ∑ K : Fin (N + 1), ((C_slice K).sub.degL x : ℝ) := by
              refine Finset.sum_congr rfl fun K _ => ?_
              unfold PM1Subcircuit.degL CircuitDegree.nonzeroCount
              rw [Finset.card_filter]; push_cast; rfl
        _ ≤ ∑ _K : Fin (N + 1), D := by
              refine Finset.sum_le_sum fun K _ => ?_
              have h1 : ((C_slice K).sub.degL x : ℝ) ≤ ((C_slice K).maxDeg : ℝ) := by
                exact_mod_cast le_trans ((C_slice K).sub.degL_le_maxDegL x) (le_max_left _ _)
              exact le_trans h1 (hD K)
        _ = ((N : ℝ) + 1) * D := by simp [Finset.sum_const]
    have hsup : (concatSlices N C_slice).maxDegL = Finset.univ.sup (concatSlices N
      C_slice).sub.degL := rfl
    by_cases h0 : (concatSlices N C_slice).maxDegL = 0
    · rw [h0, Nat.cast_zero]; positivity
    · obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (concatSlices N C_slice).sub.degL
      rw [hsup, hx]; exact hnat x
  have hR : ((concatSlices N C_slice).maxDegR : ℝ) ≤ ((N : ℝ) + 1) * D := by
    have hnat : ∀ y : Query N,
        ((concatSlices N C_slice).sub.degR y : ℝ) ≤ D := by
      intro y
      have hdeg := PM1Subcircuit.ofFintype_degR
        (concatSlicesL N C_slice) (concatSlicesR N C_slice)
        (concatSlicesL_pm1 N C_slice) (concatSlicesR_pm1 N C_slice) y
      change ((PM1Subcircuit.ofFintype (concatSlicesL N C_slice) (concatSlicesR N C_slice)
        (concatSlicesL_pm1 N C_slice) (concatSlicesR_pm1 N C_slice)).degR y : ℝ) ≤ _
      rw [hdeg, Finset.card_filter]
      have hcongr : (∑ g : ConcatGate N C_slice,
          if concatSlicesR N C_slice g y ≠ 0 then 1 else 0) =
          ∑ g : ConcatGate N C_slice,
          if (if h : (specSet y).card = g.1.val then (C_slice g.1).sub.R g.2 ⟨y,
            h⟩ else 0) ≠ 0 then 1 else 0 :=
        Finset.sum_congr rfl fun g _ => by
          by_cases h : (if h0 : (specSet y).card = g.1.val then (C_slice g.1).sub.R g.2 ⟨y,
            h0⟩ else 0) ≠ 0 <;>
            simp [concatSlicesR, Matrix.of_apply, h]
      rw [hcongr, Fintype.sum_sigma]
      let K_y : Fin (N + 1) := ⟨(specSet y).card, Nat.lt_succ_of_le (by
        calc (specSet y).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
          _ = N := by simp)⟩
      rw [Finset.sum_eq_single K_y]
      · simp only [K_y, dite_true, ← Finset.card_filter]
        have h1 : ((C_slice K_y).sub.degR ⟨y, rfl⟩ : ℝ) ≤ ((C_slice K_y).maxDeg : ℝ) := by
          exact_mod_cast le_trans ((C_slice K_y).sub.degR_le_maxDegR _) (le_max_right _ _)
        exact le_trans h1 (hD K_y)
      · intro K _ hne
        apply Finset.sum_eq_zero; intro j _
        have hneq : (specSet y).card ≠ K.val := fun h => hne (Fin.ext h.symm)
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ K_y) h
    have hsup : (concatSlices N C_slice).maxDegR = Finset.univ.sup (concatSlices N
      C_slice).sub.degR := rfl
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (concatSlices N C_slice).sub.degR
    rw [hsup, hy]
    calc ((concatSlices N C_slice).sub.degR y : ℝ) ≤ D := hnat y
      _ ≤ ((N : ℝ) + 1) * D := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  change ((max (concatSlices N C_slice).maxDegL (concatSlices N C_slice).maxDegR : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max]
  exact max_le hL hR

/-! ## Proof of Theorem 1 -/

/-- Block length `k = 2_000_000` used in Theorem 1. -/
abbrev kBlock : ℕ := 2000000

/-- Danger-band slice index type `𝒮 = {690_000, …, 724_000}`. -/
private abbrev DangerBand : Type := {S : ℕ // S ∈ Finset.Icc 690000 724000}

private lemma dangerBand_base_circuits :
    ∀ S : DangerBand, ∃ B : Fin 3 → ColoredPM1Circuit (sliceMat kBlock S.val),
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin 3,
        (B i).tauVolume τ < 2 * ((kBlock : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (certGamma0 * (kBlock : ℝ)) := by
  classical
  set M : ℝ := 2 * ((kBlock : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (certGamma0 * (kBlock : ℝ))
  intro S
  have hS_bounds : 690000 ≤ S.val ∧ S.val ≤ 724000 := Finset.mem_Icc.mp S.property
  have hS1 : 1 ≤ S.val := by omega
  have hSk : S.val ≤ kBlock - 1 := le_trans hS_bounds.2 (by decide)
  have hs_mem : ((S.val : ℝ) / (kBlock : ℝ)) ∈ Set.Icc certSMinus certSPlus := by
    have hlo : (690000 : ℝ) ≤ (S.val : ℝ) := by exact_mod_cast hS_bounds.1
    have hhi : (S.val : ℝ) ≤ (724000 : ℝ) := by exact_mod_cast hS_bounds.2
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < kBlock)]; dsimp only [certSMinus, kBlock]; linarith
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < kBlock)]; dsimp only [certSPlus, kBlock]; linarith
  obtain ⟨B0, hB0⟩ := exists_fv_colored_circuit hS1 hSk (r := certR1) (by norm_num) (by norm_num)
  obtain ⟨B1, hB1⟩ := exists_fv_colored_circuit hS1 hSk (r := certR2) (by norm_num) (by norm_num)
  obtain ⟨B2, hB2⟩ := exists_mirror_triangle_circuit
    (a := certA) (b := certB) (by norm_num) (by norm_num)
    (k := kBlock) (S := S.val) (A := 15000) (B_sz := 1250000) (C_half := 375000)
    (by norm_num) (le_trans hSk (Nat.sub_le _ _)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by
      have h_lt : 2 * certA < certSMinus := by norm_num
      linarith [hs_mem.1])
    (by
      have h_lt : (1 - certB) - 2 * certA < 1 - certSPlus := by norm_num
      linarith [hs_mem.2])
  let B : Fin 3 → ColoredPM1Circuit (sliceMat kBlock S.val) :=
    fun i => if i = 0 then B0 else if i = 1 then B1 else B2
  refine ⟨B, fun τ hτ => ?_⟩
  by_cases h1 : τ ≤ certT2
  · refine ⟨0, ?_⟩
    have hv := hB0 τ hτ
    have hexp := cert_fv_r1_lt_gamma0 ⟨hτ.1, h1⟩
    have hk_pos : (0 : ℝ) < kBlock := by norm_num
    have hpow_lt : (2 : ℝ) ^ ((τ * (1 + certR1 - fvPsi certR1) + (1 - τ) * certR1) *
      (kBlock : ℝ)) <
        (2 : ℝ) ^ (certGamma0 * (kBlock : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_lt_mul_of_pos_right hexp hk_pos)
    have hpoly : 2 * ((kBlock : ℝ) + 1) ^ 2 ≤ 2 * ((kBlock : ℝ) + 1) ^ 4 := by norm_num
    calc (B 0).tauVolume τ
        ≤ 2 * ((kBlock : ℝ) + 1) ^ 2 *
            (2 : ℝ) ^ ((τ * (1 + certR1 - fvPsi certR1) + (1 - τ) * certR1) * (kBlock : ℝ)) := hv
      _ ≤ 2 * ((kBlock : ℝ) + 1) ^ 4 *
            (2 : ℝ) ^ ((τ * (1 + certR1 - fvPsi certR1) + (1 - τ) * certR1) * (kBlock : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ < M := mul_lt_mul_of_pos_left hpow_lt (by positivity)
  · by_cases h2 : certT3 ≤ τ
    · refine ⟨1, ?_⟩
      have hv := hB1 τ hτ
      have hexp := cert_fv_r2_lt_gamma0 ⟨h2, hτ.2⟩
      have hk_pos : (0 : ℝ) < kBlock := by norm_num
      have hpow_lt : (2 : ℝ) ^ ((τ * (1 + certR2 - fvPsi certR2) + (1 - τ) * certR2) *
        (kBlock : ℝ)) <
          (2 : ℝ) ^ (certGamma0 * (kBlock : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_lt_mul_of_pos_right hexp hk_pos)
      have hpoly : 2 * ((kBlock : ℝ) + 1) ^ 2 ≤ 2 * ((kBlock : ℝ) + 1) ^ 4 := by norm_num
      calc (B 1).tauVolume τ
          ≤ 2 * ((kBlock : ℝ) + 1) ^ 2 *
              (2 : ℝ) ^ ((τ * (1 + certR2 - fvPsi certR2) + (1 - τ) * certR2) * (kBlock : ℝ))
                := hv
        _ ≤ 2 * ((kBlock : ℝ) + 1) ^ 4 *
              (2 : ℝ) ^ ((τ * (1 + certR2 - fvPsi certR2) + (1 - τ) * certR2) * (kBlock : ℝ)) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ < M := mul_lt_mul_of_pos_left hpow_lt (by positivity)
    · refine ⟨2, ?_⟩
      have hτ_mid : τ ∈ Set.Icc certT2 certT3 := ⟨le_of_not_ge h1, le_of_not_ge h2⟩
      have hv := hB2 τ ⟨hτ_mid.1, hτ.2⟩
      have hexp := cert_triExp_lt_gamma0 hs_mem hτ_mid
      have hk_pos : (0 : ℝ) < kBlock := by norm_num
      have hpow_lt : (2 : ℝ) ^ (triExp certA certB ((S.val : ℝ) / (kBlock : ℝ)) τ * (kBlock : ℝ)) <
          (2 : ℝ) ^ (certGamma0 * (kBlock : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_lt_mul_of_pos_right hexp hk_pos)
      calc (B 2).tauVolume τ
          ≤ 2 * ((kBlock : ℝ) + 1) ^ 4 *
              (2 : ℝ) ^ (triExp certA certB ((S.val : ℝ) / (kBlock : ℝ)) τ * (kBlock : ℝ)) := hv
        _ < M := mul_lt_mul_of_pos_left hpow_lt (by positivity)

/-- Main degree upper bound along multiples `N = k · d` (`d ≥ 1`): there exists `C₀ > 0`
such that for every `d ≥ 1`, `P₁^{\otimes (k · d)}` admits a `PM1` (hence `EXACT_ℤ`) circuit
of maximum degree at most `(N + 1) · max{(N + 1)², C₀ · N} · 2^{(47/160) N}`. -/
theorem exists_pm1_circuits_below_r0 :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ d : ℕ, 1 ≤ d →
        let N := kBlock * d
        ∃ C : PM1Circuit (partialMatchKron N),
          (C.maxDeg : ℝ) ≤
            ((N : ℝ) + 1) * max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ)) *
              (2 : ℝ) ^ (certR0 * (N : ℝ)) := by
  classical
  have : Nonempty DangerBand := ⟨⟨690000, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩⟩
  set M : ℝ := 2 * ((kBlock : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (certGamma0 * (kBlock : ℝ))
  have hM_pos : 0 < M := by positivity
  have h3 := dangerBand_base_circuits
  let B_fam : ∀ S : DangerBand, Fin 3 → ColoredPM1Circuit (sliceMat kBlock S.val) :=
    fun S => Classical.choose (h3 S)
  have hB_fam : ∀ S : DangerBand, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin 3, (B_fam S i).tauVolume τ <
    M :=
    fun S => Classical.choose_spec (h3 S)
  -- Apply Lemma 4 (uniform mixed-slice rebalancing) on `DangerBand`
  obtain ⟨C₀, hC₀_pos, hRebal⟩ := uniform_mixed_slice_rebalancing
    (fun S : DangerBand => sliceMat kBlock S.val) (by norm_num : 1 ≤ 3) B_fam hM_pos hB_fam
  refine ⟨C₀, hC₀_pos, fun d hd => ?_⟩
  set N := kBlock * d
  have hN_pos : 0 < N := Nat.mul_pos (by norm_num) hd
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set D : ℝ := max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ)) * (2 : ℝ) ^ (certR0 * (N : ℝ))
  have hD_nn : 0 ≤ D := by positivity
  -- Build a `PM1` circuit `C_{N, K}` of degree `≤ D` for every slice `K : Fin (N + 1)`
  have hslice : ∀ K : Fin (N + 1), ∃ C : PM1Circuit (sliceMat N K.val), (C.maxDeg : ℝ) ≤ D := by
    intro K
    have hK_le_N : K.val ≤ N := Nat.lt_succ_iff.mp K.isLt
    have h2r0_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (certR0 * (N : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hN1sq_ge1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
    by_cases hK0 : K.val = 0
    · rw [hK0]
      refine ⟨sliceCircuitZero N, ?_⟩
      have h1 : ((sliceCircuitZero N).maxDeg : ℝ) ≤ 1 := by exact_mod_cast sliceCircuitZero_maxDeg N
      have h2 : (1 : ℝ) ≤ max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ)) := le_trans hN1sq_ge1
        (le_max_left _ _)
      dsimp [D]; exact le_trans h1 (one_le_mul_of_one_le_of_one_le h2 h2r0_ge1)
    · by_cases hKN : K.val = N
      · rw [hKN]
        refine ⟨sliceCircuitFull N, ?_⟩
        have h1 : ((sliceCircuitFull N).maxDeg : ℝ) ≤ 1 := by
          exact_mod_cast sliceCircuitFull_maxDeg N
        have h2 : (1 : ℝ) ≤ max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ)) := le_trans hN1sq_ge1
          (le_max_left _ _)
        dsimp [D]; exact le_trans h1 (one_le_mul_of_one_le_of_one_le h2 h2r0_ge1)
      · have hK1 : 1 ≤ K.val := by omega
        have hKN1 : K.val ≤ N - 1 := by omega
        by_cases hband : certSMinus ≤ (K.val : ℝ) / (N : ℝ) ∧ (K.val : ℝ) / (N : ℝ) ≤ certSPlus
        · -- Danger band: Lemma 4 + Lemma 5
          have hK_lo : 690000 * d ≤ K.val := by
            have h1 : certSMinus * (N : ℝ) ≤ (K.val : ℝ) := (le_div_iff₀ hN_posR).mp hband.1
            have h2 : certSMinus * (N : ℝ) = ((690000 * d : ℕ) : ℝ) := by
              dsimp [N, kBlock, certSMinus]; push_cast; ring
            rw [h2] at h1; exact_mod_cast h1
          have hK_hi : K.val ≤ 724000 * d := by
            have h1 : (K.val : ℝ) ≤ certSPlus * (N : ℝ) := (div_le_iff₀ hN_posR).mp hband.2
            have h2 : certSPlus * (N : ℝ) = ((724000 * d : ℕ) : ℝ) := by
              dsimp [N, kBlock, certSPlus]; push_cast; ring
            rw [h2] at h1; exact_mod_cast h1
          have hsched_band : ∀ t : Fin d, 690000 ≤ balSched d K.val t ∧ balSched d K.val t ≤
            724000 := by
            intro t
            have hdiv := Nat.div_add_mod K.val d
            have hd_pos : 0 < d := by omega
            have hS_lo : 690000 ≤ K.val / d := (Nat.le_div_iff_mul_le hd_pos).mpr hK_lo
            have hS_hi : K.val / d ≤ 724000 := Nat.div_le_of_le_mul (by linarith : K.val ≤ d *
              724000)
            unfold balSched
            split_ifs with h
            · exact ⟨hS_lo, hS_hi⟩
            · have hw_ne : K.val % d ≠ 0 := by
                intro hw0; rw [hw0, Nat.sub_zero] at h; exact h t.isLt
              have hlt_mul : d * (K.val / d) < d * 724000 := by omega
              have hS_lt : K.val / d < 724000 := Nat.lt_of_mul_lt_mul_left hlt_mul
              omega
          let seq : Fin d → DangerBand := fun t => ⟨balSched d K.val t, Finset.mem_Icc.mpr
            (hsched_band t)⟩
          obtain ⟨E, hE⟩ := hRebal d seq
          -- Note `kronFamily (fun S : DangerBand => sliceMat kBlock S.1) seq = kronFamily
          -- (sliceMat kBlock) (balSched d K.val)` definitionally!
          obtain ⟨C, hCL, hCR⟩ := exists_block_balanced_circuit (k := kBlock) (d := d) (K := K.val)
            (by norm_num) hd hK_le_N E
          refine ⟨C, ?_⟩
          -- Overhead check: `2 * (kBlock + 1)^5 < 2^106`, and `γ₀ + 106 / kBlock < r₀`
          have hpow106 : 2 * ((kBlock : ℝ) + 1) ^ 5 ≤ (2 : ℝ) ^ (106 : ℕ) := by norm_num
          have hM_comb : (((kBlock + 1 : ℕ) : ℝ) ^ d) * M ^ d ≤ (2 : ℝ) ^ (certR0 * (N : ℝ)) := by
            have hstep1 : (((kBlock + 1 : ℕ) : ℝ) ^ d) * M ^ d =
                (2 * ((kBlock : ℝ) + 1) ^ 5) ^ d * (2 : ℝ) ^ (certGamma0 * (N : ℝ)) := by
              dsimp only [M, N, kBlock]
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
                Nat.cast_add, Nat.cast_one, Nat.cast_mul]
              norm_num
              have h1 : ((2000000 : ℝ) + 1) ^ d * (2 * ((2000000 : ℝ) + 1) ^ 4) ^ d =
                  (2 * ((2000000 : ℝ) + 1) ^ 5) ^ d := by
                rw [← mul_pow]; congr 1; ring
              rw [← mul_assoc]
              congr 1
              · rw [← mul_pow]; congr 1; norm_num
              · congr 1; ring
            rw [hstep1]
            calc (2 * ((kBlock : ℝ) + 1) ^ 5) ^ d * (2 : ℝ) ^ (certGamma0 * (N : ℝ))
                ≤ ((2 : ℝ) ^ (106 : ℕ)) ^ d * (2 : ℝ) ^ (certGamma0 * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow106 d)
                    (by positivity)
              _ = (2 : ℝ) ^ ((106 : ℝ) * (d : ℝ) + certGamma0 * (N : ℝ)) := by
                  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
                    Nat.cast_mul, Nat.cast_ofNat]
              _ ≤ (2 : ℝ) ^ (certR0 * (N : ℝ)) := by
                  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  dsimp [N, kBlock, certGamma0, certR0]; rw [Nat.cast_mul]; norm_num; linarith
                    [Nat.cast_nonneg (α := ℝ) d]
          have hCL_R : (C.maxDegL : ℝ) ≤ D := by
            have h1 : (C.maxDegL : ℝ) ≤ (N : ℝ) * (((kBlock + 1 : ℕ) : ℝ) ^ d) * (E.maxDegL : ℝ)
              := by
              have hcast : (C.maxDegL : ℝ) ≤ ((kBlock * d * (kBlock + 1) ^ d * E.maxDegL : ℕ) : ℝ)
                :=
                Nat.cast_le.mpr hCL
              push_cast at hcast
              dsimp [N]; push_cast; linarith
            have h2 : (E.maxDegL : ℝ) ≤ C₀ * M ^ d :=
              le_trans (by exact_mod_cast le_max_left E.maxDegL E.maxDegR) hE
            calc (C.maxDegL : ℝ) ≤ (N : ℝ) * (((kBlock + 1 : ℕ) : ℝ) ^ d) * (C₀ * M ^ d) :=
                  le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
              _ = (C₀ * (N : ℝ)) * ((((kBlock + 1 : ℕ) : ℝ) ^ d) * M ^ d) := by ring
              _ ≤ (C₀ * (N : ℝ)) * (2 : ℝ) ^ (certR0 * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hM_comb (by positivity)
              _ ≤ D := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          have hCR_R : (C.maxDegR : ℝ) ≤ D := by
            have h1 : (C.maxDegR : ℝ) ≤ C₀ * M ^ d :=
              le_trans (by exact_mod_cast le_trans hCR (le_max_right E.maxDegL E.maxDegR)) hE
            have hkd_ge1 : (1 : ℝ) ≤ (N : ℝ) * (((kBlock + 1 : ℕ) : ℝ) ^ d) := by
              have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
              have hpow1 : (1 : ℝ) ≤ (((kBlock + 1 : ℕ) : ℝ) ^ d) :=
                one_le_pow₀ (by norm_num : (1 : ℝ) ≤ ((kBlock + 1 : ℕ) : ℝ))
              nlinarith
            calc (C.maxDegR : ℝ) ≤ C₀ * M ^ d := h1
              _ = 1 * (C₀ * M ^ d) := (one_mul _).symm
              _ ≤ ((N : ℝ) * (((kBlock + 1 : ℕ) : ℝ) ^ d)) * (C₀ * M ^ d) :=
                  mul_le_mul_of_nonneg_right hkd_ge1 (by positivity)
              _ = (C₀ * (N : ℝ)) * ((((kBlock + 1 : ℕ) : ℝ) ^ d) * M ^ d) := by ring
              _ ≤ (C₀ * (N : ℝ)) * (2 : ℝ) ^ (certR0 * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hM_comb (by positivity)
              _ ≤ D := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          change ((max C.maxDegL C.maxDegR : ℕ) : ℝ) ≤ _
          rw [Nat.cast_max]
          exact max_le hCL_R hCR_R
        · -- Outside the danger band, use the signed bound from Lemma 2 and Lemma 6(2).
          obtain ⟨C, hCR, _, hCL_lam, hCL_full⟩ :=
            exists_fv_circuit hK1 hKN1 (r := certR0) (by norm_num) (by norm_num)
          refine ⟨C, ?_⟩
          have hCR_D : (C.maxDegR : ℝ) ≤ D := by
            have h2le : (2 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
              have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
              nlinarith
            calc (C.maxDegR : ℝ) ≤ 2 * (2 : ℝ) ^ (certR0 * (N : ℝ)) := hCR
              _ ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (certR0 * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right h2le (by positivity)
              _ ≤ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          have hCL_D : (C.maxDegL : ℝ) ≤ D := by
            by_cases hfull : N ≤ K.val + Nat.ceil (certR0 * (N : ℝ))
            · have h1 : (C.maxDegL : ℝ) ≤ 1 := by exact_mod_cast hCL_full hfull
              have h2 : (1 : ℝ) ≤ max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ)) :=
                le_trans hN1sq_ge1 (le_max_left _ _)
              dsimp [D]; exact le_trans h1 (one_le_mul_of_one_le_of_one_le h2 h2r0_ge1)
            · push Not at hfull
              have hsr_lt1 : (K.val : ℝ) / (N : ℝ) + certR0 < 1 := by
                have h1 : (K.val : ℝ) + certR0 * (N : ℝ) ≤
                    (K.val : ℝ) + (Nat.ceil (certR0 * (N : ℝ)) : ℝ) := by
                  linarith [Nat.le_ceil (certR0 * (N : ℝ))]
                have h2 : (K.val : ℝ) + (Nat.ceil (certR0 * (N : ℝ)) : ℝ) < (N : ℝ) := by
                  exact_mod_cast hfull
                rw [div_add' _ _ _ hN_posR.ne', div_lt_one hN_posR]; linarith
              have hout : (K.val : ℝ) / (N : ℝ) < certSMinus ∨ certSPlus < (K.val : ℝ) / (N : ℝ)
                := by
                by_contra hnot
                push Not at hnot
                exact hband hnot
              have hlam_lt : lamS ((K.val : ℝ) / (N : ℝ)) certR0 < certR0 :=
                cert_lamS_outside_band (div_pos (Nat.cast_pos.mpr hK1) hN_posR) (by linarith) hout
              calc (C.maxDegL : ℝ)
                  ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (lamS ((K.val : ℝ) / (N : ℝ)) certR0 * (N : ℝ)) :=
                    hCL_lam hfull
                _ ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (certR0 * (N : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                        (mul_le_mul_of_nonneg_right hlam_lt.le hN_posR.le))
                      (by positivity)
                _ ≤ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          change ((max C.maxDegL C.maxDegR : ℕ) : ℝ) ≤ _
          rw [Nat.cast_max]
          exact max_le hCL_D hCR_D
  let C_slice : ∀ K : Fin (N + 1), PM1Circuit (sliceMat N K.val) :=
    fun K => Classical.choose (hslice K)
  have hC_slice : ∀ K : Fin (N + 1), ((C_slice K).maxDeg : ℝ) ≤ D :=
    fun K => Classical.choose_spec (hslice K)
  refine ⟨concatSlices N C_slice, ?_⟩
  have hcat := concatSlices_maxDeg_le C_slice hD_nn hC_slice
  dsimp [D] at hcat
  linarith

/-- **Theorem 1 (Exponent upper bound):** `Γ_δ(P₁; EXACT_ℤ) ≤ 47/160 = 0.29375`. -/
theorem theorem1_exponent_le : gammaDeltaExactZ ≤ certR0 := by
  obtain ⟨C₀, hC₀_pos, hcirc⟩ := exists_pm1_circuits_below_r0
  -- First prove `deltaExactZ ≤ 2 ^ (certR0 + η)` for every `η > 0`
  have hdelta_le_eps : ∀ η : ℝ, 0 < η → deltaExactZ ≤ (2 : ℝ) ^ (certR0 + η) := by
    intro η hη
    set c : ℝ := (2 : ℝ) ^ η
    have hc_gt1 : 1 < c := Real.one_lt_rpow (by norm_num) hη
    set B : ℝ := max 1 C₀
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left 1 C₀)
    have htend : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ 3 / c ^ N) Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 3 hc_gt1
      have hshift : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ 3 / c ^ (N + 1)) Filter.atTop
        (nhds 0) :=
        h1.comp (Filter.tendsto_add_atTop_nat 1)
      have hmul := hshift.const_mul c
      rw [mul_zero] at hmul
      refine hmul.congr fun N => ?_
      have hc_ne : c ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hc_ne]
      ring
    have hev : ∀ᶠ N : ℕ in Filter.atTop, ((N : ℝ) + 1) ^ 3 / c ^ N < B⁻¹ :=
      htend.eventually (gt_mem_nhds (inv_pos.mpr hB_pos))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    let d : ℕ := max 1 N₀
    have hd1 : 1 ≤ d := le_max_left 1 N₀
    set N := kBlock * d
    have hN_ge : N₀ ≤ N := by
      have : d ≤ N := Nat.le_mul_of_pos_left d (by norm_num : 0 < kBlock)
      exact le_trans (le_max_right 1 N₀) this
    have hN_pos : 0 < N := Nat.mul_pos (by norm_num) hd1
    have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hsmall : B * ((N : ℝ) + 1) ^ 3 < c ^ N := by
      have hlt := hN₀ N hN_ge
      rw [div_lt_iff₀ (pow_pos (by linarith : 0 < c) N)] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hB_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul] at hmul
    obtain ⟨C, hC⟩ := hcirc d hd1
    have hmin_le : minExactZDeg N ≤ C.maxDeg := by
      unfold minExactZDeg
      exact Nat.sInf_le ⟨C.toExactZCircuit, rfl⟩
    have hpref : ((N : ℝ) + 1) * max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ)) ≤ B * ((N : ℝ) + 1) ^ 3
      := by
      have hmax_le : max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ)) ≤ B * ((N : ℝ) + 1) ^ 2 := by
        apply max_le
        · have hB1 : 1 ≤ B := le_max_left 1 C₀
          nlinarith [sq_nonneg ((N : ℝ) + 1)]
        · have hBC : C₀ ≤ B := le_max_right 1 C₀
          have hN_le : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
          nlinarith
      calc ((N : ℝ) + 1) * max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ))
          ≤ ((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
        _ = B * ((N : ℝ) + 1) ^ 3 := by ring
    have hdeg_le : (minExactZDeg N : ℝ) ≤ (2 : ℝ) ^ ((certR0 + η) * (N : ℝ)) := by
      calc (minExactZDeg N : ℝ) ≤ (C.maxDeg : ℝ) := Nat.cast_le.mpr hmin_le
        _ ≤ ((N : ℝ) + 1) * max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ)) * (2 : ℝ) ^ (certR0 * (N : ℝ))
          := hC
        _ ≤ (B * ((N : ℝ) + 1) ^ 3) * (2 : ℝ) ^ (certR0 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hpref (by positivity)
        _ ≤ c ^ N * (2 : ℝ) ^ (certR0 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hsmall.le (by positivity)
        _ = (2 : ℝ) ^ ((certR0 + η) * (N : ℝ)) := by
            dsimp [c]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ η), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1; ring
    have hroot : (minExactZDeg N : ℝ) ^ ((N : ℝ)⁻¹) ≤ (2 : ℝ) ^ (certR0 + η) := by
      calc (minExactZDeg N : ℝ) ^ ((N : ℝ)⁻¹)
          ≤ ((2 : ℝ) ^ ((certR0 + η) * (N : ℝ))) ^ ((N : ℝ)⁻¹) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hdeg_le (inv_nonneg.mpr hN_posR.le)
        _ = (2 : ℝ) ^ (certR0 + η) := by
            rw [← Real.rpow_mul (by norm_num), mul_inv_cancel_right₀ hN_posR.ne']
    have hbdd : BddBelow ((fun n : ℕ => (minExactZDeg n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, _, rfl⟩
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmem : (minExactZDeg N : ℝ) ^ ((N : ℝ)⁻¹) ∈
        (fun n : ℕ => (minExactZDeg n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1 :=
      ⟨N, hN_pos, rfl⟩
    exact le_trans (csInf_le hbdd hmem) hroot
  -- Letting `η → 0⁺` gives `deltaExactZ ≤ 2 ^ certR0`
  have hdelta_le : deltaExactZ ≤ (2 : ℝ) ^ certR0 := by
    by_contra hgt
    push Not at hgt
    have hcont : Continuous (fun η : ℝ => (2 : ℝ) ^ (certR0 + η)) :=
      continuous_const.rpow (continuous_const.add continuous_id) (fun _ => Or.inl (by norm_num))
    have hnhds : ∀ᶠ η in nhds (0 : ℝ), (2 : ℝ) ^ (certR0 + η) < deltaExactZ := by
      have h0 : (2 : ℝ) ^ (certR0 + (0 : ℝ)) < deltaExactZ := by simpa using hgt
      exact hcont.continuousAt.eventually (gt_mem_nhds h0)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨ε, hε_pos, hε⟩ := hnhds
    have hlt := hε (y := ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    have hle := hdelta_le_eps (ε / 2) (by linarith)
    linarith
  -- Conclude `gammaDeltaExactZ = log₂(deltaExactZ) ≤ certR0`
  unfold gammaDeltaExactZ
  have hdelta_nn : 0 ≤ deltaExactZ := by
    apply Real.sInf_nonneg
    rintro _ ⟨n, _, rfl⟩
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases eq_or_lt_of_le hdelta_nn with h0 | hpos
  · rw [← h0, Real.logb_zero]; norm_num
  · calc Real.logb 2 deltaExactZ ≤ Real.logb 2 ((2 : ℝ) ^ certR0) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hdelta_le
      _ = certR0 := Real.logb_rpow (by norm_num) (by norm_num)

/-- The strict exponent inequality in Question 12.28, `Γ_δ(P₁; EXACT_ℤ) < γ_FV`. -/
theorem theorem1_question1228 : Question1228 := by
  unfold Question1228
  calc gammaDeltaExactZ ≤ certR0 := theorem1_exponent_le
    _ < certGammaLo := by norm_num
    _ < gammaFV := cert_gammaLo_lt_gammaFV

/-- The exponent comparison in Question 12.28 holds, `Γ_δ(P₁; EXACT_ℤ) < γ_FV`. -/
def answer : Bool := true

/-- Main target: the strict exponent inequality in Question 12.28 of Lixi Ye
(`arXiv:2612.05835v1`, Section 12.7). -/
theorem main_target :
    if answer then Question1228 else ¬ Question1228 := by
  simpa [answer] using theorem1_question1228

end Ye2612

end
