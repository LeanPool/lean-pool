/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorTube.Regional
import LeanPool.FPPFluctuations.Lattice.CorTube.Compression
import LeanPool.FPPFluctuations.Lattice.CorTube.Entropy
import LeanPool.FPPFluctuations.Lattice.CorTube.Records
public import LeanPool.FPPFluctuations.Lattice.CorTube.Ray
import LeanPool.FPPFluctuations.Lattice.CorRate.Lower
import LeanPool.FPPFluctuations.Lattice.CorCover.Interpolant
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs
import Mathlib.Data.Fin.VecNotation

/-! A list with favorable probability gives a five-type representation of the desired direction. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corTube_probability_exp_neg_log {p : ℝ≥0∞} (hp : 0 < p) (ht : p ≠ ⊤) :
    ENNReal.ofReal (Real.exp (-(-Real.log p.toReal))) = p := by
  rw [neg_neg, Real.exp_log (ENNReal.toReal_pos hp.ne' ht), ENNReal.ofReal_toReal ht]

theorem corTube_prod_exp {q : ℕ} (a : Fin q → ℝ) :
    ∏ i, ENNReal.ofReal (Real.exp (a i)) = ENNReal.ofReal (Real.exp (∑ i, a i)) := by
  rw [Real.exp_sum]
  exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)).symm

private theorem corTube_compress_segments {q : ℕ} (hq : 0 < q)
    (u : Fin q → Vertex 1) (t r : Fin q → ℝ) {N : ℝ} (hN : 0 < N) :
    ∃ (d : ℕ) (_ : d ≤ 5) (j : Fin d → Fin q) (w : Fin d → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = q / N ∧
      (∑ i, w i • point (u (j i))) = N⁻¹ • point (∑ i, u i) ∧
      (∑ i, w i * t (j i)) = (∑ i, t i) / N ∧
      (∑ i, w i * r (j i)) = (∑ i, r i) / N := by
  let X (i : Fin q) : Fin 4 → ℝ :=
    ![corColumnCoord 0 (point (u i)), corHeightCoord (point (u i)), t i, r i]
  obtain ⟨d, hd, j, w, hw, hwN, hX⟩ := corTube_compress_vectors hq X hN
  have hh (l : Fin 4) : (∑ i, w i * X (j i) l) = N⁻¹ * (∑ i, X i l) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hX l
  refine ⟨d, hd, j, w, hw, hwN, ?_, ?_, ?_⟩
  · have h₀ : corColumnCoord 0 (∑ i, w i • point (u (j i))) =
        corColumnCoord 0 (N⁻¹ • point (∑ i, u i)) := by
      simpa only [map_sum, map_smul, smul_eq_mul, point_sum, X, Matrix.cons_val_zero] using hh 0
    have h₁ : corHeightCoord (∑ i, w i • point (u (j i))) =
        corHeightCoord (N⁻¹ • point (∑ i, u i)) := by
      simpa only [map_sum, map_smul, smul_eq_mul, point_sum, X,
        Matrix.cons_val_one, Matrix.cons_val_zero] using hh 1
    apply pt_ext
    · simpa only [corColumnCoord, Int.cast_zero, zero_mul, add_zero, LinearMap.coe_mk,
        AddHom.coe_mk] using h₀
    · ext i
      rw [Subsingleton.elim i 0]
      exact h₁
  · simpa [X, div_eq_mul_inv, mul_comm] using hh 2
  · simpa [X, div_eq_mul_inv, mul_comm] using hh 3

/-- Uniform short-ray information supplies the compressed types, with the budget and rate
losses controlled separately. -/
theorem corTube_exists_types {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {k : ℤ} (hk : |k| ≤ 1) (z : {z : Vertex 1 // z ≠ 0}) {m K : ℕ}
    (hm : 0 < m) (b r M ε : ℝ)
    (hb : b ≤ M * corRadius k z.val)
    (hmε : ((K : ℝ) + 2) / m ≤ ε)
    (hmRate : (12 * ((K : ℝ) + 1) + (M + K + 2)) / Real.sqrt m ≤ ε)
    (hRay : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-((n : ℝ) * corRadius k z.val) * (r + ε))) ≤
        P (corTubeShortEvent (n • z.val) (K * (n * corRadius k z.val)) ((n : ℝ) * b))) :
    ∃ (d : ℕ) (_ : d ≤ 5) (u : Fin d → Vertex 1) (w t ρ : Fin d → ℝ),
      (∀ i, u i ∈ corBox k 0 m) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ t i) ∧
      (∀ i, 0 ≤ ρ i ∧ ENNReal.ofReal (Real.exp (-(ρ i))) =
        P (corTubeSegment k m 0 (u i) (t i))) ∧
      (∑ i, w i) ≤ ((K : ℝ) + 1) / m ∧
      (∑ i, w i • point (u i)) = (corRadius k z.val : ℝ)⁻¹ • point z.val ∧
      (∑ i, w i * t i) ≤ b / corRadius k z.val + ε ∧
      (∑ i, w i * ρ i) ≤ r + 2 * ε := by
  classical
  have hradN := corRadius_pos k z.property
  have hrad : 0 < (corRadius k z.val : ℝ) := by exact_mod_cast hradN
  obtain ⟨n, hn, hprob⟩ := ((eventually_ge_atTop m).and hRay).exists
  let N₀ := n * corRadius k z.val
  let N : ℝ := N₀
  let L := K * N₀
  let Q := L / m + 1
  let T := ⌈(n : ℝ) * b + Q⌉₊
  have hn' : 0 < n := hm.trans_le hn
  have hN_m : (m : ℝ) ≤ N := by
    have h : m ≤ N₀ := hn.trans (Nat.le_mul_of_pos_right _ hradN)
    dsimp only [N]
    exact_mod_cast h
  have hN : 0 < N := (by exact_mod_cast hm : 0 < (m : ℝ)).trans_le hN_m
  have hN_def : N = (n : ℝ) * corRadius k z.val := by simp [N, N₀]
  have hQ : (Q : ℝ) ≤ ((K : ℝ) + 1) * N / m := by
    have hdiv : ((L / m : ℕ) : ℝ) * m ≤ (K : ℝ) * N := by
      simpa only [Nat.cast_mul, L, N] using
        (show ((L / m : ℕ) : ℝ) * m ≤ (L : ℝ) by exact_mod_cast Nat.div_mul_le_self L m)
    apply (le_div_iff₀ (by positivity : 0 < (m : ℝ))).mpr
    simp only [Q, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [hdiv, hN_m]
  let p := ENNReal.ofReal (Real.exp (-N * (r + ε)))
  have hp : 0 < p := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  rw [← hN_def] at hprob
  have hb₀ : 0 ≤ (n : ℝ) * b := by
    have hnon : (corTubeShortEvent (n • z.val) L ((n : ℝ) * b)).Nonempty := by
      by_contra! h
      rw [show K * (n * corRadius k z.val) = L from rfl, h, measure_empty] at hprob
      exact hp.not_ge hprob
    obtain ⟨ω, γ, _, _, hcost⟩ := hnon
    exact (NNReal.coe_nonneg _).trans hcost
  have hT : (n : ℝ) * b + Q ≤ T := Nat.le_ceil _
  have hT' : (T : ℝ) ≤ (n : ℝ) * b + Q + 1 :=
    (Nat.ceil_lt_add_one (add_nonneg hb₀ (Nat.cast_nonneg _))).le
  have hQ1 : (Q : ℝ) + 1 ≤ ((K : ℝ) + 2) * N / m := by
    have h1 : (1 : ℝ) ≤ N / m := (le_div_iff₀ (by positivity)).mpr (by simpa using hN_m)
    linarith only [hQ, h1, show ((K : ℝ) + 2) * N / m =
      ((K : ℝ) + 1) * N / m + N / m by ring]
  have hTloss : (T : ℝ) ≤ (n : ℝ) * b + ε * N := by
    have h := mul_le_mul_of_nonneg_right hmε hN.le
    linarith only [hT', hQ1, h, show ((K : ℝ) + 2) / m * N = ((K : ℝ) + 2) * N / m by ring]
  have hTmax : (T : ℝ) ≤ (M + K + 2) * N := by
    have hnb := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
    have hQ' : ((K : ℝ) + 2) * N / m ≤ ((K : ℝ) + 2) * N := by
      apply div_le_self (by positivity)
      exact_mod_cast hm
    rw [mul_left_comm, ← hN_def] at hnb
    linarith only [hT', hQ1, hQ', hnb, show (M + K + 2) * N = M * N + (K + 2) * N by ring]
  obtain ⟨q, U, t, hqQ, hu, ht, hprod⟩ := corTube_exists_record hP hk hm (Q := Q)
    (L := L) (T := T) le_rfl (n • z.val) ((n : ℝ) * b) hT hp hprob
  let S (i : Fin q) := P (corTubeSegment k m 0 (U i).val (t i))
  have hSi (i : Fin q) : 0 < S i := by
    by_contra! hi
    have hi0 := le_antisymm hi bot_le
    have hh : ∏ j, S j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi0
    change p ≤ _ * ∏ j, S j at hprod
    rw [hh, mul_zero] at hprod
    exact hp.not_ge hprod
  let R (i : Fin q) := -Real.log (S i).toReal
  have hR (i : Fin q) : 0 ≤ R i :=
    neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg (by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
        (show S i ≤ 1 from prob_le_one)))
  have hS (i : Fin q) : ENNReal.ofReal (Real.exp (-(R i))) = S i :=
    corTube_probability_exp_neg_log (hSi i) (measure_ne_top _ _)
  have he := corTube_record_entropy_le hm hN.le hQ hTmax hmRate
  have hRsum : (∑ i, R i) ≤ N * (r + 2 * ε) := by
    have h : p ≤ ENNReal.ofReal (Real.exp (N * ε)) * ∏ i, S i :=
      hprod.trans (by gcongr)
    simp_rw [← hS] at h
    rw [corTube_prod_exp, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add] at h
    have hh := (Real.exp_le_exp.mp
      ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h))
    rw [Finset.sum_neg_distrib] at hh
    nlinarith only [hh]
  have hq : 0 < q := by
    by_contra! h
    obtain rfl : q = 0 := by omega
    exact corRate_nsmul_ne_zero z.property hn' (by simpa using hu.symm)
  obtain ⟨d, hd, j, w, hw, hwm, hwp, hwt, hwr⟩ :=
    corTube_compress_segments hq (fun i => (U i).val) (fun i => (t i : ℝ)) R hN
  refine ⟨d, hd, fun i => (U (j i)).val, w, fun i => t (j i), fun i => R (j i),
    fun i => (U (j i)).prop, hw, fun _ => Nat.cast_nonneg _, fun i => ⟨hR _, hS _⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hwm]
    apply (div_le_iff₀ hN).mpr
    have hh : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hh' := hh.trans hQ
    calc
      (q : ℝ) ≤ ((K : ℝ) + 1) * N / m := hh'
      _ = ((K : ℝ) + 1) / m * N := by ring
  · rw [hwp, hu, point_nsmul, smul_smul, hN_def]
    congr 1
    field_simp
  · rw [hwt]
    apply (div_le_iff₀ hN).mpr
    have hTc : (∑ i, (t i : ℝ)) ≤ T := by exact_mod_cast ht
    calc
      _ ≤ _ := hTc.trans hTloss
      _ = _ := by rw [hN_def]; field_simp
  · rw [hwr]
    exact (div_le_iff₀ hN).mpr (by rwa [mul_comm])

end FPPLattice
