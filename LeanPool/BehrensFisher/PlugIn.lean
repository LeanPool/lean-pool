/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import LeanPool.BehrensFisher.Threshold

/- Mathematics: G. Taraldsen, "Validity of the Behrens–Fisher solution",
   arXiv:2611.06987 v2 (2026). -/

/-!
# Theorem 1: the plug-in inequality

Proof as in Taraldsen: Step 2 (reduce to the smallest threshold `d*`, which is attained and
positively homogeneous) followed by Step 1 for `d*`: the conditioning step (7), via the product
law of `(X, S)` and Tonelli, and the limit step (8).  Measurability of `d*` is never needed:
the final event contains the measurable event `⋂ₙ {N(∑X) ≤ G(S) (δ* + 1/(n+1))}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BehrensFisher

variable {ι : Type*} [Fintype ι]

lemma PosHom.map_zero {N : ℝ → ℝ} (hN : PosHom N) : N 0 = 0 := by
  have h := hN.hom 2 0 two_pos
  rw [mul_zero] at h
  linarith

lemma geomMean_pos {w c : ι → ℝ} (hc : ∀ i, 0 < c i) : 0 < geomMean w c :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hc i) _

lemma measurable_geomMean (w : ι → ℝ) : Measurable fun u : ι → ℝ => geomMean w u := by
  unfold geomMean
  exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _

lemma geomMean_one (w : ι → ℝ) : geomMean w (fun _ => (1 : ℝ)) = 1 := by
  simp [geomMean]

/-- The coefficient vector `c_i = v_i G(u) / u_i` of the conditioning step has `G(c) = G(v)`. -/
lemma geomMean_mul_div {w : ι → ℝ} (hw : ∑ i, w i = 1) {v u : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i) :
    geomMean w (fun i => v i * geomMean w u / u i) = geomMean w v := by
  have hG : 0 < geomMean w u := geomMean_pos hu
  set G := geomMean w u with hGdef
  unfold geomMean
  calc ∏ i, (v i * G / u i) ^ w i = ∏ i, (v i ^ w i * G ^ w i / u i ^ w i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.div_rpow (mul_nonneg (hv i).le hG.le) (hu i).le,
          Real.mul_rpow (hv i).le hG.le]
    _ = (∏ i, v i ^ w i) * (∏ i, G ^ w i) / ∏ i, u i ^ w i := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    _ = ∏ i, v i ^ w i := by
        rw [← Real.rpow_sum_of_pos hG, hw, Real.rpow_one]
        have : ∏ i, u i ^ w i = G := rfl
        rw [this]
        field_simp

/-- `S / G(S)` has weighted geometric mean `1`. -/
lemma geomMean_normalize {w : ι → ℝ} (hw : ∑ i, w i = 1) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) : geomMean w (fun i => (1 / geomMean w u) * u i) = 1 := by
  have hG : 0 < geomMean w u := geomMean_pos hu
  set G := geomMean w u with hGdef
  unfold geomMean
  calc ∏ i, ((1 / G) * u i) ^ w i = ∏ i, ((1 / G) ^ w i * u i ^ w i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.mul_rpow (by positivity) (hu i).le]
    _ = (∏ i, (1 / G) ^ w i) * ∏ i, u i ^ w i := Finset.prod_mul_distrib
    _ = 1 := by
        rw [← Real.rpow_sum_of_pos (by positivity), hw, Real.rpow_one]
        have : ∏ i, u i ^ w i = G := rfl
        rw [this]
        field_simp

/-- **Theorem 1 (Taraldsen's plug-in inequality).** -/
theorem plugin_inequality' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → ℝ} (hN : PosHom N) {X S : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hS : ∀ i, Measurable (S i))
    (hSpos : ∀ᵐ ω ∂P, ∀ i, 0 < S i ω)
    (hXS : IndepFun (fun ω i => X i ω) (fun ω i => S i ω) P)
    {w : ι → ℝ} (hconc : Concentration N (P.map fun ω i => X i ω) w)
    (ε : ℝ) (d : (ι → ℝ) → ℝ)
    (h1 : ∀ s : ι → ℝ, (∀ i, 0 < s i) →
      ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, s i * (X i ω / S i ω)) ≤ d s}) :
    ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, X i ω) ≤ d (fun i => S i ω)} := by
  classical
  by_cases hε1 : 1 ≤ ε
  · rw [ENNReal.ofReal_eq_zero.2 (by linarith)]
    exact bot_le
  push Not at hε1
  have ha0 : 0 < ENNReal.ofReal (1 - ε) := ENNReal.ofReal_pos.2 (by linarith)
  generalize ENNReal.ofReal (1 - ε) = a at ha0 h1 ⊢
  obtain ⟨hw0, hw1, hcc⟩ := hconc
  set Y : Ω → (ι → ℝ) := fun ω i => X i ω with hYdef
  set U : Ω → (ι → ℝ) := fun ω i => S i ω with hUdef
  have hYm : Measurable Y := measurable_pi_iff.2 hX
  have hUm : Measurable U := measurable_pi_iff.2 hS
  have hg : ∀ s : ι → ℝ, Measurable fun ω => N (∑ i, s i * (X i ω / S i ω)) := fun s =>
    hN.measurable.comp (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((hX i).div (hS i)))
  -- the smallest admissible threshold `d*` (display (3))
  obtain ⟨dstar, hdstar⟩ : ∃ f : (ι → ℝ) → ℝ,
      f = fun s => sInf (admissible P (fun ω => N (∑ i, s i * (X i ω / S i ω))) a) := ⟨_, rfl⟩
  -- Step 2: `d` is admissible, so `d* ≤ d`, and `d*` is attained
  have hd_adm : ∀ s, (∀ i, 0 < s i) →
      d s ∈ admissible P (fun ω => N (∑ i, s i * (X i ω / S i ω))) a := by
    intro s hs
    refine ⟨?_, h1 s hs⟩
    by_contra hneg
    push Not at hneg
    have hempty : {ω | N (∑ i, s i * (X i ω / S i ω)) ≤ d s} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hneg (hN.nonneg _)
    have := h1 s hs
    rw [hempty, measure_empty] at this
    exact absurd this (not_le.2 ha0)
  have hd_mem : ∀ s, (∀ i, 0 < s i) →
      dstar s ∈ admissible P (fun ω => N (∑ i, s i * (X i ω / S i ω))) a := by
    intro s hs
    rw [hdstar]
    exact sInf_admissible_mem (hg s) ⟨_, hd_adm s hs⟩
  have hd_le : ∀ s, (∀ i, 0 < s i) → dstar s ≤ d s := by
    intro s hs
    rw [hdstar]
    exact sInf_admissible_le (hd_adm s hs)
  have hd_nonneg : ∀ s, 0 ≤ dstar s := by
    intro s
    rw [hdstar]
    exact sInf_admissible_nonneg _ _ _
  -- positive homogeneity of `d*` (the direction we need)
  have hd_hom : ∀ s, (∀ i, 0 < s i) → ∀ c : ℝ, 0 < c →
      dstar (fun i => c * s i) ≤ c * dstar s := by
    intro s hs c hc
    have hmem := hd_mem s hs
    have h0 := hd_nonneg s
    rw [hdstar] at hmem h0 ⊢
    apply sInf_admissible_le
    refine ⟨mul_nonneg hc.le h0, ?_⟩
    refine hmem.2.trans (measure_mono fun ω hω => ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    have hsum : (∑ i, (c * s i) * (X i ω / S i ω)) = c * ∑ i, s i * (X i ω / S i ω) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hN.hom c _ hc]
    exact mul_le_mul_of_nonneg_left hω hc.le
  -- the joint law of `(X, S)`
  have hjoint : P.map (fun ω => (Y ω, U ω)) = (P.map Y).prod (P.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hUm.aemeasurable).1 hXS
  have hposset : MeasurableSet {u : ι → ℝ | ∀ i, 0 < u i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hUpos : ∀ᵐ u ∂(P.map U), ∀ i, 0 < u i := by
    rw [ae_map_iff hUm.aemeasurable hposset]
    exact hSpos
  have hGm := measurable_geomMean (ι := ι) w
  -- Step 1, display (7)
  have h7 : ∀ v : ι → ℝ, (∀ i, 0 < v i) → geomMean w v = 1 →
      a ≤ P {ω | N (∑ i, X i ω) ≤ geomMean w (U ω) * dstar v} := by
    intro v hv hv1
    set t := dstar v with htdef
    have ht0 : 0 ≤ t := hd_nonneg v
    set C : Set ((ι → ℝ) × (ι → ℝ)) :=
      {p | N (∑ i, (v i * geomMean w p.2 / p.2 i) * p.1 i) ≤ geomMean w p.2 * t} with hCdef
    set D : Set ((ι → ℝ) × (ι → ℝ)) :=
      {p | N (∑ i, p.1 i) ≤ geomMean w p.2 * t} with hDdef
    have hCm : MeasurableSet C := by
      refine measurableSet_le (hN.measurable.comp ?_) ((hGm.comp measurable_snd).mul_const _)
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((measurable_const.mul (hGm.comp measurable_snd)).div
        ((measurable_pi_apply i).comp measurable_snd)).mul
        ((measurable_pi_apply i).comp measurable_fst)
    have hDm : MeasurableSet D := by
      refine measurableSet_le (hN.measurable.comp ?_) ((hGm.comp measurable_snd).mul_const _)
      exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_fst
    have hYU : Measurable fun ω => (Y ω, U ω) := hYm.prodMk hUm
    -- (6): rewrite (1) at `s = v` with the factor `G(S) > 0`
    have hA : a ≤ P ((fun ω => (Y ω, U ω)) ⁻¹' C) := by
      refine (hd_mem v hv).2.trans (measure_mono_ae ?_)
      filter_upwards [hSpos] with ω hω
      intro hmem
      change N (∑ i, (v i * geomMean w (U ω) / U ω i) * Y ω i) ≤ geomMean w (U ω) * t
      have hG : 0 < geomMean w (U ω) := geomMean_pos hω
      have hsum : ∑ i, (v i * geomMean w (U ω) / U ω i) * Y ω i =
          geomMean w (U ω) * ∑ i, v i * (X i ω / S i ω) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (hω i).ne'
        simp only [hYdef, hUdef]
        field_simp
      rw [hsum, hN.hom _ _ hG]
      exact mul_le_mul_of_nonneg_left hmem hG.le
    -- conditioning on `S = u` and the concentration condition (Tonelli)
    have hB : P ((fun ω => (Y ω, U ω)) ⁻¹' C) ≤ P ((fun ω => (Y ω, U ω)) ⁻¹' D) := by
      rw [← Measure.map_apply hYU hCm, ← Measure.map_apply hYU hDm, hjoint,
        Measure.prod_apply_symm hCm, Measure.prod_apply_symm hDm]
      apply lintegral_mono_ae
      filter_upwards [hUpos] with u hu
      have hG : 0 < geomMean w u := geomMean_pos hu
      have hc : ∀ i, 0 < v i * geomMean w u / u i := fun i => by
        have := hv i; have := hu i; positivity
      have key := hcc (fun i => v i * geomMean w u / u i) hc (geomMean w u * t)
        (mul_nonneg hG.le ht0)
      rw [geomMean_mul_div hw1 hv hu, hv1] at key
      simp only [one_mul] at key
      exact key
    exact hA.trans (hB.trans le_rfl)
  -- display (8)
  set Vset := {v : ι → ℝ | (∀ i, 0 < v i) ∧ geomMean w v = 1} with hVdef
  have h1mem : (fun _ => (1 : ℝ)) ∈ Vset := ⟨fun _ => one_pos, geomMean_one w⟩
  have hne : (dstar '' Vset).Nonempty := ⟨_, ⟨_, h1mem, rfl⟩⟩
  set δ := sInf (dstar '' Vset) with hδdef
  have hδbdd : BddBelow (dstar '' Vset) := ⟨0, by rintro _ ⟨v, _, rfl⟩; exact hd_nonneg v⟩
  have hδle : ∀ v ∈ Vset, δ ≤ dstar v := fun v hv => csInf_le hδbdd ⟨v, hv, rfl⟩
  set A : ℕ → Set Ω := fun n =>
    {ω | (∀ i, 0 < S i ω) ∧ N (∑ i, X i ω) ≤ geomMean w (U ω) * (δ + 1 / (n + 1))} with hAdef
  have hAm : ∀ n, MeasurableSet (A n) := by
    intro n
    change MeasurableSet ({ω | ∀ i, 0 < S i ω} ∩
      {ω | N (∑ i, X i ω) ≤ geomMean w (U ω) * (δ + 1 / (n + 1))})
    refine MeasurableSet.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hS i)
    · exact measurableSet_le (hN.measurable.comp (Finset.measurable_sum _ fun i _ => hX i))
        ((hGm.comp hUm).mul_const _)
  have hAanti : Antitone A := by
    intro m n hmn ω hω
    refine ⟨hω.1, hω.2.trans ?_⟩
    have hG : 0 < geomMean w (U ω) := geomMean_pos hω.1
    gcongr
  have hAn : ∀ n, a ≤ P (A n) := by
    intro n
    have hlt : δ < δ + 1 / (n + 1) := by
      linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]
    obtain ⟨_, ⟨v, hvV, rfl⟩, hvlt⟩ := exists_lt_of_csInf_lt hne hlt
    refine (h7 v hvV.1 hvV.2).trans (measure_mono_ae ?_)
    filter_upwards [hSpos] with ω hω
    intro hmem
    refine ⟨hω, hmem.trans ?_⟩
    have hG : 0 < geomMean w (U ω) := geomMean_pos hω
    exact mul_le_mul_of_nonneg_left hvlt.le hG.le
  refine (le_measure_iInter hAm hAanti hAn).trans (measure_mono fun ω hω => ?_)
  simp only [mem_iInter] at hω
  have hpos : ∀ i, 0 < S i ω := (hω 0).1
  have hG : 0 < geomMean w (U ω) := geomMean_pos hpos
  set G := geomMean w (U ω) with hGdef
  have hN1 : N (∑ i, X i ω) ≤ G * δ := by
    refine le_of_forall_le_add_div (c := G) fun n => ?_
    have := (hω n).2
    calc N (∑ i, X i ω) ≤ G * (δ + 1 / (n + 1)) := this
      _ = G * δ + G / (n + 1) := by ring
  -- `S / G(S) ∈ Vset`
  have hnormV : (fun i => (1 / G) * S i ω) ∈ Vset := by
    refine ⟨fun i => by have := hpos i; positivity, ?_⟩
    exact geomMean_normalize hw1 hpos
  have h2 : G * dstar (fun i => (1 / G) * S i ω) ≤ dstar (fun i => S i ω) := by
    have := hd_hom (fun i => S i ω) hpos (1 / G) (by positivity)
    have h3 : G * dstar (fun i => (1 / G) * S i ω) ≤ G * ((1 / G) * dstar fun i => S i ω) :=
      mul_le_mul_of_nonneg_left this hG.le
    calc G * dstar (fun i => (1 / G) * S i ω) ≤ G * ((1 / G) * dstar fun i => S i ω) := h3
      _ = dstar fun i => S i ω := by field_simp
  change N (∑ i, X i ω) ≤ d (fun i => S i ω)
  calc N (∑ i, X i ω) ≤ G * δ := hN1
    _ ≤ G * dstar (fun i => (1 / G) * S i ω) := mul_le_mul_of_nonneg_left (hδle _ hnormV) hG.le
    _ ≤ dstar (fun i => S i ω) := h2
    _ ≤ d (fun i => S i ω) := hd_le _ hpos

end BehrensFisher
