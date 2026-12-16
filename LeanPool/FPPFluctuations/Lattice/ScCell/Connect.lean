/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPFluctuations.Lattice.ScCell.Rounded
import LeanPool.FPPFluctuations.Lattice.ScCell.Chain
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform scale cell connectors

Connect a lattice anchor to every site in the target cell by a nested dyadic
chain. At the physical cutoff, the last edge still has positive longitudinal
length and bounded slope, so the rounded-pair estimate covers it as well.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private def scCellPlace (o : Vertex 1) (back : Bool) (p : Vertex 1) : Vertex 1 :=
  if back then o - p else o + p

private noncomputable def scCellCost (μ : PtNorm 1) (t b : ℝ) (o : Vertex 1)
    (back : Bool) (ω : Config 1) (p q : Vertex 1) : ℝ :=
  (passageTime ω (scCellPlace o back p) (scCellPlace o back q) : ℝ) -
    scLinear μ t b (q - p)

private theorem scCell_place_zero (o : Vertex 1) (back : Bool) :
    scCellPlace o back 0 = o := by cases back <;> simp [scCellPlace]

private theorem scCell_cost_triangle (μ : PtNorm 1) (t b : ℝ) (o : Vertex 1)
    (back : Bool) (ω : Config 1) (p q r : Vertex 1) :
    scCellCost μ t b o back ω p r ≤
      scCellCost μ t b o back ω p q + scCellCost μ t b o back ω q r := by
  have h : (passageTime ω (scCellPlace o back p) (scCellPlace o back r) : ℝ) ≤
      (passageTime ω (scCellPlace o back p) (scCellPlace o back q) : ℝ) +
        (passageTime ω (scCellPlace o back q) (scCellPlace o back r) : ℝ) := by
    exact_mod_cast passageTime_triangle ω (scCellPlace o back p) (scCellPlace o back q)
      (scCellPlace o back r)
  simp only [scCellCost, scCell_linear_sub]
  linarith only [h]

private theorem scCell_passage_eq (o : Vertex 1) (back : Bool) (ω : Config 1) (p q : Vertex 1) :
    let l := if back then scCellPlace o back q else scCellPlace o back p
    passageTime ω (scCellPlace o back p) (scCellPlace o back q) =
      passageTime ω l (l + (q - p)) := by
  cases back
  · have h : o + p + (q - p) = o + q := by abel
    simp only [scCellPlace, Bool.false_eq_true, ite_false, h]
  · have h : o - q + (q - p) = o - p := by abel
    simpa only [scCellPlace, ite_true, h] using passageTime_symm ω (o - p) (o - q)

private def scCellEdgeFits (n t w θ δ : ℝ) (d : Vertex 1) (y : ℝ) : Prop :=
  n * δ / 4 ≤ (d.1 : ℝ) ∧ (d.1 : ℝ) ≤ 2 * n * δ ∧
    |y| ≤ θ * δ ∧ |(d.2 0 : ℝ) - t * d.1 - w * y| ≤ 3 ∧ |(d.2 0 : ℝ)| ≤ 3 * d.1

private theorem scCell_connector_cover {P : Measure (Config 1)} {μ : PtNorm 1}
    {ρ n w Q x v t b a θ K C : ℝ} (o : Vertex 1) (back : Bool)
    (hn : 0 < n) (hw : 0 < w) (hwn : w ≤ n) (ht : |t| ≤ 2)
    (ha : 0 < a) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 8) (haN : 32 ≤ n * a)
    (hC : 1 ≤ C)
    (hbudget : ∀ J : ℕ,
      (∑ j ∈ Finset.range (J + 1),
        (2 * θ * scCellScale a j * Q + K * (scCellScale a j) ^ ρ *
          Q * scCellTail x (v + scCellTrialRate * (j + 1)))) ≤
        (C * θ * a + C * a ^ ρ * scCellTail x v) * Q)
    (htrial : ∀ (j : ℕ) (p q : Vertex 1) (y : ℝ), 32 ≤ n * scCellScale a j →
      scCellEdgeFits n t w θ (scCellScale a j) (q - p) y →
      P {ω | 2 * θ * scCellScale a j * Q + K * (scCellScale a j) ^ ρ *
          Q * scCellTail x (v + scCellTrialRate * (j + 1)) < scCellCost μ t b o back ω p q} ≤
        ENNReal.ofReal (Real.exp (-(v + scCellTrialRate * (j + 1))))) :
    P {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ * a ∧ |scCoordY t w q| ≤ θ * a ∧
        (C * θ * a + C * a ^ ρ * scCellTail x v) * Q < scCellCost μ t b o back ω 0 q} ≤
      ENNReal.ofReal (C * Real.exp (-v)) := by
  classical
  obtain ⟨J, hJ, hJ', hdepth⟩ := scCell_stop haN
  let Z (j : ℕ) (p : Fin j → ScCellBranch) := scCellRound n t w (scCellNode a θ j p)
  let src (j : ℕ) (i : ScCellTrial j) := Z j (Fin.init i.1)
  let dst (j : ℕ) (i : ScCellTrial j) :=
    if j < J then Z (j + 1) i.1 else src j i + scCellOffset i.2
  let Y (j : ℕ) (i : ScCellTrial j) :=
    if j < J then (scCellNode a θ (j + 1) i.1).2 - (scCellNode a θ j (Fin.init i.1)).2
    else scCoordY t w (dst j i) - (scCellNode a θ j (Fin.init i.1)).2
  let H (j : ℕ) := 2 * θ * scCellScale a j * Q +
    K * (scCellScale a j) ^ ρ * Q * scCellTail x (v + scCellTrialRate * (j + 1))
  let B (j : ℕ) (i : ScCellTrial j) : Set (Config 1) :=
    if j ≤ J ∧ scCellEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i)
    then {ω | H j < scCellCost μ t b o back ω (src j i) (dst j i)}
    else ∅
  have hB (j : ℕ) (i : ScCellTrial j) :
      P (B j i) ≤ ENNReal.ofReal (Real.exp (-(v + scCellTrialRate * (j + 1)))) := by
    unfold B
    split
    · rename_i h
      exact htrial j (src j i) (dst j i) (Y j i) (hdepth j h.1) h.2
    · rw [measure_empty]
      exact bot_le
  have hsub : {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ * a ∧ |scCoordY t w q| ≤ θ * a ∧
      (C * θ * a + C * a ^ ρ * scCellTail x v) * Q < scCellCost μ t b o back ω 0 q} ⊆
        ⋃ j, ⋃ i, B j i := by
    rintro ω ⟨q, hq₁, hq₂, hbad⟩
    by_contra hout
    have hgood (j : ℕ) (i : ScCellTrial j) (hj : j ≤ J)
        (hi : scCellEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i)) :
        scCellCost μ t b o back ω (src j i) (dst j i) ≤ H j := by
      apply le_of_not_gt
      intro h
      apply hout
      have htest : j ≤ J ∧ scCellEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i) :=
        ⟨hj, hi⟩
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, by
        simpa only [B, ite_eq_left htest, mem_ofPred_eq] using h⟩⟩
    have hchain (j : ℕ) (hj : j ≤ J) (p : Fin j → ScCellBranch) :
        scCellCost μ t b o back ω 0 (Z j p) ≤ ∑ l ∈ Finset.range j, H l := by
      induction j with
      | zero =>
        rw [show Z 0 p = 0 from scCell_round_node_zero n t w a θ p]
        simp [scCellCost, passageTime_self, scCell_linear_zero]
      | succ j ih =>
        let e : ScCellOffset := (0, 0)
        let i : ScCellTrial j := (p, e)
        have hj' : j < J := by omega
        have hfit : scCellEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i) := by
          simpa only [dst, Y, ite_eq_left hj', src, i, Z, scCellEdgeFits] using
            scCell_rounded_edge hn ht hw hwn ha hθ hθ₁ j (hdepth j hj'.le) p
        have he := hgood j i hj'.le hfit
        simp only [dst, ite_eq_left hj', src, i] at he
        rw [Finset.sum_range_succ]
        exact (scCell_cost_triangle μ t b o back ω 0 (Z j (Fin.init p)) (Z (j + 1) p)).trans
          (add_le_add (ih hj'.le (Fin.init p)) he)
    have hq₁' : |(scCoordR n q, scCoordY t w q).1 - (a, (0 : ℝ)).1| ≤ 2 * θ * a / 2 := by
      dsimp only
      linarith only [hq₁]
    have hq₂' : |(scCoordR n q, scCoordY t w q).2 - (a, (0 : ℝ)).2| ≤ 2 * θ * a / 2 := by
      dsimp only
      rw [sub_zero]
      linarith only [hq₂]
    obtain ⟨p, hp₁, hp₂⟩ := scCellCenter_cover ha (show 0 ≤ 2 * θ by positivity)
      (a, 0) (scCoordR n q, scCoordY t w q) hq₁' hq₂' J
    have hp₁' : |scCoordR n q - (scCellCenter a (2 * θ) (a, 0) J p).1| ≤ θ * scCellScale a J := by
      linarith only [hp₁]
    have hp₂' : |scCoordY t w q - (scCellCenter a (2 * θ) (a, 0) J p).2| ≤ θ * scCellScale a J := by
      linarith only [hp₂]
    obtain ⟨hs, hs', hy, hr, hk, hl₁, hl₂⟩ :=
      scCell_terminal_edge hn ht hw hwn ha hθ₁ J hJ hJ' p q hp₁' hp₂'
    obtain ⟨e, he⟩ := scCell_offset_exists (q - Z J p) hl₁ hl₂
    let i : ScCellTrial J := (Fin.snoc p (false, false), e)
    have hsrc : src J i = Z J p := by simp only [src, i, Fin.init_snoc]
    have hdst : dst J i = q := by
      simp only [dst, lt_irrefl, ite_false, hsrc, i, he]
      abel
    have hfit : scCellEdgeFits n t w θ (scCellScale a J) (dst J i - src J i) (Y J i) := by
      simpa only [Y, lt_irrefl, ite_false, hdst, hsrc, i, Fin.init_snoc, scCellEdgeFits] using
        And.intro hs (And.intro hs' (And.intro hy (And.intro hr hk)))
    have hh := hgood J i le_rfl hfit
    rw [hsrc, hdst] at hh
    have hl := (scCell_cost_triangle μ t b o back ω 0 (Z J p) q).trans
      (add_le_add (hchain J le_rfl p) hh)
    rw [← Finset.sum_range_succ] at hl
    exact hbad.not_ge (hl.trans (hbudget J))
  exact (measure_mono hsub).trans ((scCell_measure_trials P B v hB).trans
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Real.exp_nonneg _) hC)))

/-- Uniform connectors for the shifted and rescaled lattice cell, in either orientation. -/
theorem sc_connect_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ 1 →
      ∃ (n₁ : ℕ) (ε₁ : ℝ), 2 ≤ n₁ ∧ 0 < ε₁ ∧ ∀ (n : ℕ) (A x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ 1 → 1 ≤
        A → 1 ≤ x → |t| ≤ 2 →
        ScRecordTail P μ ρ n A →
        scWidth μ n t (envelopeB μ ρ (A * x) n t) ≤ ε₁ * n →
        ∀ b : ℝ, (b = symmSecant μ t (scWidth μ n t (envelopeB μ ρ (A * x) n t) / n) ∨
            ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) →
        ∀ (o : Vertex 1) (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q : Vertex 1, |σ * scCoordR n (q - o) - a| ≤ θ * a ∧
              |σ * scCoordY t (scWidth μ n t (envelopeB μ ρ (A * x) n t)) (q - o)| ≤ θ * a ∧
              (C * θ * a + C * a ^ ρ * max (v / x) ((v / x) ^ 2)) * envelopeB μ ρ (A * x) n t <
                (passageTime ω o q : ℝ) - σ * scLinear μ t b (q - o)} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨D, hD, hpair⟩ := sc_rounded_pair_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨c, hc, hwidth⟩ := scWidth_bounds μ hρ hρ'.le
  obtain ⟨K, hK, hthreshold⟩ := scCell_edge_threshold μ hρ hρ' hc hD
  obtain ⟨C, hC, hsum⟩ := scCell_sum_thresholds hρ hK
  refine ⟨C, 1 / 8, zero_lt_one.trans_le hC, by norm_num, ?_⟩
  intro θ a₀ hθ hθ₁ ha₀ _ha₀'
  obtain ⟨N, hN⟩ := exists_nat_ge (32 / a₀)
  refine ⟨max 2 N, 1, le_max_left .., zero_lt_one, ?_⟩
  intro n A x t a hn₁ ha₀a ha₁ hA hx ht hreg hwN b hb o σ hσ v hv
  let Q := envelopeB μ ρ (A * x) n t
  let w := scWidth μ n t Q
  have hn : 1 ≤ n := by omega
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha := ha₀.trans_le ha₀a
  have hna : 32 ≤ (n : ℝ) * a := calc
    32 ≤ (N : ℝ) * a₀ := (div_le_iff₀ ha₀).1 hN
    _ ≤ _ := mul_le_mul (by exact_mod_cast (le_max_right 2 N).trans hn₁) ha₀a ha₀.le hn₀.le
  have hwN' : w ≤ n := by simpa only [one_mul] using hwN
  have hz : 1 ≤ A * x := one_le_mul_of_one_le_of_one_le hA hx
  obtain ⟨hQlow, _, _, hp⟩ := hwidth n (A * x) t hn hz (ht.trans (by norm_num))
  have hQ : 0 < Q := (by positivity : 0 < c * (A * x) ^ 2 * (n : ℝ) ^ ρ).trans_le hQlow
  obtain ⟨hw, heq⟩ := scWidth_spec μ hn₀ hQ t
  have hcore (back : Bool) :
      P {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ * a ∧ |scCoordY t w q| ≤ θ * a ∧
        (C * θ * a + C * a ^ ρ * scCellTail x v) * Q < scCellCost μ t b o back ω 0 q} ≤
          ENNReal.ofReal (C * Real.exp (-v)) := by
    apply scCell_connector_cover o back hn₀ hw hwN' ht ha hθ.le hθ₁ hna hC
      (hsum ha hθ.le hQ hx hv)
    intro j p q y hj hgeom
    obtain ⟨hs, hs', hy, hr, hk⟩ := hgeom
    let d := q - p
    let s := d.1.toNat
    let k := d.2 0
    let l := if back then scCellPlace o back q else scCellPlace o back p
    have hdpos : 1 ≤ (d.1 : ℝ) := by linarith only [hs, hj]
    have hdpos' : 1 ≤ d.1 := by exact_mod_cast hdpos
    have his : (s : ℤ) = d.1 := Int.toNat_of_nonneg (by omega)
    have hsr : (s : ℝ) = d.1 := by exact_mod_cast his
    have hsNat : 1 ≤ s := by omega
    have hd : vtx s k = d := by rw [his, scCell_vtx_self]
    have hpT (ω : Config 1) :
        passageTime ω (scCellPlace o back p) (scCellPlace o back q) =
          passageTime ω l (l + vtx s k) := by
      rw [hd]
      exact scCell_passage_eq o back ω p q
    let u := v + scCellTrialRate * (j + 1)
    have hu : 1 ≤ u := scCell_trial_parameter_ge hv j
    have hk' : |(k : ℝ)| ≤ 3 * s := by rw [hsr]; exact hk
    have hr' : |(k : ℝ) - t * s - w * y| ≤ 3 := by rw [hsr]; exact hr
    have htrial := hpair n A x t hn hA hx ht hreg l s k y hsNat hk' (hr'.trans (by norm_num)) u hu
    have hcmp := hthreshold hn₀ hw hQlow hA hx hu heq hb hp
      (scCellScale_pos ha j) (scCellScale_le ha.le j |>.trans ha₁) hj hθ₁
      (hsr.symm ▸ hs) (hsr.symm ▸ hs') hy hr'
    refine (measure_mono fun ω hω => ?_).trans htrial
    change D * scCellTail x u *
        (scPairWeight ρ ((s : ℝ) / n) y * Q + A * x * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) <
      |(passageTime ω l (l + vtx s k) : ℝ) - (s : ℝ) * slopeCost μ ((k : ℝ) / s)|
    change 2 * θ * scCellScale a j * Q + K * (scCellScale a j) ^ ρ *
      Q * scCellTail x u < scCellCost μ t b o back ω p q at hω
    change D * scCellTail x u *
        (scPairWeight ρ ((s : ℝ) / n) y * Q + A * x * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) +
        ((s : ℝ) * slopeCost μ ((k : ℝ) / s) - ((s : ℝ) * slopeCost μ t + b * ((k : ℝ) - t * s))) ≤
      2 * θ * scCellScale a j * Q + K * (scCellScale a j) ^ ρ * Q * scCellTail x u at hcmp
    apply lt_of_not_ge
    intro hω'
    have hle := (le_abs_self ((passageTime ω l (l + vtx s k) : ℝ) -
      (s : ℝ) * slopeCost μ ((k : ℝ) / s))).trans hω'
    have hω'' := hcmp.trans_lt hω
    dsimp only [scCellCost] at hω''
    rw [hpT ω] at hω''
    have hlin : scLinear μ t b (q - p) =
        (s : ℝ) * slopeCost μ t + b * ((k : ℝ) - t * s) := by
      unfold scLinear
      rw [hsr]
    rw [hlin] at hω''
    linarith only [hω'', hle]
  refine (measure_mono ?_).trans (hcore (if σ = 1 then false else true))
  rintro ω ⟨q, h₁, h₂, h₃⟩
  rcases hσ with rfl | rfl
  · refine ⟨q - o, ?_, ?_, ?_⟩
    · simpa only [one_mul] using h₁
    · simpa only [one_mul] using h₂
    · have hq : o + (q - o) = q := by abel
      simpa only [scCellCost, ite_true, scCell_place_zero, scCellPlace, Bool.false_eq_true,
        ite_false, hq, add_zero, sub_zero, one_mul, scCellTail] using h₃
  · have hR : scCoordR n (o - q) = -scCoordR n (q - o) := by
      simp only [scCoordR, Prod.fst_sub, Int.cast_sub]
      ring
    have hY : scCoordY t w (o - q) = -scCoordY t w (q - o) := by
      simp only [scCoordY, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
      ring
    have hL : scLinear μ t b (o - q) = -scLinear μ t b (q - o) := by
      rw [scCell_linear_sub, scCell_linear_sub]
      ring
    refine ⟨o - q, ?_, ?_, ?_⟩
    · simpa only [hR, neg_one_mul] using h₁
    · simpa only [hY, neg_one_mul] using h₂
    · have hne : ¬ (-1 : ℝ) = 1 := by norm_num
      simpa only [scCellCost, ite_eq_right hne, scCell_place_zero, scCellPlace, ite_true,
        sub_sub_cancel, sub_zero, hL, neg_one_mul, scCellTail] using h₃

end FPPLattice
