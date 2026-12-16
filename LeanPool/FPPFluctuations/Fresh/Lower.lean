/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.Exp.Tail
import LeanPool.FPPFluctuations.Gate.Coords
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.MinimizerMeasurable
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.LocalizedVersion
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Modulus.ModulusPairs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! # The localized lower passage-time test for a fresh gate

The lower-test estimate in the proof of Lemma `fresh` (growth.tex l.682–684) follows
from the free passage-time tail on a finite net of the gate box.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Metric
open scoped ENNReal

namespace FPPFluctuations.Fresh

open BoundJ Exp Gate Record Shift Strip

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem dist_le_add_abs_of_sq_eq {d a b : ℝ} (hd : 0 ≤ d)
    (hs : d ^ 2 = a ^ 2 + b ^ 2) : d ≤ |a| + |b| := by
  apply (pow_le_pow_iff_left₀ hd (add_nonneg (abs_nonneg _) (abs_nonneg _)) two_ne_zero).mp
  nlinarith only [hs, sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

private theorem gateBox_dist_le (p : Pt 1) (θ σ K P ℓ H : ℝ) :
    ∀ x ∈ gateBox p θ σ K P ℓ H, ∀ y ∈ gateBox p θ σ K P ℓ H,
      dist x y ≤ ℓ + 2 * Real.sqrt (ℓ * H) + 4 := by
  have ht : Continuous trv := Infra.Slab.continuous_tr_apply 0
  have hx : Continuous (xi p θ) :=
    ((Pt.continuous_lon.sub continuous_const).mul_const _).add
      ((ht.sub continuous_const).mul_const _)
  have he : Continuous (eta p θ) :=
    ((ht.sub continuous_const).mul_const _).sub
      ((Pt.continuous_lon.sub continuous_const).mul_const _)
  have hc : IsClosed (gateRect p θ σ K P ℓ H) :=
    (isClosed_le continuous_const hx).inter
      ((isClosed_le hx continuous_const).inter
        (isClosed_le (he.sub continuous_const).abs continuous_const))
  simp only [gateBox, hc.cthickening_eq_biUnion_closedBall (by norm_num : (0 : ℝ) ≤ 2)]
  intro x hx y hy
  obtain ⟨x', hx', hxx'⟩ := mem_iUnion₂.mp hx
  obtain ⟨y', hy', hyy'⟩ := mem_iUnion₂.mp hy
  obtain ⟨hx₀, hx₁, hx₂⟩ := hx'
  obtain ⟨hy₀, hy₁, hy₂⟩ := hy'
  have hu : |xi p θ x' - xi p θ y'| ≤ ℓ :=
    abs_le.mpr ⟨by linarith only [hx₀, hy₁], by linarith only [hy₀, hx₁]⟩
  have hv := (abs_sub_le (eta p θ x') (σ * K * Real.sqrt (ℓ * H)) (eta p θ y'))
  rw [abs_sub_comm (σ * K * Real.sqrt (ℓ * H))] at hv
  have hd := dist_le_add_abs_of_sq_eq dist_nonneg (dist_sq_eq_xi_eta p θ x' y')
  have htri := dist_triangle4 x x' y' y
  rw [dist_comm y' y] at htri
  linarith only [hu, hv, hx₂, hy₂, hd, htri, mem_closedBall.mp hxx', mem_closedBall.mp hyy']

private theorem gateLo_mem_gateBox (p : Pt 1) (θ σ K P ℓ H : ℝ) (hℓ : 0 ≤ ℓ) :
    gateLo p θ σ K P ℓ H ∈ gateBox p θ σ K P ℓ H := by
  apply self_subset_cthickening
  change _ ≤ xi p θ _ ∧ xi p θ _ ≤ _ ∧ |eta p θ _ - _| ≤ _
  simp only [gateLo, xi_gatePt, eta_gatePt, sub_self, abs_zero]
  exact ⟨le_rfl, by linarith only [hℓ], Real.sqrt_nonneg _⟩

private theorem floor_mem_centered_interval {a : ℝ} {N : ℤ} (ha : |a| ≤ N) :
    ⌊a⌋ ∈ Finset.Icc (-N) N := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  exact Finset.mem_Icc.mpr
    ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg] using hl),
      (Int.floor_le_floor hu).trans_eq (Int.floor_intCast N)⟩

private theorem abs_sub_le_one_of_floor_eq {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a - b| ≤ 1 := by
  have ha := Int.floor_le a
  have hb := Int.lt_floor_add_one a
  rw [h] at ha hb
  exact abs_le.mpr ⟨by linarith only [ha, Int.lt_floor_add_one b],
    by linarith only [hb, Int.floor_le b]⟩

/-- Choose one point of the set in each occupied lattice cell. The net thus
inherits the diameter bound of the set, including at the boundary. -/
private theorem exists_box_net {S : Set (Pt 1)} {z : Pt 1} {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hS : S ⊆ closedBall z (2 * ℓ)) :
    ∃ J : Finset (Pt 1), (↑J : Set (Pt 1)) ⊆ S ∧ (J.card : ℝ) ≤ (7 * ℓ) ^ 2 ∧
      ∀ x ∈ S, ∃ y ∈ J, dist x y ≤ 2 := by
  classical
  let N := ⌈2 * ℓ⌉
  let I := Finset.Icc (-N) N
  let index (x : Pt 1) : ℤ × ℤ := (⌊Pt.lon x - Pt.lon z⌋, ⌊trv x - trv z⌋)
  let cells := (I.product I).filter fun i => ∃ x ∈ S, index x = i
  have hex (i : cells) : ∃ x ∈ S, index x = i.val := (Finset.mem_filter.mp i.property).2
  choose v hvS hvi using hex
  let J := cells.attach.image v
  refine ⟨J, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hvS i
  · have hN : 0 ≤ N := by
      exact_mod_cast (show (0 : ℝ) ≤ N from
        le_trans (by linarith only [hℓ]) (Int.le_ceil (2 * ℓ)))
    have hcard : (I.card : ℝ) = 2 * (N : ℝ) + 1 := by
      have h := Int.card_Icc_of_le (a := -N) (b := N) (by omega)
      exact_mod_cast (show (I.card : ℤ) = 2 * N + 1 by dsimp [I]; omega)
    have hN' : (N : ℝ) ≤ 2 * ℓ + 1 := (Int.ceil_lt_add_one _).le
    have hcount : (I.card : ℝ) ≤ 7 * ℓ := by linarith only [hcard, hN', hℓ]
    have hJ : J.card ≤ (I.product I).card := calc
      _ ≤ cells.attach.card := Finset.card_image_le
      _ = cells.card := Finset.card_attach
      _ ≤ _ := Finset.card_filter_le _ _
    calc
      _ ≤ ((I.product I).card : ℝ) := by exact_mod_cast hJ
      _ = (I.card : ℝ) ^ 2 := by
        rw [show (I.product I).card = I.card * I.card from Finset.card_product I I,
          Nat.cast_mul, pow_two]
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount _
  · intro x hx
    have hd := (mem_closedBall.mp (hS hx)).trans (Int.le_ceil (2 * ℓ))
    have hi : index x ∈ cells := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨floor_mem_centered_interval ((gate_abs_lon_sub_le_dist x z).trans hd),
          floor_mem_centered_interval ((Proofs.Labels.abs_tr_sub_le_dist x z 0).trans hd)⟩,
        x, hx, rfl⟩
    let i : cells := ⟨index x, hi⟩
    refine ⟨v i, Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have hx₁ := abs_sub_le_one_of_floor_eq (congrArg Prod.fst (hvi i).symm)
    have hx₂ := abs_sub_le_one_of_floor_eq (congrArg Prod.snd (hvi i).symm)
    change |(Pt.lon x - Pt.lon z) - (Pt.lon (v i) - Pt.lon z)| ≤ 1 at hx₁
    change |(trv x - trv z) - (trv (v i) - trv z)| ≤ 1 at hx₂
    rw [sub_sub_sub_cancel_right] at hx₁ hx₂
    linarith only [hx₁, hx₂, dist_le_add_abs_of_sq_eq dist_nonneg (gate_dist_sq_lon_trv x (v i))]

private theorem passTime_le_stripDist_of_mem (X : Setting.{u} 1) {M n : ℝ}
    (hM : X.IsUpperBound M) (ω : X.Ω) {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) :
    X.passTime ω x y ≤ stripDist M (X.ρ ω) n x y := by
  rw [strip_eq_set] at hx hy
  rw [stripDist, Infra.Slab.passTime_eq_passageTime_extDensity _ _ _ hx hy]
  refine Proofs.Modulus.passageTime_mono (fun p => ?_) (Infra.Slab.extDensity_le _ (hM ω)) x y
  by_cases hp : p ∈ (e1Slab 0 n).set
  · rw [Infra.Slab.extDensity_of_mem _ _ _ hp, Paper.Slab.density]
    split_ifs
    · exact hM ω p
    · exact le_rfl
  · rw [Infra.Slab.extDensity_of_notMem _ _ _ hp]
    exact hM ω p

private theorem measure_passTime_dev_eq (X : Setting.{u} 1) (x y : Pt 1) (t : ℝ) :
    X.P {ω | t < |X.passTime ω x y - dist x y|} =
      X.P {ω | t < |X.TRV (dist x y) ω - dist x y|} := by
  let A : Set ℝ := {r | t < |r - dist x y|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hx := Proofs.Profiles.aemeasurable_passTime (X := X) x y
  have hy : AEMeasurable (X.TRV (dist x y)) X.P :=
    Proofs.Profiles.aemeasurable_passTime (X := X) 0 (dist x y • e₁)
  change X.P ((fun ω => X.passTime ω x y) ⁻¹' A) = X.P (X.TRV (dist x y) ⁻¹' A)
  rw [← Measure.map_apply_of_aemeasurable hx hA, ← Measure.map_apply_of_aemeasurable hy hA,
    Proofs.Profiles.map_passTime_eq_map_TRV (X := X) le_rfl]

private theorem exists_localized_box_event (m M : ℝ) (X : Setting.{u} 1)
    (hm : 0 < m) (hM : 0 ≤ M) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    {z : Pt 1} {S : Set (Pt 1)} {ℓ t : ℝ} (hℓ : 2 ≤ ℓ)
    (hS : S ⊆ closedBall z (2 * ℓ)) (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * ℓ)
    {q : ℝ≥0∞}
    (htail : ∀ x ∈ S, ∀ y ∈ S, X.P {ω | t < |X.passTime ω x y - dist x y|} ≤ q) :
    ∃ NL : Set X.Ω,
      MeasurableSet[X.info (closedBall z ((3 + (2 * M + 1) / m) * ℓ))] NL ∧
      X.P NL ≤ ENNReal.ofReal ((7 * ℓ) ^ 4) * q ∧
      ∀ᵐ ω ∂X.P, ω ∉ NL → ∀ x ∈ S, ∀ y ∈ S,
        dist x y - (t + 4 * (M + 1)) ≤ X.passTime ω x y := by
  classical
  obtain ⟨J, hJS, hcard, hnet⟩ := exists_box_net (by linarith only [hℓ]) hS
  let Q := closedBall z ((3 + (2 * M + 1) / m) * ℓ)
  let F := J.product J
  have hV (i : F) : ∃ V : X.Ω → ℝ, Measurable[X.info Q] V ∧
      V =ᵐ[X.P] fun ω => X.passTime ω i.val.1 i.val.2 := by
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp i.property
    obtain ⟨V, hVm, hVae⟩ := Proofs.Classical.exists_localized_passTime_version X hm hX
      i.val.1 i.val.2
    refine ⟨V, hVm.mono (X.info_mono ?_) le_rfl, hVae⟩
    intro w hw
    have hdz := mem_closedBall.mp (hS (hJS hi))
    have hd := hdiam _ (hJS hi) _ (hJS hj)
    have hbound : (M * dist i.val.1 i.val.2 + 1) / m ≤ ((2 * M + 1) / m) * ℓ := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff_of_pos_right hm).mpr
      linarith only [mul_le_mul_of_nonneg_left hd hM, hℓ]
    have ht := dist_triangle w i.val.1 z
    have hw' := mem_ball.mp hw
    change dist w z ≤ (3 + (2 * M + 1) / m) * ℓ
    linarith only [hdz, hbound, ht, hw', hℓ]
  choose V hVm hVae using hV
  let E (i : F) := {ω | t < |V i ω - dist i.val.1 i.val.2|}
  let NL := ⋃ i, E i
  refine ⟨NL, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hVm i).sub_const _))
  · have hE (i : F) : X.P (E i) ≤ q := by
      rw [measure_congr (show E i =ᵐ[X.P]
          {ω | t < |X.passTime ω i.val.1 i.val.2 - dist i.val.1 i.val.2|} from by
          filter_upwards [hVae i] with ω hω
          change (t < |V i ω - _|) ↔ (t < |X.passTime ω _ _ - _|)
          rw [hω])]
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp i.property
      exact htail _ (hJS hi) _ (hJS hj)
    calc
      _ ≤ ∑' i, X.P (E i) := measure_iUnion_le E
      _ ≤ ∑' _i : F, q := tsum_le_tsum hE
      _ = ENNReal.ofReal (F.card : ℝ) * q := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
          ENNReal.ofReal_natCast]
      _ ≤ _ := by
        gcongr
        rw [show F.card = J.card * J.card from Finset.card_product J J, Nat.cast_mul, ← pow_two,
          show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
  · filter_upwards [ae_all_iff.mpr hVae] with ω hω hNL x hx y hy
    obtain ⟨x', hx', hxx'⟩ := hnet x hx
    obtain ⟨y', hy', hyy'⟩ := hnet y hy
    let i : F := ⟨(x', y'), Finset.mem_product.mpr ⟨hx', hy'⟩⟩
    have hgood : |X.passTime ω x' y' - dist x' y'| ≤ t := by
      apply le_of_not_gt
      intro hbad
      apply hNL
      refine mem_iUnion.mpr ⟨i, ?_⟩
      change t < |V i ω - dist x' y'|
      rwa [hω i]
    have ht : |X.passTime ω x y - X.passTime ω x' y'| ≤ M * (dist x x' + dist y y') :=
      Infra.TimeConstant.abs_passage_sub_le (X.measurable_ρ.comp measurable_prodMk_left)
        hM (fun w => (hX ω w).2) x y x' y'
    have hdist := dist_triangle4 x x' y' y
    rw [dist_comm y' y] at hdist
    have herr := mul_le_mul_of_nonneg_left
      (show dist x x' + dist y y' ≤ 4 by linarith only [hxx', hyy']) hM
    linarith only [neg_abs_le (X.passTime ω x' y' - dist x' y'), hgood,
      neg_abs_le (X.passTime ω x y - X.passTime ω x' y'), ht, hdist, herr, hxx', hyy']

private theorem eventually_lower_scales (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∀ᶠ s in atTop, 8 ≤ s ∧ 8 * (M + 1) ≤ envelope X s ∧
      envelope X s ≤ s / 16 := by
  have hpow := (tendsto_atTop.1 (tendsto_rpow_atTop (show 0 < rhoExp by norm_num [rhoExp])))
    (8 * (M + 1))
  have hsmall := (tendsto_envelope_div X hnorm hm hX).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 16)
  filter_upwards [eventually_ge_atTop (8 : ℝ), hpow, hsmall] with s hs hpow hs'
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 8).trans hs
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  exact ⟨hs, hpow.trans (trialScale_envelope X hs₁).2.1, by
    have h := (div_lt_iff₀ hs₀).mp hs'
    linarith only [h]⟩

private theorem sqrt_mul_le_quarter {ℓ H : ℝ} (hℓ : 0 ≤ ℓ) (hH : H ≤ ℓ / 16) :
    Real.sqrt (ℓ * H) ≤ ℓ / 4 := by
  rw [← Real.sqrt_sq (show 0 ≤ ℓ / 4 by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    ℓ * H ≤ ℓ * (ℓ / 16) := mul_le_mul_of_nonneg_left hH hℓ
    _ = (ℓ / 4) ^ 2 := by ring

/-- **FRESH-b** (`goodlower`, l.682–684). The gate box has diameter at most
`ℓ + 2w + 4 ≤ 2ℓ` for large `s`. Apply the free passage-time tail on the net pairs
with comparison length `ℓ`, distance factor `2`, and threshold multiplier `B₂/2 ≥ 1/2`.
The localized versions for those pairs define one exceptional event. Outside it,
Lipschitz interpolation gives the free lower bound throughout the box. If the box
lies in the strip, the strip distance dominates the free passage time. -/
theorem exists_goodLower_event_of_growth (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C) :
    ∃ C C_Q c₀ : ℝ, 0 < C ∧ 0 < C_Q ∧ 0 < c₀ ∧ ∀ B₂ : ℝ, 1 ≤ B₂ → ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s →
    ∀ k : ℕ, 1 ≤ k → ∀ (p : ℤ × ℤ) (θ σ K P : ℝ),
      ∃ NL : Set X.Ω,
        MeasurableSet[X.info (closedBall (gateLo (label p) θ σ K P (k * s) (k * envelope X s))
          (C_Q * (k * s)))] NL ∧
        X.P NL ≤ ENNReal.ofReal (C * (k * s) ^ C * Real.exp (-(c₀ * B₂ * k))) ∧
        ∀ᵐ ω ∂X.P, ω ∉ NL → ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b),
          gateBox (label p) θ σ K P (k * s) (k * envelope X s) ⊆ strip n →
          GoodLower X hm hX n a b hn hab p θ σ K P (k * s) (k * envelope X s) B₂ ω := by
  obtain ⟨CR, _, hCR⟩ := hgrowth
  obtain ⟨A, c, hc, htail⟩ := measure_abs_TRV_gt_of_growth m M CR 2 (1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨L₀, htail⟩ := htail X hnorm hm hX hCR
  obtain ⟨ω₀⟩ : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  have hM : 0 ≤ M := hm.le.trans ((hX ω₀ 0).1.trans (hX ω₀ 0).2)
  let C := max 4 (7 ^ 4 * max 1 A)
  let C_Q := 3 + (2 * M + 1) / m
  have hC₄ : (4 : ℝ) ≤ C := le_max_left _ _
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 4).trans_le hC₄
  have hCQ : 0 < C_Q := by dsimp [C_Q]; positivity
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (eventually_lower_scales m M X hnorm hm hX)
  refine ⟨C, C_Q, c / 2, hC, hCQ, by positivity, fun B₂ hB₂ => ⟨max S₀ L₀, ?_⟩⟩
  intro s hs k hk p θ σ K P
  obtain ⟨hs₈, hRlarge, hRsmall⟩ := hS₀ s ((le_max_left _ _).trans hs)
  let ℓ : ℝ := k * s
  let H : ℝ := k * envelope X s
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk₁
  have hsℓ : s ≤ ℓ := le_mul_of_one_le_left (by linarith only [hs₈]) hk₁
  have hℓ : 8 ≤ ℓ := hs₈.trans hsℓ
  have hHlarge : 8 * (M + 1) ≤ H := hRlarge.trans
    (le_mul_of_one_le_left (by linarith only [hRlarge, hM]) hk₁)
  have hHsmall : H ≤ ℓ / 16 := by
    dsimp [H, ℓ]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hRsmall hk₀.le
  let z := gateLo (label p) θ σ K P ℓ H
  let S := gateBox (label p) θ σ K P ℓ H
  have hdiam (x : Pt 1) (hx : x ∈ S) (y : Pt 1) (hy : y ∈ S) : dist x y ≤ 2 * ℓ := by
    have h := gateBox_dist_le (label p) θ σ K P ℓ H x hx y hy
    have hw := sqrt_mul_le_quarter (by linarith only [hℓ]) hHsmall
    linarith only [h, hw, hℓ]
  have hz : z ∈ S := gateLo_mem_gateBox _ _ _ _ _ _ _ (by linarith only [hℓ])
  have hball : S ⊆ closedBall z (2 * ℓ) := fun x hx => mem_closedBall.mpr (hdiam x hx z hz)
  let t := B₂ * H / 2
  let q := ENNReal.ofReal (A * Real.exp (-(c / 2 * B₂ * k)))
  have hp (x : Pt 1) (hx : x ∈ S) (y : Pt 1) (hy : y ∈ S) :
      X.P {ω | t < |X.passTime ω x y - dist x y|} ≤ q := by
    have hratio : ℓ / (k : ℝ) = s := mul_div_cancel_left₀ s hk₀.ne'
    have hp := htail k hk ℓ (hratio ▸ (le_max_right S₀ L₀).trans hs)
      (dist x y) dist_nonneg (hdiam x hx y hy) (B₂ / 2) (by linarith only [hB₂])
    have ht : B₂ / 2 * k * envelope X s = t := by dsimp [t, H]; ring
    have hc' : c * (B₂ / 2) * k = c / 2 * B₂ * k := by ring
    rw [hratio, ht, hc'] at hp
    rw [measure_passTime_dev_eq]
    exact hp
  obtain ⟨NL, hNLm, hNLp, hNL⟩ := exists_localized_box_event m M X hm hM hX
    (by linarith only [hℓ]) hball hdiam hp
  refine ⟨NL, hNLm, hNLp.trans ?_, ?_⟩
  · dsimp only [q]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hA : A ≤ max 1 A := le_max_right _ _
    have hℓ₁ : 1 ≤ ℓ := by linarith only [hℓ]
    have hpow : ℓ ^ (4 : ℕ) ≤ ℓ ^ C := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hℓ₁ (by exact_mod_cast hC₄)
    have hcoef : (7 * ℓ) ^ 4 * A ≤ C * ℓ ^ C := calc
      _ ≤ (7 * ℓ) ^ 4 * max 1 A := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = (7 ^ 4 * max 1 A) * ℓ ^ (4 : ℕ) := by ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) hpow (by positivity) hC.le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
  · have hbudget : t + 4 * (M + 1) ≤ B₂ * H := by
      have hH : 0 ≤ H := by linarith only [hHlarge, hM]
      have hBH := le_mul_of_one_le_left hH hB₂
      dsimp [t]
      linarith only [hHlarge, hBH]
    filter_upwards [hNL] with ω hω hωNL n a b hn hab hstrip x hx y hy
    calc
      _ ≤ dist x y - (t + 4 * (M + 1)) := sub_le_sub_left hbudget _
      _ ≤ X.passTime ω x y := hω hωNL x hx y hy
      _ ≤ _ := passTime_le_stripDist_of_mem X (fun ω x => (hX ω x).2) ω (hstrip hx) (hstrip hy)

end FPPFluctuations.Fresh
