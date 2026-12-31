/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.ScTrim.Tail
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Entrance separation and strict second arrival on the first strip face. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

private theorem int_nomeet_separation_cast_tendsto :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

private theorem int_nomeet_separation_cutoff_le (n : ℕ+) {ξ : ℝ} (hξ : 0 < ξ) :
    intNomeetCutoff n ξ ≤ (n : ℕ) := by
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  unfold intNomeetCutoff
  have hr := Real.rpow_le_rpow_of_exponent_le hn (show 1 - ξ / 2 ≤ 1 by linarith)
  rw [Real.rpow_one] at hr
  exact Nat.floor_le_of_le hr

private theorem int_nomeet_separation_mem_bound {n : ℕ+} {ξ : ℝ} (hξ : 0 < ξ) {i : ℤ}
    (hi : i ∈ Finset.Icc (-(intNomeetCutoff n ξ : ℤ)) (intNomeetCutoff n ξ : ℤ)) :
    |(i : ℝ)| ≤ (n : ℕ) := by
  have h := abs_le.mpr (Finset.mem_Icc.mp hi)
  have hc : |(i : ℝ)| ≤ (intNomeetCutoff n ξ : ℕ) := by exact_mod_cast h
  exact hc.trans (by exact_mod_cast int_nomeet_separation_cutoff_le n hξ)

private theorem int_nomeet_separation_face_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop,
      ∃ H : Set (Config 1), MeasurableSet H ∧ P H ≤ ENNReal.ofReal ε ∧
        ∀ ω ∉ H, ∀ i j : ℤ, |(i : ℝ)| ≤ (n : ℕ) → |(j : ℝ)| ≤ (n : ℕ) →
          (μ.val (pt2 0 1) - κ / 2) * |(j : ℝ) - i| - B * Real.log (2 + (n : ℕ)) ^ 2 ≤
            (passageTime ω (vtx 0 i) (vtx 0 j) : ℝ) := by
  obtain ⟨B, hB, hface⟩ :=
    sc_trim_measure_face_failure_le F hW P hP μ hμ (κ / 2) (by positivity) 1
  refine ⟨B, hB, fun ε hε => ?_⟩
  have hlarge := int_nomeet_separation_cast_tendsto.eventually_ge_atTop (ε⁻¹)
  filter_upwards [hlarge] with n hn
  let H : Set (Config 1) := ⋃ i : ℤ, ⋃ j : ℤ,
    if |(i : ℝ)| ≤ (n : ℕ) ∧ |(j : ℝ)| ≤ (n : ℕ) then
      {ω | (passageTime ω (vtx 0 i) (vtx 0 j) : ℝ) <
        (μ.val (pt2 0 1) - κ / 2) * |(j : ℝ) - i| -
          B * Real.log (2 + (n : ℕ)) ^ 2}
    else ∅
  refine ⟨H, MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun j => ?_)), ?_, ?_⟩
  · split_ifs
    · exact measurableSet_lt (measurable_passageTime_real _ _) measurable_const
    · exact MeasurableSet.empty
  · have hb := hface n n.pos 0 0
    simp only [zero_add, Nat.cast_zero, or_self, pow_one] at hb
    refine ((measure_mono ?_).trans hb).trans (ENNReal.ofReal_le_ofReal ?_)
    · intro ω hω
      obtain ⟨i, j, hij⟩ := mem_iUnion.mp hω |>.imp fun _ h => mem_iUnion.mp h
      split_ifs at hij with h
      · exact ⟨0, i, j, rfl, by linarith only [h.1], by linarith only [h.2], hij⟩
      · exact hij.elim
    · simpa only [inv_inv] using
        inv_anti₀ (inv_pos.mpr hε) (show ε⁻¹ ≤ 2 + ((n : ℕ) : ℝ) by linarith)
  · intro ω hω i j hi hj
    apply le_of_not_gt
    intro ht
    apply hω
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
    change ω ∈ (if _ then _ else _)
    rw [ite_eq_left (And.intro hi hj)]
    exact ht

private theorem int_nomeet_separation_distance_gap {a b d e x : ℝ}
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (hx : b + 5 * (d - b) / 8 ≤ x) :
    (d - b) / 4 ≤ Metric.infDist x (Icc a b) - Metric.infDist x (Icc d e) := by
  have hleft : x - b ≤ Metric.infDist x (Icc a b) := by
    apply (Metric.le_infDist (nonempty_Icc.mpr hab)).mpr
    intro y hy
    rw [Real.dist_eq]
    exact (sub_le_sub_left hy.2 x).trans (le_abs_self _)
  rcases le_or_gt x d with hxd | hdx
  · have hright := Metric.infDist_le_dist_of_mem (x := x) (show d ∈ Icc d e from ⟨le_rfl, hde⟩)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxd), neg_sub] at hright
    linarith only [hleft, hright, hx]
  · rcases le_or_gt x e with hxe | hex
    · rw [Metric.infDist_zero_of_mem (show x ∈ Icc d e from ⟨hdx.le, hxe⟩)]
      linarith only [hleft, hx, hbd]
    · have hright := Metric.infDist_le_dist_of_mem (x := x) (show e ∈ Icc d e from ⟨hde, le_rfl⟩)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hex.le)] at hright
      linarith only [hleft, hright, hde, hbd]

private theorem int_nomeet_separation_near_right {b d e x : ℝ} (hde : d ≤ e)
    (hx : Metric.infDist x (Icc d e) < (d - b) / 8) :
    d - (d - b) / 8 < x := by
  have h : d - x ≤ Metric.infDist x (Icc d e) := by
    apply (Metric.le_infDist (nonempty_Icc.mpr hde)).mpr
    intro y hy
    rw [Real.dist_eq]
    exact (sub_le_sub_right hy.1 x).trans (by simpa only [neg_sub] using neg_le_abs (x - y))
  linarith only [h, hx]

private theorem int_nomeet_separation_arrival_lower
    (K : StripCompetition) (ω : Config 1) {s B : ℝ} {j : ℤ}
    (hlip : ∀ i : ℤ, i ∈ K.I₁ → K.G₁ j - K.G₁ i ≤ s * |(j : ℝ) - i|)
    (hface : ∀ i : ℤ, i ∈ K.I₁ → s * |(j : ℝ) - i| - B ≤
      (passageTime ω (vtx 0 i) (vtx 0 j) : ℝ)) :
    ((K.G₁ j - B : ℝ) : EReal) ≤ K.A₁ ω (vtx 0 j) := by
  apply le_iInf₂
  intro i hi
  have hreal : K.G₁ j - B ≤ K.G₁ i + (passageTime ω (vtx 0 i) (vtx 0 j) : ℝ) := by
    linarith only [hlip i hi, hface i hi]
  calc
    _ ≤ ((K.G₁ i + (passageTime ω (vtx 0 i) (vtx 0 j) : ℝ) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr hreal
    _ ≤ _ := by
      rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
      exact add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (passageTime_le_stripTime _ _ _ _ _)) _

private theorem int_nomeet_separation_start_offer
    (K : StripCompetition) (ω : Config 1) (c : ℝ) {i : ℤ} (hi : i ∈ K.I₂)
    {z : Vertex 1}
    (heq : K.A₁ ω z = (stripTime 0 K.N ω (vtx 0 i) z : EReal) + ↑(K.G₁ i))
    (hstrict : K.A₁ ω z < K.A₂ ω c z) :
    K.G₁ i < K.G₂ i + c := by
  by_contra! h
  have hbound := famArrival_le_offer K.N ω (fun k => K.G₂ k + c) hi z
  apply hstrict.not_ge
  refine hbound.trans ?_
  rw [heq, add_comm]
  exact add_le_add_right (EReal.coe_le_coe_iff.mpr h) _

private theorem int_nomeet_separation_eventually_log_error {B c L : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hL : 0 < L) :
    ∀ᶠ n : ℕ+ in atTop,
      B * Real.log (2 + (n : ℕ)) ^ 2 < L * (c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ)) := by
  let ρ : ℝ := 1 / 6
  let θ := L * c / (2 * B * 3 ^ ρ)
  have hρ : 0 < ρ := by norm_num [ρ]
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hcast : Tendsto (fun n : ℕ+ => 2 + ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) int_nomeet_separation_cast_tendsto
  filter_upwards [hcast.eventually ((isLittleO_log_rpow_rpow_atTop 2 hρ).def hθ)] with n hn
  let x : ℝ := (n : ℕ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast n.pos
  change ‖Real.log (2 + x) ^ (2 : ℝ)‖ ≤ θ * ‖(2 + x) ^ ρ‖ at hn
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)] at hn
  have hpow : (2 + x) ^ ρ ≤ 3 ^ ρ * x ^ ρ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity : 0 ≤ x)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hρ.le
  have hbound := mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hpow hθ.le)) hB.le
  have heq : B * (θ * (3 ^ ρ * x ^ ρ)) = L * (c * x ^ ρ) / 2 := by
    dsimp only [θ]
    field_simp
  rw [heq] at hbound
  exact hbound.trans_lt (half_lt_self (by positivity))

/-- The second entrance wins at its own start, and every strict first prefix starts below it. -/
theorem int_nomeet_ordered_prefixes_of_atom_lt_half_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_int_nomeet_scale_bounds_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
        ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
          c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ) ≤ scaleR μ (n : ℕ) t ∧
          scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
    (h_int_nomeet_ordered_offers_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
        ∀ (h M : ℝ), 0 < h → 10 ≤ M →
        ∀ᶠ n : ℕ+ in atTop, ∀ (t γ ξ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
        ∀ (Y : Set ℝ) (a b d e : ℝ), a ≤ b → b < d → d ≤ e →
          let N := intNomeetLength n h
          let p := intNomeetTilt μ n t γ
          let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
          2 ≤ N ∧ |p| ≤ μ.val (pt2 0 1) - 4 * κ ∧
          |p - deriv (slopeCost μ) t| ≤ η ∧
          (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧
          PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ξ h M a b d e u v : ℝ) (hξ : 0 < ξ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (_huv : u ≤ v) :
    ∃ c₁ c₂ δ₁ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop, ∀ (t γ δ : ℝ),
      |t| ≤ 1 → |γ| ≤ 1 → 0 < δ → δ ≤ δ₁ →
      let q := scaleR μ (n : ℕ) t
      let w := q ^ 2
      let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
      ∃ H : Set (Config 1), MeasurableSet H ∧ P H ≤ ENNReal.ofReal ε ∧
      ∀ ω ∉ H, ∀ c ∈ intNomeetLagWindow q δ, ∀ j ∈ K.I₂,
        Metric.infDist ((j : ℝ) / w) (Icc d e) < (d - b) / 8 →
        c₁ * q ≤ K.G₁ j - (K.G₂ j + c) ∧
        K.A₂ ω c (vtx 0 j) < K.A₁ ω (vtx 0 j) ∧
        (∀ (z : Vertex 1) (i : ℤ), i ∈ K.I₁ →
          K.A₁ ω z = ((stripTime 0 K.N ω (vtx 0 i) z : EReal) + ↑(K.G₁ i)) →
          K.A₁ ω z < K.A₂ ω c z → c₂ * w ≤ (j : ℝ) - i) := by
  obtain ⟨c, _, _, hc, _, _, _, hscale⟩ :=
    h_int_nomeet_scale_bounds_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨κ, hκ, hoffers⟩ :=
    h_int_nomeet_ordered_offers_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨B, hB, hface⟩ := int_nomeet_separation_face_bound F
    (h_assumptionW F hexp hatom) P hP μ hμ κ hκ
  let g := d - b
  let L := M * g / 8
  let D := min 1 (M * g / 48)
  have hg : 0 < g := sub_pos.mpr hbd
  have hM' : 0 < M := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := lt_min zero_lt_one (by positivity)
  have hD' : D ≤ M * g / 48 := min_le_right _ _
  refine ⟨L, g / 4, D, hL, by positivity, hD, min_le_left _ _, fun ε hε => ?_⟩
  have hlarge : ∀ᶠ n : ℕ+ in atTop,
      32 / (M * g) ≤ c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ) :=
    (((tendsto_rpow_atTop (show 0 < (1 / 6 : ℝ) by norm_num)).comp
      int_nomeet_separation_cast_tendsto).const_mul_atTop hc).eventually_ge_atTop _
  filter_upwards [hface ε hε, hoffers 1 zero_lt_one h M hh hM, hlarge,
    int_nomeet_separation_eventually_log_error hB hc hL] with n hnface hnoffers hnlarge hnlog
  intro t γ δ ht hγ hδ hδD
  let q := scaleR μ (n : ℕ) t
  let w := q ^ 2
  let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
  have hqlo := (hscale n t ht).1
  have hq : 0 < q := (mul_pos hc (by positivity :
    0 < ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ))).trans_le hqlo
  have hw : 0 < w := pow_pos hq 2
  have hsame : K.I₁ = K.I₂ := rfl
  have hmem {i : ℤ} (hi : i ∈ K.I₁) : |(i : ℝ)| ≤ (n : ℕ) := by
    apply int_nomeet_separation_mem_bound hξ
    simpa only [K, intNomeetCompetition, powCompetition, Int.natCast_zero, add_zero] using hi
  have hlog := hnlog.trans_le (mul_le_mul_of_nonneg_left hqlo hL.le)
  have hpert (i : ℤ) (hi : i ∈ K.I₁) : -2 ≤ 2 * (intNomeetPerturbation n * (i : ℝ)) := by
    have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
    have hn4 := le_self_pow₀ hn (by decide : 4 ≠ 0)
    have hpow : 0 < ((n : ℕ) : ℝ) ^ 4 := by positivity
    have h : |(i : ℝ)| / ((n : ℕ) : ℝ) ^ 4 ≤ 1 :=
      (div_le_iff₀ hpow).mpr (by simpa only [one_mul] using (hmem hi).trans hn4)
    have hi' := (div_le_div_of_nonneg_right (neg_le_abs (i : ℝ)) hpow.le).trans h
    rw [neg_div, div_eq_mul_inv, mul_comm (i : ℝ)] at hi'
    change -(intNomeetPerturbation n * (i : ℝ)) ≤ 1 at hi'
    linarith only [hi']
  have hgap (lag : ℝ) (hlag : lag ∈ intNomeetLagWindow q δ) (i : ℤ) (hi : i ∈ K.I₁)
      (hiray : b + 5 * g / 8 ≤ (i : ℝ) / w) :
      L * q ≤ K.G₁ i - (K.G₂ i + lag) := by
    have hdist := int_nomeet_separation_distance_gap hab hbd hde hiray
    have hdist' := mul_le_mul_of_nonneg_left hdist (mul_nonneg hq.le hM'.le)
    have hlag' := mul_le_mul_of_nonneg_right (hδD.trans hD') hq.le
    have hpert' := hpert i hi
    have hbig := (div_le_iff₀ (mul_pos hM' hg)).mp (hnlarge.trans hqlo)
    have hlaghi : lag ≤ 3 * δ * q := hlag.2
    change L * q ≤ _ - _
    dsimp only [K, intNomeetCompetition, powCompetition]
    dsimp only [L, w, q] at *
    nlinarith only [hdist', hlag', hpert', hbig, hlaghi]
  obtain ⟨H, hH, hHP, hbound⟩ := hnface
  have hord : PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F :=
    (hnoffers t γ ξ ht hγ (Icc u v) a b d e hab hbd hde).2.2.2.2
  have hlip (i j : ℤ) (hi : i ∈ K.I₁) (hj : j ∈ K.I₁) :
      K.G₁ j - K.G₁ i ≤ (μ.val (pt2 0 1) - κ / 2) * |(j : ℝ) - i| := by
    rcases hord.2 with ⟨k, l, _, hk, _⟩ | ⟨_, _, _, _, _, _, hg₁, _⟩
    · rw [hk, Finset.mem_singleton] at hi hj
      simp only [hi, hj, sub_self, abs_zero, mul_zero, le_refl]
    · refine (le_abs_self _).trans ((hg₁ j i).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [hκ]) (abs_nonneg _)
  change ∃ H, MeasurableSet H ∧ P H ≤ ENNReal.ofReal ε ∧ _
  refine ⟨H, hH, hHP, fun ω hω lag hlag j hj hjnear => ?_⟩
  have hj₁ : j ∈ K.I₁ := hsame ▸ hj
  have hjnear' := int_nomeet_separation_near_right hde hjnear
  have hjray : b + 5 * g / 8 ≤ (j : ℝ) / w := by dsimp [g]; linarith only [hbd, hjnear']
  have hjgap := hgap lag hlag j hj₁ hjray
  refine ⟨hjgap, ?_, ?_⟩
  · have hfirst := int_nomeet_separation_arrival_lower K ω (fun i hi => hlip i j hi hj₁)
      (fun i hi => hbound ω hω i j (hmem hi) (hmem hj₁))
    have hsecond := famArrival_le_offer K.N ω (fun i => K.G₂ i + lag) hj (vtx 0 j)
    rw [stripTime_self, EReal.coe_ennreal_zero, add_zero] at hsecond
    exact hsecond.trans_lt ((EReal.coe_lt_coe_iff.mpr (by linarith only [hjgap, hlog])).trans_le
      hfirst)
  · intro z i hi hz hstrict
    have hoffer := int_nomeet_separation_start_offer K ω lag (hsame ▸ hi) hz hstrict
    have hiray : (i : ℝ) / w < b + 5 * g / 8 := by
      by_contra! h
      have hh := hgap lag hlag i hi h
      linarith only [hoffer, hh, mul_pos hL hq]
    have hsep : g / 4 ≤ (j : ℝ) / w - (i : ℝ) / w := by
      change (d - b) / 4 ≤ (j : ℝ) / w - (i : ℝ) / w
      change (i : ℝ) / w < b + 5 * (d - b) / 8 at hiray
      linarith only [hiray, hjnear']
    rw [← sub_div] at hsep
    exact (le_div_iff₀ hw).mp hsep

end FPPLattice
