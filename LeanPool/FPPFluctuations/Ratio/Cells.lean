/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Ratio.Core.Cells
import LeanPool.FPPFluctuations.Arr.Abstract.Integral
import LeanPool.FPPFluctuations.Arr.Euclid
import LeanPool.FPPFluctuations.Arr.Modulus.Grid
import LeanPool.FPPFluctuations.Cells.DevApi
import LeanPool.FPPFluctuations.Cells.Main
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Tube.Path
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Limit cell moments at a smaller reference length

The cells in the variance argument have fixed width in the limit coordinates.
In the original coordinates each is covered by four cells at reference length
`s`. The finite cover gives an estimate uniform in the number of time steps.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set
open scoped ENNReal Topology
open FPPFluctuations.Arr FPPFluctuations.Cells FPPFluctuations.Record
open FPPFluctuations.Strip FPPFluctuations.Tube

namespace FPPFluctuations.Ratio

universe u

private theorem ratio_eventually_step_bounds {L s : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hL : ∀ l, 0 < L l) (haLim : Tendsto (fun l => s l / L l) atTop (𝓝 a)) :
    ∀ᶠ l in atTop, (1 / 6 : ℝ) * s l ≤ L l / ⌈4 / a⌉₊ ∧ L l / ⌈4 / a⌉₊ ≤ s l / 2 := by
  let n := ⌈4 / a⌉₊
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr (div_pos four_pos ha)
  have hlo : 4 ≤ (n : ℝ) * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hhi : (n : ℝ) * a ≤ 5 := by
    have hc : (n : ℝ) < 4 / a + 1 := Nat.ceil_lt_add_one (div_nonneg four_pos.le ha.le)
    have h := mul_lt_mul_of_pos_right hc ha
    rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at h
    linarith only [h, ha₁]
  have hsmall : (2 : ℝ) / n < a := (div_lt_iff₀ hn).mpr (by linarith only [hlo])
  have hlarge : a < (6 : ℝ) / n := (lt_div_iff₀ hn).mpr (by linarith only [hhi])
  have hlo' : ∀ᶠ l in atTop, (2 : ℝ) / n < s l / L l := haLim.eventually (Ioi_mem_nhds hsmall)
  filter_upwards [hlo', haLim.eventually_lt_const hlarge] with l hl hu
  have h₁ := (lt_div_iff₀ (hL l)).mp hl
  have h₂ := (div_lt_iff₀ (hL l)).mp hu
  change _ ≤ L l / n ∧ L l / n ≤ _
  rw [div_mul_eq_mul_div, mul_div_assoc] at h₁
  rw [div_mul_eq_mul_div, mul_div_assoc] at h₂
  constructor <;> linarith only [h₁, h₂]

private theorem ratio_trialQ_bounds {s R d : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (hd₁ : (1 / 6 : ℝ) * s ≤ d) (hd₂ : d ≤ s) :
    R / 6 ≤ trialQ s R d ∧ trialQ s R d ≤ R := by
  have hp : (1 / 6 : ℝ) ≤ d / s := (le_div_iff₀ hs).mpr hd₁
  have hq : d / s ≤ 1 := (div_le_one hs).mpr hd₂
  have hp₀ : 0 ≤ d / s := (by norm_num : (0 : ℝ) ≤ 1 / 6).trans hp
  unfold trialQ
  constructor
  · have hpow : d / s ≤ (d / s) ^ rhoExp := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge ((by norm_num : (0 : ℝ) < 1 / 6).trans_le hp) hq
          (show rhoExp ≤ 1 by norm_num [rhoExp])
    calc
      R / 6 = (1 / 6 : ℝ) * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp.trans hpow) hR
  · simpa only [Real.one_rpow, one_mul] using
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp₀ hq (by norm_num [rhoExp])) hR

private theorem ratio_quarter_width_le {r L A B q : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hA : 0 < A) (hB : 0 < B) (hq : B * A / 12 ≤ q) :
    Real.sqrt (B * r) * arrW L A / 4 ≤ Real.sqrt ((r * L) * q) := by
  have hright : 0 ≤ Real.sqrt ((r * L) * q) := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ hright
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hB.le hr.le), arrW,
    Real.sq_sqrt (mul_nonneg hL.le hA.le),
    Real.sq_sqrt (mul_nonneg (mul_nonneg hr.le hL.le)
      ((div_nonneg (mul_nonneg hB.le hA.le) (by norm_num)).trans hq))]
  calc
    B * r * (L * A) / 4 ^ 2 = (r * L) * (B * A / 16) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hq, mul_nonneg hB.le hA.le])
      (mul_nonneg hr.le hL.le)

private noncomputable def ratioQuarterCenter (w : ℝ) (j : ℤ) (i : Fin 4) : ℝ :=
  (j : ℝ) * w + ((i.val : ℝ) + 1 / 2) * (w / 4)

private theorem ratio_quarter_center_mem {w : ℝ} (hw : 0 ≤ w) (j : ℤ) (i : Fin 4) :
    ratioQuarterCenter w j i ∈ ratioCell w j := by
  have hi₀ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hi₁ : (i.val : ℝ) + 1 ≤ 4 := by exact_mod_cast i.isLt
  have hl := mul_nonneg (show 0 ≤ (i.val : ℝ) + 1 / 2 by linarith only [hi₀])
    (div_nonneg hw (by norm_num : (0 : ℝ) ≤ 4))
  have hu := mul_le_mul_of_nonneg_right (show (i.val : ℝ) + 1 / 2 ≤ 4 by linarith only [hi₁])
    (div_nonneg hw (by norm_num : (0 : ℝ) ≤ 4))
  change (j : ℝ) * w ≤ _ ∧ _ ≤ ((j : ℝ) + 1) * w
  unfold ratioQuarterCenter
  constructor <;> linarith only [hl, hu]

private theorem ratio_quarter_cover {w x : ℝ} {j : ℤ} (hx : x ∈ ratioCell w j) :
    ∃ i : Fin 4, |x - ratioQuarterCenter w j i| ≤ w / 8 := by
  change (j : ℝ) * w ≤ x ∧ x ≤ ((j : ℝ) + 1) * w at hx
  by_cases h₁ : x ≤ (j : ℝ) * w + w / 4
  · refine ⟨0, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      norm_num [ratioQuarterCenter] <;> linarith only [hx.1, h₁]
  by_cases h₂ : x ≤ (j : ℝ) * w + w / 2
  · refine ⟨1, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      norm_num [ratioQuarterCenter] <;> linarith only [not_le.mp h₁, h₂]
  by_cases h₃ : x ≤ (j : ℝ) * w + 3 * w / 4
  · refine ⟨2, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      norm_num [ratioQuarterCenter] <;> linarith only [not_le.mp h₂, h₃]
  · refine ⟨3, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      norm_num [ratioQuarterCenter] <;> linarith only [not_le.mp h₃, hx.2]

private theorem ratio_abs_sub_le_of_mem_cells {w x y : ℝ} {j k : ℤ}
    (hx : x ∈ ratioCell w j) (hy : y ∈ ratioCell w k) :
    |y - x| ≤ |(k : ℝ) * w - (j : ℝ) * w| + w := by
  change (j : ℝ) * w ≤ x ∧ x ≤ ((j : ℝ) + 1) * w at hx
  change (k : ℝ) * w ≤ y ∧ y ≤ ((k : ℝ) + 1) * w at hy
  rw [show y - x = ((k : ℝ) * w - (j : ℝ) * w) + ((y - k * w) - (x - j * w)) by ring]
  have hdiff : |(y - (k : ℝ) * w) - (x - (j : ℝ) * w)| ≤ w := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith only [hx.2, hy.1]
    · nlinarith only [hx.1, hy.2]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hdiff)

private theorem ratio_mem_rescaled_vseg {w W q t x b : ℝ} (hW : 0 ≤ W)
    (hx : |x - b| ≤ w / 8) (hw : w * W / 4 ≤ q) :
    pt t (x * W) ∈ vseg t (b * W) q := by
  refine ⟨tube_lon_pt _ _, ?_⟩
  rw [tube_trv_pt, ← sub_mul, abs_mul, abs_of_nonneg hW]
  linarith only [mul_le_mul_of_nonneg_right hx hW, hw]

private theorem ratio_abs_prelim_sub_kin_le (X : Setting.{u} 1) (ω : X.Ω) (p : TimePair)
    {L A x y E B H : ℝ} (hL : 0 < L) (hA : 0 < A) (hH : 0 < H) (hxy : |y - x| ≤ H)
    (hκ : A / L ≤ B * (p.dur : ℝ) ^ 3 / H ^ 4)
    (hdev : |X.passTime ω (pt (p.u * L) (x * arrW L A)) (pt (p.v * L) (y * arrW L A)) -
      dist (pt (p.u * L) (x * arrW L A)) (pt (p.v * L) (y * arrW L A))| ≤ E) :
    |prelimField X L A ω p (x, y) - kin p.dur x y| ≤ E / A + B := by
  let u₀ : ℝ := p.u
  let v₀ : ℝ := p.v
  have hr : (p.dur : ℝ) = v₀ - u₀ := Rat.cast_sub _ _
  have hr₀ : 0 < (p.dur : ℝ) := by exact_mod_cast p.dur_pos
  have huv : u₀ < v₀ := sub_pos.mp (hr ▸ hr₀)
  let v := pt (u₀ * L) (x * arrW L A)
  let w := pt (v₀ * L) (y * arrW L A)
  have hsplit : prelimField X L A ω p (x, y) - kin p.dur x y =
      (X.passTime ω v w - dist v w) / A +
        (eucCorr L A u₀ v₀ x y - kin p.dur x y) := by
    change prelimReal X L A ω u₀ v₀ (x, y) - kin p.dur x y = _
    dsimp only [prelimReal, eucCorr, v, w]
    ring
  have hpow : (y - x) ^ 4 ≤ H ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hxy 4
    rwa [← abs_pow, abs_of_nonneg (show 0 ≤ (y - x) ^ 4 by positivity)] at h
  have heuc : |eucCorr L A u₀ v₀ x y - kin p.dur x y| ≤ B := by
    rw [eucCorr_eq_phiCorr hL hA huv, ← hr,
      show kin (p.dur : ℝ) x y = kin (p.dur : ℝ) 0 (y - x) by simp only [kin, sub_zero]]
    refine (abs_phiCorr_sub_kin_le (div_nonneg hA.le hL.le) hr₀).trans ?_
    apply (div_le_iff₀ (pow_pos hr₀ 3)).mpr
    calc
      A / L * (y - x) ^ 4 ≤ (B * (p.dur : ℝ) ^ 3 / H ^ 4) * H ^ 4 :=
        mul_le_mul hκ hpow (by positivity) ((div_nonneg hA.le hL.le).trans hκ)
      _ = _ := div_mul_cancel₀ _ (pow_ne_zero _ hH.ne')
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ heuc)
  rw [abs_div, abs_of_pos hA]
  exact div_le_div_of_nonneg_right hdev hA.le

private theorem ratio_lintegral_exp_cellSup_prelim (m M : ℝ) :
    ∃ C ε L₀ : ℝ, 0 < ε ∧
      ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
        (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (p : TimePair)
        (L s A R B : ℝ), 0 < L → 0 < A → 0 < B → L₀ ≤ s → TrialScale X s R → R ≤ ε * s →
        (1 / 6 : ℝ) * s ≤ (p.dur : ℝ) * L → (p.dur : ℝ) * L ≤ s →
        B * A / 2 ≤ R → R ≤ 2 * B * A →
        ∀ j k : ℤ, ∀ H : ℝ, 0 < H →
          |(k : ℝ) * Real.sqrt (B * p.dur) - (j : ℝ) * Real.sqrt (B * p.dur)| +
            Real.sqrt (B * p.dur) ≤ H →
          H * arrW L A ≤ (p.dur : ℝ) * L → A / L ≤ B * (p.dur : ℝ) ^ 3 / H ^ 4 →
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) *
            cellSup (prelimField X L A ω) p (Real.sqrt (B * p.dur)) j k / B)) ∂X.P ≤
            ENNReal.ofReal C := by
  obtain ⟨C, ε, L₀, hε, hcell⟩ := lintegral_exp_cellDev_of_trialScale.{u} m M 1 1 (1 / 6)
    one_pos one_pos (by norm_num) (by norm_num)
  refine ⟨16 * (Real.exp 1 * max C 0), ε, L₀, hε, ?_⟩
  intro X hn hm hρ p L s A R B hL hA hB hL₀ htrial hRε hd₁ hd₂ hR₁ hR₂ j k H hH hloc hslope hκ
  let r : ℝ := p.dur
  let d := r * L
  let w := Real.sqrt (B * r)
  let W := arrW L A
  let q := trialQ s R d
  let w₀ := trialW s R d
  have hr : 0 < r := Rat.cast_pos.mpr p.dur_pos
  have hs : 0 < s := (mul_pos hr hL).trans_le hd₂
  have hR : 0 < R := (div_pos (mul_pos hB hA) two_pos).trans_le hR₁
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨hq₁, hq₂⟩ := ratio_trialQ_bounds hs hR.le hd₁ hd₂
  have hqlo : B * A / 12 ≤ q := by linarith only [hR₁, hq₁]
  have hqhi : q ≤ 2 * B * A := hq₂.trans hR₂
  have hq : 0 < q := (by positivity : 0 < B * A / 12).trans_le hqlo
  have hwidth : w * W / 4 ≤ w₀ := ratio_quarter_width_le hr hL hA hB hqlo
  let I (a : Fin 4) := vseg (p.u * L) (ratioQuarterCenter w j a * W) w₀
  let J (b : Fin 4) := vseg (p.v * L) (ratioQuarterCenter w k b * W) w₀
  let D (z : Fin 4 × Fin 4) (ω : X.Ω) := cellDev X (I z.1) (J z.2) ω
  let F (z : Fin 4 × Fin 4) (ω : X.Ω) := ENNReal.ofReal (Real.exp 1) *
    ENNReal.ofReal (Real.exp (D z ω / q))
  have hbounded (t b : ℝ) : Bornology.IsBounded (vseg t b w₀) :=
    Metric.isBounded_closedBall.subset fun _ hx =>
      Metric.mem_closedBall.mpr (tube_cell_center_dist hx)
  have hmeas (z : Fin 4 × Fin 4) :
      AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (D z ω / q))) X.P :=
    ((aemeasurable_cellDev X hm hρ _ _).div_const q).exp.ennreal_ofReal
  have hF (z : Fin 4 × Fin 4) : ∫⁻ ω, F z ω ∂X.P ≤ ENNReal.ofReal (Real.exp 1 * max C 0) := by
    have hc : |ratioQuarterCenter w k z.2 * W - ratioQuarterCenter w j z.1 * W| ≤ 1 * d := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hW, one_mul]
      exact (mul_le_mul_of_nonneg_right
        ((ratio_abs_sub_le_of_mem_cells (ratio_quarter_center_mem hw j z.1)
          (ratio_quarter_center_mem hw k z.2)).trans hloc) hW).trans hslope
    have h := hcell X hn hm hρ s R hL₀ htrial hRε d hd₁ hd₂ (p.u * L)
      (ratioQuarterCenter w j z.1 * W) (ratioQuarterCenter w k z.2 * W) w₀ w₀ le_rfl le_rfl hc
    have htime : (p.u : ℝ) * L + d = (p.v : ℝ) * L := by
      change (p.u : ℝ) * L + (p.dur : ℝ) * L = _
      rw [show (p.dur : ℝ) = (p.v : ℝ) - (p.u : ℝ) from Rat.cast_sub _ _]
      ring
    simp only [htime, one_mul] at h
    change (∫⁻ ω, ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (D z ω / q)) ∂X.P) ≤ _
    rw [lintegral_const_mul'' _ (hmeas z), ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hpoint (ω : X.Ω) (x : ratioCell w j) (y : ratioCell w k) :
      |prelimField X L A ω p (x, y) - kin p.dur x y| ≤
        Finset.univ.sup' Finset.univ_nonempty (fun z => D z ω) / A + B := by
    obtain ⟨a, ha⟩ := ratio_quarter_cover x.property
    obtain ⟨b, hb⟩ := ratio_quarter_cover y.property
    have hdev := abs_passTime_sub_dist_le_cellDev X hm hρ
      (I := I a) (J := J b) (hbounded _ _) (hbounded _ _) ω
      (ratio_mem_rescaled_vseg (t := (p.u : ℝ) * L) hW ha hwidth)
      (ratio_mem_rescaled_vseg (t := (p.v : ℝ) * L) hW hb hwidth)
    have hsup : D (a, b) ω ≤ Finset.univ.sup' Finset.univ_nonempty (fun z => D z ω) :=
      Finset.le_sup' (fun z => D z ω) (Finset.mem_univ _)
    exact ratio_abs_prelim_sub_kin_le X ω p hL hA hH
      ((ratio_abs_sub_le_of_mem_cells x.property y.property).trans hloc) hκ (hdev.trans hsup)
  calc
    _ ≤ ∫⁻ ω, ∑ z : Fin 4 × Fin 4, F z ω ∂X.P := by
      apply lintegral_mono
      intro ω
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z => D z ω)
      have hD : 0 ≤ D z ω := cellDev_nonneg _ _ _ _
      have hmax : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun z => D z ω) / A + B := by
        rw [hz]
        exact add_nonneg (div_nonneg hD hA.le) hB.le
      have hb : cellSup (prelimField X L A ω) p w j k ≤ D z ω / A + B := by
        rw [← hz]
        exact Real.iSup_le (fun x => Real.iSup_le (hpoint ω x) hmax) hmax
      have hscale : D z ω / (2 * B * A) ≤ D z ω / q :=
        div_le_div_of_nonneg_left hD hq hqhi
      have he : (1 / 2 : ℝ) * cellSup (prelimField X L A ω) p w j k / B ≤ 1 + D z ω / q := by
        calc
          _ ≤ (1 / 2 : ℝ) * (D z ω / A + B) / B :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hB.le
          _ = 1 / 2 + D z ω / (2 * B * A) := by
            field_simp [hA.ne', hB.ne']
            ring
          _ ≤ _ := by linarith only [hscale]
      apply le_trans _ (Finset.single_le_sum (fun z' _ => (zero_le : 0 ≤ F z' ω)) (Finset.mem_univ
        z))
      dsimp only [F]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)
    _ = ∑ z : Fin 4 × Fin 4, ∫⁻ ω, F z ω ∂X.P :=
      lintegral_finsetSum' _ fun z _ => aemeasurable_const.mul (hmeas z)
    _ ≤ ∑ _z : Fin 4 × Fin 4, ENNReal.ofReal (Real.exp 1 * max C 0) :=
      Finset.sum_le_sum fun z _ => hF z
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      norm_num [Finset.card_univ, Fintype.card_prod]

/-- The limit cell bound in the fixed-ratio argument (growth.tex, l.330).
The moment parameter and bound depend only on the deterministic density bounds. -/
theorem lintegral_exp_cellSup_le_of_isArrLimit_ratio (m M : ℝ) : ∃ θ₀ C₀ : ℝ, 0 < θ₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L s : ℕ → ℝ) (a B : ℝ) (ha : 0 < a)
    (μ : ProbabilityMeasure FieldArray), IsRecordSeq X L → (∀ k, 1 ≤ s k ∧ s k ≤ L k) →
      Tendsto (fun k => s k / L k) atTop (𝓝 a) → a ≤ 1 →
      Tendsto (fun k => envelope X (s k) / envelope X (L k)) atTop (𝓝 B) → 0 < B →
      IsArrLimit X L μ →
      ∀ (i : Fin ⌈4 / a⌉₊) (j k : ℤ), ∫⁻ ζ, ENNReal.ofReal (Real.exp (θ₀ *
        cellSup ζ (stepPair ⌈4 / a⌉₊ (Nat.ceil_pos.mpr (div_pos four_pos ha)) i)
          (Real.sqrt (B / ⌈4 / a⌉₊)) j k / B)) ∂(μ : Measure FieldArray) ≤ ENNReal.ofReal C₀ := by
  obtain ⟨C, ε, L₀, hε, hprelim⟩ := ratio_lintegral_exp_cellSup_prelim.{u} m M
  refine ⟨1 / 2, C, by norm_num, ?_⟩
  intro X hn hm hρ L s a B ha μ hrec hs haLim ha₁ hBLim hB hμ i j k
  let n := ⌈4 / a⌉₊
  let p := stepPair n (Nat.ceil_pos.mpr (div_pos four_pos ha)) i
  let r : ℝ := p.dur
  let w := Real.sqrt (B * r)
  let H := |(k : ℝ) * w - (j : ℝ) * w| + w + 1
  let A (l : ℕ) := envelope X (L l)
  let R (l : ℕ) := envelope X (s l)
  have hr : 0 < r := Rat.cast_pos.mpr p.dur_pos
  have hw : w = Real.sqrt (B / n) := by
    dsimp only [w, r, p]
    rw [stepPair_dur, mul_one_div]
  have hH : 0 < H :=
    add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) one_pos
  have hL (l : ℕ) : 0 < L l := zero_lt_one.trans_le ((hs l).1.trans (hs l).2)
  have hs₀ (l : ℕ) : 0 < s l := zero_lt_one.trans_le (hs l).1
  have hA (l : ℕ) : 0 < A l :=
    (Real.rpow_pos_of_pos (hL l) _).trans_le (trialScale_envelope X ((hs l).1.trans (hs l).2)).2.1
  have hsInf : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hrec.2.const_mul_atTop (half_pos ha))
    have hlo : ∀ᶠ l in atTop, a / 2 < s l / L l :=
      haLim.eventually (Ioi_mem_nhds (half_lt_self ha))
    filter_upwards [hlo] with l hl
    exact ((lt_div_iff₀ (hL l)).mp hl).le
  have hRLim := (tendsto_envelope_div X hn hm hρ).comp hsInf
  have hALim := (tendsto_envelope_div X hn hm hρ).comp hrec.2
  have hsmall : ∀ᶠ l in atTop, B / 2 < R l / A l :=
    hBLim.eventually (Ioi_mem_nhds (half_lt_self hB))
  have hlarge : ∀ᶠ l in atTop, R l / A l < 2 * B :=
    hBLim.eventually_lt_const (by linarith only [hB])
  have hd := ratio_eventually_step_bounds ha ha₁ hL haLim
  have hslope := hALim.eventually_lt_const (show 0 < (r / H) ^ 2 by positivity)
  have hκ := hALim.eventually_lt_const (show 0 < B * r ^ 3 / H ^ 4 by positivity)
  let f (ζ : FieldArray) := Real.exp ((1 / 2 : ℝ) * cellSup ζ p w j k / B)
  have heval : Continuous (fun ζ : FieldArray => ζ p) := continuous_apply p
  have hf : Continuous f :=
    Real.continuous_exp.comp
      ((((continuous_ratioCellSup r w j k).comp heval).const_mul (1 / 2)).div_const B)
  suffices (∫⁻ ζ, ENNReal.ofReal (f ζ) ∂(μ : Measure FieldArray)) ≤ ENNReal.ofReal C by
    simpa only [f, hw] using this
  refine lintegral_le_of_tendsto hμ hf (fun ζ => (Real.exp_pos _).le) ?_
  filter_upwards [hsInf.eventually_ge_atTop L₀, hRLim.eventually_lt_const hε, hd, hsmall, hlarge,
    hslope, hκ] with l hl hεl hdl hsl hul hslope' hκ'
  change (∫⁻ ζ, ENNReal.ofReal (f ζ) ∂X.P.map (prelimField X (L l) (A l))) ≤ _
  rw [lintegral_map' hf.measurable.ennreal_ofReal.aemeasurable (aemeasurable_prelimField X _ _)]
  have hslope'' : H * arrW (L l) (A l) ≤ r * L l := by
    have hwidth := modulus_arrW_le (hL l) ((div_le_iff₀ (hL l)).mp hslope'.le)
      (div_nonneg hr.le hH.le)
    calc
      _ ≤ H * (r / H * L l) := mul_le_mul_of_nonneg_left hwidth hH.le
      _ = _ := by field_simp [hH.ne']
  have hd₁ : (1 / 6 : ℝ) * s l ≤ r * L l := by
    simpa only [r, p, stepPair_dur, one_div, inv_mul_eq_div] using hdl.1
  have hd₂ : r * L l ≤ s l := by
    have h := (half_le_self (hs₀ l).le)
    exact (show r * L l ≤ s l / 2 by
      simpa only [r, p, stepPair_dur, one_div, inv_mul_eq_div] using hdl.2).trans h
  exact hprelim X hn hm hρ p (L l) (s l) (A l) (R l) B (hL l) (hA l) hB hl
    (trialScale_envelope X (hs l).1) ((div_le_iff₀ (hs₀ l)).mp hεl.le) hd₁ hd₂
    (by simpa only [div_mul_eq_mul_div, mul_comm B (A l)] using ((lt_div_iff₀ (hA l)).mp hsl).le)
    ((div_le_iff₀ (hA l)).mp hul.le) j k H hH
    (le_add_of_nonneg_right zero_le_one) hslope'' hκ'.le

end FPPFluctuations.Ratio
