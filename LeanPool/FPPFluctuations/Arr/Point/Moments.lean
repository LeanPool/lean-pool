/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import LeanPool.FPPFluctuations.Cells.Ratio
public import LeanPool.FPPFluctuations.Tube.Ratio
import LeanPool.FPPFluctuations.Arr.Euclid
import LeanPool.FPPFluctuations.Arr.Point.Unity
import LeanPool.FPPFluctuations.Cells.DevApi
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Tube.Path
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Exponential moments on prelimit unit cells

The two spatial intervals use translates of the same finite cover of the unit
interval. The cover and the moment coefficient depend only on the duration bounds.
The cutoff on the trial scale controls the chord slope and Euclidean correction.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped ENNReal
open FPPFluctuations.Cells FPPFluctuations.Record FPPFluctuations.Strip FPPFluctuations.Tube

namespace FPPFluctuations.Arr

universe u

private theorem unit_interval_cell_cover {k : ℝ} (hk : 0 < k) :
    ∃ S : Finset ℝ, (∀ i ∈ S, i ∈ Icc (0 : ℝ) 1) ∧
      ∀ z ∈ Icc (0 : ℝ) 1, ∃ i ∈ S, |z - i| ≤ k / 2 := by
  classical
  have hc : Icc (0 : ℝ) 1 ⊆ ⋃ i ∈ Icc (0 : ℝ) 1, Metric.ball i (k / 2) := by
    intro z hz
    exact mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (half_pos hk)⟩
  obtain ⟨s, hs, hf, hcover⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hc
  refine ⟨hf.toFinset, fun i hi => hs (hf.mem_toFinset.mp hi), fun z hz => ?_⟩
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hcover hz)
  exact ⟨i, hf.mem_toFinset.mpr hi, (by simpa only [Metric.mem_ball, Real.dist_eq] using hzi.le)⟩

private theorem unit_cell_abs_sub_le {x₀ y₀ a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    |(y₀ + b) - (x₀ + a)| ≤ |y₀ - x₀| + 1 := by
  rw [show (y₀ + b) - (x₀ + a) = (y₀ - x₀) + (b - a) by ring]
  have hab : |b - a| ≤ (1 : ℝ) := abs_le.mpr
    ⟨by linarith only [hb.1, ha.2], by linarith only [hb.2, ha.1]⟩
  exact (abs_add_le _ _).trans (add_le_add_right hab _)

private theorem unit_cell_trialW_lower {k L A s : ℝ} (hk : 0 < k) (hk₁ : k ≤ 1)
    (hL : 0 < L) (hA : 0 < A) (hs : k * L ≤ s) :
    k * arrW L A ≤ trialW L A s := by
  have hs₀ : 0 < s := (mul_pos hk hL).trans_le hs
  have hQ : k * A ≤ trialQ L A s := by
    unfold trialQ
    apply mul_le_mul_of_nonneg_right _ hA.le
    calc
      k = k ^ (1 : ℝ) := (Real.rpow_one k).symm
      _ ≤ k ^ rhoExp := Real.rpow_le_rpow_of_exponent_ge hk hk₁ (by norm_num [rhoExp])
      _ ≤ (s / L) ^ rhoExp :=
        Real.rpow_le_rpow hk.le ((le_div_iff₀ hL).mpr hs) (by norm_num [rhoExp])
  have he : k * arrW L A = Real.sqrt ((k * L) * (k * A)) := by
    rw [arrW, show (k * L) * (k * A) = k ^ 2 * (L * A) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  rw [he, trialW]
  exact Real.sqrt_le_sqrt (mul_le_mul hs hQ (mul_nonneg hk.le hA.le) hs₀.le)

private theorem unit_cell_mem_vseg {t x₀ z i W k w : ℝ} (hW : 0 ≤ W)
    (hz : |z - x₀ - i| ≤ k / 2) (hw : k * W ≤ w) :
    pt t (z * W) ∈ vseg t ((x₀ + i) * W) w := by
  refine ⟨tube_lon_pt _ _, ?_⟩
  rw [tube_trv_pt, ← sub_mul, abs_mul, abs_of_nonneg hW,
    show z - (x₀ + i) = z - x₀ - i by ring]
  have h := mul_le_mul_of_nonneg_right hz hW
  linarith only [h, hw]

private theorem unit_cell_vseg_bounded (t b w : ℝ) : Bornology.IsBounded (vseg t b w) :=
  Metric.isBounded_closedBall.subset fun _ hx =>
    Metric.mem_closedBall.mpr (tube_cell_center_dist hx)

private theorem unit_cell_euc_error {L A t₀ t₁ x y d H : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hd : 0 < d) (ht : d ≤ t₁ - t₀)
    (hH : 0 < H) (hxy : |y - x| ≤ H) (hκ : A / L ≤ d ^ 3 / H ^ 4) :
    |eucCorr L A t₀ t₁ x y - kin (t₁ - t₀) x y| ≤ 1 := by
  have ht₀ := hd.trans_le ht
  rw [eucCorr_eq_phiCorr hL hA (sub_pos.mp ht₀),
    show kin (t₁ - t₀) x y = kin (t₁ - t₀) 0 (y - x) by simp only [kin, sub_zero]]
  refine (abs_phiCorr_sub_kin_le (div_nonneg hA.le hL.le) ht₀).trans ?_
  have hpow : (y - x) ^ 4 ≤ H ^ 4 := by
    rw [← abs_of_nonneg (show 0 ≤ (y - x) ^ 4 by positivity), abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hxy _
  rw [div_le_one (pow_pos ht₀ _)]
  calc
    A / L * (y - x) ^ 4 ≤ (d ^ 3 / H ^ 4) * H ^ 4 :=
      mul_le_mul hκ hpow (by positivity) (by positivity)
    _ = d ^ 3 := div_mul_cancel₀ _ (pow_ne_zero _ hH.ne')
    _ ≤ (t₁ - t₀) ^ 3 := pow_le_pow_left₀ hd.le ht _

private theorem unit_cell_point_error (X : Setting.{u} 1) (ω : X.Ω)
    {L A t₀ t₁ x y E : ℝ} (hA : 0 < A)
    (hdev : |X.passTime ω (pt (t₀ * L) (x * arrW L A)) (pt (t₁ * L) (y * arrW L A)) -
      dist (pt (t₀ * L) (x * arrW L A)) (pt (t₁ * L) (y * arrW L A))| ≤ E)
    (heuc : |eucCorr L A t₀ t₁ x y - kin (t₁ - t₀) x y| ≤ 1) :
    |prelimReal X L A ω t₀ t₁ (x, y) - kin (t₁ - t₀) x y| ≤ E / A + 1 := by
  let p := pt (t₀ * L) (x * arrW L A)
  let q := pt (t₁ * L) (y * arrW L A)
  have heq : prelimReal X L A ω t₀ t₁ (x, y) - kin (t₁ - t₀) x y =
      (X.passTime ω p q - dist p q) / A +
        (eucCorr L A t₀ t₁ x y - kin (t₁ - t₀) x y) := by
    dsimp only [prelimReal, eucCorr, p, q]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ?_ heuc)
  rw [abs_div, abs_of_pos hA]
  exact div_le_div_of_nonneg_right hdev hA.le

/-- Uniform exponential moments on translated unit cells at durations in `[d₀, d₁]`,
conditional on the fixed-ratio estimates from Lemmas `cells` and `tube`. -/
theorem lintegral_exp_sup_prelim_of_trialScale_of_cells (m M : ℝ)
    (hcell : cellEstimateRatio.{u} m M) (_htube : tubeEstimateRatio.{u} m M) :
    ∀ d₀ d₁ θ : ℝ, 0 < d₀ → d₀ ≤ d₁ → 0 < θ → ∃ C : ℝ, ∀ x₀ y₀ : ℝ, ∃ ε₀ L₀ : ℝ, 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ u v : ℝ, d₀ ≤ v - u → v - u ≤ d₁ →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ⨆ (x : Set.Icc x₀ (x₀ + 1)) (y : Set.Icc y₀ (y₀ + 1)),
        |prelimReal X L A ω u v ((x : ℝ), (y : ℝ)) - kin (v - u) x y|)) ∂X.P ≤
        ENNReal.ofReal C := by
  classical
  intro d₀ d₁ θ hd₀ hd₁ hθ
  let k := min 1 d₀
  let U := max 1 d₁
  have hk : 0 < k := lt_min one_pos hd₀
  have hk₁ : k ≤ 1 := min_le_left _ _
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  obtain ⟨S, hS, hcover⟩ := unit_interval_cell_cover hk
  let P := S.product S
  have hP : P.Nonempty := by
    obtain ⟨i, hi, _⟩ := hcover 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨(i, i), Finset.mem_product.mpr ⟨hi, hi⟩⟩
  obtain ⟨C, ε, L₀, hε, hC⟩ := hcell 1 (θ * U) d₀ d₁ one_pos (mul_pos hθ hU₀) hd₀ hd₁
  refine ⟨(P.card : ℝ) * (Real.exp θ * max C 0), fun x₀ y₀ => ?_⟩
  let H := |y₀ - x₀| + 1
  have hH : 0 < H := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  let ε₀ := min ε (min ((d₀ / H) ^ 2) (d₀ ^ 3 / H ^ 4))
  refine ⟨ε₀, L₀, lt_min hε (lt_min (by positivity) (by positivity)), ?_⟩
  intro X hn hm hρ L A hL₀ htrial hAε u v hd₀uv huv₁
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  have hA : 0 < A := (Real.rpow_pos_of_pos hL _).trans_le htrial.2.1
  let s := (v - u) * L
  let W := arrW L A
  let w := trialW L A s
  let q := trialQ L A s
  have hs₀ : d₀ * L ≤ s := mul_le_mul_of_nonneg_right hd₀uv hL.le
  have hs : 0 < s := (mul_pos hd₀ hL).trans_le hs₀
  have hs₁ : s ≤ d₁ * L := mul_le_mul_of_nonneg_right huv₁ hL.le
  have hw : k * W ≤ w :=
    unit_cell_trialW_lower hk hk₁ hL hA ((mul_le_mul_of_nonneg_right (min_le_right 1 d₀)
    hL.le).trans hs₀)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hq : 0 < q := mul_pos (Real.rpow_pos_of_pos (div_pos hs hL) _) hA
  have hqU : q ≤ U * A := by
    have hr : s / L ≤ U := (div_le_iff₀ hL).mpr
      (hs₁.trans (mul_le_mul_of_nonneg_right (le_max_right 1 d₁) hL.le))
    have hpow : U ^ rhoExp ≤ U := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hU (show rhoExp ≤ 1 by norm_num [rhoExp])
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow (div_nonneg hs.le hL.le) hr (by norm_num [rhoExp])).trans hpow) hA.le
  have hslope : H * W ≤ s := by
    have ha : A ≤ (d₀ / H) ^ 2 * L :=
      hAε.trans (mul_le_mul_of_nonneg_right
        ((min_le_right ε _).trans (min_le_left _ _)) hL.le)
    have hwidth : W ≤ d₀ / H * L := by
      change Real.sqrt (L * A) ≤ _
      rw [← Real.sqrt_sq (mul_nonneg (div_nonneg hd₀.le hH.le) hL.le)]
      apply Real.sqrt_le_sqrt
      calc
        L * A ≤ L * ((d₀ / H) ^ 2 * L) := mul_le_mul_of_nonneg_left ha hL.le
        _ = (d₀ / H * L) ^ 2 := by ring
    calc
      H * W ≤ H * (d₀ / H * L) := mul_le_mul_of_nonneg_left hwidth hH.le
      _ = d₀ * L := by field_simp [hH.ne']
      _ ≤ s := hs₀
  have hκ : A / L ≤ d₀ ^ 3 / H ^ 4 := (div_le_iff₀ hL).mpr
    (hAε.trans (mul_le_mul_of_nonneg_right
      ((min_le_right ε _).trans (min_le_right _ _)) hL.le))
  let I (i : ℝ) := vseg (u * L) ((x₀ + i) * W) w
  let J (j : ℝ) := vseg (v * L) ((y₀ + j) * W) w
  let D (p : ℝ × ℝ) (ω : X.Ω) := cellDev X (I p.1) (J p.2) ω
  let F (p : ℝ × ℝ) (ω : X.Ω) := ENNReal.ofReal (Real.exp (θ * (D p ω / A + 1)))
  have hfm (p : ℝ × ℝ) : AEMeasurable (F p) X.P :=
    ((((aemeasurable_cellDev X hm hρ _ _).div_const A).add_const 1).const_mul θ).exp.ennreal_ofReal
  have hFm (p : ℝ × ℝ) (hp : p ∈ P) :
      ∫⁻ ω, F p ω ∂X.P ≤ ENNReal.ofReal (Real.exp θ * max C 0) := by
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    have hchord : |(y₀ + p.2) * W - (x₀ + p.1) * W| ≤ 1 * s := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hW, one_mul]
      exact (mul_le_mul_of_nonneg_right (unit_cell_abs_sub_le (hS _ hi) (hS _ hj)) hW).trans hslope
    have hbase := hC X hn hm hρ L A hL₀ htrial
      (hAε.trans (mul_le_mul_of_nonneg_right (min_le_left ε _) hL.le))
      s hs₀ hs₁ (u * L) ((x₀ + p.1) * W) ((y₀ + p.2) * W) w w le_rfl le_rfl hchord
    have htime : u * L + s = v * L := by dsimp only [s]; ring
    rw [htime] at hbase
    have hexp (ω : X.Ω) : θ * (D p ω / A + 1) ≤ θ + θ * U * D p ω / q := by
      have hD : 0 ≤ D p ω := cellDev_nonneg _ _ _ _
      have hDq : D p ω / A ≤ U * D p ω / q := (div_le_div_iff₀ hA hq).mpr (by
        calc
          D p ω * q ≤ D p ω * (U * A) := mul_le_mul_of_nonneg_left hqU hD
          _ = U * D p ω * A := by ring)
      calc
        _ ≤ θ * (U * D p ω / q + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hDq _) hθ.le
        _ = _ := by ring
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp θ) *
          ENNReal.ofReal (Real.exp (θ * U * D p ω / q)) ∂X.P := by
        apply lintegral_mono
        intro ω
        dsimp only [F]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hexp ω))
      _ ≤ ENNReal.ofReal (Real.exp θ * max C 0) := by
        have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (θ * U * D p ω / q))) X.P :=
          (((aemeasurable_cellDev X hm hρ _ _).const_mul (θ * U)).div_const q).exp.ennreal_ofReal
        rw [lintegral_const_mul'' _ hmeas, ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        exact hbase.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hpoint (ω : X.Ω) (x : Icc x₀ (x₀ + 1)) (y : Icc y₀ (y₀ + 1)) :
      |prelimReal X L A ω u v ((x : ℝ), (y : ℝ)) - kin (v - u) x y| ≤
        P.sup' hP (fun p => D p ω) / A + 1 := by
    have hx : (x : ℝ) - x₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [x.property.1],
        by linarith [x.property.2]⟩
    have hy : (y : ℝ) - y₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [y.property.1],
        by linarith [y.property.2]⟩
    obtain ⟨i, hi, hxi⟩ := hcover _ hx
    obtain ⟨j, hj, hyj⟩ := hcover _ hy
    have hxy : |(y : ℝ) - (x : ℝ)| ≤ H := by
      have h := unit_cell_abs_sub_le (x₀ := x₀) (y₀ := y₀) hx hy
      rwa [show x₀ + ((x : ℝ) - x₀) = x by ring, show y₀ + ((y : ℝ) - y₀) = y by ring] at h
    have hdev := abs_passTime_sub_dist_le_cellDev X hm hρ
      (unit_cell_vseg_bounded (u * L) ((x₀ + i) * W) w)
      (unit_cell_vseg_bounded (v * L) ((y₀ + j) * W) w) ω
      (unit_cell_mem_vseg hW hxi hw) (unit_cell_mem_vseg hW hyj hw)
    have hsup : D (i, j) ω ≤ P.sup' hP (fun p => D p ω) :=
      Finset.le_sup' (fun p => D p ω) (Finset.mem_product.mpr ⟨hi, hj⟩)
    exact unit_cell_point_error X ω hA (hdev.trans hsup)
      (unit_cell_euc_error hL hA hd₀ hd₀uv hH hxy hκ)
  calc
    _ ≤ ∫⁻ ω, ∑ p ∈ P, F p ω ∂X.P := by
      apply lintegral_mono
      intro ω
      have hmax : 0 ≤ P.sup' hP (fun p => D p ω) / A + 1 := by
        obtain ⟨p, hp⟩ := hP
        have h := (cellDev_nonneg X (I p.1) (J p.2) ω).trans
          (Finset.le_sup' (fun p => D p ω) hp)
        exact add_nonneg (div_nonneg h hA.le) zero_le_one
      have hb := Real.iSup_le (fun x => Real.iSup_le (hpoint ω x) hmax) hmax
      obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup' hP (fun p => D p ω)
      rw [heq] at hb
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hb hθ.le))).trans
        (Finset.single_le_sum (fun q _ => (zero_le : 0 ≤ F q ω)) hp)
    _ = ∑ p ∈ P, ∫⁻ ω, F p ω ∂X.P := lintegral_finsetSum' P fun p _ => hfm p
    _ ≤ ∑ _p ∈ P, ENNReal.ofReal (Real.exp θ * max C 0) := Finset.sum_le_sum hFm
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- The record identity in the fixed-ratio interface. Its proof uses the cell
estimate at duration one. -/
theorem lintegral_exp_prelim_unit_eq_two_of_cells (m M : ℝ)
    (_hcell : cellEstimateRatio.{u} m M) (_htube : tubeEstimateRatio.{u} m M)
    (X : Setting.{u} 1) (_ : X.IsNormalized)
    (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) : ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
    IsRecord X L →
      ∫⁻ ω, ENNReal.ofReal (Real.exp |prelimReal X L (envelope X L) ω 0 1 (0, 0)|) ∂X.P = 2 := by
  rename_i hn hm hρ
  exact lintegral_exp_prelim_unit_eq_two m M X hn hm hρ

/-- Uniform exponential moments of every order of `sup |𝒟^L − K|` over unit cells, uniformly over
the location of the cells (the chord slope tends to zero) and over durations in `[d₀, d₁]`. -/
theorem lintegral_exp_sup_prelim_of_trialScale (m M : ℝ) : ∀ d₀ d₁ θ : ℝ, 0 < d₀ → d₀ ≤ d₁ →
    0 < θ → ∃ C : ℝ, ∀ x₀ y₀ : ℝ, ∃ ε₀ L₀ : ℝ, 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ u v : ℝ, d₀ ≤ v - u → v - u ≤ d₁ →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ⨆ (x : Set.Icc x₀ (x₀ + 1)) (y : Set.Icc y₀ (y₀ + 1)),
        |prelimReal X L A ω u v ((x : ℝ), (y : ℝ)) - kin (v - u) x y|)) ∂X.P ≤
        ENNReal.ofReal C :=
  lintegral_exp_sup_prelim_of_trialScale_of_cells m M (lintegral_exp_cellDev_of_trialScale_ratio m
  M)
    (tube_of_trialScale_ratio m M)

end FPPFluctuations.Arr
