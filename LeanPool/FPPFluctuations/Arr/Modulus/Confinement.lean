/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import LeanPool.FPPFluctuations.Tube.Ratio
import LeanPool.FPPFluctuations.Arr.Modulus.Grid
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Arr.Line
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.ExistsNearOptimal

/-! # Confinement at interior cuts for Lemma `arr` -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric Filter
open FPPFluctuations.Cells FPPFluctuations.Record FPPFluctuations.Strip FPPFluctuations.Tube
open scoped ENNReal Topology

namespace FPPFluctuations.Arr

universe u

/-- Some near-minimizer between the endpoint boxes has excessive height at an interior cut. -/
def modulusConfineBad (X : Setting.{u} 1) (L A u v N K : ℝ) : Set X.Ω :=
  {ω | ∃ x y : ℝ, |x| ≤ N ∧ |y| ≤ N ∧
    ∃ γ : RectifiableCurve (Pt 1), IsOneOptimal (X.ρ ω) univ
      (pt (u * L) (x * arrW L A)) (pt (v * L) (y * arrW L A)) γ ∧
    ∃ t ∈ Icc (0 : ℝ) 1, Pt.lon (γ.toFun t) ∈ Icc (u * L) (v * L) ∧
      K * arrW L A < |trv (γ.toFun t)|}

private theorem modulus_height_le_of_line {a s y₀ y₁ B : ℝ} (hs : 0 < s)
    (hy : |y₁ - y₀| ≤ s) (h₀ : |y₀| ≤ B) (h₁ : |y₁| ≤ B)
    {z : Pt 1} (hz : Pt.lon z ∈ Icc a (a + s)) :
    (|trv z| - B) / 2 ≤ infDist z (line[ℝ, pt a y₀, pt (a + s) y₁] : Set (Pt 1)) := by
  let r := (Pt.lon z - a) / s
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hz.1) hs.le
  have hr₁ : r ≤ 1 := (div_le_one hs).mpr (by have := hz.2; linarith)
  have he : Pt.lon z = a + r * s := by dsimp [r]; field_simp; ring
  let b := (1 - r) * y₀ + r * y₁
  have hb : |b| ≤ B := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr₁), abs_of_nonneg hr₀]
    calc
      _ ≤ (1 - r) * B + r * B :=
        add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr₁))
          (mul_le_mul_of_nonneg_left h₁ hr₀)
      _ = _ := by ring
  refine (le_infDist ⟨_, left_mem_affineSpan_pair ℝ (pt a y₀) (pt (a + s) y₁)⟩).mpr ?_
  intro p hp
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [tube_lineMap_pt]
  let q := pt ((1 - t) * a + t * (a + s)) ((1 - t) * y₀ + t * y₁)
  change _ ≤ dist z q
  have hq : trv q - b = (t - r) * (y₁ - y₀) := by
    simp only [q, tube_trv_pt, b]
    ring
  have hl : Pt.lon q - Pt.lon z = (t - r) * s := by
    rw [he]
    simp only [q, tube_lon_pt]
    ring
  have htr : |trv q - b| ≤ dist z q := by
    rw [hq, abs_mul]
    refine (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans ?_
    rw [← abs_of_pos hs, ← abs_mul, ← hl, abs_sub_comm]
    exact (tube_dist_bounds z q).1
  have ht := abs_add_le (trv z - trv q) (trv q - b)
  rw [sub_add_sub_cancel] at ht
  have ht' := abs_add_le (trv z - b) b
  rw [sub_add_cancel] at ht'
  linarith only [ht, ht', hb, htr, (tube_dist_bounds z q).2.1]

theorem modulus_confine_bad_le (m M : ℝ) (htube : tubeEstimateRatio.{u} m M)
    {d D N ε : ℝ} (hd : 0 < d) (hdD : d ≤ D) (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ K ε₀ L₀ : ℝ, N ≤ K ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L →
    TrialScale X L A → A ≤ ε₀ * L →
    ∀ u v : ℝ, d ≤ v - u → v - u ≤ D →
      X.P (modulusConfineBad X L A u v N K) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, c, e, T, hc, he, ht⟩ := htube d D hd hdD
  let k := min 1 d
  let D' := max 1 D
  let I := modulusGrid N k
  let B := N + 2 * k
  let a := d / (2 * B)
  have hk : 0 < k := lt_min one_pos hd
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : 0 < a := div_pos hd (by positivity)
  have hlim : Tendsto (fun H : ℝ =>
      ((Fintype.card (I × I) : ℝ) * max C 0) * Real.exp (-(c * H ^ 2))) atTop (𝓝 0) := by
    have hh : Tendsto (fun H : ℝ => c * H ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop hc
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul
        ((Fintype.card (I × I) : ℝ) * max C 0)
  obtain ⟨H, hH⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hlim.eventually (gt_mem_nhds hε)))
  have hH₁ : 1 ≤ H := (hH H le_rfl).1
  have hprobH := (hH H le_rfl).2
  let K := B + 2 * H * D'
  have hK : N ≤ K := by
    dsimp [K, B]
    have h : 0 ≤ 2 * H * D' := by positivity
    linarith
  refine ⟨K, min e (a ^ 2), T, hK, lt_min he (sq_pos_of_ne_zero ha.ne'), ?_⟩
  intro X hX hm hρ L A hL hT hA u v huv hv
  have hLpos := zero_lt_one.trans_le hT.1
  have hApos := (Real.rpow_pos_of_pos hLpos rhoExp).trans_le hT.2.1
  let W := arrW L A
  have hW : 0 < W := Real.sqrt_pos.2 (mul_pos hLpos hApos)
  have hA₁ := hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hLpos.le)
  have hA₂ := hA.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hLpos.le)
  have hWsmall := modulus_arrW_le hLpos hA₂ ha.le
  let s := (v - u) * L
  have hs₁ : d * L ≤ s := mul_le_mul_of_nonneg_right huv hLpos.le
  have hs₂ : s ≤ D * L := mul_le_mul_of_nonneg_right hv hLpos.le
  have hs := (mul_pos hd hLpos).trans_le hs₁
  have hsEq : u * L + s = v * L := by dsimp [s]; ring
  obtain ⟨hW₁, hW₂⟩ := modulus_trialW_bounds hLpos hApos hk (min_le_left _ _)
    (le_max_left _ _) ((mul_le_mul_of_nonneg_right (min_le_right _ _) hLpos.le).trans hs₁)
    (hs₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hLpos.le))
  let center (i : I) := (i.val : ℝ) * k * W
  have hcenter (i : I) : |center i| ≤ B * W := by
    dsimp only [center]
    rw [abs_mul, abs_of_pos hW]
    exact mul_le_mul_of_nonneg_right (modulus_grid_center hk i) hW.le
  have hslope (i j : I) : |center j - center i| ≤ s := by
    refine (abs_sub _ _).trans ((add_le_add (hcenter j) (hcenter i)).trans ?_)
    calc
      _ = (2 * B) * W := by ring
      _ ≤ (2 * B) * (a * L) := mul_le_mul_of_nonneg_left hWsmall (by positivity)
      _ = d * L := by dsimp [a]; field_simp
      _ ≤ _ := hs₁
  let E (p : I × I) : Set X.Ω := {ω |
    ∃ v₀ ∈ vseg (u * L) (center p.1) (trialW L A s),
    ∃ v₁ ∈ vseg (u * L + s) (center p.2) (trialW L A s),
    ∃ γ : RectifiableCurve (Pt 1), IsOneOptimal (X.ρ ω) univ v₀ v₁ γ ∧
      ∃ t ∈ Icc (0 : ℝ) 1, H * trialW L A s <
        infDist (γ.toFun t) (line[ℝ, pt (u * L) (center p.1),
          pt (u * L + s) (center p.2)] : Set (Pt 1))}
  have hE (p : I × I) : X.P (E p) ≤ ENNReal.ofReal (max C 0 * Real.exp (-(c * H ^ 2))) :=
    (ht X hX hm hρ L A hL hT hA₁ s hs₁ hs₂ (u * L) (center p.1) (center p.2)
      H (hslope p.1 p.2) hH₁).trans (ENNReal.ofReal_le_ofReal (by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
  refine (measure_mono (t := ⋃ p, E p) ?_).trans <|
    (modulus_measure_iUnion_le X.P E hE).trans (ENNReal.ofReal_le_ofReal ?_)
  · rintro ω ⟨x, y, hx, hy, γ, hγ, t, ht, hcut, hbad⟩
    obtain ⟨i, hi⟩ := modulus_grid_cover (t := u * L) hk hW.le hx hW₁
    obtain ⟨j, hj⟩ := modulus_grid_cover (t := v * L) hk hW.le hy hW₁
    rw [← hsEq] at hj hcut
    refine mem_iUnion_of_mem (i, j) ⟨_, hi, _, hj, γ, by simpa only [hsEq] using hγ, t, ht, ?_⟩
    refine lt_of_lt_of_le ?_ (modulus_height_le_of_line hs (hslope i j) (hcenter i) (hcenter j)
      hcut)
    rw [lt_div_iff₀ (by norm_num)]
    have hh := mul_le_mul_of_nonneg_left hW₂ (show 0 ≤ H by linarith)
    dsimp [K] at hbad
    linarith only [hbad, hh, show (B + 2 * H * D') * W = B * W + 2 * (H * (D' * W)) by ring]
  · simpa only [mul_assoc] using hprobH.le

/-- A confined near-minimizer gives a split with normalized error at most `1 / A`. -/
theorem modulus_split_of_not_mem_confineBad (X : Setting.{u} 1) {L A u w v x y N K : ℝ}
    (hL : 0 < L) (hA : 0 < A) {ω : X.Ω}
    (hgood : ω ∉ modulusConfineBad X L A u v N K)
    (hx : |x| ≤ N) (hy : |y| ≤ N) (huw : u ≤ w) (hwv : w ≤ v) :
    ∃ z : ℝ, |z| ≤ K ∧
      prelimReal X L A ω u w (x, z) + prelimReal X L A ω w v (z, y) ≤
        prelimReal X L A ω u v (x, y) + 1 / A := by
  let W := arrW L A
  let a := pt (u * L) (x * W)
  let b := pt (v * L) (y * W)
  have hW : 0 < W := Real.sqrt_pos.2 (mul_pos hL hA)
  have ha : Pt.lon a ≤ w * L := mul_le_mul_of_nonneg_right huw hL.le
  have hb : w * L ≤ Pt.lon b := mul_le_mul_of_nonneg_right hwv hL.le
  obtain ⟨γ, hγ⟩ := Proofs.SlabComparison.exists_oneOptimal X ω a b
  obtain ⟨t, ht, htEq, hcost⟩ := exists_cross_of_isOneOptimal X ω ha hb hγ
  let z := trv (γ.toFun t) / W
  have hz : z * W = trv (γ.toFun t) := div_mul_cancel₀ _ hW.ne'
  have hg : pt (w * L) (z * W) = γ.toFun t := by
    rw [hz, ← htEq, tube_pt_eta]
  have hbound : |trv (γ.toFun t)| ≤ K * W := by
    apply le_of_not_gt
    intro hbad
    exact hgood ⟨x, y, hx, hy, γ, hγ, t, ht, by rw [htEq]; exact ⟨ha, hb⟩, hbad⟩
  refine ⟨z, ?_, ?_⟩
  · dsimp only [z]
    rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
    exact hbound
  · simp only [prelimReal, ← add_div]
    change (X.passTime ω a (pt (w * L) (z * W)) - (w - u) * L +
      (X.passTime ω (pt (w * L) (z * W)) b - (v - w) * L)) / A ≤
      (X.passTime ω a b - (v - u) * L + 1) / A
    rw [hg]
    apply div_le_div_of_nonneg_right _ hA.le
    linarith only [hcost, show (w - u) * L + (v - w) * L = (v - u) * L by ring]

end FPPFluctuations.Arr
