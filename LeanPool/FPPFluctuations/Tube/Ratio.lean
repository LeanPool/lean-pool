/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
public import LeanPool.FPPFluctuations.Record.Defs
import LeanPool.FPPFluctuations.Cells.Ratio
import LeanPool.FPPFluctuations.Cells.Rect
import LeanPool.FPPFluctuations.Cells.Rect.Point
import LeanPool.FPPFluctuations.Tube.Detour
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Tube.Path
import LeanPool.FPPFluctuations.Tube.Tails
import LeanPool.FPPFluctuations.Tube.Probability
import LeanPool.FPPFluctuations.Tube.Scales
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic

/-! # Confinement at a trial scale for bounded length ratios -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory
open FPPFluctuations.Strip FPPFluctuations.Cells FPPFluctuations.Record
open IsotropicVariance.Paper.Proofs
open scoped ENNReal

namespace FPPFluctuations.Tube

universe u

/-- Lemma `tube` (growth.tex l.234–250) on a fixed interval of length ratios. -/
@[expose]
def tubeEstimateRatio (m M : ℝ) : Prop :=
  ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ ≤ c₂ → ∃ C c₀ ε₀ L₀ : ℝ, 0 < c₀ ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, c₁ * L ≤ s → s ≤ c₂ * L → ∀ t₀ y₀ y₁ H : ℝ, |y₁ - y₀| ≤ s → 1 ≤ H →
      X.P {ω | ∃ v ∈ vseg t₀ y₀ (trialW L A s), ∃ w ∈ vseg (t₀ + s) y₁ (trialW L A s),
        ∃ γ : RectifiableCurve (Pt 1), IsOneOptimal (X.ρ ω) Set.univ v w γ ∧
          ∃ t ∈ Set.Icc (0 : ℝ) 1, H * trialW L A s <
            Metric.infDist (γ.toFun t) (line[ℝ, pt t₀ y₀, pt (t₀ + s) y₁] : Set (Pt 1))} ≤
      ENNReal.ofReal (C * Real.exp (-c₀ * H ^ 2))

private theorem ratio_tube_row_curvature {s W Q D y H : ℝ} (hs : 0 < s) (hW : 0 < W)
    (hD : 0 < D) (hQ : W ^ 2 = s * Q) (hH : 1 ≤ H) {j : ℤ}
    (hy : H * W < |y|) (hj : |y - (j : ℝ) * W| ≤ W / 2) :
    Q * ((H ^ 2 + (j : ℝ) ^ 2 - 1) / (8 * D)) ≤ y ^ 2 / (2 * (D * s)) := by
  have hh := pow_le_pow_left₀ (show 0 ≤ H * W by positivity) hy.le 2
  rw [sq_abs, mul_pow] at hh
  have he := pow_le_pow_left₀ (abs_nonneg _) hj 2
  rw [sq_abs] at he
  have hj' : ((j : ℝ) * W) ^ 2 ≤ 2 * y ^ 2 + W ^ 2 / 2 := by
    nlinarith only [he, sq_nonneg (2 * y - (j : ℝ) * W)]
  rw [mul_pow] at hj'
  have ht : (H ^ 2 + (j : ℝ) ^ 2 - 1) * W ^ 2 ≤ 4 * y ^ 2 := by
    nlinarith only [hh, hj', sq_nonneg W, sq_nonneg y]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have heq : Q * (H ^ 2 + (j : ℝ) ^ 2 - 1) * (2 * (D * s)) =
      (2 * D) * ((H ^ 2 + (j : ℝ) ^ 2 - 1) * W ^ 2) := by rw [hQ]; ring
  rw [heq]
  calc
    _ ≤ (2 * D) * (4 * y ^ 2) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

private theorem ratio_tube_error_budget {D H J : ℝ} (hD : 1 ≤ D) :
    4 + 3 * (1 / (100 * D) * H ^ 2) +
      2 * (1 / (100 * D) * (H ^ 2 + J ^ 2) - 5) <
      (H ^ 2 + J ^ 2 - 1) / (8 * D) := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 800 * D by positivity)
  field_simp [hD₀.ne']
  nlinarith only [hD, sq_nonneg H, sq_nonneg J]

private theorem ratio_tube_excludes_detour (X : Setting.{u} 1) {m M s W Q R t₀ y₀ y₁ H : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hs₁ : 1 ≤ s) (hW : 0 < W) (hWs : W ≤ s / 4096) (hWQ : W ^ 2 = s * Q)
    (hQ : 1 ≤ Q) (hR : 2 ≤ R) (hR' : 1 + (3 * M + 1) / m ≤ R)
    (hy : |y₁ - y₀| ≤ s) (hH : 1 ≤ H)
    (g : Pt 1 ≃ᵃⁱ[ℝ] Pt 1)
    (hg₀ : g (pt 0 0) = pt t₀ y₀)
    (hg₁ : g (pt (dist (pt t₀ y₀) (pt (t₀ + s) y₁)) 0) = pt (t₀ + s) y₁)
    (ω : X.Ω) {v w : Pt 1} {γ : RectifiableCurve (Pt 1)} {t : ℝ}
    (hv₀ : v ∈ vseg t₀ y₀ W) (hw₀ : w ∈ vseg (t₀ + s) y₁ W)
    (hγ : IsOneOptimal (X.ρ ω) Set.univ v w γ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hbad : H * W < infDist (γ.toFun t) (line[ℝ, pt t₀ y₀, pt (t₀ + s) y₁] : Set (Pt 1))) :
    let p := pt t₀ y₀
    let q := pt (t₀ + s) y₁
    let r := dist p q
    let D := 8 * R + 8
    let δ := 1 / (100 * D)
    let K := 1024 * (R + 1)
    let axis := fun b : Bool => if b then r + 2 * R * s else -(2 * R * s)
    let endPt := fun b => g (pt (axis b) 0)
    let center := fun b : Bool => if b then q else p
    let I := fun b => vseg (Pt.lon (center b)) (trv (center b)) W
    let box := fun i j : ℤ => g '' tubeRect (i * tubeMesh s j) (j * W) (tubeMesh s j / 2) (W / 2)
    let Good := fun i j : ℤ =>
      |(i : ℝ) * tubeMesh s j| ≤ (R + 1) * s ∧ |(j : ℝ) * W| ≤ (R + 1) * s
    let ec := cellDev X (I false) (I true) ω
    let ee := fun b => cellDev X {endPt b} (I b) ω
    let er := fun i j b => cellDev X {endPt b} (box i j) ω
    (∀ x ∈ I false, ∀ y ∈ I true, dist x y ≤ 3 * s) →
    (∀ b, ∀ z ∈ I b, dist z (center b) ≤ W / 2) →
    (∀ b, ∀ z ∈ I b, dist (endPt b) z ≤ D * s) →
    (∀ i j b, Good i j → ∀ z ∈ box i j, dist (endPt b) z ≤ D * s) →
    ec < Q * (δ * H ^ 2) →
    (∀ b, ee b < Q * (δ * H ^ 2)) →
    (∀ i j b, Good i j → |(i : ℝ)| ≤ K * (|(j : ℝ)| + 1) →
      er i j b < Q * (δ * (H ^ 2 + (j : ℝ) ^ 2) - 5)) → False := by
  intro p q r D δ K axis endPt center I box Good ec ee er hcp hend hep hRow hc he hLower
  have hI₀ : I false = vseg t₀ y₀ W := by simp [I, center, p]
  have hI₁ : I true = vseg (t₀ + s) y₁ W := by simp [I, center, q]
  have hv : v ∈ I false := hI₀.symm ▸ hv₀
  have hw : w ∈ I true := hI₁.symm ▸ hw₀
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hWsmall : W ≤ s / 2 := by linarith only [hWs, hs]
  have hρM (ω : X.Ω) (p : Pt 1) := (hρ ω p).2
  obtain ⟨hrs, _⟩ := tube_center_dist_bounds (t₀ := t₀) hs.le hy
  let z := g.symm (γ.toFun t)
  have hz : g z = γ.toFun t := g.apply_symm_apply _
  have hzdist : dist z (pt 0 0) ≤ R * s := by
    rw [← g.dist_map, hz, hg₀]
    exact tube_curve_ball X hm hM hρ hs₁ (by linarith only [hWs, hs]) hy hR'
      (hI₀ ▸ hv) (hI₁ ▸ hw) hγ ht
  have hzlon : |Pt.lon z| ≤ R * s := by
    have h := (tube_dist_bounds z (pt 0 0)).1.trans hzdist
    simpa only [tube_lon_pt, sub_zero] using h
  have hztrv : |trv z| ≤ R * s := by
    have h := (tube_dist_bounds z (pt 0 0)).2.1.trans hzdist
    simpa only [tube_trv_pt, sub_zero] using h
  have hHeight : H * W < |trv z| := by
    rw [← hz, ← hg₀, ← hg₁] at hbad
    exact hbad.trans_le (tube_infDist_line_le g (hs.trans_le hrs) z)
  obtain ⟨i, j, hzbox, hix, hjy⟩ := tube_cover hs hW (by linarith only [hWs, hs]) hzlon hztrv
  have hij : Good i j := ⟨hix, hjy⟩
  have hindex : |(i : ℝ)| ≤ K * (|(j : ℝ)| + 1) := tube_grid_index_bound hs hix
  have hzJ : γ.toFun t ∈ box i j := ⟨z, hzbox, hz⟩
  have hl (b : Bool) := hLower i j b hij hindex
  have hcv := tube_abs_passTime_sub_dist_le_cellDev X hM hρM ω
    hcp hv hw
  have hev (b : Bool) {x : Pt 1} (hx : x ∈ I b) :
      |X.passTime ω (endPt b) x - dist (endPt b) x| ≤ ee b :=
    tube_abs_passTime_sub_dist_le_cellDev X hM hρM ω
      (fun _ ha _ hz => (mem_singleton_iff.mp ha).symm ▸ hep b _ hz) rfl hx
  have hrv (b : Bool) :
      |X.passTime ω (endPt b) (γ.toFun t) - dist (endPt b) (γ.toFun t)| ≤ er i j b :=
    tube_abs_passTime_sub_dist_le_cellDev X hM hρM ω
      (fun a ha z' hz' => by
        rw [mem_singleton_iff.mp ha]
        exact hRow i j b hij z' hz') rfl hzJ
  have hv' : dist (g.symm v) (pt 0 0) ≤ W / 2 := by
    rw [← g.dist_map, g.apply_symm_apply, hg₀]
    exact hend false _ hv
  have hw' : dist (g.symm w) (pt r 0) ≤ W / 2 := by
    rw [← g.dist_map, g.apply_symm_apply, hg₁]
    exact hend true _ hw
  have haa : axis false ≤ -s := by
    change -(2 * R * s) ≤ -s
    nlinarith only [mul_le_mul_of_nonneg_right hR hs.le, hs]
  have hbb : r + s ≤ axis true := by
    change r + s ≤ r + 2 * R * s
    nlinarith only [mul_le_mul_of_nonneg_right hR hs.le, hs]
  have hExt := tube_extended_euclidean hs hW.le hWsmall hWQ hrs haa hbb hv' hw'
  rw [← g.dist_map (pt (axis false) 0), ← g.dist_map (g.symm v) (g.symm w),
    ← g.dist_map (g.symm w) (pt (axis true) 0)] at hExt
  simp only [g.apply_symm_apply] at hExt
  have haZ : axis false < Pt.lon z := by
    change -(2 * R * s) < Pt.lon z
    nlinarith only [(abs_le.mp hzlon).1, mul_le_mul_of_nonneg_right hR hs.le, hs]
  have hdZ : dist (pt (axis false) 0) z ≤ D * s := by
    rw [← g.dist_map, hz]
    exact hRow i j false hij _ hzJ
  have hDet := tube_detour_lower (b := axis true) haZ hdZ
  rw [← g.dist_map (pt (axis false) 0), ← g.dist_map z, hz] at hDet
  have hCurv := ratio_tube_row_curvature hs hW hD₀ hWQ hH hHeight hzbox.2
  have hCut := tube_cut_cost X hρM ω hγ ht (endPt false) (endPt true)
  rw [Profiles.passTime_comm (X := X) ω _ (endPt true),
    Profiles.passTime_comm (X := X) ω w (endPt true)] at hCut
  have hBudget := mul_lt_mul_of_pos_left (ratio_tube_error_budget (H := H) (J := (j : ℝ)) hD) hQ₀
  change |X.passTime ω v w - dist v w| ≤ ec at hcv
  change dist (endPt false) v + dist v w + dist w (endPt true) ≤
    axis true - axis false + 3 * Q at hExt
  rw [dist_comm w (endPt true)] at hExt
  change axis true - axis false + trv z ^ 2 / (2 * (D * s)) ≤
    dist (endPt false) (γ.toFun t) + dist (γ.toFun t) (endPt true) at hDet
  rw [dist_comm (γ.toFun t) (endPt true)] at hDet
  nlinarith only [hCut, hExt, hDet, hCurv, hBudget, hc, he false, he true, hl false, hl true,
    (abs_le.mp (hev false hv)).2, (abs_le.mp (hev true hw)).2, (abs_le.mp hcv).2,
    (abs_le.mp (hrv false)).1, (abs_le.mp (hrv true)).1, hQ]

private theorem ratio_tube_trial_width {L A s U c₁ c₂ W : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hs : 0 ≤ s) (hU : 1 ≤ U)
    (hA₁ : A ≤ c₁ / 4096 ^ 2 / U * L) (hcs : c₁ * L ≤ s)
    (hsL : s ≤ c₂ * L) (hW : 0 ≤ W) (hWQ : W ^ 2 = s * trialQ L A s)
    (hc₂ : c₂ ≤ U) : W ≤ s / 4096 := by
  have hU₀ := zero_lt_one.trans_le hU
  have hQ : trialQ L A s ≤ s / 4096 ^ 2 := calc
    _ ≤ U * A :=
      ratio_trialQ_le_mul hL hA hs hU (hsL.trans (mul_le_mul_of_nonneg_right hc₂ hL.le))
    _ ≤ U * (c₁ / 4096 ^ 2 / U * L) := mul_le_mul_of_nonneg_left hA₁ hU₀.le
    _ = (c₁ * L) / 4096 ^ 2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hcs (by norm_num)
  apply (sq_le_sq₀ hW (by positivity)).mp
  rw [hWQ]
  exact (mul_le_mul_of_nonneg_left hQ hs).trans_eq (by ring)

/-- TUBE-1c. The extended chords have upper length ratio at most `D * c₂`,
where `D` is the geometric bound on their lengths in units of `s`. -/
theorem tube_of_trialScale_ratio (m M : ℝ) : tubeEstimateRatio.{u} m M := by
  intro c₁ c₂ hc₁ hc₁₂
  by_cases hm : 0 < m
  swap
  · exact ⟨1, 1, 1, 1, one_pos, one_pos, fun _ _ h => (hm h).elim⟩
  let R := 2 + (3 * max M 0 + 1) / m
  let D := 8 * R + 8
  let δ := 1 / (100 * D)
  have hR : 2 ≤ R := by
    have h : 0 ≤ (3 * max M 0 + 1) / m := by positivity
    dsimp [R]
    linarith
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨Cc, εc, Lc, hεc_pos, hCell⟩ :=
    lintegral_exp_cellDev_of_trialScale_ratio.{u} m M 1 1 c₁ c₂ one_pos one_pos hc₁ hc₁₂
  obtain ⟨lam, Cr, εr, Lr, hlam, hεr_pos, hRect⟩ :=
    lintegral_exp_rectDev_of_trialScale.{u} m M 1 c₁ (D * c₂) one_pos hc₁
      (hc₁₂.trans (le_mul_of_one_le_left hc₂.le hD))
  let k := min 1 (lam / D)
  let C' := max 1 (max Cc Cr)
  have hk : 0 < k := lt_min one_pos (div_pos hlam hD₀)
  have hkD : k * D ≤ lam := (le_div_iff₀ hD₀).mp (min_le_right _ _)
  have hC' : 1 ≤ C' := le_max_left _ _
  let K := 1024 * (R + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  let C := tubeCoverConstant C' k δ K
  let U := max 1 c₂
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  let εw := c₁ / 4096 ^ 2 / U
  have hεw : 0 < εw := by dsimp only [εw]; positivity
  refine ⟨C, k * δ, min εw (min εc εr), max (1 / c₁) (max Lc Lr),
    mul_pos hk hδ, lt_min hεw (lt_min hεc_pos hεr_pos), ?_⟩
  intro X hX _ hρ L A hL hT hA s hcs hsL t₀ y₀ y₁ H hy hH
  have hA₁ : A ≤ εw * L :=
    hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans hT.1))
  have hLc : Lc ≤ L := (le_max_left Lc Lr).trans ((le_max_right _ _).trans hL)
  have hLr : Lr ≤ L := (le_max_right Lc Lr).trans ((le_max_right _ _).trans hL)
  have hεc : A ≤ εc * L := hA.trans <|
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (zero_le_one.trans hT.1)
  have hεr : A ≤ εr * L := hA.trans <|
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (zero_le_one.trans
    hT.1)
  have hs₁ : 1 ≤ s := ((div_le_iff₀ hc₁).mp ((le_max_left _ _).trans hL)).trans
    (by simpa only [mul_comm L c₁] using hcs)
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hL₀ : 0 < L := zero_lt_one.trans_le hT.1
  have hA₀ : 0 ≤ A := (Real.rpow_nonneg hL₀.le _).trans hT.2.1
  let Q := trialQ L A s
  let W := trialW L A s
  have hQ : 1 ≤ Q := rect_trialQ_one_le hT hs₁
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hW : 0 < W := Real.sqrt_pos.2 (mul_pos hs hQ₀)
  have hWQ : W ^ 2 = s * Q := Real.sq_sqrt (mul_nonneg hs.le hQ₀.le)
  have hWs : W ≤ s / 4096 :=
    ratio_tube_trial_width hL₀ hA₀ hs.le hU hA₁ hcs hsL hW.le hWQ (le_max_right ..)
  have hM : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure X.P
    exact hm.le.trans ((hρ ω 0).1.trans (hρ ω 0).2)
  have hρM (ω : X.Ω) (p : Pt 1) := (hρ ω p).2
  have hR' : 1 + (3 * M + 1) / m ≤ R := by
    dsimp [R]
    rw [max_eq_left hM]
    linarith
  let p := pt t₀ y₀
  let q := pt (t₀ + s) y₁
  let r := dist p q
  obtain ⟨hrs, hr⟩ := tube_center_dist_bounds (t₀ := t₀) hs.le hy
  obtain ⟨g, hg₀, hg₁⟩ := tube_exists_chord_frame p q
  let axis (b : Bool) : ℝ := if b then r + 2 * R * s else -(2 * R * s)
  let endPt (b : Bool) : Pt 1 := g (pt (axis b) 0)
  let center (b : Bool) : Pt 1 := if b then q else p
  let I (b : Bool) := vseg (Pt.lon (center b)) (trv (center b)) W
  let box (i j : ℤ) := g '' tubeRect (i * tubeMesh s j) (j * W) (tubeMesh s j / 2) (W / 2)
  let Good (i j : ℤ) : Prop :=
    |(i : ℝ) * tubeMesh s j| ≤ (R + 1) * s ∧ |(j : ℝ) * W| ≤ (R + 1) * s
  let ec (ω : X.Ω) := cellDev X (I false) (I true) ω
  let ee (b : Bool) (ω : X.Ω) := cellDev X {endPt b} (I b) ω
  let er (i j : ℤ) (b : Bool) (ω : X.Ω) := cellDev X {endPt b} (box i j) ω
  have hI₀ : I false = vseg t₀ y₀ W := by simp [I, center, p]
  have hI₁ : I true = vseg (t₀ + s) y₁ W := by simp [I, center, q]
  have hcp {v w : Pt 1} (hv : v ∈ I false) (hw : w ∈ I true) :
      dist v w ≤ 3 * s := by
    rw [hI₀] at hv
    rw [hI₁] at hw
    have hh := dist_triangle4 v p q w
    rw [dist_comm q w] at hh
    exact hh.trans (by linarith only [tube_cell_center_dist hv, tube_cell_center_dist hw,
      hr, hWs, hs])
  have hept := tube_extended_end_dist g hg₀ hg₁ (show 0 ≤ 2 * R * s by positivity)
  have hend (b : Bool) {z : Pt 1} (hz : z ∈ I b) : dist z (center b) ≤ W / 2 := by
    simpa only [tube_pt_eta] using tube_cell_center_dist hz
  have hep (b : Bool) {z : Pt 1} (hz : z ∈ I b) :=
    tube_end_cell_dist hs hR (by linarith only [hWs, hs]) (hept b) (hend b hz)
  have hrow (i j : ℤ) (b : Bool) (hij : Good i j) :=
    tube_row_connector (r := r) (i := i) (j := j) g hs hW.le hWs hR hrs hr
      (a := axis b) (by cases b <;> simp [axis]) hij.1 hij.2
  have rectangle_tail (a c : Pt 1) (J : Set (Pt 1)) (h₁ : s ≤ dist a c)
      (h₂ : dist a c ≤ D * s) (hJ : IsRectBox J c)
      (hdiam : ∀ z ∈ J, ∀ z' ∈ J, dist z z' ≤ dist a c / 128)
      (hline : ∀ z ∈ J, infDist z (line[ℝ, a, c] : Set (Pt 1)) ≤ W)
      (hpair : ∀ z ∈ J, dist a z ≤ D * s) (t : ℝ) :
      X.P {ω | t ≤ cellDev X {a} J ω / Q} ≤ ENNReal.ofReal (C' * Real.exp (-k * t)) := by
    obtain ⟨hql, hqu, hwu⟩ := tube_trial_scale_compare hL₀ hA₀ hs.le h₁ h₂ hD
    have hmeas := tube_aemeasurable_cellDev X hM hρM (I := {a}) (J := J)
      (fun z hz w hw => (mem_singleton_iff.mp hz).symm ▸ hpair w hw)
    have hcomp : k * trialQ L A (dist a c) ≤ lam * Q := by
      calc
        _ ≤ k * (D * Q) := mul_le_mul_of_nonneg_left hqu hk.le
        _ = (k * D) * Q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hkD hQ₀.le
    refine tube_normalized_tail hmeas hQ₀ (hQ₀.trans_le hql) hlam hk hcomp
      ((le_max_right _ _).trans (le_max_right _ _)) hC' ?_ t
    refine hRect X hX hm hρ L A hLr hT hεr (dist a c) (hcs.trans h₁)
      (h₂.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsL hD₀.le)) a c {a} J
      rfl
      (tube_singleton_isRectBox a) hJ ?_ hdiam ?_ ?_
    · intro z hz z' hz'
      simp only [mem_singleton_iff.mp hz, mem_singleton_iff.mp hz', dist_self]
      positivity
    · intro z hz
      rw [mem_singleton_iff.mp hz]
      simpa only [one_mul, dist_self] using
        (tube_infDist_first_le (a := a) (p := c) (z := a)).trans
          (show dist a a ≤ trialW L A (dist a c) by rw [dist_self]; exact hW.le.trans hwu)
    · intro z hz
      simpa only [one_mul] using (hline z hz).trans hwu
  have heTail (b : Bool) (t : ℝ) :
      X.P {ω | t ≤ ee b ω / Q} ≤ ENNReal.ofReal (C' * Real.exp (-k * t)) := by
    have hd : s ≤ dist (endPt b) (center b) := by
      rw [hept]
      nlinarith only [mul_le_mul_of_nonneg_right hR hs.le, hs]
    refine rectangle_tail _ _ _ hd ?_ (tube_vseg_isRectBox _ hW.le) ?_
      (fun z hz => tube_infDist_center_le.trans ((hend b hz).trans (by linarith only [hW])))
      (fun z hz => hep b hz) t
    · rw [hept]
      dsimp [D]
      nlinarith only [mul_le_mul_of_nonneg_right hR hs.le, hs]
    · intro z hz z' hz'
      exact (tube_vseg_diameter hz hz').trans (by linarith only [hWs, hd, hs])
  have hcTail (t : ℝ) : X.P {ω | t ≤ ec ω / Q} ≤ ENNReal.ofReal (C' * Real.exp (-k * t)) := by
    refine tube_normalized_tail (tube_aemeasurable_cellDev X hM hρM (fun _ hv _ hw => hcp hv hw))
      hQ₀ hQ₀ one_pos hk ?_ ((le_max_left _ _).trans (le_max_right _ _)) hC' ?_ t
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hQ₀.le
    · simpa only [ec, hI₀, hI₁, one_mul] using
        hCell X hX hm hρ L A hLc hT hεc s hcs hsL t₀ y₀ y₁ W W le_rfl le_rfl (by simpa using hy)
  let Upper (a : Fin 3) : Set X.Ω := {ω |
    δ * H ^ 2 ≤ (if a = 0 then ec ω else ee (decide (a = 2)) ω) / Q}
  let Lower (i j : ℤ) (b : Bool) : Set X.Ω := {ω |
    Good i j ∧ δ * (H ^ 2 + (j : ℝ) ^ 2) - 5 ≤ er i j b ω / Q}
  have hUpper (a : Fin 3) : X.P (Upper a) ≤ ENNReal.ofReal (C' * Real.exp (-(k * δ) * H ^ 2)) := by
    rw [show -(k * δ) * H ^ 2 = -k * (δ * H ^ 2) by ring]
    fin_cases a
    · simpa [Upper] using hcTail (δ * H ^ 2)
    · simpa [Upper] using heTail false (δ * H ^ 2)
    · simpa [Upper] using heTail true (δ * H ^ 2)
  have hLower (i j : ℤ) (b : Bool) : X.P (Lower i j b) ≤
      ENNReal.ofReal (C' * Real.exp (-k * (δ * (H ^ 2 + (j : ℝ) ^ 2) - 5))) := by
    by_cases hij : Good i j
    · obtain ⟨h₁, h₂, hJ, hdiam, hline, hpair⟩ := hrow i j b hij
      simpa only [Lower, er, hij, true_and] using rectangle_tail _ _ _ h₁ h₂ hJ hdiam hline hpair _
    · simp [Lower, hij]
  refine le_trans (measure_mono (t := (⋃ a, Upper a) ∪ ⋃ (i : ℤ) (j : ℤ) (b : Bool)
    (_ : |(i : ℝ)| ≤ K * (|(j : ℝ)| + 1)), Lower i j b) ?_) ?_
  · rintro ω ⟨v, hv, w, hw, γ, hγ, t, ht, hbad⟩
    rw [← hI₀] at hv
    rw [← hI₁] at hw
    by_contra hn
    have hnu (a : Fin 3) : ω ∉ Upper a :=
      fun ha => hn (Or.inl (mem_iUnion_of_mem a ha))
    have hc : ec ω < Q * (δ * H ^ 2) := by
      have hh : ec ω / Q < δ * H ^ 2 :=
        lt_of_not_ge fun h => hnu 0 (by simpa [Upper] using h)
      simpa only [mul_comm] using (div_lt_iff₀ hQ₀).mp hh
    have he (b : Bool) : ee b ω < Q * (δ * H ^ 2) := by
      have hh : ee b ω / Q < δ * H ^ 2 := by
        cases b
        · exact lt_of_not_ge fun h => hnu 1 (by simpa [Upper] using h)
        · exact lt_of_not_ge fun h => hnu 2 (by simpa [Upper] using h)
      simpa only [mul_comm] using (div_lt_iff₀ hQ₀).mp hh
    exact ratio_tube_excludes_detour X hm hM hρ hs₁ hW hWs hWQ hQ hR hR' hy hH g hg₀ hg₁
      ω (hI₀ ▸ hv) (hI₁ ▸ hw) hγ ht hbad
      (fun _ hx _ hy => hcp hx hy) (fun b _ hz => hend b hz) (fun b _ hz => hep b hz)
      (fun i j b hij => (hrow i j b hij).2.2.2.2.2) hc he
      (fun i j b hij hindex => by
        have hnl : ω ∉ Lower i j b := fun hb =>
          hn (Or.inr (mem_iUnion_of_mem i (mem_iUnion_of_mem j (mem_iUnion_of_mem b
            (mem_iUnion_of_mem hindex hb)))))
        have hh : er i j b ω / Q < δ * (H ^ 2 + (j : ℝ) ^ 2) - 5 :=
          lt_of_not_ge (fun h => hnl ⟨hij, h⟩)
        change er i j b ω < Q * (δ * (H ^ 2 + (j : ℝ) ^ 2) - 5)
        exact ((div_lt_iff₀ hQ₀).mp hh).trans_eq (mul_comm _ _))
  · exact tube_measure_cover X.P (zero_le_one.trans hC') hk hδ hK H Upper Lower hUpper hLower

end FPPFluctuations.Tube
