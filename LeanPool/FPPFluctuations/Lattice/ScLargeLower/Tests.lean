/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Extension
import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Estimates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Marginal shortfall bounds for full pieces, short final pieces and the reserved remainder. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

/-- Admissible endpoint displacements of the pieces from SC-LARGE-CUT. -/
@[expose] def scLargeLowerStepOK (n t w δ : ℝ) (cap : Bool) (u v : Vertex 1) : Prop :=
  let d := max |scCoordR n (v - u)| |scCoordY t w (v - u)|
  d ≤ δ + δ / 10 ∧ (cap = true → δ ≤ d)

/-- Deterministic part of the reduced-cost bound, evaluated at the actual endpoints. -/
@[expose] noncomputable def scLargeLowerStepBase (n δ loss : ℝ) (cap : Bool) (u v : Vertex 1) : ℝ
  :=
  if cap then δ / 10 - 12 * scCoordR n (v - u) else -loss

/-- Threshold for a strict cheap witness. Ineligible pairs have zero threshold. -/
@[expose] noncomputable def scLargeLowerStepThreshold (μ : PtNorm 1)
    (n t w Q b δ loss : ℝ) (cap : Bool) (s : ℝ) (u v : Vertex 1) : ℝ := by
  classical
  exact if scLargeLowerStepOK n t w δ cap u v then
    scLinear μ t b (v - u) + Q * (scLargeLowerStepBase n δ loss cap u v - s) else 0

/-- The extension estimate's threshold written in terms of the extended chord. -/
@[expose] noncomputable def scLargeLowerExtentLevel (μ : PtNorm 1) (n t w Q ρ C θ a R Y x v : ℝ)
    (cap : Bool) : ℝ :=
  (if cap then R * reducedSlopeCost μ t (w / n) (Y / R) else 0) -
    C * θ * a - C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ R Y) - C / Q

private theorem scLargeLower_extended_slope {n t w ε R Y H : ℝ} (hn : 0 < n)
    (hw : 0 ≤ w) (hε : 0 ≤ ε) (hw' : w ≤ ε * n) (ht : |t| ≤ 2) (hR : 0 < R)
    (hY : |Y| ≤ H * R) (hH : ε * H ≤ 1 / 2) :
    |t + w / n * (Y / R)| ≤ 5 / 2 := by
  have hw'' := (div_le_iff₀ hn).2 hw'
  have hy : |Y| / R ≤ H := (div_le_iff₀ hR).2 hY
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_div Y R, abs_of_pos hR, abs_of_nonneg (div_nonneg hw hn.le)]
  linarith only [ht, (mul_le_mul hw'' hy (div_nonneg (abs_nonneg _) hR.le) hε).trans hH]

/-- Short witness events inherit the extension bound, with nonnegativity in the backward case. -/
theorem scLargeLower_short_measure (μ : PtNorm 1) {P : Measure (Config 1)} {B : ℤ}
    (i j : ScLargeLowerCell B) {n t w Q b δ h loss C θ ρ x v s g L ε : ℝ} (cap : Bool)
    (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q) (hd : 0 < secondDiff μ t (w / n)) (hδ : 0 < δ) (hδ' : 2
      * δ ≤ 1)
    (hh : h = θ * (δ / 20)) (hh₀ : 0 ≤ h) (hh' : h ≤ δ / 200)
    (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hQ' : Q ≤ L * w) (hL : 0 ≤ L) (hb : |b| ≤ L) (hg : 0 < g) (htg : g ≤ slopeCost μ t)
    (ht : |t| ≤ 2) (hε : 0 ≤ ε) (hw' : w ≤ ε * n) (hε' : ε * 80 ≤ 1 / 2)
    (hneg : ε * (L * (2 * δ + 14 * δ)) ≤ (δ / 40) * g)
    (hround : C / Q ≤ h) (hloss : (C + 1) * h ≤ loss)
    (hcaploss : (C + 1) * h ≤ δ / 20)
    (herr : 5 * C * δ ^ ρ * max (v / x) ((v / x) ^ 2) ≤ s)
    (hs : 0 ≤ s) :
    let a := δ / 20
    let r := (scLargeLowerCellCenter h j).1 - (scLargeLowerCellCenter h i).1
    let Y := (scLargeLowerCellCenter h j).2 - (scLargeLowerCellCenter h i).2
    let R := r + 2 * a
    (a / 2 ≤ R → |t + w / n * (Y / R)| ≤ 5 / 2 →
      P (scLargeLowerBadPair μ t b Q
        (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)
        (fun _ _ => scLargeLowerExtentLevel μ n t w Q ρ C θ a R Y x v cap)) ≤
      ENNReal.ofReal (C * Real.exp (-v))) →
    P (witnessEvent (scStepWitness (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)
      (scLargeLowerStepThreshold μ n t w Q b δ loss cap s))) ≤ ENNReal.ofReal (C * Real.exp (-v))
        := by
  classical
  intro a r Y R hext
  let S := scLargeLowerCell n t w h i
  let T := scLargeLowerCell n t w h j
  let β := scLargeLowerStepThreshold μ n t w Q b δ loss cap s
  refine (measure_mono (sc_witnessEvent_step_subset S T β)).trans ?_
  let E := {ω | ∃ u ∈ S, ∃ z ∈ T, (passageTime ω u z : ℝ) < β u z}
  change P E ≤ _
  have hpair {ω : Config 1} (hω : ω ∈ E) :
      ∃ u ∈ S, ∃ z ∈ T, scLargeLowerStepOK n t w δ cap u z ∧
        ((passageTime ω u z : ℝ) - scLinear μ t b (z - u)) / Q <
          scLargeLowerStepBase n δ loss cap u z - s := by
    obtain ⟨u, hu, z, hz, hc⟩ := hω
    have hc₀ : 0 ≤ (passageTime ω u z : ℝ) := NNReal.coe_nonneg _
    by_cases hok : scLargeLowerStepOK n t w δ cap u z
    · simp only [β, scLargeLowerStepThreshold, ite_eq_left hok] at hc
      exact ⟨u, hu, z, hz, hok, (div_lt_iff₀ hQ).2 (by linarith only [hc,
        show (scLargeLowerStepBase n δ loss cap u z - s) * Q =
          Q * (scLargeLowerStepBase n δ loss cap u z - s) from mul_comm _ _])⟩
    · simp only [β, scLargeLowerStepThreshold, ite_eq_right hok] at hc
      exact (hc.not_ge hc₀).elim
  have hbase_ge : 0 ≤ loss := (mul_nonneg (by positivity) hh₀).trans hloss
  have hRdef : R = r + δ / 10 := by dsimp [R, a]; ring
  by_cases hnR : r < -a
  · have hEmpty : E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      obtain ⟨u, hu, z, hz, hok, hc⟩ := hpair hω
      obtain ⟨her, _⟩ := scLargeLower_center_error hu hz
      have hRneg : scCoordR n (z - u) ≤ -(δ / 40) := by
        dsimp only [a] at hnR
        linarith only [(abs_le.mp her).2, hnR, hh', hδ]
      have hYle : |scCoordY t w (z - u)| ≤ 2 * δ :=
        ((le_max_right _ _).trans hok.1).trans (by linarith only [hδ])
      have hlin := scLargeLower_negative_linear μ hn hw hQ hg (by positivity : 0 ≤ δ / 40)
        (by positivity : 0 ≤ 2 * δ) (by positivity : 0 ≤ 14 * δ) hL htg hb hw' hQ' hneg hRneg hYle
      have hD : scLargeLowerStepBase n δ loss cap u z ≤ 14 * δ := by
        have hRle := (le_max_left _ _).trans hok.1
        cases cap
        · change -loss ≤ _
          linarith only [hbase_ge, hδ]
        · change δ / 10 - 12 * scCoordR n (z - u) ≤ _
          linarith only [(abs_le.mp hRle).1, hδ]
      have hc' := (div_lt_iff₀ hQ).mp hc
      have hm := mul_le_mul_of_nonneg_right hD hQ.le
      have hs' := mul_nonneg hs hQ.le
      linarith only [hc', hlin, hm, hs', NNReal.coe_nonneg (passageTime ω u z),
        show (14 * δ) * Q = Q * (14 * δ) from mul_comm _ _]
    rw [hEmpty, measure_empty]
    exact zero_le
  · by_cases hE : E.Nonempty
    · obtain ⟨ω, hω⟩ := hE
      obtain ⟨u, hu, z, hz, hok, _⟩ := hpair hω
      obtain ⟨her, hey⟩ := scLargeLower_center_error hu hz
      have hRlo : a ≤ R := by dsimp only [R]; linarith only [le_of_not_gt hnR]
      have ha : 0 < a := by dsimp [a]; positivity
      have hRpos := ha.trans_le hRlo
      have hRhi : R ≤ 2 * δ := by
        have hm := (le_max_left _ _).trans hok.1
        rw [hRdef]
        linarith only [(abs_le.mp her).1, (abs_le.mp hm).2, hh', hδ]
      have hYhi : |Y| ≤ 2 * δ := by
        have hm := (le_max_right _ _).trans hok.1
        obtain ⟨h₁, h₂⟩ := abs_le.mp hey
        obtain ⟨h₃, h₄⟩ := abs_le.mp hm
        exact abs_le.mpr ⟨by linarith only [h₁, h₂, h₃, h₄, hh', hδ],
          by linarith only [h₁, h₂, h₃, h₄, hh', hδ]⟩
      have hYR : |Y| ≤ 80 * R := by dsimp only [a] at hRlo; linarith only [hYhi, hRlo, hδ]
      have hτ := scLargeLower_extended_slope hn hw.le hε hw' ht hRpos hYR hε'
      have hweight := scLargeLower_short_weight hρ hρ' hδ hδ' hRpos hRhi hYhi
      have herror : C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ R Y) ≤ s := by
        have hh' := mul_le_mul_of_nonneg_left hweight
          (show 0 ≤ C * max (v / x) ((v / x) ^ 2) from
            mul_nonneg hC.le ((sq_nonneg _).trans (le_max_right _ _)))
        exact hh'.trans (by convert herr using 1; ring)
      refine (measure_mono ?_).trans (hext (by linarith only [hRlo, ha]) hτ)
      intro ω hω
      obtain ⟨u, hu, z, hz, hok, hc⟩ := hpair hω
      refine ⟨u, hu, z, hz, hc.trans_le ?_⟩
      obtain ⟨her, hey⟩ := scLargeLower_center_error hu hz
      rw [scLargeLowerExtentLevel]
      have hround' : C * θ * a + C / Q ≤ (C + 1) * h := by
        rw [mul_assoc, ← hh, add_mul, one_mul]
        exact add_le_add_right hround _
      cases cap
      · change -loss - s ≤ 0 - C * θ * a - _ - _
        linarith only [hloss, hround', herror]
      · change δ / 10 - 12 * scCoordR n (z - u) - s ≤
          R * reducedSlopeCost μ t (w / n) (Y / R) - C * θ * a - _ - _
        have hshape := scLargeLower_full_shape μ (div_pos hw hn) hd hδ hh' hRpos hRhi
          (show |scCoordR n (z - u) - (R - δ / 10)| ≤ 2 * h by
            rwa [hRdef, add_sub_cancel_right]) hey hRlo (hok.2 rfl)
        linarith only [hshape, hcaploss, hround', herror]
    · rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty]
      exact zero_le

/-- Cheap remainder pairs in an ordinary cell pair, for longitudinal displacement at least `-1`. -/
@[expose] def scLargeLowerRemainderBad (μ : PtNorm 1) (n t w Q b H D : ℝ)
    (S T : Set (Vertex 1)) : Set (Config 1) :=
  {ω | ∃ u ∈ S, ∃ z ∈ T,
    -1 ≤ scCoordR n (z - u) ∧
    max |scCoordR n (z - u)| |scCoordY t w (z - u)| ≤ H ∧
    ((passageTime ω u z : ℝ) - scLinear μ t b (z - u)) / Q <
      -(scCoordR n (z - u) + 3) - D}

theorem scLargeLower_remainder_measure (μ : PtNorm 1) {P : Measure (Config 1)}
    {B : ℤ} (i j : ScLargeLowerCell B) {n t w Q b h θ ρ C x H ε : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hd : 0 < secondDiff μ t (w / n))
    (hH : 0 ≤ H) (hh : h ≤ 1 / 4) (hx : 1 ≤ x) (hC : 0 < C)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (ht : |t| ≤ 2)
    (hε : 0 ≤ ε) (hw' : w ≤ ε * n) (hε' : ε * (2 * (H + 3)) ≤ 1 / 2)
    (herr : C * θ + C / Q + 2 * h ≤ 1) :
    let S := scLargeLowerCell n t w h i
    let T := scLargeLowerCell n t w h j
    let R := (scLargeLowerCellCenter h j).1 - (scLargeLowerCellCenter h i).1 + 2
    let Y := (scLargeLowerCellCenter h j).2 - (scLargeLowerCellCenter h i).2
    (1 / 2 ≤ R → |t + w / n * (Y / R)| ≤ 5 / 2 →
      P (scLargeLowerBadPair μ t b Q S T
        (fun _ _ => scLargeLowerExtentLevel μ n t w Q ρ C θ 1 R Y x (4 * x) true)) ≤
      ENNReal.ofReal (C * Real.exp (-(4 * x)))) →
    P (scLargeLowerRemainderBad μ n t w Q b H (48 * C * (H + 3) ^ (1 - ρ / 2)) S T) ≤
      ENNReal.ofReal (C * Real.exp (-(4 * x))) := by
  intro S T R Y hext
  let E := scLargeLowerRemainderBad μ n t w Q b H (48 * C * (H + 3) ^ (1 - ρ / 2)) S T
  change P E ≤ _
  by_cases hE : E.Nonempty
  · obtain ⟨ω, u, hu, z, hz, hback, hdisp, _⟩ := hE
    obtain ⟨her, hey⟩ := scLargeLower_center_error hu hz
    have hr := abs_le.mp ((le_max_left _ _).trans hdisp)
    have hy := abs_le.mp ((le_max_right _ _).trans hdisp)
    have hR : 1 / 2 ≤ R := by dsimp only [R]; linarith only [(abs_le.mp her).2, hback, hh]
    have hRu : R ≤ H + 3 := by dsimp only [R]; linarith only [(abs_le.mp her).1, hr.2, hh]
    have hY : |Y| ≤ H + 3 := by
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hey).2, hy.1, hh],
        by linarith only [(abs_le.mp hey).1, hy.2, hh]⟩
    have hYR : |Y| ≤ (2 * (H + 3)) * R := by
      refine hY.trans ?_
      have hm := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2 * (H + 3) by positivity)
      linarith only [hm]
    have hRpos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hR
    have hτ := scLargeLower_extended_slope hn hw.le hε hw' ht hRpos hYR hε'
    have hweight := scLargeLower_long_weight hρ hρ'
      (show 1 ≤ H + 3 by linarith only [hH]) hRpos.le hRu hY
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have herror : C * max (4 * x / x) ((4 * x / x) ^ 2) *
        (1 ^ ρ + scPairWeight ρ R Y) ≤ 48 * C * (H + 3) ^ (1 - ρ / 2) := by
      rw [mul_div_cancel_right₀ _ hx₀.ne']
      norm_num
      have hh' := mul_le_mul_of_nonneg_left hweight (show 0 ≤ C * 16 by positivity)
      simp only [Real.one_rpow] at hh'
      linarith only [hh']
    have hshape := scLargeLower_remainder_shape μ (div_pos hw hn) hd (Y := Y) hRpos.le
    refine (measure_mono ?_).trans (hext hR hτ)
    rintro ω ⟨u, hu, z, hz, _, _, hc⟩
    refine ⟨u, hu, z, hz, hc.trans_le ?_⟩
    have hr₀ := (abs_le.mp (scLargeLower_center_error hu hz).1).1
    change -(scCoordR n (z - u) + 3) - _ ≤
      R * reducedSlopeCost μ t (w / n) (Y / R) - C * θ * 1 - _ - _
    have hr₁ : R ≤ scCoordR n (z - u) + 2 + 2 * h := by dsimp only [R]; linarith only [hr₀]
    linarith only [hr₁, herr, hshape, herror]
  · rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty]
    exact zero_le

/-- The sublinear remainder penalty is eventually smaller than the full-piece gain. -/
theorem scLargeLower_exists_cap {ρ C : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hC : 0 < C) :
    ∃ M : ℕ, 1 ≤ M ∧ 27 + 48 * C * (2 * (M : ℝ) + 5) ^ (1 - ρ / 2) ≤ (M : ℝ) / 10 := by
  let γ := 1 - ρ / 2
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith only [hρ']
  let D := 48 * C * (7 : ℝ) ^ γ
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (half_pos hρ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (20
      * D))
  let M := max M₀ 540
  have hM : 540 ≤ M := le_max_right _ _
  have hM' : (540 : ℝ) ≤ M := by exact_mod_cast hM
  have hM₁ : 1 ≤ (M : ℝ) := by linarith only [hM']
  have hMpos := zero_lt_one.trans_le hM₁
  refine ⟨M, by omega, ?_⟩
  have h := calc
    48 * C * (2 * (M : ℝ) + 5) ^ γ ≤ 48 * C * (7 * (M : ℝ)) ^ γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by linarith only [hM₁]) hγ) (by positivity)
    _ = D * (M : ℝ) ^ γ := by rw [Real.mul_rpow (by norm_num) hMpos.le]; dsimp [D]; ring
  have hmul := mul_le_mul_of_nonneg_right (hM₀ M (le_max_left _ _))
    (Real.rpow_nonneg hMpos.le γ)
  have he : (M : ℝ) ^ (ρ / 2) * (M : ℝ) ^ γ = M := by
    rw [← Real.rpow_add hMpos, show ρ / 2 + γ = 1 by dsimp [γ]; ring, Real.rpow_one]
  simp only [Function.comp_apply] at hmul
  rw [he] at hmul
  linarith only [h, hmul, hM']

/-- Inverting the short-piece error profile at a positive grid threshold. -/
theorem scLargeLower_invert {k ρ b u : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hu : 0 ≤ u) :
    let Z := k ^ ρ * u
    let m := min Z (Real.sqrt Z)
    0 ≤ m ∧ max (b * m) ((b * m) ^ 2) ≤ b * Z := by
  intro Z m
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hm : 0 ≤ m := le_min hZ (Real.sqrt_nonneg _)
  have hms := mul_le_mul_of_nonneg_left (min_le_right Z (Real.sqrt Z)) hb
  have hs := pow_le_pow_left₀ (mul_nonneg hb hm) hms 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hZ] at hs
  have hb_sq : b ^ 2 ≤ b := by nlinarith only [mul_nonneg hb (sub_nonneg.mpr hb')]
  exact ⟨hm, max_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    (by simpa only [mul_pow] using hs.trans (mul_le_mul_of_nonneg_right hb_sq hZ))⟩

theorem scLargeLower_angle_budget {θ₀ C M : ℝ} (hθ₀ : 0 < θ₀) (hC : 0 < C) (hM₁ : 1 ≤ M) :
    let θ := min θ₀ (1 / (10 * ((C + 1) * M)))
    0 < θ ∧ θ ≤ θ₀ ∧ θ * ((C + 1) * M) ≤ 1 / 10 ∧
      (C + 1) * θ ≤ 1 / 10 ∧ θ ≤ 1 / 10 := by
  intro θ
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hθ' : θ ≤ θ₀ := min_le_left _ _
  have hθM : θ * ((C + 1) * M) ≤ 1 / 10 := by
    have hh : θ * (10 * ((C + 1) * M)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right θ₀ _)
    linarith only [hh, show θ * (10 * ((C + 1) * M)) = 10 * (θ * ((C + 1) * M)) by ring]
  have hθC : (C + 1) * θ ≤ 1 / 10 := by
    have hh := le_mul_of_one_le_right (show 0 ≤ (C + 1) * θ by positivity) hM₁
    linarith only [hh, hθM, show (C + 1) * θ * M = θ * ((C + 1) * M) by ring]
  have hθlim : θ ≤ 1 / 10 := by
    have hh := mul_nonneg hC.le hθ.le
    linarith only [hh, hθC]
  exact ⟨hθ, hθ', hθM, hθC, hθlim⟩

theorem scLargeLower_grid_budget {k C M θ : ℝ} (hk' : 2 ≤ k) (hC : 0 < C)
    (hθ : 0 < θ) (hθlim : θ ≤ 1 / 10) (hθC : (C + 1) * θ ≤ 1 / 10)
    (hθM : θ * ((C + 1) * M) ≤ 1 / 10) :
    let δ := 1 / k
    let a := δ / 20
    let h := θ * a
    let loss := (C + 1) * h
    0 < δ ∧ 2 * δ ≤ 1 ∧ 0 < a ∧ a ≤ 1 ∧ 0 < h ∧ h ≤ δ / 200 ∧
      0 ≤ loss ∧ loss ≤ δ / 20 ∧ M * k * loss ≤ 1 / 8 := by
  intro δ a h loss
  have hkpos := (by norm_num : (0 : ℝ) < 2).trans_le hk'
  have hδ : 0 < δ := one_div_pos.mpr hkpos
  have hδ' : 2 * δ ≤ 1 := by
    dsimp only [δ]
    rw [← mul_div_assoc, mul_one, div_le_one hkpos]
    exact hk'
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := by dsimp only [a]; linarith only [hδ']
  have hh : 0 < h := mul_pos hθ ha
  have hh' : h ≤ δ / 200 := by
    calc
      h ≤ (1 / 10) * a := mul_le_mul_of_nonneg_right hθlim ha.le
      _ = δ / 200 := by dsimp [a]; ring
  have hloss : 0 ≤ loss := mul_nonneg (add_nonneg hC.le zero_le_one) hh.le
  have hloss' : loss ≤ δ / 20 := by
    have ht := mul_le_mul_of_nonneg_right hθC ha.le
    have he : loss = ((C + 1) * θ) * a := by dsimp [loss, h]; ring
    rw [he]
    dsimp only [a] at ht ⊢
    linarith only [ht, hδ]
  have hmass : M * k * loss ≤ 1 / 8 := by
    have he : M * k * loss = θ * ((C + 1) * M) / 20 := by
      dsimp [loss, h, a, δ]
      field_simp
    rw [he]
    linarith only [hθM]
  exact ⟨hδ, hδ', ha, ha', hh, hh', hloss, hloss', hmass⟩

theorem scLargeLower_marginal_budget {k C E b₀ x s s₀ ρ : ℝ}
    (hkpos : 0 < k) (hC : 0 < C) (hE : 0 < E) (hb₀ : 0 < b₀) (hb₀' : b₀ ≤ 1)
    (hbC : 5 * C * b₀ ≤ 1) (hxpos : 0 < x) (hs₀ : 0 < s₀) (hs : s₀ ≤ s) :
    let δ := 1 / k
    let mfun (u : ℝ) := min (k ^ ρ * u) (Real.sqrt (k ^ ρ * u))
    2 * (E + 1) / (b₀ * mfun s₀) ≤ x →
    let v := b₀ * x * mfun s
    2 * (E + 1) ≤ v ∧ 1 ≤ v ∧
      5 * C * δ ^ ρ * max (v / x) ((v / x) ^ 2) ≤ s := by
  intro δ mfun hx v
  have hδ : 0 < δ := one_div_pos.mpr hkpos
  have hmono : Monotone mfun := fun _ _ hab =>
    min_le_min (mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hkpos.le _))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hkpos.le _)))
  have hm₀ : 0 < mfun s₀ := lt_min (by positivity) (Real.sqrt_pos_of_pos (by positivity))
  have hv : 2 * (E + 1) ≤ v := by
    have hh' := (div_le_iff₀ (mul_pos hb₀ hm₀)).mp hx
    have hm := mul_le_mul_of_nonneg_left (hmono hs) (mul_nonneg hb₀.le hxpos.le)
    linarith only [hh', hm, show x * (b₀ * mfun s₀) = b₀ * x * mfun s₀ by ring]
  have hv₁ : 1 ≤ v := by linarith only [hv, hE]
  have hvx : v / x = b₀ * mfun s := by dsimp [v]; field_simp
  have hs' := hs₀.le.trans hs
  have hInv := (scLargeLower_invert (ρ := ρ) hkpos hb₀.le hb₀' hs').2
  have herror : 5 * C * δ ^ ρ * max (v / x) ((v / x) ^ 2) ≤ s := by
    rw [hvx]
    refine (mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 5 * C * δ ^ ρ)).trans ?_
    have he : δ ^ ρ * k ^ ρ = 1 := by
      rw [← Real.mul_rpow hδ.le hkpos.le, show δ * k = 1 by
        exact div_mul_cancel₀ _ hkpos.ne', Real.one_rpow]
    have he' : 5 * C * δ ^ ρ * (b₀ * (k ^ ρ * s)) = (5 * C * b₀) * s := by
      rw [← one_mul ((5 * C * b₀) * s), ← he]
      ring
    rw [he']
    exact mul_le_of_le_one_left hs' hbC
  exact ⟨hv, hv₁, herror⟩

/-- A mesh fine enough to absorb endpoint rounding and resolve both chart coordinates. -/
theorem scLargeLower_mesh_resolution {n k q δ h C Q w : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    (hh : 0 < h) (hQ : 0 < Q) (hδk : δ = 1 / k) (hk : 0 < k) (hn : 10 * k ≤ n)
    (hQin : max (C / h) (20 / (q * δ)) ≤ Q) (hwlow : q * Q ≤ w) :
    C / Q ≤ h ∧ 2 ≤ w * (δ / 10) ∧ 1 ≤ n * (δ / 10) := by
  have hround : C / Q ≤ h := by
    have h := (div_le_iff₀ hh).mp ((le_max_left _ _).trans hQin)
    exact (div_le_iff₀ hQ).mpr (by rwa [mul_comm])
  have hwstep : 2 ≤ w * (δ / 10) := by
    have h := (div_le_iff₀ (mul_pos hq hδ)).mp ((le_max_right _ _).trans hQin)
    have hw := mul_le_mul_of_nonneg_right hwlow hδ.le
    linarith only [h, hw, show Q * (q * δ) = q * Q * δ by ring,
      show w * (δ / 10) = (w * δ) / 10 by ring]
  have he : (10 * k) * (δ / 10) = 1 := by rw [hδk]; field_simp
  exact ⟨hround, hwstep, he ▸ mul_le_mul_of_nonneg_right hn (by positivity)⟩

/-- The mesh and penalty bounds required by the remainder estimate. -/
theorem scLargeLower_remainder_budget {C θ δ h Q : ℝ} (hθ : 0 < θ)
    (hθC : (C + 1) * θ ≤ 1 / 10) (hδ : 2 * δ ≤ 1) (hh : h ≤ δ / 200)
    (hround : C / Q ≤ h) :
    h ≤ 1 / 4 ∧ C * θ + C / Q + 2 * h ≤ 1 := by
  constructor
  · linarith only [hh, hδ]
  · linarith only [hround, hh, hδ, hθC, hθ,
      show (C + 1) * θ = C * θ + θ by ring]

end FPPLattice
