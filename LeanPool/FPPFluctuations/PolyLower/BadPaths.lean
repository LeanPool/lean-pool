/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.PolyLower.BadCenters
public import LeanPool.FPPFluctuations.PolyLower.GridWindow
import LeanPool.FPPFluctuations.PolyLower.RareEvents
import LeanPool.FPPFluctuations.Shape.Free

/-! # A near-optimal curve visits few bad centers

Uniformly rare local events are counted using arc-length covers and the
independence of events in each sufficiently spaced residue class. -/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric Filter
open FPPFluctuations.Shape
open scoped ENNReal Topology

namespace FPPFluctuations.PolyLower

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- Some route of length at most `L * n` visits too many bad centers. -/
def badCurveEvent {Ω : Type*} (B : GridIndex → Set Ω) (r L β n : ℝ) : Set Ω :=
  {ω | ∃ γ : RectifiableCurve (Pt 1), γ.toFun 0 = 0 ∧ γ.length.toReal ≤ L * n ∧
    ∃ s : Finset GridIndex, (∀ i ∈ s, visitsBall γ (gridPoint (r / 10) i) (r + 2) ∧ ω ∈ B i) ∧
      β * (n / r) < (s.card : ℝ)}

private theorem poly_word_length_bounds {r L n : ℝ} (hr : 2 ≤ r) (hL : 0 ≤ L)
    (hn : r ≤ n) :
    let k := ⌈L * n / (r / 10)⌉₊
    (k : ℝ) + 1 ≤ (10 * L + 2) * (n / r) := by
  dsimp only
  have hr0 : 0 < r := by linarith only [hr]
  have hv : 1 ≤ n / r := (le_div_iff₀ hr0).mpr (by rwa [one_mul])
  have h := (Nat.ceil_lt_add_one
    (show 0 ≤ L * n / (r / 10) from div_nonneg (mul_nonneg hL (hr0.le.trans hn)) (by
      positivity))).le
  have hId : L * n / (r / 10) = 10 * L * (n / r) := by ring
  rw [hId] at h ⊢
  nlinarith only [h, hv]

private theorem poly_word_covers {r L n : ℝ} (hr : 2 ≤ r)
    (γ : RectifiableCurve (Pt 1)) (hStart : γ.toFun 0 = 0) (hLength : γ.length.toReal ≤ L * n) :
    ∃ w : Fin ⌈L * n / (r / 10)⌉₊ → GridStep, ∀ i,
      visitsBall γ (gridPoint (r / 10) i) (r + 2) → i ∈ gridWalkCover w 21 := by
  have hh : 0 < r / 10 := by linarith only [hr]
  apply exists_gridWalkCover_of_curve _ hh (by norm_num; linarith only [hr]) γ hStart
  exact hLength.trans ((div_le_iff₀ hh).mp (Nat.le_ceil _ ) |>.trans_eq (mul_comm _ _))

/-- Uniform deterministic bound on the number of enlarged balls visited by a route. -/
theorem card_visited_le {r L n : ℝ} (hr : 2 ≤ r) (hL : 0 ≤ L) (hn : r ≤ n)
    (γ : RectifiableCurve (Pt 1)) (hStart : γ.toFun 0 = 0) (hLength : γ.length.toReal ≤ L * n)
    (s : Finset GridIndex) [DecidablePred (fun i => visitsBall γ (gridPoint (r / 10) i) (r + 2))] :
    ((s.filter (fun i => visitsBall γ (gridPoint (r / 10) i) (r + 2))).card : ℝ) ≤
      (43 ^ 2 * (10 * L + 2)) * (n / r) := by
  obtain ⟨w, hw⟩ := poly_word_covers hr γ hStart hLength
  have hcard := (Finset.card_le_card (s := s.filter (fun i => visitsBall γ (gridPoint (r / 10) i)
    (r + 2)))
    fun _ hi => hw _ (Finset.mem_filter.mp hi).2).trans
    (card_gridWalkCover_le w 21)
  have he : (((s.filter (fun i => visitsBall γ (gridPoint (r / 10) i) (r + 2))).card : ℕ) : ℝ) ≤
      ((⌈L * n / (r / 10)⌉₊ : ℝ) + 1) * 43 ^ 2 := by exact_mod_cast hcard
  exact he.trans ((mul_le_mul_of_nonneg_right (poly_word_length_bounds hr hL hn)
    (by norm_num : (0 : ℝ) ≤ 43 ^ 2)).trans_eq (by ring))

private theorem poly_measure_badCurveEvent_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : GridIndex → Set Ω) {b : ℕ} (hb : 0 < b)
    {r L β J : ℝ} (hr : 2 ≤ r) (hL : 0 ≤ L) (hβ : 0 < β) (hJ : 0 ≤ J)
    (hProb : ∀ i, P (B i) ≤ ENNReal.ofReal (Real.exp (-J)))
    (hInd : ∀ t : Finset GridIndex, (∀ i ∈ t, ∀ j ∈ t, gridResidue hb i = gridResidue hb j) →
      P (⋂ i ∈ t, B i) = ∏ i ∈ t, P (B i))
    (hJlarge : (9 + 2 * 43 ^ 2) * (10 * L + 2) + 1 ≤
      J * (β / (2 * (b : ℝ) ^ 2))) :
    ∀ᶠ n : ℝ in atTop, P (badCurveEvent B r L β n) ≤ ENNReal.ofReal (Real.exp (-(n / r))) := by
  classical
  have hr0 : 0 < r := by linarith only [hr]
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hlarge : ∀ᶠ n : ℝ in atTop, 2 * (b : ℝ) ^ 2 / β * r ≤ n :=
    eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop r, hlarge] with n hn hLarge
  let k := ⌈L * n / (r / 10)⌉₊
  let K := ⌊β * (n / r) / (b : ℝ) ^ 2⌋₊
  have hn0 : 0 ≤ n := hr0.le.trans hn
  have hv : 0 ≤ n / r := div_nonneg hn0 hr0.le
  let X := β * (n / r) / (b : ℝ) ^ 2
  have hX₂ : 2 ≤ X := by
    have h := (le_div_iff₀ hr0).mpr hLarge
    have h' := (div_le_iff₀ hβ).mp h
    dsimp only [X]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm β] using h')
  have hK : 2 * (K : ℝ) ≥ X := by
    have ht := Nat.lt_floor_add_one X
    change X < (K : ℝ) + 1 at ht
    linarith only [ht, hX₂]
  let cover (w : Fin k → GridStep) := gridWalkCover w 21
  let color := gridResidue hb
  have hχ : Nonempty (Fin b × Fin b) := ⟨⟨⟨0, hb⟩, ⟨0, hb⟩⟩⟩
  have hχcard : Fintype.card (Fin b × Fin b) = b ^ 2 := by simp [pow_two]
  have hSubset : badCurveEvent B r L β n ⊆
      {ω | ∃ w : Fin k → GridStep, Fintype.card (Fin b × Fin b) * K ≤
        ((cover w).filter fun i => ω ∈ B i).card} := by
    rintro ω ⟨γ, h0, hLen, s, hs, hBig⟩
    obtain ⟨w, hw⟩ := poly_word_covers hr γ h0 hLen
    refine ⟨w, ?_⟩
    have hsub : s ⊆ (cover w).filter (fun i => ω ∈ B i) := fun i hi =>
      Finset.mem_filter.mpr ⟨hw i (hs i hi).1, (hs i hi).2⟩
    apply le_trans _ (Finset.card_le_card hsub)
    have hFloor : (K : ℝ) ≤ β * (n / r) / (b : ℝ) ^ 2 :=
      Nat.floor_le (by positivity)
    have hCount : (b : ℝ) ^ 2 * (K : ℝ) ≤ s.card := by
      rw [mul_comm]
      exact ((le_div_iff₀ (sq_pos_of_pos hb0)).mp hFloor).trans hBig.le
    rw [hχcard]
    exact_mod_cast hCount
  have hcount := measure_exists_crowded_cover_le P cover color B
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr hJ)))
    hProb hInd ((k + 1) * 43 ^ 2) K (fun w => card_gridWalkCover_le w 21)
  refine (measure_mono hSubset).trans (hcount.trans ?_)
  rw [Fintype.card_fun, Fintype.card_fin, card_gridStep]
  have hOne : (9 : ℝ) ≤ Real.exp 9 := by linarith only [Real.add_one_le_exp (9 : ℝ)]
  have hTwo : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
  have hPow (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ Real.exp c) (k : ℕ) :
      a ^ k ≤ Real.exp (c * k) := by
    rw [mul_comm, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ ha hac k
  have hK' : β / (2 * (b : ℝ) ^ 2) * (n / r) ≤ K := by
    have hId : β / (2 * (b : ℝ) ^ 2) * (n / r) = X / 2 := by dsimp only [X]; ring
    rw [hId]
    linarith only [hK]
  have hSize := poly_word_length_bounds hr hL hn
  change (k : ℝ) + 1 ≤ _ at hSize
  have hExp : 9 * (k : ℝ) + 2 * (((k + 1) * 43 ^ 2 : ℕ) : ℝ) + (-J) * (K : ℝ) ≤ -(n / r) := by
    have h₁ := mul_le_mul_of_nonneg_left hSize (by norm_num : (0 : ℝ) ≤ 9 + 2 * 43 ^ 2)
    have h₂ := mul_le_mul_of_nonneg_left hK' hJ
    have h₃ := mul_le_mul_of_nonneg_right hJlarge hv
    push_cast
    nlinarith only [h₁, h₂, h₃]
  calc
    _ = ENNReal.ofReal ((9 : ℝ) ^ k * 2 ^ ((k + 1) * 43 ^ 2) * (Real.exp (-J)) ^ K) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.ofReal_pow (by positivity : 0 ≤ (9 : ℝ)),
        ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)), ENNReal.ofReal_pow (Real.exp_pos _).le]
      norm_cast
    _ ≤ _ := ENNReal.ofReal_le_ofReal <| calc
      _ ≤ Real.exp (9 * k) * Real.exp (2 * (((k + 1) * 43 ^ 2 : ℕ) : ℝ)) * (Real.exp (-J)) ^ K :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hPow 9 9 (by norm_num) hOne _) (hPow 2 2 (by norm_num) hTwo _)
            (by positivity) (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, mul_comm (K : ℝ)]
        exact Real.exp_le_exp.mpr hExp

private theorem poly_measure_inter_of_same_residue (X : Setting.{u} 1)
    {b : ℕ} (hb : 0 < b) {h R : ℝ} (hh : 0 < h) (hSep : 2 * R < h * b)
    (B : GridIndex → Set X.Ω) (hB : ∀ i, MeasurableSet[X.info (closedBall (gridPoint h i) R)] (B i))
    (t : Finset GridIndex) (hc : ∀ i ∈ t, ∀ j ∈ t, gridResidue hb i = gridResidue hb j) :
    X.P (⋂ i ∈ t, B i) = ∏ i ∈ t, X.P (B i) := by
  have hInd := poly_iIndepSet_of_closedBalls X (fun i : t => gridPoint h i) R (fun i : t => B i)
    (fun i => hB i) (fun i j hij =>
      closedBall_disjoint_closedBall (by
        rw [← two_mul]
        exact hSep.trans_le (gridPoint_dist_ge_of_residue hb hh
          (fun he => hij (Subtype.ext he)) (hc i i.property j j.property))))
  have h := hInd.meas_biInter Finset.univ
  simp only [Finset.mem_univ, iInter_true] at h
  rw [← Finset.prod_attach, Finset.attach_eq_univ]
  convert h using 2
  ext ω
  simp

/-- At a sufficiently large fixed replacement radius, bad-center versions
can be chosen so the probability of a route with too many bad visits tends
to zero. -/
theorem exists_badCenter_control (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hM : 0 < M) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    {L β δ : ℝ} (hL : 0 ≤ L) (hβ : 0 < β) (hδ : 0 < δ) (r₀ : ℝ) :
    ∃ r : ℝ, r₀ ≤ r ∧ 2 ≤ r ∧ ∃ B : GridIndex → Set X.Ω,
      (∀ i, B i =ᵐ[X.P] badCenter X (gridPoint (r / 10) i) (r + 2) (δ * r)) ∧
      ∀ᶠ n : ℝ in atTop, X.P (badCurveEvent B r L β n) ≤ ENNReal.ofReal (Real.exp (-(n / r))) := by
  let A := 3 + (4 * M + 1) / m
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let b := ⌈20 * A⌉₊ + 1
  have hb : 0 < b := Nat.succ_pos _
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hSep (r : ℝ) (hr : 2 ≤ r) : 2 * badCenterNoiseRadius m M (r + 2) < r / 10 * b := by
    have hr0 : 0 < r := by linarith only [hr]
    have hB : 20 * A < (b : ℝ) := by
      dsimp only [b]
      push_cast
      linarith only [Nat.le_ceil (20 * A)]
    have hRad : badCenterNoiseRadius m M (r + 2) ≤ A * r := by
      dsimp only [badCenterNoiseRadius, A]
      have h := div_le_div_of_nonneg_right (show M * (2 * (r + 2)) + 1 ≤ (4 * M + 1) * r by
        nlinarith only [hr, mul_nonneg hM.le (sub_nonneg.mpr hr)]) hm.le
      have hId : (4 * M + 1) / m * r = ((4 * M + 1) * r) / m := by ring
      rw [add_mul, hId]
      linarith only [h, hr]
    exact (mul_le_mul_of_nonneg_left hRad (by norm_num)).trans_lt
      (by nlinarith only [mul_lt_mul_of_pos_left hB hr0])
  let J := ((9 + 2 * 43 ^ 2) * (10 * L + 2) + 1) / (β / (2 * (b : ℝ) ^ 2))
  have hDiv : 0 < β / (2 * (b : ℝ) ^ 2) := by positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  obtain ⟨C, c, σ, r₁, hc, hσ, hShape⟩ :=
    measure_shape_free m M X hnorm hm hX 2 (by norm_num)
  have hTail : ∀ᶠ r : ℝ in atTop, C * Real.exp (-(c * r ^ σ)) ≤ Real.exp (-J) := by
    have hneg : Tendsto (fun r : ℝ => -(c * r ^ σ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hσ).const_mul_atTop hc)
    have h := (Real.tendsto_exp_atBot.comp hneg).const_mul C
    rw [mul_zero] at h
    exact h.eventually_le_const (Real.exp_pos _)
  have hSmall : ∀ᶠ r : ℝ in atTop, r ^ ((9 : ℝ) / 10) ≤ δ * r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10))) (1 / δ)] with r hr h
    have hr0 := zero_lt_one.trans_le hr
    have hh := (div_le_iff₀ hδ).mp h
    have hId : (r ^ ((1 : ℝ) / 10) * δ) * r ^ ((9 : ℝ) / 10) = δ * r := by
      rw [mul_right_comm, ← Real.rpow_add hr0, show (1 : ℝ) / 10 + 9 / 10 = 1 by norm_num,
        Real.rpow_one, mul_comm]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq hId
  have hR : ∀ᶠ r : ℝ in atTop, r₀ ≤ r ∧ 2 ≤ r ∧ r₁ ≤ r ∧
      C * Real.exp (-(c * r ^ σ)) ≤ Real.exp (-J) ∧ r ^ ((9 : ℝ) / 10) ≤ δ * r := by
    filter_upwards [eventually_ge_atTop r₀, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop r₁,
    hTail, hSmall]
      with r h₀ h₂ h₁ hT hS
    exact ⟨h₀, h₂, h₁, hT, hS⟩
  obtain ⟨r, hr₀, hr, hr₁, hTail, hSmall⟩ := hR.exists
  let h := r / 10
  have hh : 0 < h := by dsimp only [h]; linarith only [hr]
  choose B hB hEq using fun i : GridIndex =>
    exists_badCenter_version X hm hX (gridPoint h i) (r + 2) (δ * r)
  have hProb (i : GridIndex) : X.P (B i) ≤ ENNReal.ofReal (Real.exp (-J)) := by
    rw [measure_congr (hEq i)]
    refine (measure_mono ?_).trans ((hShape r hr₁ (gridPoint h i)).trans (ENNReal.ofReal_le_ofReal
    hTail))
    rintro ω ⟨x, hx, y, hy, hxy⟩
    have hRad : r + 2 ≤ 2 * r := by linarith only [hr]
    exact ⟨x, closedBall_subset_closedBall hRad hx, y, closedBall_subset_closedBall hRad hy,
      hSmall.trans_lt (by linarith only [hxy, neg_le_abs (X.passTime ω x y - dist x y)])⟩
  exact ⟨r, hr₀, hr, B, hEq, poly_measure_badCurveEvent_le X.P B hb hr hL hβ hJ hProb
    (poly_measure_inter_of_same_residue X hb hh (hSep r hr) B hB)
    (by dsimp only [J]; rw [div_mul_cancel₀ _ hDiv.ne'])⟩

end FPPFluctuations.PolyLower
