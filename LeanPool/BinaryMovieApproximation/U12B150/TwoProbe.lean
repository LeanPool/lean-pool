/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B150.GridPrice

/-! Genuine sufficiency of just the two randomized clipped probes.
The coefficient of their square-root contrast is as displayed in S6;
the physical log correction proved here is the weaker inherited one. -/

@[expose] public section
namespace U12B150
open Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Path A62U12.Family
  A62U12.Bridge U12B105 U12B134 U12B136 U12B139 U12B145
open scoped ENNReal NNReal
noncomputable section


variable {X : Type*} [Fintype X] [DecidableEq X]

theorem nativeBin_has_colors (C : Rival X) (b : X → Bool) (k : ℕ) {u v z l r : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z)
    (pos : 0 < nativeBin C b k u v z hu hv hz l r) :
    (∃ j,b j=false) ∧ Nonempty (Inside b) := by
  constructor
  · by_contra! h
    have e (j : X) : b j=true := by cases e : b j <;> first | exact (h j e).elim | rfl
    unfold nativeBin at pos
    simp [successDensity,ageRow,palmPass,colorPassage,e] at pos
  · by_contra h
    let _ : IsEmpty (Inside b) := not_nonempty_iff.mp h
    unfold nativeBin at pos
    simp [successDensity] at pos

omit [DecidableEq X] in
theorem native_entropy_nonneg (C : Rival X) : 0≤dissipation C :=
  (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>
    mul_nonneg (mul_nonneg (C.positive i).le
      (C.nonneg i j)) (sq_nonneg _))).trans (current_information_cost C)

theorem nativeBin_square_price (C : Rival X) (b : X → Bool) (k : ℕ) {u v z B s h x y : ℝ}
    (hu : 0 < u) (hv : u ≤ v) (hz : 0 ≤ z) (hB : 0 < B - s) (hs : 0 < s) (hh : 0 < h)
    (h1 : h ≤ 1) (cap : ∀ i, exits C i ≤ 1 / h) (hy : 0 ≤ y)
    (early : nativeBin C b k u v z hu.le hv hz (B - s) B ≤ x)
    (late : y ≤ nativeBin C b k u v z hu.le hv hz B (B + s)) :
    max 0
        ((4 * B * (B - s) / (u * s ^ 2)) * (A62U12.gap y x) ^ 2 -
          ((2 / u) * (1 + Real.log (1 / h)) + 3)) ≤
      dissipation C := by
  have Λ : 1 ≤ 1 / h := (one_le_div hh).mpr h1
  have l : 0 ≤ 1 + Real.log (1 / h) := by linarith [Real.log_nonneg Λ]
  apply max_le (native_entropy_nonneg C)
  by_cases zero : y = 0
  · rw [zero, A62U12.gap, Real.sqrt_zero, zero_sub,
      max_eq_right (neg_nonpos.mpr (Real.sqrt_nonneg _))]
    have r : 0 ≤ (2 / u) * (1 + Real.log (1 / h)) := mul_nonneg (by positivity) l
    linarith only [r, native_entropy_nonneg C]
  let g (j _ : X) := nearGate (reversedRival C) b u v z k j
  let a' (_ : Inside b) (e : X) := nearGate C b u v z k e
  have hg : ∀ j i, g j i ∈ Icc 0 1 := fun j _ =>
    near_bounds (reversedRival C) b hu.le hv hz k j
  have ha' : ∀ i e, a' i e ∈ Icc 0 1 := fun _ e => near_bounds C b hu.le hv hz k e
  have pos := (lt_of_le_of_ne hy (Ne.symm zero)).trans_le late
  obtain ⟨⟨o, ho⟩, ⟨i⟩⟩ := nativeBin_has_colors C b k hu.le hv hz pos
  have p := all_gates_bin_bound C b g hg Λ cap hu hs hB o ho i a' ha'
  change
    (2 * B * (B - s) / (u * s ^ 2)) *
        (A62U12.gap (nativeBin C b k u v z hu.le hv hz B (B + s))
            (nativeBin C b k u v z hu.le hv hz (B - s) B)) ^
          2 ≤
      price C b g hg (1 / h) at p
  have gb := A62U12.gap_mono late early
  have sq := pow_le_pow_left₀ (le_max_right _ _) gb 2
  have co : 0 ≤ 2 * B * (B - s) / (u * s ^ 2) := by
    have bpos : 0 < B := by linarith only [hB, hs]
    positivity
  have pp := (mul_le_mul_of_nonneg_left sq co).trans p
  have sep :=
    guard_intensity C b g hg u hu
      (by
        intro j _
        have z := physical_guard C b hu.le hv hz k j
        unfold liveK at z
        rw [reverse_survival_is_guard] at z
        simpa [g, mul_comm] using (le_div_iff₀ (C.positive j)).mp z)
  have d := mul_le_mul_of_nonneg_right sep l
  unfold price at pp
  change (2 * B * (B - s) / (u * s ^ 2)) * (A62U12.gap y x) ^ 2 ≤ _ at pp
  rw [show
      (4 * B * (B - s) / (u * s ^ 2)) * (A62U12.gap y x) ^ 2 =
        2 * ((2 * B * (B - s) / (u * s ^ 2)) * (A62U12.gap y x) ^ 2)
      by ring,
    show (2 / u) * (1 + Real.log (1 / h)) = 2 * ((1 / u) * (1 + Real.log (1 / h))) by ring]
  linarith only [pp, d]

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Same finite recorded prefix and same Poisson clipping on both probes.
It needs no grid-TV closeness; only the two measured probability bounds. -/
theorem two_probe_price (C : Rival X) (b : X → Bool) (P : Measure (ℝ → X))
    [IsProbabilityMeasure P] (pl : hiddenLaw (rivalSkeleton C) P) (k : ℕ)
    {u v z B s L R W h x y q : ℝ} (hu : 0 < u) (hv : u ≤ v) (hz : 0 ≤ z) (hs : 0 < s)
    (hB : 0 < B - s) (T0 : 0 < L + R) (left : reach k v z ≤ L)
    (right : u + (B + s) + reach k v z ≤ R) (hh : 0 < h) (h1 : h ≤ 1) (x0 : 0 ≤ x)
    (y0 : 0 ≤ y) (q0 : 0 ≤ q) :
    let T := L + R
    let rate := (T / h).toNNReal
    let n := ⌊W / h⌋₊
    let G := ((P.map (nativeTape b h)).map (takeFrames n)).prod (epochLaw rate)
    let clip (l r : ℝ) := G (limited n T (windowTest k u v z L R (times l r)))
    clip (B - s) B ≤ ENNReal.ofReal x →
      ENNReal.ofReal y ≤ clip B (B + s) →
        poissonMeasure rate (Ioi n) ≤ ENNReal.ofReal q →
          max 0
              ((4 * B * (B - s) / (u * s ^ 2)) * (A62U12.gap y (min 1 (x + q))) ^ 2 -
                ((2 / u) * (1 + Real.log (1 / h)) + 3)) ≤
            dissipation C := by
  intro T rate n G clip xe ye qe
  have nx : Nonempty X := by
    by_contra no
    let _ : IsEmpty X := not_nonempty_iff.mp no
    simpa using C.norm
  let D := retimedRival C h hh
  obtain ⟨Q, qp, ql, stat, _⟩ := rival_cadlag_law D (Classical.choice nx)
  let _ : IsProbabilityMeasure Q := qp
  let M := Q.map Subtype.val
  let _ : IsProbabilityMeasure M := inferInstance
  let Ptape := P.map (nativeTape b h)
  let _ : IsProbabilityMeasure Ptape :=
    (Measure.isProbabilityMeasure_map_iff (nativeTape_meas b h).aemeasurable).mpr
      inferInstance
  have law := observed_native_playback C b P M pl hh ql T0
  have exact_bin (l r : ℝ) (l0 : 0 ≤ l) (lr : l ≤ r) (fit : u + r + reach k v z ≤ R) :
    clip l r ≤ ENNReal.ofReal (nativeBin D b k u v z hu.le hv hz l r) ∧
      ENNReal.ofReal (nativeBin D b k u v z hu.le hv hz l r) ≤
        clip l r + poissonMeasure rate (Ioi n) := by
    let E := windowTest k u v z L R (times l r)
    have mE : MeasurableSet E := windowTest_meas k u v z L R (times_meas ..)
    have cmp := clip_sandwich n T rate Ptape E mE
    have eval := congrArg (fun μ : Measure (Icc 0 T → Bool) => μ E) law
    rw [Measure.map_apply (fullPlay_meas T) mE,
      measured_nativeBin D b Q ql stat k hu.le hv hz l0 lr left fit] at eval
    rw [← eval]
    exact cmp
  have e0 : 0 ≤ B - s := hB.le
  have b0 : 0 ≤ B := by linarith only [hB, hs]
  have fit : u + B + reach k v z ≤ R := by linarith only [right, hs]
  have e := exact_bin (B - s) B e0 (by linarith only [hs]) fit
  have l := exact_bin B (B + s) b0 (by linarith only [hs]) right
  let x' := nativeBin D b k u v z hu.le hv hz (B - s) B
  let y' := nativeBin D b k u v z hu.le hv hz B (B + s)
  have hi : x' ≤ x + q := by
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg x0 q0)).mp
    rw [ENNReal.ofReal_add x0 q0]
    exact e.2.trans (add_le_add xe qe)
  have one : x' ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (show (0 : ℝ) ≤ 1 by norm_num)).mp
    rw [ENNReal.ofReal_one, ←
      measured_nativeBin D b Q ql stat k hu.le hv hz e0 (by linarith only [hs]) left fit]
    let _ : IsProbabilityMeasure (M.map (readWindow b 0 T)) :=
      (Measure.isProbabilityMeasure_map_iff (readWindow_meas ..).aemeasurable).mpr
        inferInstance
    exact prob_le_one
  have lo : y ≤ y' :=
    (ENNReal.ofReal_le_ofReal_iff
          (nativeBin_nn D b k hu.le hv hz b0 (by linarith only [hs]))).mp
      (ye.trans l.1)
  exact
    (nativeBin_square_price D b k hu hv hz hB hs hh h1
          (fun i => (retimed_exit_cap C hh i).trans (min_le_left ..)) y0 (le_min one hi)
          lo).trans
      (native_poisson_proxy_entropy_contracts C hh)

end
end U12B150
