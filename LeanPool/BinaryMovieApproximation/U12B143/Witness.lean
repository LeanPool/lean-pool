/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B143.ClockMax
public import LeanPool.BinaryMovieApproximation.U12B139.ObservedProxy
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzpObservedPrice

/-! Quantitative error for the exact clipped observation and its measured
two-bin signal in the original shorter window. -/

@[expose] public section
namespace U12B143
open Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Path A62U12.Family
  A62U12.Bridge U12B136 U12B139
open scoped ENNReal NNReal
noncomputable section


/-- Constant in the padded-window error estimate, depending on the window and its slack. -/
def errorConstant (W T : ℝ) : ℝ := 16+24*W+(W-T)⁻¹

theorem errorConstant_pos {W T : ℝ} (T0 : 0 ≤ T) (slack : T < W) :
    0<errorConstant W T := by
  have W0 : 0 ≤ W := T0.trans slack.le
  have gap : 0<W-T := sub_pos.mpr slack
  unfold errorConstant
  positivity

theorem exact_budget {h W L R : ℝ} (hh : 0 < h) (T0 : 0 < L + R) (slack : L + R < W) :
    errorBudget h L R W ((L + R) / h).toNNReal ≤
      ENNReal.ofReal (errorConstant W (L + R) * (h + 2 * Real.sqrt ((L + R) * h))) := by
  apply (errorBudget_le_expected hh T0.le slack ((L + R) / h).toNNReal).trans
  change ENNReal.ofReal (errorConstant W (L + R)) * _ ≤ _
  rw [ENNReal.ofReal_mul (errorConstant_pos T0.le slack).le,
    ENNReal.ofReal_add hh.le (by positivity)]
  exact mul_le_mul_right (add_le_add_right (clockSup_mean T0 hh) _) _

theorem exact_overflow_le_budget {h W L R : ℝ} (hh : 0 < h) (T0 : 0 ≤ L + R) :
    poissonMeasure ((L+R)/h).toNNReal (Ioi ⌊W/h⌋₊) ≤
      errorBudget h L R W ((L+R)/h).toNNReal := by
  let μ := epochLaw ((L+R)/h).toNNReal
  let E : Set Epochs := {ω | ⌊W/h⌋₊<ω.1}
  have m : MeasurableSet E := measurableSet_lt measurable_const measurable_fst
  rw [←overflow_probability,show {ω : Epochs | ⌊W/h⌋₊<ω.1}=E from rfl,
    ←show (∫⁻ ω, E.indicator (fun _=> (1:ℝ≥0∞)) ω ∂μ)=μ E by
      rw [lintegral_indicator m,setLIntegral_const,one_mul]]
  apply lintegral_mono
  intro ω
  by_cases e : ω∈E
  · have n : W<(ω.1:ℝ)*h := by
      by_contra! n
      exact not_le_of_gt e (Nat.le_floor ((le_div_iff₀ hh).mpr n))
    have s := deviation_control T0 hh.le ω (L+R) ⟨T0,le_rfl⟩
    unfold deviationAt at s
    rw [ticks_end T0] at s
    have out : ¬ L+R+(clockSup (L+R) h ω).toReal ≤ W := by
      have z := (abs_le.mp s).2
      linarith only [n,z]
    simp only [indicator_of_mem e,capBound]
    rw [ite_eq_right out]
  · simp only [indicator_of_notMem e,zero_le]

/-- Choose a mesh step bounded by one, the guard width and the square of the scaled tolerance. -/
def designGrid (W T u η : ℝ) : ℝ :=
  min (min 1 u) ((η/(errorConstant W T*(1+2*Real.sqrt T)))^2)

theorem designGrid_budget {W L R u η : ℝ} (T0 : 0 < L + R) (slack : L + R < W) (u0 : 0 < u) (η0 :
    0 < η) :
    let h := designGrid W (L+R) u η
    0<h ∧ h ≤ min 1 u ∧
      errorBudget h L R W ((L+R)/h).toNNReal ≤ ENNReal.ofReal η ∧
      poissonMeasure ((L+R)/h).toNNReal (Ioi ⌊W/h⌋₊) ≤ ENNReal.ofReal η := by
  let T := L+R
  let C := errorConstant W T
  let c := C*(1+2*Real.sqrt T)
  let h := designGrid W T u η
  have C0 : 0<C := errorConstant_pos T0.le slack
  have c0 : 0<c := by dsimp [c]; positivity
  have A : 0<η/c := div_pos η0 c0
  have hh : 0<h := lt_min (lt_min zero_lt_one u0) (sq_pos_of_pos A)
  have b : h ≤ min 1 u := min_le_left ..
  have h1 : h ≤ 1 := b.trans (min_le_left _ _)
  have hle : h ≤ (η/c)^2 := min_le_right ..
  have rs : Real.sqrt h ≤ η/c := (Real.sqrt_le_iff).mpr ⟨A.le,hle⟩
  have al : h ≤ Real.sqrt h := by
    have ult : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
    have s := Real.sq_sqrt hh.le
    have x := mul_nonneg (Real.sqrt_nonneg h) (sub_nonneg.mpr ult)
    nlinarith only [s,x]
  have coef : C*(h+2*Real.sqrt (T*h)) ≤ η := by
    rw [Real.sqrt_mul T0.le]
    calc
      _ ≤ C*(Real.sqrt h+2*(Real.sqrt T*Real.sqrt h)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left al _) C0.le
      _=c*Real.sqrt h := by dsimp [c];ring
      _ ≤ c*(η/c) := mul_le_mul_of_nonneg_left rs c0.le
      _=η := by field_simp
  have Q := (exact_budget hh T0 slack).trans (ENNReal.ofReal_le_ofReal coef)
  exact ⟨hh,b,Q,(exact_overflow_le_budget hh T0.le).trans Q⟩

/-- The true shortened-window events have the same zero-to-linear contrast
as the original full-window events whenever both guards are observable. -/
theorem shortened_truth (k c hc u v z s) {L R : ℝ} (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c)
    (hs : 0 < s) (hsw : s < Real.log 2) (hL : reach k v z ≤ L)
    (hR : u + (hi c + s) + reach k v z < R) :
    idealFilm k c hc (directed k u v z L R (times (hi c-s) (hi c)))=0 ∧
      gain k u v z c*ENNReal.ofReal s ≤ idealFilm k c hc (directed k u v z L R (times (hi c)
        (hi c+s))) := by
  let O := outerR k u v z c
  let F := reach k v z
  let P := idealFilm k c hc
  have hv0 : 0 ≤ v := (hu.trans hv).le
  have F0 : 0 ≤ F := by dsimp [F,reach];positivity
  have c0 : 0 ≤ c := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)).trans hc
  have hb : 0 ≤ hi c := by unfold hi;linarith
  have w0 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have O0 : 0 ≤ O := by dsimp [O,outerR];linarith only [F0,hu,hb,w0]
  have R0 : 0 ≤ R := by linarith only [F0,hu,hb,hs,hR]
  have same (l r : ℝ) (rmax : r ≤ hi c+s) :
      P (directed k u v z L R (times l r))=
        (P.map (readWindow id (-F) (F+O))) (windowTest k u v z F O (times l r)) := by
    have mJ := times_meas l r
    have ht (t : ℝ≥0) (e : t∈times l r) : (t:ℝ) ≤ hi c+s := e.2.trans rmax
    have a := true_window_mass k c hc u v z L R hu.le hcut hshort (F0.trans hL) R0 _ mJ hL
      (fun t e=>by linarith only [hR,ht t e])
    have b := true_window_mass k c hc u v z F O hu.le hcut hshort F0 O0 _ mJ le_rfl
      (fun t e=>by dsimp [O,outerR];linarith only [hsw,ht t e])
    rw [Measure.map_apply (readWindow_meas ..) (windowTest_meas k u v z L R mJ),
      window_preimage _ _ _ _ _ _ _ (F0.trans hL) R0] at a
    exact a.trans b.symm
  obtain ⟨early,late⟩ := window_edge_evidence k c hc u v z s hu hv hcut hz hshort hs hsw
  exact ⟨(same _ _ (by linarith only [hs])).trans early,
    late.trans_eq (same _ _ le_rfl).symm⟩

/-- Original shortened horizon W minus one half of the right slack.
The literal clipped ideal early and late bin probabilities have the promised
errors at an explicit quadratic grid, and the actual overflow is also small. -/
theorem original_shortened_grid_witness (k c hc u v z s)
    (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤
        lo c)
    (hs : 0 < s) (hsmall : s < Real.log 2 / 2) :
    let L := reach k v z
    let R := outerR k u v z c-Real.log 2/2
    let T := L+R
    let W := L+outerR k u v z c
    let g := gain k u v z c*ENNReal.ofReal s
    let η := g.toReal/64
    let h := designGrid W T u η
    let Pcl := ((idealFilm k c hc).map (gridPrefix ⌊W/h⌋₊ h L)).prod (epochLaw (T/h).toNNReal)
    let clip (l r : ℝ) := Pcl (limited ⌊W/h⌋₊ T (windowTest k u v z L R (times l r)))
    0<h ∧ h ≤ min 1 u ∧
      clip (hi c-s) (hi c) ≤ ENNReal.ofReal η ∧
      g ≤ clip (hi c) (hi c+s)+ENNReal.ofReal η ∧
      poissonMeasure (T/h).toNNReal (Ioi ⌊W/h⌋₊) ≤ ENNReal.ofReal η := by
  intro L R T W g η h Pcl clip
  have w0 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hv0 : 0 ≤ v := (hu.trans hv).le
  have L0 : 0 ≤ L := by dsimp [L,reach];positivity
  have c0 : 0 ≤ c := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)).trans hc
  have hb : 0 ≤ hi c := by unfold hi;linarith
  have fit : u+(hi c+s)+reach k v z<R := by dsimp [R,outerR];linarith only [hsmall]
  have R0 : 0<R := by
    change u+(hi c+s)+L<R at fit
    linarith only [fit,L0,hb,hs,hu]
  have T0 : 0<T := add_pos_of_nonneg_of_pos L0 R0
  have slack : T<W := by dsimp only [T,W,R];linarith only [w0]
  have η0 : 0<η := by
    have gp : g≠0 := mul_ne_zero (gain_pos k hu hv hz).ne' (ENNReal.ofReal_pos.mpr hs).ne'
    have gf : g≠⊤ := ENNReal.mul_ne_top (gain_finite k u v z c) ENNReal.ofReal_ne_top
    exact div_pos (ENNReal.toReal_pos gp gf) (by norm_num)
  obtain ⟨hh,hlim,err,q⟩ := designGrid_budget T0 slack hu η0
  obtain ⟨a,b⟩ := shortened_truth k c hc u v z s hu hv hcut hz hshort hs
    (by linarith only [hsmall,w0]) le_rfl fit
  have early := (observed_stability (W:=W) (h:=h) hh L0 R0.le T0 k c hc u v z (hi c-s) (hi c)
    (T/h).toNNReal).1
  have late := (observed_stability (W:=W) (h:=h) hh L0 R0.le T0 k c hc u v z (hi c) (hi c+s)
    (T/h).toNNReal).2
  change clip (hi c-s) (hi c) ≤ _ at early
  rw [a,zero_add] at early
  refine ⟨hh,hlim,early.trans err,?_,q⟩
  exact b.trans (late.trans (add_le_add_right err _))

open A62U12 U12B105 in
/-- The measured native proxy bin is controlled by the same quantitative
error and genuine overflow, while its cap and entropy bound remain in force. -/
theorem quantified_native_bin {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (C : Rival X) (b : X → Bool) (P Q : Measure (ℝ → X))
    (lp : hiddenLaw (rivalSkeleton C) P) {h L R W : ℝ} (hh : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (retimedRival C h hh)) Q) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (L0 : 0 ≤ L) (R0 : 0 ≤ R) (T0 : 0 < L + R) (slack : L + R < W)
    (k c hc u v z l r) {ε : ℝ≥0∞}
    (tv :
      eventTV ((idealFilm k c hc).map (gridPrefix ⌊W / h⌋₊ h L))
          ((P.map (nativeTape b h)).map (takeFrames ⌊W / h⌋₊)) ≤
        ε) :
    let target := idealFilm k c hc (directed k u v z L R (times l r))
    let rival := (Q.map (readWindow b 0 (L + R))) (windowTest k u v z L R (times l r))
    let e := ENNReal.ofReal (errorConstant W (L + R) * (h + 2 * Real.sqrt ((L + R) * h)))
    (target ≤ rival + ε + e ∧
        rival ≤ target + e + ε + poissonMeasure ((L + R) / h).toNNReal (Ioi ⌊W / h⌋₊)) ∧
      (∀ i, exits (retimedRival C h hh) i ≤ 1 / h) ∧
        dissipation (retimedRival C h hh) ≤ dissipation C := by
  obtain ⟨⟨fwd, back⟩, cap, contraction⟩ :=
    capped_observed_native_bin C b P Q lp hh lq L0 R0 T0 k c hc u v z l r tv
  have e := exact_budget hh T0 slack
  exact
    ⟨⟨fwd.trans (add_le_add_right e _),
        back.trans (add_le_add_left (add_le_add_left (add_le_add_right e _) _) _)⟩,
      cap, contraction⟩

end
end U12B143
