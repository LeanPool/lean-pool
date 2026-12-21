/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.ObservedJoin

/-! Apply the physical selected-excursion Fisher lower bound to the native
proxy's exact two measured bins. Neither a rival peak nor its visible
intensity is bounded by the movie tolerance. -/

@[expose] public section
namespace U12B145
open Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Path A62U12.Family
open A62U12.Bridge
  U12B105 U12B134 U12B136 U12B139 U12B143
open scoped ENNReal NNReal
noncomputable section


/-- Real-valued mass gain of the flank and central-bin test. -/
def signal (k : ℕ) (u v z c : ℝ) : ℝ := (gain k u v z c).toReal

theorem signal_pos (k : ℕ) {u v z c : ℝ} (hu : 0 < u) (hv : u < v) (hz : 0 < z) :
    0<signal k u v z c :=
  ENNReal.toReal_pos (gain_pos k hu hv hz).ne' (gain_finite k u v z c)

theorem signal_eq (k : ℕ) {u v z c : ℝ} (hu : 0 < u) :
    signal k u v z c=u*perGuard k u v z c := by
  unfold signal perGuard
  field_simp

theorem signal_cast (k : ℕ) (u v z c : ℝ) :
    ENNReal.ofReal (signal k u v z c)=gain k u v z c :=
  ENNReal.ofReal_toReal (gain_finite k u v z c)

/-- Right observation reach shortened by half of `log 2`. -/
def shortRight (k : ℕ) (u v z c : ℝ) : ℝ :=
  outerR k u v z c-Real.log 2/2

theorem design_geometry (k : ℕ) {u v z c s : ℝ} (hc : Real.log (3 / 2) ≤ c)
    (hu : 0 < u) (hv : u < v) (hz : 0 < z) (hs : 0 < s) (hsmall : s < Real.log 2 / 2) :
    let L := reach k v z
    let R := shortRight k u v z c
    let W := L+outerR k u v z c
    0 ≤ L ∧ 0<R ∧ L+R<W ∧ u+(hi c+s)+reach k v z<R := by
  intro L R W
  have hv0 : 0 ≤ v := (hu.trans hv).le
  have L0 : 0 ≤ L := by dsimp [L,reach];positivity
  have c0 : 0 ≤ c := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)).trans hc
  have hB : 0 ≤ hi c := by unfold hi;linarith
  have w0 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have fit : u+(hi c+s)+reach k v z<R := by dsimp [R,shortRight,outerR];linarith only [hsmall]
  have R0 : 0<R := by
    change u+(hi c+s)+L<R at fit
    linarith only [fit,hu,hB,hs,L0]
  exact ⟨L0,R0,by dsimp [W,R,shortRight];linarith only [w0],fit⟩

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- A finite uncapped lower on the physical-time entropy of the true rival.
Only its finite deterministic grid law is used. The chosen resolution may be
the original epsilon-to-the-sixth, or the separate explicit quadratic grid. -/
theorem guarded_native_grid_price (C : Rival X) (b : X → Bool) (P : Measure (ℝ → X))
    [IsProbabilityMeasure P] (pl : hiddenLaw (rivalSkeleton C) P)
    (k c hc u v z s) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (hs : 0 < s) (hsmall : s < Real.log 2 / 2) (hB : 2 * s ≤ hi c)
    {h ε δ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (ε0 : 0 ≤ ε) (εsmall : ε < 1 / 2) (δ0 : 0 ≤ δ)
    (contrast : 16 * (ε + 2 * δ) ≤ signal k u v z c * s) :
    let L := reach k v z
    let R := shortRight k u v z c
    let W := L+outerR k u v z c
    eventTV ((idealFilm k c hc).map (gridPrefix ⌊W/h⌋₊ h L))
      ((P.map (nativeTape b h)).map (takeFrames ⌊W/h⌋₊)) ≤ ENNReal.ofReal ε →
    errorBudget h L R W ((L+R)/h).toNNReal ≤ ENNReal.ofReal δ →
    (hi c)^2*perGuard k u v z c/(2*s)-(2/u)*(1+Real.log (1/h))-3 ≤ dissipation C := by
  intro L R W tv budget
  obtain ⟨L0,R0,_,fit⟩ := design_geometry k hc hu hv hz hs hsmall
  have T0 : 0<L+R := add_pos_of_nonneg_of_pos L0 R0
  obtain ⟨o,ho⟩ := grid_has_color k c hc P b ⌊W/h⌋₊ h L ε εsmall tv false
  obtain ⟨i,hcolor⟩ := grid_has_color k c hc P b ⌊W/h⌋₊ h L ε εsmall tv true
  let C' := retimedRival C h hh
  obtain ⟨Q,qprob,ql,qstat,_⟩ := rival_cadlag_law C' o
  let _ : IsProbabilityMeasure Q := qprob
  let _ : IsProbabilityMeasure (Q.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr qprob
  let m := perGuard k u v z c
  let g := u*m*s
  have m0 : 0<m := perGuard_pos k hu hv hz
  have g0 : 0<g := mul_pos (mul_pos hu m0) hs
  have sig : signal k u v z c*s=g := by rw [signal_eq k hu]
  rw [sig] at contrast
  have Eq : gain k u v z c*ENNReal.ofReal s=ENNReal.ofReal g := by
    rw [←signal_cast,←ENNReal.ofReal_mul (signal_pos k hu hv hz).le,sig]
  have late0 : 0 ≤ hi c := by linarith only [hs,hB]
  have early0 : 0 ≤ hi c-s := by linarith only [hs,hB]
  have fitEarly : u+hi c+reach k v z ≤ R := by linarith only [fit,hs]
  have qTail := (exact_overflow_le_budget hh T0.le (W:=W)).trans budget
  obtain ⟨ze,zi⟩ := shortened_truth k c hc u v z s hu hv hcut hz hshort hs
    (by linarith only [hsmall,Real.log_pos (by norm_num : (1:ℝ)<2)]) le_rfl fit
  rw [Eq] at zi
  have proxy (l r : ℝ) := (capped_observed_native_bin C b P (Q.map Subtype.val) pl hh ql
      L0 R0.le T0 k c hc u v z l r tv).1
  have e := (proxy (hi c-s) (hi c)).2
  have f := (proxy (hi c) (hi c+s)).1
  rw [ze,zero_add,measured_nativeBin C' b Q ql qstat k hu.le hv.le hz.le early0
    (by linarith only [hs]) le_rfl fitEarly] at e
  rw [measured_nativeBin C' b Q ql qstat k hu.le hv.le hz.le late0
    (by linarith only [hs]) le_rfl fit.le] at f
  have la0 := nativeBin_nn C' b k hu.le hv.le hz.le late0 (by linarith only [hs] : hi c ≤ hi c+s)
  have E : nativeBin C' b k u v z hu.le hv.le hz.le (hi c-s) (hi c) ≤ ε+2*δ := by
    have H := e.trans (add_le_add (add_le_add_left budget _) qTail)
    rw [←ENNReal.ofReal_add δ0 ε0,←ENNReal.ofReal_add (add_nonneg δ0 ε0) δ0] at H
    have r := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg δ0 ε0) δ0)).mp H
    linarith only [r]
  have F : g ≤ nativeBin C' b k u v z hu.le hv.le hz.le (hi c) (hi c+s)+ε+δ := by
    have H := zi.trans (f.trans (add_le_add_right budget _))
    rw [←ENNReal.ofReal_add la0 ε0,←ENNReal.ofReal_add (add_nonneg la0 ε0) δ0] at H
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg la0 ε0) δ0)).mp H
  have Em : nativeBin C' b k u v z hu.le hv.le hz.le (hi c-s) (hi c) ≤ u*m*s/16 :=
    E.trans (by linarith only [contrast])
  have Fm : 9*(u*m*s)/16 ≤ nativeBin C' b k u v z hu.le hv.le hz.le (hi c) (hi c+s) := by
    linarith only [F,contrast,δ0,g0]
  have hΛ : 1 ≤ 1/h := (one_le_div hh).mpr h1
  have peak j : exits C' j ≤ 1/h := (retimed_exit_cap C hh j).trans (min_le_left ..)
  apply le_trans _ (native_poisson_proxy_entropy_contracts C hh)
  refine guarded_signal_lower C' b hΛ peak hu hs m0 hB o ho (⟨i,hcolor⟩ : Inside b)
    (fun j _=>nearGate (reversedRival C') b u v z k j)
    (fun j _=>near_bounds (reversedRival C') b hu.le hv.le hz.le k j) ?_
    (fun _ e=>nearGate C' b u v z k e)
    (fun _ e=>near_bounds C' b hu.le hv.le hz.le k e) Em Fm
  intro j _
  have p := physical_guard C' b hu.le hv.le hz.le k j
  unfold liveK at p
  rw [reverse_survival_is_guard] at p
  simpa [mul_comm] using (le_div_iff₀ (C'.positive j)).mp p

end
end U12B145
