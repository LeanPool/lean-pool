/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZcResidualKernel

/-! Integrate the actual stopped tape on finite windows by its completed
boundary histories. Both its pending side and its terminal censor are
explicit; a crossing exactly at the endpoint uses the post-crossing color. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Bridge
open scoped ENNReal NNReal
variable {W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
/-- Replace the trace by a fixed color starting at the specified time. -/
def paint (s : ℝ) (b : Bool) (m : ℝ → Bool) (x : ℝ) := if s≤x then b else m x
/-- Evaluate a register-dependent duration row at a marked interval. -/
def rawRows (f : W → ℝ → ℝ≥0∞) (z : Marked W) :=
  f z.1 z.2
omit [Fintype W] in
theorem rawRows_meas [Finite W] {f : W → ℝ → ℝ≥0∞} (mf : ∀ u, Measurable (f u)) :
    Measurable (rawRows f) := by
  classical
  let := Fintype.ofFinite W
  apply measurable_from_prod_countable_right; intro u
  exact (mf u).comp measurable_coe_nnreal_real
variable (K : W → W → ℝ≥0∞) (f : W → ℝ → ℝ≥0∞) (c : W → Bool) (T : ℝ) (P : (ℝ → Bool) → ℝ≥0∞)
/-- Truncated continuation value of a tape for the supplied movie observable. -/
def vTape (n : ℕ) : Tape W→ℝ≥0∞ :=
  value (clockBase W) (regDraw K (rawRows f)) (advance c) Prod.fst T (fun h => P h.2.2) n
omit [Fintype W] in
theorem vTape_meas [Finite W] (mf : ∀ w, Measurable (f w)) (mP : Measurable P) (n : ℕ) :
    Measurable (vTape K f c T P n) := by
  classical
  let := Fintype.ofFinite W
  exact
    value_meas _ _ (regDraw_meas K _ (rawRows_meas mf)) (advance_meas c (measurable_of_countable _))
        measurable_fst (mP.comp (measurable_snd.comp measurable_snd)) n
/-- Integrate tape continuation after a positive waiting time with the supplied density. -/
def useTime (g : ℝ → ℝ≥0∞) (n : ℕ) (s : ℝ) (u : W) (m : ℝ → Bool) :=
  ∫⁻ d in Ioi (0:ℝ),g d*vTape K f c T P n (s+d,u,m)
theorem tape_row (mf : ∀ w, Measurable (f w)) (mP : Measurable P)
    (n : ℕ) (s : ℝ) (u : W) (m : ℝ → Bool) :
    row (clockBase W) (regDraw K (rawRows f)) (advance c) (vTape K f c T P n) (s,u,m)=
      ∑ w,K u w*useTime K f c T P (f w) n s w (paint s (c w) m) := by
  let h : Tape W := (s,u,m)
  let v := vTape K f c T P n
  have mv : Measurable v := vTape_meas K f c T P mf mP n
  have mg : Measurable (fun z : Marked W => regDraw K (rawRows f) (h,z)*v (advance c (h,z))) :=
    ((regDraw_meas K _ (rawRows_meas mf)).comp measurable_prodMk_left).mul
      (mv.comp ((advance_meas c (measurable_of_countable _)).comp measurable_prodMk_left))
  unfold row clockBase
  rw [lintegral_prod _ mg.aemeasurable,lintegral_count,tsum_fintype]
  apply Finset.sum_congr rfl;intro w _
  let b (d : ℝ) := f w d*v (s+d,w,paint s (c w) m)
  have mb : Measurable b := (mf w).mul (mv.comp (by fun_prop))
  change (∫⁻ d : ℝ≥0,(K u w*f w d)*v (s+(d:ℝ),w,paint s (c w) m) ∂clockVol)=_
  simp_rw [mul_assoc];change (∫⁻ d : ℝ≥0,K u w*b d ∂clockVol)=_
  rw [lintegral_const_mul (f:=fun d : ℝ≥0 => b d) _
    (mb.comp measurable_coe_nnreal_real),clock_test mb];rfl
/-- Abstract crossed-history unfolding, explicitly retaining its terminal
elapsed duration and all the paint operations. The first density g may be
the ordinary residual tail, rather than the fresh duration density. -/
def historyLaw (g : ℝ → ℝ≥0∞) : ℕ→ℝ→W→(ℝ→Bool)→ℝ≥0∞
  | 0,s,_,m => (∫⁻ d in Ioi (T-s),g d)*P m
  | n+1,s,u,m => (∫⁻ d in Ioi (T-s),g d)*P m +
      ∫⁻ d in Ioc 0 (T-s),g d*∑ w,K u w*historyLaw (f w) n (s+d) w (paint (s+d) (c w) m)
omit [Fintype W] [MeasurableSingletonClass W] in
theorem split_duration
    (n : ℕ) (s : ℝ) (hs : s ≤ T) (u : W) (m : ℝ → Bool) (g : ℝ → ℝ≥0∞) (mg : Measurable g) :
    useTime K f c T P g n s u m=
      (∫⁻ d in Ioi (T-s),g d)*P m + ∫⁻ d in Ioc 0 (T-s),g d*vTape K f c T P n (s+d,u,m) := by
  let U := T-s
  have hp : 0≤U := sub_nonneg.mpr hs
  have union : Ioi U ∪ Ioc 0 U=Ioi (0:ℝ) := by
    ext x;simp only [mem_union,mem_Ioi,mem_Ioc];constructor
    · rintro (h|h)
      · exact hp.trans_lt h
      · exact h.1
    · intro h
      by_cases e : x ≤ U
      · exact Or.inr ⟨h, e⟩
      · exact Or.inl (lt_of_not_ge e)
  have disj : Disjoint (Ioi U) (Ioc 0 U) := by
    apply disjoint_left.mpr;intro x hx hy;exact (not_lt_of_ge hy.2) hx
  unfold useTime
  rw [←union,lintegral_union measurableSet_Ioc disj]
  have stop (i : ℕ) : (∫⁻ d in Ioi U,g d*vTape K f c T P i (s+d,u,m))=
      (∫⁻ d in Ioi U,g d)*P m := by
    rw [←lintegral_mul_const _ mg]
    apply setLIntegral_congr_fun measurableSet_Ioi;intro d hd
    have hn : ¬s+d≤T := by dsimp [U] at hd; linarith [hd.out]
    cases i <;> simp [vTape,value,hn]
  rw [stop]
theorem capped_history (mf : ∀ w, Measurable (f w)) (mP : Measurable P)
    (n : ℕ) (s : ℝ) (hs : s ≤ T) (u : W) (m : ℝ → Bool) (g : ℝ → ℝ≥0∞) (mg : Measurable g) :
    useTime K f c T P g n s u m=historyLaw K f c T P g n s u m := by
  induction n generalizing s u m g with
  | zero =>
    rw [split_duration K f c T P 0 s hs u m g mg]
    let U := T-s
    have e : (∫⁻ d in Ioc 0 U,g d*vTape K f c T P 0 (s+d,u,m))=0 := by
      rw [←lintegral_zero (μ:=volume.restrict (Ioc 0 U))]
      apply setLIntegral_congr_fun measurableSet_Ioc;intro d hd
      have hn : s+d≤T := by dsimp [U] at hd;linarith [hd.2]
      simp [vTape,value,hn]
    rw [e,add_zero];rfl
  | succ n ih =>
    rw [split_duration K f c T P (n+1) s hs u m g mg,historyLaw];apply congrArg₂ (·+·) rfl
    apply setLIntegral_congr_fun measurableSet_Ioc;intro d hd
    have hn : s+d≤T := by linarith [hd.2]
    apply congrArg (g d*·)
    change (if s+d≤T then row _ _ _ _ _ else _)=_
    simp only [ite_true,hn];change row _ _ _ (vTape K f c T P n) (s+d,u,m)=_
    rw [tape_row K f c T P mf mP n]
    apply Finset.sum_congr rfl;intro w _;congr 1
    exact ih (s+d) hn w (paint (s+d) (c w) m) (f w) (mf w)
end A62U12.Path
