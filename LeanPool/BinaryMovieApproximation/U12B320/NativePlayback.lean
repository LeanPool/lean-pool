/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B320.DiscreteTape

/-! The CP63 word path played at the original retained physical epochs,
with complete native window-law equality on the coordinate sigma algebra.
The target-time change and local J1 convergence are separate. -/

@[expose] public section
namespace U12B320
open Set Function MeasureTheory ProbabilityTheory A62U12 A62U12.Path A62U12.Flow A62U12.Ideal
  U12B105 U12B136 U12B139 U12B206 U12B316
open scoped ENNReal NNReal
noncomputable section



variable {X : Type*} [MeasurableSpace X]

/-- Exact clock playback: tick (j) reads the (j)-th word of the
independently sampled stationary tape; there is no cap or extrapolation. -/
def tapePlayback (T : ℝ) (z : (ℝ → X) × Epochs) (t : Icc 0 T) : X :=
  z.1 (ticks T t z.2:ℝ)

theorem tape_playback_meas (T : ℝ) : Measurable (tapePlayback (X:=X) T) := by
  convert retimeHidden_meas (X:=X) T 1 using 1
  funext z t
  simp [tapePlayback,retimeHidden]

/-- Once the clock is observed, only its actual N+1 word states are
used. The type bound uses the literal count of the clock. -/
def fromFiniteTape (T : ℝ) (ω : Epochs) (q : Fin (ω.1 + 1) → X) (t : Icc 0 T) : X :=
  q ⟨ticks T t ω, Nat.lt_succ_of_le (ticks_le ..)⟩

theorem from_finite_tape_meas (T : ℝ) (ω : Epochs) : Measurable (fromFiniteTape (X:=X) T ω) :=
  Measurable.of_eval (fun _=>measurable_pi_apply _)

theorem playback_given_epochs (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (P : Measure (ℝ → PositiveWord (idealGrid k c hc h) m))
    (law : hiddenLaw (wordTapeSkeleton k c hc m h0 h1) P) (T : ℝ) (ω : Epochs) :
    P.map (fun f=>tapePlayback T (f,ω)) =
      (refreshedPathLaw (idealGrid k c hc h) m ω.1 (h^2)).map (fromFiniteTape T ω) := by
  rw [←tape_prefix_law k c hc h0 h1 P law ω.1,
    Measure.map_map (from_finite_tape_meas T ω) (tupleRead_meas _)]
  rfl

/-- The ordinary physical semigroup entry is exactly the true
expectation of the refreshed matrix power over one native count gap. -/
theorem word_poisson_gap (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    {d : ℝ} (d0 : 0 ≤ d) (x y : PositiveWord (idealGrid k c hc h) m) :
    let V := idealGrid k c hc h
    let K : Mat (PositiveWord V m) := Matrix.of (refreshedWord V m (h^2))
    (∫⁻ n : ℕ,ENNReal.ofReal ((K^n) x y) ∂poissonMeasure (d/h).toNNReal) =
      ENNReal.ofReal (propM (generatorQ (idealWordRival k c hc hm h0 h1)) d x y) := by
  dsimp only
  let V := idealGrid k c hc h
  let K : Mat (PositiveWord V m) := Matrix.of (refreshedWord V m (h^2))
  let u := d/h
  have u0 : 0≤u := div_nonneg d0 h0.le
  have uR : ((d/h).toNNReal:ℝ)=u := Real.coe_toNNReal _ u0
  have kn : ∀ a b,0≤K a b :=
    fun a b=>(refreshed_word_positive V m (show 0<h^2 by positivity) (pow_le_one₀ h0.le h1) a b).le
  have wn (n : ℕ) : 0≤poissonW u n := by unfold poissonW; positivity
  have H := ideal_word_uniformized k c hc hm h0 h1 d x y
  change HasSum (fun n=>poissonW u n*(K^n) x y) _ at H
  rw [lintegral_countable',←H.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (wn n) (ppow_nonneg K kn n x y)) H.summable]
  apply tsum_congr
  intro n
  rw [poissonMeasure_singleton,uR,ENNReal.ofReal_mul (wn n)]
  simp only [poissonW]
  rw [mul_div_assoc,mul_comm]

private theorem tape_partition_cylinder (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (P Q : Measure (ℝ → PositiveWord (idealGrid k c hc h) m))
    [IsFiniteMeasure P]
    (lp : hiddenLaw (wordTapeSkeleton k c hc m h0 h1) P)
    (lq : hiddenLaw (rivalSkeleton (idealWordRival k c hc hm h0 h1)) Q)
    {T : ℝ} (T0 : 0 < T) {r : ℕ} (a : Partition r T)
    (x : Fin (r + 2) → PositiveWord (idealGrid k c hc h) m) :
    (P.prod (epochLaw (T/h).toNNReal))
      {z | ∀ i,z.1 (ticks T (a.time i) z.2:ℝ)=x i} = Q (tupleRead a.time ⁻¹' {x}) := by
  let V := idealGrid k c hc h
  let Y := PositiveWord V m
  let K : Mat Y := Matrix.of (refreshedWord V m (h^2))
  let U : Set ((ℝ→Y)×Epochs) := {z | ∀ i,z.1 (ticks T (a.time i) z.2:ℝ)=x i}
  have mU : MeasurableSet U := by
    let ta (i : Fin (r+2)) : Icc 0 T :=
      ⟨a.time i,a.zero.symm.le.trans (a.monotone (Fin.zero_le _)),
        (a.monotone (Fin.le_last _)).trans_eq a.last⟩
    have read : Measurable (fun (f : Icc 0 T→Y) i=>f (ta i)) :=
      Measurable.of_eval (fun i=>measurable_pi_apply (ta i))
    have m : Measurable (fun z i=>tapePlayback T z (ta i)) :=
      read.comp (tape_playback_meas T)
    convert (measurableSet_singleton x).preimage m using 1
    ext z
    exact funext_iff.symm
  have eval (ω : Epochs) :
      P ((fun f=>(f,ω)) ⁻¹' U) =
        ENNReal.ofReal (wordPi V m (x 0)) *
          ∏ i,ENNReal.ofReal ((K^(gaps a ω i)) (x i.castSucc) (x i.succ)) := by
    let s (i : Fin (r+2)) := ticks T (a.time i) ω
    have e : (fun f=>(f,ω)) ⁻¹' U=tupleRead (fun i=>(s i:ℝ)) ⁻¹' {x} := by
      ext f
      exact funext_iff.symm
    have mono : Monotone s := fun i j ij=>ticks_mono T ω (a.monotone ij)
    rw [e,word_tape_tuple k c hc h0 h1 P lp s mono x]
    rfl
  have avg : (∫⁻ ω,P ((fun f=>(f,ω)) ⁻¹' U) ∂epochLaw (T/h).toNNReal)=
      ∫⁻ ω,ENNReal.ofReal (wordPi V m (x 0)) *
        ∏ i,ENNReal.ofReal ((K^(gaps a ω i)) (x i.castSucc) (x i.succ))
        ∂epochLaw (T/h).toNNReal := lintegral_congr eval
  change (P.prod (epochLaw (T/h).toNNReal)) U=_
  rw [Measure.prod_apply_symm mU,avg,native_tuple_mass _ Q lq a.time a.monotone x]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    gap_factor a T0 h (fun i n=>ENNReal.ofReal ((K^n) (x i.castSucc) (x i.succ)))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact word_poisson_gap k c hc hm h0 h1 (width_nonneg a i) _ _

/-- The actual infinite word tape played at the retained clock has the
native physical CTMC's **entire bounded-window coordinate law**. Its
finite ordered tests include both endpoints and repeated observations. -/
theorem native_word_window (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (P Q : Measure (ℝ → PositiveWord (idealGrid k c hc h) m))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (lp : hiddenLaw (wordTapeSkeleton k c hc m h0 h1) P)
    (lq : hiddenLaw (rivalSkeleton (idealWordRival k c hc hm h0 h1)) Q)
    {T : ℝ} (T0 : 0 < T) :
    ((P.prod (epochLaw (T/h).toNNReal)).map (tapePlayback T))=Q.map (windowHidden T) := by
  let Y := PositiveWord (idealGrid k c hc h) m
  let μ := (P.prod (epochLaw (T/h).toNNReal)).map (tapePlayback T)
  let ν := Q.map (windowHidden T)
  let M (I : Finset (Icc 0 T)) := ν.map (I.restrict (π:=fun _=>Y))
  have a0 : IsProjectiveLimit ν M := fun _=>rfl
  have b0 : IsProjectiveLimit μ M := by
    intro I
    let E := I.orderIsoOfFin rfl
    let mid (i : Fin I.card) : Icc 0 T := E i
    have mm : Monotone mid := fun _ _ e=>E.monotone e
    let a := closedPartition T0.le mid mm
    let ta (i : Fin (I.card+2)) : Icc 0 T :=
      ⟨a.time i,a.zero.symm.le.trans (a.monotone (Fin.zero_le _)),
        (a.monotone (Fin.le_last _)).trans_eq a.last⟩
    let tup (f : Icc 0 T→Y) (i : Fin (I.card+2)) : Y := f (ta i)
    have mt : Measurable tup := Measurable.of_eval (fun i=>measurable_pi_apply (ta i))
    have et : μ.map tup=ν.map tup := by
      apply Measure.ext_of_singleton
      intro x
      dsimp only [μ,ν]
      rw [Measure.map_map mt (tape_playback_meas T),Measure.map_map mt (windowHidden_meas T),
        Measure.map_apply (mt.comp (tape_playback_meas T)) (measurableSet_singleton x),
        Measure.map_apply (mt.comp (windowHidden_meas T)) (measurableSet_singleton x)]
      have e : (tup ∘ tapePlayback T) ⁻¹' {x}=
          {z | ∀ i,z.1 (ticks T (a.time i) z.2:ℝ)=x i} := by
        ext z
        exact funext_iff
      have f : tup ∘ windowHidden T=tupleRead a.time := rfl
      rw [e,f]
      exact tape_partition_cylinder k c hc hm h0 h1 P Q lp lq T0 a x
    let sel (f : Fin (I.card+2)→Y) (j : I) : Y := f (E.symm j).castSucc.succ
    have ms : Measurable sel := Measurable.of_eval (fun j=>measurable_pi_apply
      (E.symm j).castSucc.succ)
    have er : sel ∘ tup=I.restrict (π:=fun _=>Y) := by
      funext f j
      change f (ta (E.symm j).castSucc.succ)=f j.val
      apply congrArg f
      apply Subtype.ext
      exact (closedPartition_mid T0.le mid mm (E.symm j)).trans
        (congrArg (fun t : I=>((t.val:Icc 0 T):ℝ)) (E.apply_symm_apply j))
    change μ.map I.restrict=ν.map I.restrict
    rw [←er,←Measure.map_map ms mt,←Measure.map_map ms mt,et]
  exact IsProjectiveLimit.unique b0 a0

/-- Equality for the literal dyadic approximant's observed binary
window, obtained by projecting the native hidden-window identity. -/
theorem dyadic_observed_window (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (j : ℕ) (P : Measure (ℝ → ApproxWord k c hc j)) (Q : Measure (RegularPath
        (ApproxWord k c hc j)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (lp : hiddenLaw (wordTapeSkeleton k c hc (approximationLength j)
      (approximation_step_pos j) (approximation_step_le_one j)) P)
    (lq : hiddenLaw (rivalSkeleton (approximatingRival k c hc j)) (Q.map Subtype.val))
    {T : ℝ} (T0 : 0 < T) :
    let U := P.prod (epochLaw (T/approximationStep j).toNNReal)
    U.map (fun z t=>approxLabel k c hc j (tapePlayback T z t)) =
      Q.map (fun f (t : Icc 0 T)=>approxLabel k c hc j (f.val t)) := by
  dsimp only
  have msub : Measurable (Subtype.val : RegularPath
    (ApproxWord k c hc j)→_) := measurable_subtype_coe
  let shade (f : Icc 0 T→ApproxWord k c hc j) (t : Icc 0 T) := approxLabel k c hc j (f t)
  have mLabel : Measurable shade :=
    Measurable.of_eval (fun t=>(measurable_of_countable (approxLabel k c hc j)).comp
      (measurable_pi_apply t))
  have e := native_word_window k c hc (approximation_length_pos j)
    (approximation_step_pos j) (approximation_step_le_one j) P (Q.map Subtype.val) lp lq T0
  have f := congrArg (fun M : Measure (Icc 0 T→ApproxWord k c hc j)=>M.map shade) e
  rw [Measure.map_map mLabel (tape_playback_meas T),
    Measure.map_map mLabel (windowHidden_meas T),
    Measure.map_map (mLabel.comp (windowHidden_meas T)) msub] at f
  exact f

end
end U12B320
