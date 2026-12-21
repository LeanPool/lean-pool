/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B136.Bins
public import LeanPool.BinaryMovieApproximation.U12B136.Clock
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzcGridTransfer

/-! Conditional Campbell bound integrated over the actual independent
Poisson retiming, and the measured comparison for the two guarded bins. -/

@[expose] public section
namespace U12B136
open Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Bridge A62U12.Path
  A62U12.Family
open scoped NNReal ENNReal
noncomputable section


/-- Initial finite block of a movie sampled on the shifted time lattice. -/
def gridPrefix (n : ℕ) (h L : ℝ) (f : Film) : Frames n :=
  takeFrames n (frameTape (fun t=>f (t-L)) h)

theorem prefix_meas (n : ℕ) (h L : ℝ) : Measurable (gridPrefix n h L) := by
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply (((i.val:ℕ):ℝ)*h-L)

/-- Pathwise cap on window-test error from the clock deviation and available padding. -/
def capBound (h L R W : ℝ) (ω : Epochs) : ℝ≥0∞ :=
  let δ := (clockSup (L+R) h ω).toReal
  if L+R+δ≤W then
    4 * ENNReal.ofReal (4*(h+δ)) +
      6 * (ENNReal.ofReal W * ENNReal.ofReal (4*(h+δ)))
  else 1

theorem capBound_meas (h L R W : ℝ) : Measurable (capBound h L R W) := by
  unfold capBound
  dsimp only
  have d : Measurable (fun ω=>(clockSup (L+R) h ω).toReal) :=
    (clockSup_meas _ _).ennreal_toReal
  have m : Measurable (fun ω=>ENNReal.ofReal (4*(h+(clockSup (L+R) h ω).toReal))) :=
    (d.const_add h |>.const_mul 4).ennreal_ofReal
  exact .ite (measurableSet_le (d.const_add _) measurable_const)
    ((m.const_mul _).add ((m.const_mul _).const_mul _)) measurable_const

/-- Samples on which the retimed finite movie and the underlying bin test disagree. -/
def mismatch (h L R W : ℝ) (k : ℕ) (u v z l r : ℝ) (b : Bool) : Set (OriginSpace × Epochs) :=
  let C := (fun x : OriginSpace×Epochs=> (gridPrefix ⌊W/h⌋₊ h L (paintAt true b x.1),x.2)) ⁻¹'
    limited ⌊W/h⌋₊ (L+R) (windowTest k u v z L R (times l r))
  let A := (fun x : OriginSpace×Epochs=>paintAt true b x.1) ⁻¹' directed k u v z L R (times l r)
  (C\A) ∪ (A\C)

theorem mismatch_meas (h L R W : ℝ) (k : ℕ) (u v z l r : ℝ) (b : Bool) :
    MeasurableSet (mismatch h L R W k u v z l r b) := by
  have mJ : MeasurableSet (times l r) := measurableSet_Ioc.preimage measurable_coe_nnreal_real
  have mF : Measurable (fun x : OriginSpace×Epochs=>paintAt true b x.1) := (paint_meas true
    b).comp measurable_fst
  have p := (prefix_meas ⌊W/h⌋₊ h L).comp mF
  have e := (limited_meas _ _ (windowTest_meas k u v z L R mJ)).preimage (p.prodMk measurable_snd)
  have a := (directed_meas k u v z L R mJ).preimage mF
  exact (e.diff a).union (a.diff e)

theorem conditional_error {h L R W : ℝ} (hh : 0 < h) (L0 : 0 ≤ L) (R0 : 0 ≤ R)
    (k c hc u v z l r) (ω : Epochs) (ok : strictEpochs (L + R) ω) :
    (2:ℝ≥0∞)⁻¹*(ordinary k c hc false) ((fun p=>(p,ω)) ⁻¹' mismatch h L R W k u v z l r false) +
    (2:ℝ≥0∞)⁻¹*(ordinary k c hc true) ((fun p=>(p,ω)) ⁻¹' mismatch h L R W k u v z l r true)
      ≤ capBound h L R W ω := by
  let δ := (clockSup (L+R) h ω).toReal
  let d := 2*(h+δ)
  let B := binBad L R W u v z l r d
  have δ0 : 0≤δ := ENNReal.toReal_nonneg
  unfold capBound
  dsimp only
  split
  next margin =>
    have dev (t : ℝ) (ht : t∈Icc 0 (L+R)) : |(ticks (L+R) t ω:ℝ)*h-t|≤δ :=
      deviation_control (add_nonneg L0 R0) hh.le ω t ht
    have incl (b : Bool) : (ordinary k c hc b) ((fun p=>(p,ω)) ⁻¹' mismatch h L R W k u v z l r b)
        ≤ (ordinary k c hc b) B := by
      apply measure_mono_ae
      filter_upwards [physical_good k c hc b,ae_restrict_mem
        (μ:=(atCross k c hc b).prod volume) inside_meas]
        with p pg pi m
      by_contra no
      have e := actual_clipped_bin_stable hh L0 R0 margin ω ok dev p pg pi k u v z l r no b
      change (_ ∧ ¬ _) ∨ (_ ∧ ¬ _) at m
      exact m.elim (fun a=>a.2 (e.mp a.1)) (fun a=>a.2 (e.mpr a.1))
    apply (add_le_add (mul_le_mul_right (incl false) _) (mul_le_mul_right (incl true) _)).trans
    have eq : (mixedOrd k c hc) B=
        (2:ℝ≥0∞)⁻¹*ordinary k c hc false B+(2:ℝ≥0∞)⁻¹*ordinary k c hc true B := by
      rw [ordinary_mixture,_root_.add_apply,_root_.smul_apply,_root_.smul_apply]
      rfl
    rw [←eq]
    have width : volume (Icc (-L) (W-L))=ENNReal.ofReal W := by
      rw [Real.volume_Icc,show W-L-(-L)=W by ring]
    have ends4 : (ends L R u).card≤4 := by
      unfold ends
      have S {x : ℝ} {s : Finset ℝ} {n : ℕ} (hn : s.card≤n) : (insert x s).card≤n+1 :=
        (Finset.card_insert_le ..).trans (Nat.add_le_add_right hn 1)
      exact S (S (S (by simp)))
    have cuts6 : (cuts u v z l r).card≤6 := by
      unfold cuts
      have S {x : ℝ} {s : Finset ℝ} {n : ℕ} (hn : s.card≤n) : (insert x s).card≤n+1 :=
        (Finset.card_insert_le ..).trans (Nat.add_le_add_right hn 1)
      exact S (S (S (S (S (by simp)))))
    apply (boundaryBad_bound k c hc measurableSet_Icc (ends L R u) (cuts u v z l r) d).trans
    rw [width,show 2*d=4*(h+δ) by dsimp [d];ring]
    exact add_le_add (mul_le_mul_left (by exact_mod_cast ends4) _)
      (mul_le_mul_left (by exact_mod_cast cuts6) _)
  next =>
    have one (b : Bool) (A : Set OriginSpace) : ordinary k c hc b A≤1 := prob_le_one
    exact (add_le_add (mul_le_mul_right (one _ _) _) (mul_le_mul_right (one _ _) _)).trans
      (by rw [mul_one,←two_mul, mul_comm, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top])

/-- Mean of the pathwise error cap under the sampled epoch law. -/
def errorBudget (h L R W : ℝ) (rate : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω,capBound h L R W ω ∂epochLaw rate

/-- Independence makes the expectation of the trajectory displacement sufficient;
no deterministic high-probability cutoff or additional power of the error is used. -/
theorem errorBudget_le_expected {h L R W : ℝ} (hh : 0 < h) (T0 : 0 ≤ L + R)
    (slack : L + R < W) (rate : ℝ≥0) :
    errorBudget h L R W rate ≤
      ENNReal.ofReal (16+24*W+(W-(L+R))⁻¹) *
        (ENNReal.ofReal h+∫⁻ ω,clockSup (L+R) h ω ∂epochLaw rate) := by
  let T := L+R
  let C := 16+24*W+(W-T)⁻¹
  have W0 : 0≤W := T0.trans slack.le
  have s0 : 0<W-T := sub_pos.mpr slack
  have C0 : 0≤C := by dsimp [C]; positivity
  have maj (ω : Epochs) : capBound h L R W ω ≤
      ENNReal.ofReal C * (ENNReal.ofReal h+clockSup T h ω) := by
    let δ := (clockSup T h ω).toReal
    have δ0 : 0≤δ := ENNReal.toReal_nonneg
    have D0 : 0≤h+δ := add_nonneg hh.le δ0
    have fin : clockSup T h ω≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (clockSup_finite T0
      hh.le ω)
    have restore : ENNReal.ofReal δ=clockSup T h ω := ENNReal.ofReal_toReal fin
    rw [←restore,←ENNReal.ofReal_add hh.le δ0,←ENNReal.ofReal_mul C0]
    unfold capBound
    dsimp only
    split
    next =>
      have h4 : 0≤4*(h+δ) := by positivity
      have hW : 0≤W*(4*(h+δ)) := mul_nonneg W0 h4
      have e1 : (4:ℝ≥0∞)*ENNReal.ofReal (4*(h+δ))=ENNReal.ofReal (4*(4*(h+δ))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
        norm_num
      have e2 : (6:ℝ≥0∞)*(ENNReal.ofReal W*ENNReal.ofReal (4*(h+δ)))=
          ENNReal.ofReal (6*(W*(4*(h+δ)))) := by
        rw [←ENNReal.ofReal_mul W0,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6)]
        norm_num
      change (4:ℝ≥0∞)*ENNReal.ofReal (4*(h+δ))+
        6*(ENNReal.ofReal W*ENNReal.ofReal (4*(h+δ))) ≤ _
      rw [e1,e2,←ENNReal.ofReal_add (mul_nonneg (by norm_num) h4) (mul_nonneg (by norm_num) hW)]
      apply ENNReal.ofReal_le_ofReal
      have extra := mul_nonneg (inv_nonneg.mpr s0.le) D0
      dsimp only [C]
      nlinarith only [extra]
    next no =>
      have e : W-T≤h+δ := by change ¬T+δ≤W at no; linarith only [lt_of_not_ge no,hh]
      have one : 1≤(W-T)⁻¹*(h+δ) := by
        rw [←div_eq_inv_mul]
        exact (one_le_div s0).mpr e
      have rest := mul_nonneg (show 0≤16+24*W by positivity) D0
      have z : 1≤C*(h+δ) := by dsimp only [C]; nlinarith only [one,rest]
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal z
  calc
    _≤∫⁻ ω,ENNReal.ofReal C*(ENNReal.ofReal h+clockSup T h ω) ∂epochLaw rate := lintegral_mono maj
    _=_ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left
        measurable_const,lintegral_const]
      simp only [measure_univ, mul_one]
      rfl

theorem joint_error {h L R W : ℝ} (hh : 0 < h) (L0 : 0 ≤ L) (R0 : 0 ≤ R) (T0 : 0 < L + R)
    (k c hc u v z l r) (rate : ℝ≥0) :
    (2 : ℝ≥0∞)⁻¹ *
          ((ordinary k c hc false).prod (epochLaw rate))
            (mismatch h L R W k u v z l r false) +
        (2 : ℝ≥0∞)⁻¹ *
          ((ordinary k c hc true).prod (epochLaw rate)) (mismatch h L R W k u v z l r true) ≤
      errorBudget h L R W rate := by
  have m (b : Bool) := (mismatch_meas h L R W k u v z l r b)
  rw [Measure.prod_apply_symm (m false), Measure.prod_apply_symm (m true)]
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp)]
  rw [← lintegral_add_left]
  · apply lintegral_mono_ae
    filter_upwards [strict_epoch_ae T0 rate] with ω ok
    exact conditional_error hh L0 R0 k c hc u v z l r ω ok
  · exact (measurable_measure_prodMk_right (m false)).const_mul _


/-- This compares the actual data operation on a finite grid of the ideal
film with the corresponding true two-sided film event. The expectation is
over the original independent clock, not a separately imposed deterministic
accuracy of the clock. The lemma is uniform in the chosen bin endpoints. -/
theorem observed_stability {h L R W : ℝ} (hh : 0 < h) (L0 : 0 ≤ L) (R0 : 0 ≤ R)
    (T0 : 0 < L + R) (k c hc u v z l r) (rate : ℝ≥0) :
    let clipped :=
      (((idealFilm k c hc).map (gridPrefix ⌊W / h⌋₊ h L)).prod (epochLaw rate))
        (limited ⌊W / h⌋₊ (L + R) (windowTest k u v z L R (times l r)))
    let trueP := idealFilm k c hc (directed k u v z L R (times l r))
    clipped ≤ trueP + errorBudget h L R W rate ∧ trueP ≤ clipped + errorBudget h L R W rate := by
  let n := ⌊W / h⌋₊
  let A := directed k u v z L R (times l r)
  let D := limited n (L + R) (windowTest k u v z L R (times l r))
  let sc : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  let ν := epochLaw rate
  let P := idealFilm k c hc
  let cp := ((P.map (gridPrefix n h L)).prod ν) D
  let tp := P A
  have mJ : MeasurableSet (times l r) := measurableSet_Ioc.preimage measurable_coe_nnreal_real
  have mA : MeasurableSet A := directed_meas k u v z L R mJ
  have mD : MeasurableSet D := limited_meas _ _ (windowTest_meas k u v z L R mJ)
  let μ (b : Bool) := (ordinary k c hc b).prod ν
  let a (b : Bool) := (fun x : OriginSpace × Epochs => paintAt true b x.1) ⁻¹' A
  let d (b : Bool) :=
    (fun x : OriginSpace × Epochs => (gridPrefix n h L (paintAt true b x.1), x.2)) ⁻¹' D
  let bErr (b : Bool) := mismatch h L R W k u v z l r b
  have wt (b : Bool) : μ b (a b) = phaseFilm k c hc b A := by
    have eq : a b = (paintAt true b ⁻¹' A) ×ˢ (univ : Set Epochs) := by ext; simp [a]
    rw [eq, phaseFilm, Measure.map_apply (paint_meas ..) mA, Measure.prod_prod]; simp [ν]
  have wc (b : Bool) : μ b (d b) = (((phaseFilm k c hc b).map (gridPrefix n h L)).prod ν) D := by
    have f := (prefix_meas n h L).comp (paint_meas true b)
    rw [phaseFilm, Measure.map_map (prefix_meas n h L) (paint_meas ..), ←
      Measure.map_id (μ := ν), Measure.map_prod_map _ _ f measurable_id,
      Measure.map_apply (f.prodMap measurable_id) mD]
    exact rfl
  have cp_eq : cp = sc * μ false (d false) + sc * μ true (d true) := by
    dsimp only [cp, P]
    rw [idealFilm, Measure.map_add _ _ (prefix_meas n h L),
      Measure.map_smul _ (prefix_meas n h L).aemeasurable,
      Measure.map_smul _ (prefix_meas n h L).aemeasurable, Measure.add_prod,
      Measure.prod_smul_left, Measure.prod_smul_left, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, wc, wc]
    rfl
  have tp_eq : tp = sc * μ false (a false) + sc * μ true (a true) := by
    dsimp only [tp, P]
    rw [idealFilm, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, wt, wt]
    rfl
  have incl₁ (b : Bool) : d b ⊆ a b ∪ bErr b := by
    intro x h
    by_cases a' : x ∈ a b
    · exact Or.inl a'
    · exact Or.inr (Or.inl ⟨h, a'⟩)
  have incl₂ (b : Bool) : a b ⊆ d b ∪ bErr b := by
    intro x h
    by_cases d' : x ∈ d b
    · exact Or.inl d'
    · exact Or.inr (Or.inr ⟨h, d'⟩)
  have join (X Y : Bool → Set (OriginSpace × Epochs)) (incl : ∀ b, X b ⊆ Y b ∪ bErr b) :
    sc * μ false (X false) + sc * μ true (X true) ≤
      sc * μ false (Y false) + sc * μ true (Y true) + errorBudget h L R W rate := by
    have s (b : Bool) :=
      (measure_mono (μ := μ b) (incl b)).trans (measure_union_le (Y b) (bErr b))
    calc
      _ ≤ _ := add_le_add (mul_le_mul_right (s false) sc) (mul_le_mul_right (s true) sc)
      _ =
          (sc * μ false (Y false) + sc * μ true (Y true)) +
            (sc * μ false (bErr false) + sc * μ true (bErr true)) :=
        by simp only [mul_add]; ac_rfl
      _ ≤ _ := by
        apply add_le_add_right
        exact joint_error hh L0 R0 T0 k c hc u v z l r rate
  change cp ≤ tp + errorBudget h L R W rate ∧ tp ≤ cp + errorBudget h L R W rate
  rw [cp_eq, tp_eq]
  exact ⟨join d a incl₁, join a d incl₂⟩

/-- Measured ideal bin versus the untruncated playback competitor, using the
same observation kernel and the genuine Poisson overflow. -/
theorem observed_versus_full {h L R W : ℝ} (hh : 0 < h) (L0 : 0 ≤ L) (R0 : 0 ≤ R)
    (T0 : 0 < L + R) (k c hc u v z l r) (rate : ℝ≥0) (Q : Measure (ℕ → Bool))
    [IsProbabilityMeasure Q] {ε : ℝ≥0∞}
    (tv :
      eventTV ((idealFilm k c hc).map (gridPrefix ⌊W / h⌋₊ h L))
          (Q.map (takeFrames ⌊W / h⌋₊)) ≤
        ε) :
    let target := idealFilm k c hc (directed k u v z L R (times l r))
    let rival :=
      (Q.prod (epochLaw rate)) (fullPlay (L + R) ⁻¹' windowTest k u v z L R (times l r))
    let e := errorBudget h L R W rate
    target ≤ rival + ε + e ∧ rival ≤ target + e + ε + poissonMeasure rate (Ioi ⌊W / h⌋₊) := by
  let P := (idealFilm k c hc).map (gridPrefix ⌊W / h⌋₊ h L)
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (prefix_meas ..).aemeasurable).mpr inferInstance
  have mJ : MeasurableSet (times l r) := measurableSet_Ioc.preimage measurable_coe_nnreal_real
  obtain ⟨a, b⟩ := observed_stability hh L0 R0 T0 k c hc u v z l r rate
  obtain ⟨c', d'⟩ :=
    grid_full_range ⌊W / h⌋₊ (L + R) rate P Q tv _ (windowTest_meas k u v z L R mJ)
  dsimp only
  exact ⟨b.trans (add_le_add_left c' _), d'.trans (add_le_add_left (add_le_add_left a _) _)⟩

end
end U12B136
