/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B172.Shear

/-! Exact fixed-count slices of the native ordered-gap integrals.
The first inter-jump wait is split with its revealed successor;
the final residual wait is neither discarded nor duplicated. -/

@[expose] public section
namespace U12B172
open Set MeasureTheory Function A62U12.Path
open scoped ENNReal
noncomputable section




variable {W : Type*} [MeasurableSpace W] [Fintype W] [MeasurableSingletonClass W]

/-- Finite list indexed by jump number of prior states and their holding times. -/
abbrev Prior (W : Type*) (n : ℕ) := Fin n→W×ℝ

omit [Fintype W] in
instance holdBase_sigma [Finite W] : SigmaFinite (U12B169.holdBase (X:=W)) := by
  let := Fintype.ofFinite W
  unfold U12B169.holdBase
  infer_instance

/-- Product reference law on the preceding state-duration pairs. -/
def priorRef (n : ℕ) : Measure (Prior W n) :=
  Measure.pi fun _=>U12B169.holdBase (X:=W)

omit [Fintype W] in
instance priorRef_sigma [Finite W] (n : ℕ) : SigmaFinite (priorRef (W:=W) n) := by
  let := Fintype.ofFinite W
  unfold priorRef
  infer_instance

/-- Total of all holding times recorded in the prior coordinates. -/
def spent {n : ℕ} (v : Prior W n) := ∑ i,(v i).2

/-- Read prior coordinates as a list of duration-and-destination pairs. -/
def records {n : ℕ} (v : Prior W n) : List (ℝ×W) :=
  List.ofFn fun i=>((v i).2,(v i).1)

omit [Fintype W] [MeasurableSingletonClass W] in
theorem spent_measurable {n : ℕ} : Measurable (spent (W:=W) (n:=n)) := by
  exact Finset.measurable_sum _ (fun i _=>(measurable_pi_apply i).snd)

omit [Fintype W] in
theorem spent_nonnegative [Finite W] (n : ℕ) : ∀ᵐ v ∂priorRef (W:=W) n,0≤spent v := by
  classical
  let := Fintype.ofFinite W
  have b : ∀ᵐ x ∂(U12B169.holdBase (X:=W)),0≤x.2 := by
    unfold U12B169.holdBase
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    exact Filter.Eventually.of_forall (fun _=> (ae_restrict_mem measurableSet_Ioi).mono
      (fun _ h=>h.le))
  filter_upwards [Filter.eventually_all.mpr (fun i : Fin n=>
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n=>U12B169.holdBase (X:=W)) (i:=i)).eventually b)]
    with z hz
  exact Finset.sum_nonneg fun i _=>hz i

/-- Integrate over prior durations with a positive terminal residual fixed by total time `t`. -/
def slice {n : ℕ} (f : Prior W n × ℝ → ℝ≥0∞) (t : ℝ) :=
  ∫⁻ v, if spent v < t then f (v, t - spent v) else 0 ∂priorRef n

omit [Fintype W] in
theorem slice_measurable [Finite W] {n : ℕ} {f : Prior W n × ℝ → ℝ≥0∞} (mf : Measurable f) :
    Measurable (slice f) := by
  let : Fintype W := Fintype.ofFinite W
  have h :
    Measurable
      (fun p : ℝ × Prior W n => if spent p.2 < p.1 then f (p.2, p.1 - spent p.2) else 0) :=
    Measurable.ite (measurableSet_lt (spent_measurable.comp measurable_snd) measurable_fst)
      (mf.comp
        (measurable_snd.prodMk (measurable_fst.sub (spent_measurable.comp measurable_snd))))
      measurable_const
  exact h.lintegral_prod_right' (ν := priorRef n)

omit [Fintype W] in
theorem slice_integrates [Finite W] {n : ℕ} {f : Prior W n × ℝ → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ t in Ioi (0 : ℝ), slice f t) = ∫⁻ v, f v ∂(priorRef n).prod positiveTime := by
  classical
  let := Fintype.ofFinite W
  exact
    (integrated_chart (priorRef n) spent_measurable (spent_nonnegative n) f mf).symm

/-- Prepend one state-duration pair to the prior coordinates. -/
def addHead {n : ℕ} (x : W × ℝ) (z : Prior W n) : Prior W (n+1) := Fin.cons x z

omit [Fintype W] [MeasurableSingletonClass W] in
theorem cons_measurable {n : ℕ} :
    Measurable (fun p : (W×ℝ)×Prior W n=>addHead p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

omit [Fintype W] [MeasurableSingletonClass W] in
theorem slice_zero {f : Prior W 0 × ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) :
    slice f t = f (Fin.elim0, t) := by
  unfold slice
  have eq (z : Prior W 0) : z = Fin.elim0 := Subsingleton.elim _ _
  simp only [spent, Finset.univ_eq_empty, Finset.sum_empty, ht, ite_true, sub_zero]
  simp_rw [eq]
  simp [priorRef]

omit [Fintype W] in
theorem slice_cut_zero [Finite W] {n : ℕ} (f : Prior W n × ℝ → ℝ≥0∞) {t : ℝ} (ht : t ≤ 0) :
    slice f t = 0 := by
  let : Fintype W := Fintype.ofFinite W
  unfold slice
  calc
    _ = ∫⁻ _v, (0 : ℝ≥0∞) ∂priorRef (W := W) n := by
      apply lintegral_congr_ae
      filter_upwards [spent_nonnegative (W := W) n] with z hz
      simp only [ite_eq_right (not_lt_of_ge (ht.trans hz))]
    _ = 0 := by simp

omit [Fintype W] in
theorem split_prior [Finite W] {n : ℕ} {f : Prior W (n + 1) → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ v,f v ∂priorRef (n+1))=
      ∫⁻ (e : W),(∫⁻ d in Ioi (0:ℝ),∫⁻ z,f (addHead (e,d) z) ∂priorRef n) ∂Measure.count := by
  let : Fintype W := Fintype.ofFinite W
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>W×ℝ) 0
  have hp : MeasurePreserving E (priorRef (n+1)) ((U12B169.holdBase (X:=W)).prod (priorRef n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>U12B169.holdBase (X:=W)) 0
  have eq (p : (W×ℝ)×Prior W n) : E.symm p=addHead p.1 p.2 := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [E,addHead]
    · simp [E,addHead]
  rw [hp.symm.lintegral_map_equiv f E.symm]
  have h : Measurable (fun p : (W×ℝ)×Prior W n=>f (E.symm p)) := mf.comp E.symm.measurable
  rw [lintegral_prod _ h.aemeasurable]
  simp_rw [eq]
  unfold U12B169.holdBase
  rw [lintegral_prod _]
  exact ((mf.comp cons_measurable).lintegral_prod_right' (ν:=priorRef n)).aemeasurable

omit [Fintype W] in
theorem prefix_slice_measurable [Finite W] {n : ℕ} {f : Prior W (n + 1) × ℝ → ℝ≥0∞}
    (mf : Measurable f) (t : ℝ) (e : W) :
    Measurable (fun d => slice (fun p => f (addHead (e, d) p.1, p.2)) (t - d)) := by
  let : Fintype W := Fintype.ofFinite W
  have g : Measurable (fun p : ℝ × Prior W n => addHead (e, p.1) p.2) :=
    cons_measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have sp : Measurable (fun p : ℝ × Prior W n => spent p.2) :=
    spent_measurable.comp measurable_snd
  have dif : Measurable (fun p : ℝ × Prior W n => t - p.1) :=
    measurable_const.sub measurable_fst
  have hm :
    Measurable
      (fun p : ℝ × Prior W n =>
        if spent p.2 < t - p.1 then f (addHead (e, p.1) p.2, t - p.1 - spent p.2) else 0) :=
    Measurable.ite (measurableSet_lt sp dif) (mf.comp (g.prodMk (dif.sub sp)))
      measurable_const
  exact hm.lintegral_prod_right' (ν := priorRef n)

theorem slice_step {n : ℕ} {f : Prior W (n + 1) × ℝ → ℝ≥0∞} (mf : Measurable f) (t : ℝ) :
    slice f t =
      ∫⁻ d in Ioc 0 t, ∑ e : W, slice (fun p => f (addHead (e, d) p.1, p.2)) (t - d) := by
  have m :
    Measurable (fun (v : Prior W (n + 1)) => if spent v < t then f (v, t - spent v) else 0) :=
    Measurable.ite (measurableSet_lt spent_measurable measurable_const)
      (mf.comp (measurable_id.prodMk (measurable_const.sub spent_measurable)))
      measurable_const
  rw [slice, split_prior m]
  have eq (e : W) (d : ℝ) :
    (∫⁻ z,
        if spent (addHead (e, d) z) < t then
          f (addHead (e, d) z, t - spent (addHead (e, d) z))
        else 0 ∂priorRef n) =
      slice (fun p => f (addHead (e, d) p.1, p.2)) (t - d) := by
    unfold slice
    apply lintegral_congr
    intro z
    have h : spent (addHead (e, d) z) = d + spent z := Fin.sum_univ_succ _
    rw [h, show t - (d + spent z) = t - d - spent z by ring]
    by_cases h0 : spent z < t - d
    · have p : d + spent z < t := by linarith
      simp only [ite_eq_left h0, ite_eq_left p]
    · have p : ¬d + spent z < t := by linarith
      simp only [ite_eq_right h0, ite_eq_right p]
  simp_rw [eq, lintegral_count, tsum_fintype]
  have h (e : W) :
    Measurable (fun d => slice (fun p => f (addHead (e, d) p.1, p.2)) (t - d)) :=
    prefix_slice_measurable mf t e
  rw [← lintegral_finsetSum _ (fun e _ => h e)]
  rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := 0) (b := t))]
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro d
  by_cases hd : 0 < d
  · rw [Set.indicator_of_mem (show d ∈ Ioi (0 : ℝ) from hd)]
    by_cases dt : d < t
    · rw [Set.indicator_of_mem (show d ∈ Ioo 0 t from ⟨hd, dt⟩)]
    · rw [Set.indicator_of_notMem (show d ∉ Ioo 0 t from fun p => dt p.2)]
      exact Finset.sum_eq_zero fun e _ => slice_cut_zero _ (sub_nonpos.mpr (le_of_not_gt dt))
  · rw [Set.indicator_of_notMem (show d ∉ Ioi (0 : ℝ) from hd),
      Set.indicator_of_notMem (show d ∉ Ioo 0 t from fun p => hd p.1)]

end
end U12B172
