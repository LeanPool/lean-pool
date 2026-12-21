/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzjIdealEnvironment

/-! A single law on *all* signed crossing indices. Conditional durations are
sampled from the calibrated S2 rows, not from an imposed symmetric path law. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasurableSpace A62U12.Family A62U12.Bridge A62U12.Mark A62U12.Window MeasureTheory
  ProbabilityTheory Set
open scoped ENNReal NNReal
/-- Index of an ideal duration: a Boolean phase and an integer cycle number. -/
abbrev Ix := Bool × ℤ
/-- Assignment of a nonnegative duration to every phase and integer cycle. -/
abbrev Holds := Ix → ℝ≥0
variable (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
/-- Conditional holding-time measure for the supplied phase and emitted mark. -/
def dwell (b : Bool) (m : alphabet k b) := clockVol.withDensity (fun t => rawVisit (s2 k c hc b)
    (m,t))
instance (b : Bool) (m : alphabet k b) : IsProbabilityMeasure (dwell k c hc b m) where
  measure_univ := by
    rw [dwell,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact cond_mass (s2 k c hc b).prob (s2 k c hc b).meas m
      (by rw [s2_cal];have : Nonempty (alphabet k b) := ⟨m⟩;exact unif_pos _) rfl
/-- Word or parity mark read at the chosen phase and integer site. -/
def mark (w : Env k) (i : Ix) := readMark k i.1 (buffer k w i.2)
theorem mark_meas (i : Ix) : Measurable (fun w : Env k => buffer k w i.2) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)
/-- Duration distribution at a fixed site in the supplied word environment. -/
def siteLaw (w : Env k) (i : Ix) := dwell k c hc i.1 (mark k w i)
instance (w : Env k) (i : Ix) : IsProbabilityMeasure
    (siteLaw k c hc w i) := by unfold siteLaw;infer_instance
/-- Product distribution of all site durations conditional on the word environment. -/
def conditional (w : Env k) : Measure Holds := Measure.infinitePi (siteLaw k c hc w)
instance (w : Env k) : IsProbabilityMeasure
    (conditional k c hc w) := by unfold conditional;infer_instance
theorem conditional_meas : Measurable (conditional k c hc) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => isPiSystem_measurableSet) (by simp))
  rintro _ ⟨I,t,ht,rfl⟩
  have H (w : Env k) := Measure.infinitePi_pi (siteLaw k c hc w) (s:=I) (t:=t) (fun i _ => ht i
    (mem_univ i))
  simp only [conditional,H]
  apply Finset.measurable_fun_prod;intro i _
  exact (measurable_of_countable (fun v : Buffer k => dwell k c hc i.1 (readMark k i.1 v)
    (t i))).comp (mark_meas k i)
/-- Duration law obtained by averaging the conditional product over word environments. -/
def indexed : Measure Holds := (iid k).bind (conditional k c hc)
instance : IsProbabilityMeasure (indexed k c hc) where
  measure_univ := by
    rw [indexed, Measure.bind_apply MeasurableSet.univ (conditional_meas ..).aemeasurable];
    simp
theorem indexed_rectangle (I : Finset Ix) (t : Ix → Set ℝ≥0) (mt : ∀ i ∈ I, MeasurableSet (t i)) :
    indexed k c hc ((I:Set Ix).pi t) =
      ∫⁻ w,∏ i ∈ I,siteLaw k c hc w i (t i) ∂iid k := by
  rw [indexed,Measure.bind_apply (.pi I.countable_toSet mt) (conditional_meas ..).aemeasurable]
  exact lintegral_congr (fun w => Measure.infinitePi_pi _ mt)
theorem reindex_product {I X : Type*} [MeasurableSpace X] (e : Equiv.Perm I) (m : I → Measure X)
    [∀ i, IsProbabilityMeasure (m i)] :
    (Measure.infinitePi m).map (fun w i => w (e i))=Measure.infinitePi (fun i => m (e i)) := by
  have h := Measure.infinitePi_map_piCongrLeft (fun i => m (e i)) e.symm
  have q : (fun (w : I→X) i => w (e i)) = (MeasurableEquiv.piCongrLeft (fun _ :
    I => X) e.symm) := by
    funext w i; obtain ⟨j,
        rfl⟩ := e.symm.surjective i;rw [MeasurableEquiv.piCongrLeft_apply_apply];simp
  rw [q];simpa using h
theorem indexed_covariance (e : Equiv.Perm ℤ) (d : Equiv.Perm Ix)
    (H : ∀ w i, siteLaw k c hc (relabel e w) i = siteLaw k c hc w (d i)) :
    (indexed k c hc).map (fun v i => v (d i))=indexed k c hc := by
  have md : Measurable (fun (v : Holds) i => v
    (d i)) := Measurable.of_eval (fun _ => measurable_pi_apply _)
  rw [indexed,Measure.map_bind (conditional_meas ..).aemeasurable md.aemeasurable]
  have eq (w : Env k) : (conditional k c hc w).map (fun v i => v
    (d i))=conditional k c hc (relabel e w) := by
    rw [conditional,reindex_product,conditional];congr 1;funext i;exact (H w i).symm
  simp_rw [eq]
  rw [←Measure.bind_map (iid_permute k e).measurable.aemeasurable
    (conditional_meas ..).aemeasurable,(iid_permute k e).map_eq]
/-- Reflect integer sites, shifting by one extra site for the parity phase. -/
def refIx (z : ℤ) : Equiv.Perm Ix where
  toFun q := (q.1, if q.1 then z-q.2-1 else z-q.2)
  invFun q := (q.1, if q.1 then z-q.2-1 else z-q.2)
  left_inv := by rintro ⟨b,i⟩;cases b <;> simp; omega
  right_inv := by rintro ⟨b,i⟩;cases b <;> simp; omega
theorem indexed_reversal (z : ℤ) : (indexed k c hc).map (fun v i => v
    (refIx z i))=indexed k c hc := by
  apply indexed_covariance k c hc (reflect z);intro w i
  rcases i with ⟨b,i⟩;cases b
  · change dwell _ _ _ false (centerWord k _)=dwell _ _ _ false (centerWord k _)
    rw [buffer_center,buffer_center];rfl
  · exact congrArg (dwell k c hc true) (reflected_digit k z i w)
theorem indexed_shift (z : ℤ) : (indexed k c hc).map (fun v i => v (i.1,i.2+z))=indexed k c hc := by
  let e := Equiv.addRight z
  apply indexed_covariance k c hc e (Equiv.prodCongr (Equiv.refl Bool) e);intro w i
  rcases i with ⟨b,i⟩;cases b
  · change dwell _ _ _ false (centerWord k _)=dwell _ _ _ false (centerWord k _)
    rw [buffer_center,buffer_center];rfl
  · exact congrArg (dwell k c hc true) (shifted_digit k z i w)
end A62U12.Ideal
