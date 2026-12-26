/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzaStoppedRead
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzznMicroExit

/-! Supports the binary-movie formalization, beginning with `emitted`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (C
    : Rival X) (d : X → Bool)
/-- Observable flagged window cut directly from a regular path. -/
def emitted (T : ℝ) (seed : X) (f : RegularPath X) := ray (Icc 0 T) (observeReg (flagged d seed) f)
/-- Flagged occupancy record spliced to the false seed until the given restart time. -/
def restarted (T : ℝ) (seed : X) (s : ℝ) (f : RegularPath X) :=
  ray (Icc 0 T) (spliceRead (flagged d seed) (false,seed) s f)
omit [DecidableEq X] in
theorem pinned_at (P : Measure (RegularPath X)) (s : ℝ) (e : X) :
    ∀ᵐ f ∂pinned C P s e,f.val s=e := Measure.ae_smul_measure (ae_restrict_mem (μ:=P)
      (regPin_meas s e)) _
open scoped Classical in
/-- Exact changing-color stopped law, jointly with the revealed successor
microstate and any measurable filter on the movie. s=T is excluded by the
readout, harmless for the Lebesgue branch; the censored atom is not an exit. -/
theorem stopped_regeneration (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (T : ℝ) (hT : 0 ≤ T) (x : Inside d) (j :
      X)
    {E : Set ℝ} (mE : MeasurableSet E) {A : Set (Icc 0 T → Bool × X)} (mA : MeasurableSet A) :
    (pinned C P 0 (x:X)).map (emitted d T x) (caught T x j E ∩ A)=
    ∫⁻ s in Ioo 0 T,if s∈E then ENNReal.ofReal (escapeK C d s x j)*pinned C P s j (restarted d T x s
      ⁻¹' A) else 0 := by
  classical
  let M:=caught T (x:X) j E ∩ A
  let c:=flagged d (x:X);let y:= (false,(x:X))
  have cm (i : Inside d):c i=y := by simp [c,y,flagged,i.property]
  have me : MeasurableSet M:=(caught_meas _ _ _ mE).inter mA
  have no : (fun _ : Icc 0 T => y)∉M:=fun h => uncaught T (x:X) j E h.1
  change ((pinned C P 0 (x:X)).map (ray (Icc 0 T) ∘ observeReg c)) M=_
  rw [actual_ray_law C d P law c y cm _ _ hT x,_root_.add_apply,_root_.smul_apply,
      smul_eq_mul,Measure.dirac_apply' _ me,
    Set.indicator_of_notMem no,mul_zero,zero_add,branches_value C d P c y _ _ x me]
  unfold fluxInt;
  rw [←(Measure.restrict_congr_set (μ:=volume) (s:=Ioo 0 T) (t:=Ioc 0 T) Ioo_ae_eq_Ioc)]
  apply setLIntegral_congr_fun measurableSet_Ioo;intro s hs
  change (∑ e,ENNReal.ofReal (escapeK C d (s-0) x e)*pinned C P s e (restarted d T x s ⁻¹' M))=_
  rw [sub_zero]
  have term (e : X) :
      ENNReal.ofReal (escapeK C d s x e)*pinned C P s e (restarted d T x s ⁻¹' M)=
      if e=j ∧ s∈E then ENNReal.ofReal (escapeK C d s x e)*pinned C P s e (restarted d T x s ⁻¹'
        A) else 0 := by
    by_cases de : d e=true
    · simp [escape_same C d s x e de]
    have de' : d e=false := by simpa using de
    by_cases hit : e=j ∧ s∈E
    · rw [ite_eq_left hit];congr 1;apply measure_congr
      filter_upwards [pinned_at C P s e] with f hf
      change (restarted d T x s f∈caught T (x:X) j E ∧ restarted d T x s f∈A) ↔ _
      have z:= (caught_splice d T s hs (x:X) e j de' f hf E).mpr ⟨hit.2,hit.1⟩
      exact and_iff_right z
    · rw [ite_eq_right hit]
      have eq : (pinned C P s e) (restarted d T x s ⁻¹' M)=0 := by
        rw [←measure_empty (μ:=pinned C P s e)];apply measure_congr
        filter_upwards [pinned_at C P s e] with f hf
        apply iff_false_intro;intro h
        obtain ⟨hh,jj⟩:=(caught_splice d T s hs (x:X) e j de' f hf E).mp h.1
        exact hit ⟨jj,hh⟩
      rw [eq,mul_zero]
  simp_rw [term];by_cases h : s∈E <;> simp [h]
theorem stopped_clock (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (T : ℝ) (hT : 0 ≤ T) (x : Inside d) (j :
      X)
    {E : Set ℝ} (mE : MeasurableSet E) :
    (pinned C P 0 (x:X)).map (emitted d T x) (caught T x j E)=
    ∫⁻ s in E ∩ Ioo 0 T,ENNReal.ofReal (escapeK C d s x j) := by
  classical
  have h:=stopped_regeneration C d P law T hT x j mE MeasurableSet.univ
  simp only [inter_univ,preimage_univ,pinned_mass C P law,mul_one] at h
  rw [h,←Measure.restrict_restrict mE,←lintegral_indicator mE];rfl
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Match the marked native density to the exhausted microscopic inter-jump
races, including every invisible jump count. -/
theorem stopped_race_density (x : Inside d) (e : X) {s : ℝ} (hs : 0 ≤ s) :
    (⨆ n,positiveSimplex n s (fun ls r => ENNReal.ofReal (silentRoute C d
      (fun j => if j=e then 1 else 0) r x ls)))=
      ENNReal.ofReal (escapeK C d s x e) := by
  rw [exitD_microscopic C d (by intro j;split <;> norm_num) x hs,escape_pay];simp [mul_ite]

end A62U12.Ideal
