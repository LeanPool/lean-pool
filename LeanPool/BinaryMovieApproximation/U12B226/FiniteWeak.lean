/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B226.WholeClockMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Finite (not necessarily probability) observed gate laws converge
weakly from continuity-set convergence. Zero selected mass is
handled separately, never normalized. -/

@[expose] public section
namespace U12B226
open Set Filter MeasureTheory U12B206 U12B209 U12B216 U12B220 U12B223
open scoped ENNReal NNReal Topology
noncomputable section




open scoped Classical in
theorem normalize_compact_apply (M : FiniteMeasure ℝ≥0∞) (nz : M ≠ 0) (D : Set ℝ≥0∞) :
    (M.normalize:Measure ℝ≥0∞) D=(↑(M.mass⁻¹:ℝ≥0):ℝ≥0∞)*(M:Measure ℝ≥0∞) D := by
  rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero M nz,Measure.coe_nnreal_smul_apply]

open scoped Classical in
theorem finite_weak_of_null_frontier (F : ℕ → FiniteMeasure ℝ≥0∞) (A : FiniteMeasure ℝ≥0∞)
    (H : ∀ {D : Set ℝ≥0∞}, MeasurableSet D → (A : Measure ℝ≥0∞) (frontier D) = 0 →
      Tendsto (fun n => (F n : Measure ℝ≥0∞) D) atTop (𝓝 ((A : Measure ℝ≥0∞) D))) :
    Tendsto F atTop (𝓝 A) := by
  have E := H (D:=univ) MeasurableSet.univ (by simp)
  have masses : Tendsto (fun n=>(F n).mass) atTop (𝓝 A.mass) :=
    (ENNReal.tendsto_toNNReal (measure_ne_top (A:Measure ℝ≥0∞) univ)).comp E
  by_cases MA : A=0
  · subst A
    simp only [FiniteMeasure.zero_mass] at masses
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass masses
  have nz := (A.mass_ne_zero_iff).mpr MA
  have V : ∀ᶠ n in atTop,F n≠0 := by
    have e := masses.eventually (isOpen_compl_singleton.mem_nhds
      (show A.mass∈({0}:Set ℝ≥0)ᶜ from nz))
    exact e.mono fun n h=>(FiniteMeasure.mass_ne_zero_iff _).mp h
  have C : ∀ {D : Set ℝ≥0∞},MeasurableSet D→(A.normalize:Measure ℝ≥0∞) (frontier D)=0→
      Tendsto (fun n=>((F n).normalize:Measure ℝ≥0∞) D) atTop (𝓝
        ((A.normalize:Measure ℝ≥0∞) D)) := by
    intro D mD Z
    have m0 : (↑(A.mass⁻¹:ℝ≥0):ℝ≥0∞)≠0 := by exact_mod_cast inv_ne_zero nz
    rw [normalize_compact_apply A MA] at Z
    have zz : (A:Measure ℝ≥0∞) (frontier D)=0 := (mul_eq_zero.mp Z).resolve_left m0
    have iC : ContinuousAt (fun s : ℝ≥0=>s⁻¹) A.mass := continuousAt_inv₀ nz
    have cm := (ENNReal.continuous_coe.continuousAt.tendsto.comp (iC.tendsto.comp masses))
    have lim := ENNReal.Tendsto.mul cm (Or.inl m0) (H mD zz) (Or.inr ENNReal.coe_ne_top)
    rw [normalize_compact_apply A MA]
    apply lim.congr'
    exact V.mono fun n zn=>(normalize_compact_apply (F n) zn D).symm
  have norm : Tendsto (fun n=>(F n).normalize) atTop (𝓝 A.normalize) :=
    tendsto_of_forall_isClosed_limsup_le' (limsup_measure_closed_le_of_forall_tendsto_measure C)
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass norm masses

open scoped Classical in
theorem selected_boundary_weak_test (V : Measure Film) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (fin : Integrable trueCount V) {q : ℝ} (q0 : 0 < q)
    (left : wholeMean V (2 * k - 1) (2 * k) (leftRead k ⁻¹' frontier G) = 0)
    (right : wholeMean V (2 * k - 1) (2 * k) (rightRead k ⁻¹' frontier G) = 0)
    {D : Set ℝ≥0∞} (zero : (selectedTimeFinite V hk mG fin q0 : Measure ℝ≥0∞) (frontier D) = 0) :
    wholeMean V (2*k-1) (2*k) (frontier (symmetricBinGate hk G (ENNReal.ofReal ⁻¹' D)))=0 := by
  let d : Set ℝ := ENNReal.ofReal ⁻¹' D
  let E := symmetricBinGate hk G (ENNReal.ofReal ⁻¹' frontier D)
  let B := symmetricBinGate hk G (frontier d)
  have mE : MeasurableSet E := symmetricBinGate_measurable hk mG
    (isClosed_frontier.measurableSet.preimage ENNReal.measurable_ofReal)
  have mB : MeasurableSet B := symmetricBinGate_measurable hk mG isClosed_frontier.measurableSet
  have inc : B⊆E := fun _ h=>⟨h.1,h.2.1,ENNReal.continuous_ofReal.frontier_preimage_subset D h.2.2⟩
  have z := selectedTimeMeasure_apply V hk mG (D:=frontier D) isClosed_frontier.measurableSet fin q0
  change selectedTimeMeasure V hk G q (frontier D)=0 at zero
  rw [zero] at z
  have ez : wholeMean V (2*k-1) (2*k) E=0 := by
    have z' := ENNReal.ofReal_eq_zero.mp z.symm
    change wholeMean V (2*k-1) (2*k) E/q≤0 at z'
    exact le_antisymm (by simpa only [zero_mul] using (div_le_iff₀ q0).mp z')
      (measured_whole_bounded V fin _ _ mE).1
  have le := measure_mono (μ:=stationaryPacketMeasure V (2*k-1) (2*k)) inc
  rw [stationaryPacketMeasure_apply V _ _ mB fin,stationaryPacketMeasure_apply V _ _ mE
    fin,ez,ENNReal.ofReal_zero] at le
  have bz : wholeMean V (2*k-1) (2*k) B=0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm le bot_le))
      (measured_whole_bounded V fin _ _ mB).1
  exact original_boundary_gives_joint V fin hk mG left right bz

end
end U12B226
