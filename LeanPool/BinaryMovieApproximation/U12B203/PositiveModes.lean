/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B203.CenterProjection

/-! Finite actual overlap, not a guessed spectral sign or a
rectangle-gate minorant, eliminates all nondecaying occupied modes. -/

@[expose] public section
namespace U12B203
open Set MeasureTheory Filter A62U12.Ideal A62U12.Flow U12B161 U12B169 U12B200 U12B197
open U12B179 U12B182 Matrix
open A62U12.Path hiding flux density
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

omit [DecidableEq X] in
theorem native_overlap_upper (d : X → Bool) (k : ℕ) {G : Set (Fin (2 * k - 1) → ℝ)}
    {D : Set ℝ} (mG : MeasurableSet G) (mD : MeasurableSet D) :
    selectedOverlap d k C G D ≤ U12B169.law C d k univ := by
  classical
  apply (Measure.le_iff.mp (matched_gate_overlap d k C mG) D mD).trans
  rw [selectedDuration, Measure.map_apply (center_measurable d k) mD,
    Measure.restrict_apply ((center_measurable d k) mD)]
  exact measure_mono (subset_univ _)

include law in
/-- Exact positive decay rates of the actual finite selected
central overlap, for arbitrary measurable common outward selector. -/
theorem native_positive_center_modes (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) :
    ∃ a lam : Inside (opp d)→ℝ,(∀ i,0≤a i) ∧ (∀ i,0<lam i) ∧
      ∀ t : ℝ,middleDensity C (opp d) (realFlankVector C d (2*k-1) G) t=
        ∑ i,a i*Real.exp (-lam i*t) := by
  let c := opp d
  let w := realFlankVector C d (2*k-1) G
  let K := U12B158.killedRoot (priorPass C c)
  obtain ⟨a,e,an,hw⟩:=U12B158.symmetric_exp_quadratic K
    (U12B158.killedRoot_symmetric (priorPass C c)) (fun x : Inside c=>w x)
  have kernel (t : ℝ) : middleDensity C c w t=∑ i,a i*Real.exp (e i*t) :=
    (center_quadratic C c w t).trans (hw t)
  have kill (i : Inside c) (hi : 0≤e i) : a i=0 := by
    by_contra ne
    have ap := lt_of_le_of_ne (an i) (Ne.symm ne)
    let r := ∑ j : Inside d,entering C d j
    let T := (r+1)/a i
    have tf : T*a i=r+1 := div_mul_cancel₀ _ ap.ne'
    have T0 : 0≤T := div_nonneg (by have p : 0<r := r0;linarith) ap.le
    have mass : U12B169.law C d k univ=ENNReal.ofReal r :=
      U12B188.original_held_total_mass C P law seed d k hk
    have mm : MeasurableSet (Ioo (0:ℝ) T) := measurableSet_Ioo
    have support : Ioo (0:ℝ) T∩Ioi 0=Ioo 0 T := inter_eq_left.mpr (fun t h=>h.1)
    have aeq : ENNReal.ofReal (a i*T)=∫⁻ _ : ℝ in Ioo 0 T,ENNReal.ofReal (a i) := by
      rw [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_mul (an i)]
    have lb : ENNReal.ofReal (a i*T)≤selectedOverlap d k C G (Ioo 0 T) := by
      rw [aeq,native_center_density C P law seed d hk mG mm,support]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) mm] with t ht
      apply ENNReal.ofReal_le_ofReal
      change a i≤middleDensity C c w t
      rw [kernel]
      refine (le_mul_of_one_le_right (an i) (Real.one_le_exp_iff.mpr
        (mul_nonneg hi ht.1.le))).trans ?_
      exact Finset.single_le_sum (f:=fun j=>a j*Real.exp (e j*t))
        (fun j _=>mul_nonneg (an j) (Real.exp_pos _).le) (Finset.mem_univ i)
    have ub := native_overlap_upper C d k mG mm
    rw [mass] at ub
    have p := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lb.trans ub)
    rw [ENNReal.toReal_ofReal (mul_nonneg (an i) T0),ENNReal.toReal_ofReal r0.le] at p
    linarith
  let lam (i : Inside c) := if e i<0 then -e i else 1
  refine ⟨a,lam,an,fun i=>?_,fun t=>?_⟩
  · by_cases p : e i<0
    · simp [lam,p,neg_pos.mpr p]
    · simp [lam,p]
  · change middleDensity C c w t=_
    rw [kernel]
    apply Finset.sum_congr rfl
    intro i _
    by_cases p : e i<0
    · simp [lam,p]
    · simp [kill i (le_of_not_gt p)]

end
end U12B203
