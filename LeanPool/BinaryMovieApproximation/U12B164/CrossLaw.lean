/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B164.Occupation
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzbFlipLaw

/-! The marked successor at a genuine next color crossing preserves the
stationary crossing intensity, from actual stopped movies. -/

@[expose] public section
namespace U12B164
open A62U12.Ideal MeasureTheory Set Filter
open A62U12.Path hiding flux
open scoped Topology ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

/-- Rate from the inside state to the specified destination, zero when it stays inside. -/
def crossRate (i : Inside d) (e : X) := if d e then 0 else C.rate i e

omit [DecidableEq X] in
theorem crossRate_nonneg (i : Inside d) (e : X) : 0≤crossRate C d i e := by
  unfold crossRate
  split
  · exact le_rfl
  · exact C.nonneg ..

/-- Density of an exit to `e` at a given age after a Palm entrance. -/
def crossDensity (t : ℝ) (e : X) :=
  ∑ i : Inside d,ageRow (palm C d) t i*crossRate C d i e

theorem crossDensity_eq (t : ℝ) (e : X) :
    crossDensity C d t e = ∑ i : Inside d, entering C d i * escapeK C d t i e := by
  have mk : killedQ (palm C d) = killedQ (priorPass C d) := by
    ext i j
    have h₁ : loss (palm C d) i = exits C i := color_loss C d _ _ i
    have h₂ : loss (priorPass C d) i = exits C i := color_loss C d _ _ i
    simp only [killedQ, h₁, h₂]
    rfl
  unfold crossDensity
  simp only [ageRow, palm_initial, mk, escapeK, liveK, crossRate, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem crossDensity_nonneg {t : ℝ} (ht : 0 ≤ t) (e : X) : 0≤crossDensity C d t e :=
  Finset.sum_nonneg (fun i _=>mul_nonneg (age_nonneg _ _ ht i) (crossRate_nonneg C d i e))

theorem crossDensity_cont (e : X) : Continuous (fun t=>crossDensity C d t e) :=
  continuous_finsetSum _ (fun i _=>(palm_age_cont C d i).mul continuous_const)

theorem crossDensity_integrable (e : X) : IntegrableOn (fun t=>crossDensity C d t e) (Ioi 0) :=
  integrable_finsetSum _ (fun i _=>(palm_age_integrable C d i).mul_const _)

/-- Exact all-time intensity per directed boundary edge, computed from the
actual live Palm row and physical exit hazard, before any mark is hidden. -/
theorem complete_cross_edge (i : Inside d) (e : X) :
    (∫ t in Ioi (0:ℝ),ageRow (palm C d) t i*crossRate C d i e)=
    if d e then 0 else flux C i e := by
  rw [integral_mul_const]
  change occ C d i*crossRate C d i e=_
  unfold crossRate
  cases h : d e
  · simp only [Bool.false_eq_true,ite_false]
    exact complete_cross_source C d i e h
  · simp

omit [DecidableEq X] in
theorem finite_sum_opposite {e : X} (he : d e = false) :
    (∑ i : Inside d,flux C i e)=entering C (opp d) ⟨e,by simp [opp,he]⟩ := by
  classical
  unfold entering
  calc
    _=(∑ i : Inside d,flux C i e)+(∑ i,if d i then 0 else flux C i e)-
      (∑ i,if d i then 0 else flux C i e) := by ring
    _=_ := by
      rw [palette_sum d (fun i=>flux C i e),←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases q : d i <;> simp [q,opp]

theorem full_marked_cross {e : X} (he : d e = false) :
    (∫ t in Ioi (0:ℝ),crossDensity C d t e)=entering C (opp d) ⟨e,by simp [opp,he]⟩ := by
  unfold crossDensity
  rw [integral_finsetSum _ (fun i _=>(palm_age_integrable C d i).mul_const _)]
  simpa [complete_cross_edge C d,he] using finite_sum_opposite C d he

variable [MeasurableSpace X] [MeasurableSingletonClass X]
variable (P : Measure (RegularPath X)) [IsProbabilityMeasure P]

/-- Entrance-weighted movie probability of detecting a specified exit destination and time
window. -/
def markedMovie (T : ℝ) (e : X) (E : Set ℝ) : ℝ≥0∞ :=
  ∑ i : Inside d,ENNReal.ofReal (entering C d i)*
    ((pinned C P 0 (i:X)).map (emitted d T i)) (caught T i e E)

/-- With the stationary crossing entrance intensities, the actual
finite measured native first-exit mark equals the restricted exit law.
The entrance intensity is not renormalized after the duration selection. -/
theorem native_marked_movie (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
    (T : ℝ) (hT : 0 ≤ T) (e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    markedMovie C d P T e E=
      ∫⁻ t in E ∩ Ioo 0 T, ENNReal.ofReal (crossDensity C d t e) := by
  unfold markedMovie
  simp_rw [stopped_clock C d P law T hT _ e mE]
  simp_rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [←lintegral_finsetSum]
  · apply setLIntegral_congr_fun (mE.inter measurableSet_Ioo)
    intro t ht
    change (∑ i : Inside d,ENNReal.ofReal (entering C d i)*ENNReal.ofReal (escapeK C d t i e))=_
    change _=ENNReal.ofReal (crossDensity C d t e)
    rw [crossDensity_eq,ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg
      (U12B161.entering_nonneg C d i) (escape_nn C d ht.2.1.le i e))]
    exact Finset.sum_congr rfl fun i _=> (ENNReal.ofReal_mul (U12B161.entering_nonneg C d i)).symm
  · intro i _
    exact (measurable_const.mul ((escape_cont C d i e).measurable.ennreal_ofReal))

/-- On the same actual movies expanded to an arbitrary positive horizon,
every destination mark exhausts to the opposite stationary entrance
intensity. This is an equality of observed successor masses, not a
spectral or approximate retiming claim. -/
theorem native_successor_complete (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
    (e : X) (he : d e = false) :
    Tendsto (fun T=>markedMovie C d P T e Set.univ) atTop
      (𝓝 (ENNReal.ofReal (entering C (opp d) ⟨e,by simp [opp,he]⟩))) := by
  have h := intervalIntegral_tendsto_integral_Ioi (μ:=volume) 0 (crossDensity_integrable C d
    e) tendsto_id
  rw [full_marked_cross C d he] at h
  have hz := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  apply hz.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  change ENNReal.ofReal (∫ t in 0..T,crossDensity C d t e)=markedMovie C d P T e Set.univ
  rw [native_marked_movie C d P law T hT e MeasurableSet.univ,univ_inter,
    intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal ((crossDensity_cont C d e).intervalIntegrable 0 T).1,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  exact crossDensity_nonneg C d ht.1.le e

end
end U12B164
