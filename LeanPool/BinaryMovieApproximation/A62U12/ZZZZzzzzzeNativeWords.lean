/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzdRayWords

/-! Supports the binary-movie formalization, beginning with `wordMass`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (C
    : Rival X) (b : X → Bool)
open scoped Classical in
/-- Weight of the alternating duration-band word obtained by integrating successive color exits. -/
def wordMass (y : Bool) : List Band→X→ℝ≥0∞
  | [],_ => 1
  | q::ls,i => if h : region b y i=true then
    ∫⁻ r in Ioc 0 q.1,if r∈q.2 then ∑ e,ENNReal.ofReal (escapeK C
      (region b y) r ⟨i,h⟩ e)*wordMass (!y) ls e else 0 else 0
/-- Mass of observed movies passing the band word when pinned to state `x` at its origin. -/
def readMass (P : Measure (RegularPath X)) (a T : ℝ) (y : Bool) (ls : List Band) (x : X) :=
  pinned C P a x {f | hits T (observeReg b f) a y ls}
theorem budget_nonneg (ls : List Band) (vl : validWord ls) : 0≤budget ls := by
  apply List.sum_nonneg;intro r hr;obtain ⟨q,h,rfl⟩:=List.mem_map.mp hr;exact (vl q h).1
omit [DecidableEq X] in
theorem event_render (P : Measure (RegularPath X)) (a T : ℝ) (at' : a ≤ T) (y : Bool) (ls :
    List Band) (vl : validWord ls) (x : X) :
    readMass C b P a T y ls x=((pinned C P a x).map (ray
      (Icc a T) ∘ observeReg b)) (bandEvent a T y ls) := by
  classical
  rw [Measure.map_apply ((ray_meas _).comp (observeReg_meas _)) (bandEvent_meas _ _ _ _ vl)]
  unfold readMass;congr 1;ext f;exact (bandEvent_unclip a T at' y ls _).symm
open scoped Classical in
theorem actual_words (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (ls : List Band) (vl : validWord ls)
    (a T : ℝ) (y : Bool) (x : Inside (region b y)) (ha : 0 ≤ a) (room : a + budget ls ≤ T) :
    readMass C b P a T y ls x=wordMass C b y ls x := by
  classical
  induction ls generalizing a y with
  | nil =>
    simpa [readMass,hits,wordMass] using pinned_mass C P law a (x:X)
  | cons q ls ih =>
    let d:=region b y
    let A:=bandEvent a T y (q::ls)
    have vq:=vl q List.mem_cons_self
    have vt : validWord ls:=fun i hi => vl i (List.mem_cons_of_mem _ hi)
    have len : 0≤budget ls:=budget_nonneg ls vt
    have maxT : a+(q.1+budget ls)≤T:=by simpa [budget] using room
    have at' : a≤T:=by linarith [vq.1]
    have mA : MeasurableSet A:=bandEvent_meas _ _ _ _ vl
    have no : (fun _ : Icc a T => y)∉A:=by
      have e:=bandEvent_unclip a T at' y (q::ls) (fun _ => y)
      intro h;have neg:=(e.mp h).1;rw [seek_constant] at neg;exact lt_irrefl _ neg
    rw [event_render C b P a T at' y _ vl,actual_ray_law C d P law b y (in_region b
      y) a T at' x,_root_.add_apply,
      _root_.smul_apply,smul_eq_mul,Measure.dirac_apply' _ mA,Set.indicator_of_notMem no,
          mul_zero,zero_add,branches_value C d P b y a T x mA]
    simp only [wordMass,dite_eq_left x.property]
    let F (s : ℝ) := if s-a∈q.2 ∧ s-a≤q.1 then ∑ e,
        ENNReal.ofReal (escapeK C d (s-a) x e)*wordMass C b (!y) ls e else 0
    have localEq (s : ℝ) (hs : s∈Ioo a T) (e : X) :
        ENNReal.ofReal (escapeK C d (s-a) x e)*pinned C P s e ((fun f => ray (Icc a T)
          (spliceRead b y s f)) ⁻¹' A)=
        if s-a∈q.2 ∧ s-a≤q.1 then ENNReal.ofReal (escapeK C d
          (s-a) x e)*wordMass C b (!y) ls e else 0 := by
      by_cases same : d e=true
      · simp [escape_same C d _ x e same]
      have other : b e= !y:=by cases v : b e <;> cases y <;> simp_all [d,region]
      have rest : region b (!y) e=true:=by simp [region,other]
      have pin:=pinned_at C P s e
      by_cases hit : s-a∈q.2 ∧ s-a≤q.1
      · rw [ite_eq_left hit,←ih vt s (!y) ⟨e,rest⟩ (ha.trans hs.1.le) (by linarith [hit.2])]
        congr 1;apply measure_congr;filter_upwards [pin] with f hf
        rw [Set.mem_preimage];
        exact (band_splice b y ha hs e other f hf q ls).trans (by simp [hit.1,hit.2])
      · rw [ite_eq_right hit]
        have eq : pinned C P s e ((fun f => ray (Icc a T) (spliceRead b y s f)) ⁻¹' A)=0 := by
          rw [←measure_empty (μ:=pinned C P s e)];apply measure_congr
          filter_upwards [pin] with f hf;apply iff_false_intro
          intro h;have z:=(band_splice b y ha hs e other f hf q ls).mp h;exact hit ⟨z.1,z.2.1⟩
        rw [eq,mul_zero]
    have sumEq (s : ℝ) (hs : s∈Ioo a T) : (∑ e,ENNReal.ofReal (escapeK C d (s-a) x e)*
        pinned C P s e ((fun f => ray (Icc a T) (spliceRead b y s f)) ⁻¹' A))=F s := by
      simp_rw [localEq s hs];unfold F;split <;> simp_all
    unfold fluxInt
    have rEq : (volume.restrict (Ioc a T):Measure ℝ)=volume.restrict (Ioo a
      T):=(Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
    rw [rEq]
    calc
      _=∫⁻ s in Ioo a T,F s := setLIntegral_congr_fun measurableSet_Ioo sumEq
      _=∫⁻ r in Ioc 0 (T-a),F (r+a) := by rw [←rEq,shift_lintegral]
      _=∫⁻ r in Ioc 0 q.1,if r∈q.2 then ∑ e,ENNReal.ofReal (escapeK C d r x
        e)*wordMass C b (!y) ls e else 0 := by
        let G (r : ℝ):=if r∈q.2 then ∑ e,
            ENNReal.ofReal (escapeK C d r x e)*wordMass C b (!y) ls e else 0
        have cut (r : ℝ) (hr : r∈Ioc 0 (T-a)) : F (r+a)=(Ioc 0 q.1).indicator G r := by
          by_cases h:r≤q.1 <;> simp [F,G,h,hr.1]
        rw [setLIntegral_congr_fun measurableSet_Ioc cut,lintegral_indicator
          measurableSet_Ioc,Measure.restrict_restrict_of_subset]
        exact fun r h => ⟨h.1,by linarith [h.2]⟩

end A62U12.Ideal
