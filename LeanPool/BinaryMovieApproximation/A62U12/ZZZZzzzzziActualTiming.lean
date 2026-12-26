/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzhStencilWords

/-! Supports the binary-movie formalization, beginning with `pull_pin`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (C
    : Rival X) (b : X → Bool)
omit [DecidableEq X] in
theorem pull_pin (P : Measure (RegularPath X)) (a : ℝ) (x : X) {A : Set (ℝ → X)} (mA :
    MeasurableSet A) :
    ((P.map Subtype.val).restrict (pinPath a x)) A =
    ENNReal.ofReal (C.π x)*pinned C P a x (Subtype.val ⁻¹' A) := by
  rw [Measure.restrict_apply mA,Measure.map_apply measurable_subtypeVal (mA.inter
    (pinPath_meas ..)),
    pinned,_root_.smul_apply,smul_eq_mul,Measure.restrict_apply (mA.preimage
      measurable_subtypeVal),
    ←mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
      (C.positive x)).ne' ENNReal.ofReal_ne_top,one_mul]
  rfl
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem word_clock_cast (d : X → Bool) (eq : region b false = d) (x : Inside d)
    (U : ℝ) {E : Set ℝ} (me : MeasurableSet E) (ls : List Band) (w : X → ℝ)
    (nn : ∀ e, 0 ≤ w e) (tail : ∀ e, wordMass C b true ls e = ENNReal.ofReal (w e)) :
    wordMass C b false ((U,E)::ls) x=clockSlice U (fun t => exitD C d w t x) E := by
  subst d;exact word_clock C b false U E me ls x w nn tail
theorem read_false (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (d : X → Bool) (eq :
      region b false = d) (x : Inside d)
    (T : ℝ) (ls : List Band) (vl : validWord ls) (room : budget ls ≤ T) :
    readMass C b P 0 T false ls x=wordMass C b false ls x := by
  subst d;exact actual_words C b P law ls vl 0 T false x le_rfl (by simpa using room)
theorem word_cons_valid (q : Band) (l : List Band) (q0 : 0 ≤ q.1) (qm : MeasurableSet q.2) (hl :
    validWord l) :
    validWord (q::l) := by
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨q0, qm⟩
  · exact hl _ h
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem left_reflected (f : RegularPath X) (T : ℝ) (hT : 0 ≤ T) (k : ℕ) (u v z : ℝ) (E : Set ℝ) :
    reflection f.val∈ray (Iic 0) ⁻¹' leftOutcome b k u v z T univ E ↔
      hits T (observeReg b f) 0 false ((v,E)::flankWord u v z k) := by
  let g := backView b (ray (Iic 0) (reflection f.val))
  let m := observeReg b f
  have loc (t : ℝ) (ht : 0≤t) : g t=m t := by
    simp [g,m,backView,ray,reflection,observeReg,min_eq_right (neg_nonpos.mpr ht)]
  change (g∈leftRead k u v z T univ ∧ layer T g 1∈E ∩ Icc 0 v) ↔ _
  rw [leftRead_local loc ..,layer_local T
    (fun t ht _ => loc t ht),left_decode _ _ _ _ _ hT,left_word _ hT]
  tauto
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem right_actual (f : RegularPath X) (color : b (f.val 0) = false) (T : ℝ) (hT : 0 ≤ T)
    (k : ℕ) (u v z l r : ℝ) (E : Set ℝ) :
    f.val∈ray (Ici 0) ⁻¹' rightOutcome b k u v z T (times l r) E ↔
      hits T (observeReg b f) 0 false ((u,E)::spanBand l r::spanBand u v::flankWord u v z k) := by
  let g := nextView b (ray (Ici 0) f.val)
  let m := observeReg b f
  have loc (t : ℝ) (ht : 0≤t) : g t=m t := by simp [g,m,nextView,ray,observeReg,max_eq_right ht]
  change (g∈rightRead k u v z T (times l r) ∧ layer T g 1∈E ∩ Icc 0 u) ↔ _
  rw [rightRead_local loc ..,layer_local T
    (fun t ht _ => loc t ht),right_decode _ _ _ _ _ _ _ hT,right_word _ hT]
  change m 0=false at color
  tauto
theorem native_future_timing (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (k : ℕ) {u v z T l r : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (hl : 0 ≤ l) (hr : l ≤ r)
    (room : u + r + reach k v z ≤ T) : futureTiming C b (P.map Subtype.val) k u v z T l r := by
  intro x E me
  let A := ray (Ici 0) ⁻¹' rightOutcome b k u v z T (times l r) E
  let w := visit C b l r (nearGate C b u v z k)
  let ls := spanBand l r :: spanBand u v :: flankWord u v z k
  have v0 : 0 ≤ v := hu.trans hv
  have r0 : 0 ≤ r := hl.trans hr
  have hT : 0 ≤ T := by
    have hReach : 0 ≤ reach k v z := by unfold reach; positivity
    linarith
  have mA : MeasurableSet A := (ro_meas _ _ _ _ _ _ (times_meas ..) me).preimage (ray_meas _)
  have valid : validWord ((u, E) :: ls) :=
    word_cons_valid _ _ hu me
      (word_cons_valid _ _ r0 measurableSet_Ioc
        (word_cons_valid _ _ v0 measurableSet_Ioc (flank_valid v0 hz k)))
  have size : budget ((u, E) :: ls) ≤ T := by
    change u + (r + (v + budget (flankWord u v z k))) ≤ T
    rw [flank_budget]; unfold reach at room; nlinarith
  have bx : b x = false := by simpa [opp] using x.property
  change ((P.map Subtype.val).restrict (pinPath 0 (x : X))) A = ENNReal.ofReal (C.π x) * _
  rw [pull_pin C P _ _ mA]
  have eq :
    (pinned C P 0 (x : X)) (Subtype.val ⁻¹' A) = readMass C b P 0 T false ((u, E) :: ls) x := by
    apply measure_congr; filter_upwards [pinned_at C P 0 (x : X)] with f hf
    exact right_actual b f (by rw [hf]; exact bx) T hT k u v z l r E
  rw [eq, read_false C b P law _ (region_zero b) x T _ valid size]
  congr 1
  exact
    word_clock_cast C b _ (region_zero b) x u me ls w
      (fun e => (visit_bounds C b hl hr (near_bounds C b hu hv hz k) e).1)
      (central_value C b hu hv hz hl hr k)
theorem native_past_timing (P : Measure (RegularPath X))
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (k : ℕ) {u v z T : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (room : reach k v z ≤ T) :
    pastTiming C b (P.map Subtype.val) k u v z T := by
  intro x E me
  obtain ⟨Q,inst,hQ,_,_⟩:=rival_cadlag_law (reversedRival C) (x:X)
  let _ : IsProbabilityMeasure Q:=inst
  let A:=ray (Iic 0) ⁻¹' leftOutcome b k u v z T univ E
  let w:=farGate (reversedRival C) b u v z k
  let ls:=flankWord u v z k
  have v0 : 0≤v := hu.trans hv
  have hT : 0≤T := le_trans (by unfold reach;positivity) room
  have mA : MeasurableSet A:=(lo_meas _ _ _ _ _ _ MeasurableSet.univ me).preimage (ray_meas _)
  have valid : validWord ((v,E)::ls):=word_cons_valid _ _ v0 me (flank_valid v0 hz k)
  have size : budget ((v,E)::ls)≤T := by
    change v+budget ls≤T
    rw [show budget ls=(k:ℝ)*(z+v) from flank_budget ..];unfold reach at room;nlinarith
  have pin : reflection (X:=X) ⁻¹' pinPath 0 (x:X)=pinPath 0 (x:X) := by
    ext f;change f (-0)=x ↔ f 0=x;rw [neg_zero]
  change ((P.map Subtype.val).restrict (pinPath 0 (x:X))) A=ENNReal.ofReal (C.π x)*_
  rw [←native_reflection C (x:X) P Q law hQ,Measure.restrict_apply mA,
    Measure.map_apply reflection_meas (mA.inter (pinPath_meas ..)),preimage_inter,pin,
    ←Measure.restrict_apply (mA.preimage reflection_meas),pull_pin (reversedRival
      C) Q _ _ (mA.preimage reflection_meas)]
  have eq : Subtype.val ⁻¹' (reflection ⁻¹' A)={f : RegularPath X | hits T (observeReg b f) 0 false
    ((v,E)::ls)} := by
    ext f;exact left_reflected b f T hT k u v z E
  rw [eq]
  change ENNReal.ofReal (C.π x)*readMass (reversedRival C) b Q 0 T false ((v,E)::ls) x=_
  rw [read_false (reversedRival C) b Q hQ _ (region_zero b) x T _ valid size]
  congr 1
  exact word_clock_cast (reversedRival C) b _ (region_zero b) x v me ls w
    (fun e => (far_bounds (reversedRival C) b hu hv hz k e).1)
    (flank_value (reversedRival C) b hu hv hz k)

end A62U12.Ideal
