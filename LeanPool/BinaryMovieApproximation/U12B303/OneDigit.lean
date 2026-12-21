/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B303.Campbell
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzaEdgeEvidence

/-! Literal S2 one-digit (native parameter zero) parity selector. In
this case no auxiliary restrictions on the intervening holds exist. -/

@[expose] public section
namespace U12B303
open Set Filter MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path A62U12.Mark
noncomputable section



open scoped Classical ENNReal NNReal in
/-- Require both immediate flanks to pass the fixed log-two time test and the central length to
lie in `J`. -/
def oneDigitGate (J : Set ℝ≥0) : Set Lengths :=
  {v | v (-1)∈times 0 (Real.log 2) ∧ v 1∈times 0 (Real.log 2) ∧ v 0∈J}

open scoped Classical ENNReal NNReal in
theorem oneDigit_gate_meas {J : Set ℝ≥0} (mJ : MeasurableSet J) : MeasurableSet (oneDigitGate J) :=
  ((times_meas ..).preimage (measurable_pi_apply (-1))).inter
    (((times_meas ..).preimage (measurable_pi_apply 1)).inter (mJ.preimage (measurable_pi_apply 0)))

open scoped Classical ENNReal NNReal in
private theorem one_digit_flank (c : ℝ) (J : Set ℝ≥0) :
    center true ⁻¹' oneDigitGate J=flankRect 0 0 (Real.log 2) (lo c) J := by
  have S : selected (flankA 0) (insert 0 (flankB 0))=
      ({(false,0),(false,1),(true,0)} : Finset Ix) := by decide
  ext w
  change w (slot true (-1))∈times 0 (Real.log 2) ∧
     w (slot true 1)∈times 0 (Real.log 2) ∧ w (slot true 0)∈J ↔
       w ∈ ((selected (flankA 0) (insert 0 (flankB 0)) : Finset Ix):Set Ix).pi _
  rw [show slot true (-1)=(false,0) by decide,show slot true 1=(false,1) by decide,
    show slot true 0=(true,0) by decide,S]
  simp [gateCells]

open scoped Classical ENNReal NNReal in
private theorem exp_native_bin (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) :
    expLaw (times l r)=ENNReal.ofReal (Real.exp (-l)-Real.exp (-r)) := by
  rw [expLaw,withDensity_apply _ (times_meas ..),clockVol,
    setLIntegral_map (times_meas ..) (by unfold lift age;fun_prop) (by fun_prop),
    posVol,Measure.restrict_restrict ((times_meas ..).preimage (by fun_prop))]
  have eq : Real.toNNReal ⁻¹' times l r ∩ Ioi (0:ℝ)=Ioc l r := by
    ext t
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      simpa [Real.coe_toNNReal _ h.le] using And.intro a b
    · intro h
      have pos := hl.trans_lt h.1
      refine ⟨?_,pos⟩
      change l<(t.toNNReal:ℝ) ∧ (t.toNNReal:ℝ)≤r
      simpa [Real.coe_toNNReal _ pos.le] using h
  rw [eq]
  have E : ∫⁻ t in Ioc l r,lift age t.toNNReal ∂volume =
      ∫⁻ t in Ioc l r,ENNReal.ofReal (Real.exp (-t)) ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp [lift,age,Real.coe_toNNReal _ (hl.trans ht.1.le)]
  rw [E,←ofReal_integral_eq_lintegral_ofReal]
  · rw [←intervalIntegral.integral_of_le hlr,intervalIntegral.integral_comp_neg,
      integral_exp]
  · exact (((Real.continuous_exp.comp continuous_neg).intervalIntegrable l r).1)
  · exact Eventually.of_forall (fun t=> (Real.exp_pos (-t)).le)

open scoped Classical ENNReal NNReal in
/-- Exact positive-oriented Palm probability for the original degree-one
selector (two neighboring A durations have first binary digit zero).
The raw bins are the two adjacent equal log-two width bins. -/
theorem ideal_oneDigit_palm_contrast (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    atCross 0 c hc true (oneDigitGate (times c (hi c)))=0 ∧
    atCross 0 c hc true (oneDigitGate (times (hi c) (hi c+Real.log 2)))=
      ENNReal.ofReal (Real.exp (-c)/16) := by
  have hw : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have hb : 0≤hi c := hc0.trans (le_add_of_nonneg_right hw.le)
  have slotA : (flankA 0).card=2 := by decide
  have slotB : (flankB 0).card=0 := by decide
  have T : threshold (2^(0+1)) 1=Real.log 2 := by
    norm_num [threshold,Real.log_div]
  have x : expLaw (times 0 (Real.log 2))=(1:ℝ≥0∞)/2 := by
    rw [exp_native_bin _ _ le_rfl hw.le,neg_zero,Real.exp_zero,Real.exp_neg,Real.exp_log
      (by norm_num)]
    rw [show (1-(2:ℝ)⁻¹)=(1:ℝ)/2 by norm_num,ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have y : expLaw (times (hi c) (hi c+Real.log 2))=ENNReal.ofReal (Real.exp (-c)/4) := by
    rw [exp_native_bin _ _ hb (le_add_of_nonneg_right hw.le)]
    have z : Real.exp (-(Real.log 2))=(2:ℝ)⁻¹ := by rw [Real.exp_neg,Real.exp_log (by norm_num)]
    simp only [hi,neg_add,Real.exp_add,z]
    congr 1
    ring
  have base (J : Set ℝ≥0) (mJ : MeasurableSet J) :
      atCross 0 c hc true (oneDigitGate J)=
        ((1:ℝ≥0∞)/4)*dwell 0 c hc true (0:ZMod 2) J := by
    rw [atCross,Measure.map_apply (center_meas true) (oneDigit_gate_meas mJ),one_digit_flank,
      flank_law 0 c hc 0 (Real.log 2) (lo c) T.ge le_rfl J mJ]
    unfold theta
    rw [slotA,slotB,x,pow_zero,mul_one]
    rw [one_div,←ENNReal.inv_pow]
    norm_num
  rw [base _ (times_meas ..),base _ (times_meas ..),
    depleted_dwell 0 c hc (times_meas ..) (fun _ h=>h),
    neutral_dwell 0 c hc (0:ZMod 2) (times_meas ..) (fun _ h=>Or.inr h.1),y]
  rw [show (1 : ℝ≥0∞) / 4 = ENNReal.ofReal ((1 : ℝ) / 4) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num, ←ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  constructor
  · simp
  · congr 1
    ring

open scoped Classical ENNReal NNReal in
/-- Boolean observation that is true exactly on the supplied label. -/
def into (e : Bool) (b : Bool) : Bool := b == e

open scoped Classical ENNReal NNReal in
private theorem ingress_into (e : Bool) (f : U12B206.Film) (t : ℝ) :
    U12B182.ingress (into e) f t ↔ U12B176.Jump f (!e) e t := by
  constructor
  · rintro ⟨u,v,hu,hv,j⟩
    have he : v=e := by simpa [into] using hv
    have hn : u= !e := by cases u <;> cases e <;> simp_all [into]
    rwa [hn,he] at j
  · exact fun j=>⟨!e,e,by cases e <;> decide,by cases e <;> decide,j⟩

open scoped Classical ENNReal NNReal in
private theorem jump_hop_adjacent {v : Lengths} (h : good v) (b w : Bool) (a : ℝ) (j : ℤ) :
    let m : ℤ := if w then j+1 else j-1
    U12B182.hop (into (on b m)) w (edge v j-a,filmOf b (v,a))=edge v m-a := by
  dsimp
  let m : ℤ := if w then j+1 else j-1
  change U12B182.hop (into (on b m)) w (edge v j-a,filmOf b (v,a))=edge v m-a
  apply U12B182.hop_eq
  refine ⟨(ingress_into ..).mpr ((actual_jump_to h b (on b m) a _).mpr ⟨m,rfl,rfl⟩),?_,?_⟩
  · cases w
    · exact sub_lt_sub_right (edge_strict h (show j-1<j by omega)) _
    · exact sub_lt_sub_right (edge_strict h (show j<j+1 by omega)) _
  · intro u jmp side between
    have hh := (ingress_into ..).mp jmp
    obtain ⟨n,en⟩:=(physical_edges h b a u).mp ⟨_,_,hh⟩
    rw [en] at side between
    have E (i j : ℤ) : edge v i-a<edge v j-a ↔ i<j :=
      ((sub_lt_sub_iff_right a).trans (edge_strict h).lt_iff_lt)
    cases w <;> simp only [U12B182.moves, Bool.false_eq_true, ite_false, ite_true, E, m]
      at side between <;> omega

open scoped Classical ENNReal NNReal in
/-- Read the left-neighbor, right-neighbor, and central holding times from crossings around the
origin, in that order. -/
def oneDigitRead (f : U12B206.Film) : ℝ≥0×ℝ≥0×ℝ≥0 :=
  let l := U12B182.hop (into false) false (0,f)
  let m := U12B182.hop (into false) true (0,f)
  let r := U12B182.hop (into true) true (m,f)
  ((-l).toNNReal,(r-m).toNNReal,m.toNNReal)

open scoped Classical ENNReal NNReal in
private theorem one_digit_read_meas : Measurable oneDigitRead := by
  let l (f : U12B206.Film) := U12B182.hop (into false) false (0,f)
  let m (f : U12B206.Film) := U12B182.hop (into false) true (0,f)
  let r (f : U12B206.Film) := U12B182.hop (into true) true (m f,f)
  have ml : Measurable l := (U12B182.hop_meas _ _).comp (measurable_const.prodMk measurable_id)
  have mm : Measurable m := (U12B182.hop_meas _ _).comp (measurable_const.prodMk measurable_id)
  have mr : Measurable r := (U12B182.hop_meas _ _).comp (mm.prodMk measurable_id)
  have nn : Measurable Real.toNNReal := by fun_prop
  exact (nn.comp ml.neg).prodMk ((nn.comp (mr.sub mm)).prodMk (nn.comp mm))

open scoped Classical ENNReal NNReal in
private theorem oneDigit_read_values {v : Lengths} (h : good v) :
    oneDigitRead (filmOf true (v,0))=(v (-1),v 1,v 0) := by
  have a := jump_hop_adjacent h true false 0 0
  have b := jump_hop_adjacent h true true 0 0
  have c := jump_hop_adjacent h true true 0 1
  norm_num only [Bool.false_eq_true, ite_false, ite_true, zero_sub, zero_add, edge_zero, sub_zero]
    at a b c
  rw [show on true (-1)=false by decide] at a
  rw [show on true 1=false by decide] at b
  rw [show on true 2=true by decide] at c
  have hL : -edge v (-1)=(v (-1):ℝ) := by
    have h := edge_next v (-1)
    rw [show -(1:ℤ)+1=0 by omega,edge_zero] at h
    linarith only [h]
  have hB : edge v 1=(v 0:ℝ) := by simpa [edge_zero] using edge_next v 0
  have hR : edge v 2-edge v 1=(v 1:ℝ) := by
    have h := edge_next v 1
    rw [show (1:ℤ)+1=2 by omega] at h
    linarith only [h]
  dsimp [oneDigitRead]
  rw [a,b,c,hR,hL,hB]
  simp only [Real.toNNReal_coe]

open scoped Classical ENNReal NNReal in
/-- Original one-digit selector and central bin, as an event of the
observed movie rooted at an upward crossing. -/
def oneDigitMovieGate (J : Set ℝ≥0) : Set U12B206.Film :=
  oneDigitRead ⁻¹' (times 0 (Real.log 2) ×ˢ times 0 (Real.log 2) ×ˢ J)

open scoped Classical ENNReal NNReal in
theorem oneDigit_movie_meas {J : Set ℝ≥0} (mJ : MeasurableSet J) :
    MeasurableSet (oneDigitMovieGate J) :=
  ((times_meas ..).prod ((times_meas ..).prod mJ)).preimage one_digit_read_meas

open scoped Classical ENNReal NNReal in
/-- Literal observable special-example witness under the native
up-crossing Palm law (the normalized law in `ideal_observed_campbell`). -/
theorem ideal_oneDigit_movie_contrast (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    let P := (atCross 0 c hc true).map (fun v=>filmOf true (v,0))
    P (oneDigitMovieGate (times c (hi c)))=0 ∧
    P (oneDigitMovieGate (times (hi c) (hi c+Real.log 2)))=
      ENNReal.ofReal (Real.exp (-c)/16) := by
  have m : Measurable (fun v : Lengths=>filmOf true (v,0)) :=
    (filmOf_meas true).comp (measurable_id.prodMk measurable_const)
  have A (J : Set ℝ≥0) (mJ : MeasurableSet J) :
      ((atCross 0 c hc true).map (fun v=>filmOf true (v,0))) (oneDigitMovieGate J)=
      atCross 0 c hc true (oneDigitGate J) := by
    rw [Measure.map_apply m (oneDigit_movie_meas mJ)]
    apply measure_congr
    filter_upwards [crossing_good 0 c hc true] with v h
    change (filmOf true (v,0)∈oneDigitMovieGate J) ↔ _
    simp only [oneDigitMovieGate,mem_preimage,oneDigit_read_values h, mem_prod]
    rfl
  dsimp only
  rw [A _ (times_meas ..),A _ (times_meas ..)]
  exact ideal_oneDigit_palm_contrast c hc

open scoped Classical ENNReal NNReal in
/-- In the actual ordinary-time native movie the expected *marked
unit-window upcounts* are zero and exp(-a)/32, respectively. -/
theorem ideal_oneDigit_selected_upcounts (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    let marked (J : Set ℝ≥0) : ℝ×U12B206.Film→ℝ≥0∞ :=
      fun q=>(oneDigitMovieGate J).indicator (fun _=>1) q.2
    (∫⁻ f,movieSum (marked (times c (hi c))) f ∂idealPath 0 c hc)=0 ∧
    (∫⁻ f,movieSum (marked (times (hi c) (hi c+Real.log 2))) f ∂idealPath 0 c hc)=
      ENNReal.ofReal (Real.exp (-c)/32) := by
  let mark (J : Set ℝ≥0) : ℝ×U12B206.Film→ℝ≥0∞ :=
    fun q=>(oneDigitMovieGate J).indicator (fun _=>1) q.2
  have r (J : Set ℝ≥0) (mJ : MeasurableSet J) :
      (∫⁻ f,movieSum (mark J) f ∂idealPath 0 c hc)=
        (2:ℝ≥0∞)⁻¹*((atCross 0 c hc true).map (fun v=>filmOf true
          (v,0))) (oneDigitMovieGate J) := by
    have m : Measurable (mark J) := (measurable_const.indicator
      (oneDigit_movie_meas mJ)).comp measurable_snd
    rw [ideal_movie_palm 0 c hc m]
    have eq (v : Lengths) : (∫⁻ t in Ioc (0:ℝ) 1,mark J (t,filmOf true (v,0)) ∂volume)=
        (oneDigitMovieGate J).indicator (fun _=>1) (filmOf true (v,0)) := by
      simp [mark,Real.volume_Ioc]
    simp_rw [eq]
    have lift : Measurable (fun v : Lengths=>filmOf true (v,0)) :=
      (filmOf_meas true).comp (measurable_id.prodMk measurable_const)
    rw [←lintegral_map (measurable_const.indicator (oneDigit_movie_meas mJ)) lift,
      lintegral_indicator (oneDigit_movie_meas mJ),setLIntegral_const,one_mul]
  change (∫⁻ f,movieSum (mark (times c (hi c))) f ∂idealPath 0 c hc)=0 ∧ _
  rw [r _ (times_meas ..),show (∫⁻ f,movieSum (mark (times (hi c)
    (hi c+Real.log 2))) f ∂idealPath 0 c hc)=_
      from r _ (times_meas ..)]
  obtain ⟨h0,h1⟩:=ideal_oneDigit_movie_contrast c hc
  rw [h0,h1,mul_zero,show ((2:ℝ≥0∞)⁻¹)=ENNReal.ofReal ((1:ℝ)/2) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)];norm_num,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
  constructor
  · rfl
  · congr 1
    ring

end
end U12B303
