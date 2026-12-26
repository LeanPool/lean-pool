/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.RawFirstExit
public import LeanPool.BinaryMovieApproximation.U12B184.LiteralPrefix

/-! Supports the binary-movie formalization, beginning with `Active`. -/

@[expose] public section
noncomputable section
namespace C195.RawStopped
open Set Filter MeasureTheory
open A62U12.Path A62U12.Ideal U12B145 U12B176 U12B179 U12B184
open C195.RawDirectedCount C195.PalmAllocation C195.RawPalm C195.RawFirst
open scoped Topology ENNReal NNReal





variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : StationaryRates X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : rawHiddenLaw C (P.map Subtype.val))

/-- The state has positive stationary weight and a positive total exit rate. -/
def Active (x : X) : Prop := 0<C.π x ∧ 0<exitRate C x

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem arrival_active {x j : X} (hx : 0 < C.π x) (q : 0 < C.rate x j) : Active C j := by
  have flux := mul_pos hx q
  exact ⟨dest_positive C x j flux,arrival_live C x j flux⟩

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem gap_eq_zero (x j : X) (q : C.rate x j = 0) : gap C x j=0 := by
  ext E mE
  rw [gap_apply C x j mE]
  simp [race,q]

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem active_gap (x j : X) (hx : Active C x) (hj : ¬Active C j) : gap C x j=0 := by
  apply gap_eq_zero C
  exact le_antisymm (not_lt.mp (fun p=>hj (arrival_active C hx.1 p))) (C.nonneg ..)

omit [IsProbabilityMeasure P] in
omit [DecidableEq X] in
theorem pin_start_ray (x : X) : ∀ᵐ m ∂postPin C P x,stateZero m=x := by
  classical
  rw [postPin,ae_map_iff wholeMovie_meas.aemeasurable
    (measurableSet_eq_fun stateZero_meas measurable_const)]
  exact rawPin_start C P x

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem gap_positive (x j : X) : ∀ᵐ t ∂gap C x j,0<t := by
  unfold gap
  exact (ae_restrict_mem measurableSet_Ioi).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

include law in
theorem step_measure (x : X) (hx : Active C x) :
    (postPin C P x).map step=firstKernel C P x := by
  rw [←actual_first_exit_kernel C P law x hx.1 hx.2,firstRecord]
  apply Measure.map_congr
  exact (pin_start_ray C P x).mono (fun z h=>by simp [step,jointFirst,h])

include law in
theorem step_payoff (x : X) (hx : Active C x) {F : (ℝ × X × PositiveRay X) → ℝ≥0∞}
    (mF : Measurable F) :
    (∫⁻ z,F (firstRec x z) ∂postPin C P x)=
      ∑ e,∫⁻ t,∫⁻ z,F (t,e,z) ∂postPin C P e ∂gap C x e := by
  rw [←lintegral_map mF (firstRec_meas x),←firstRecord,actual_first_exit_kernel C P law x hx.1 hx.2,
    firstKernel,lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro e _
  let _ : IsFiniteMeasure (postPin C P e) := postPin_finite C P law e
  rw [lintegral_prod _ mF.aemeasurable]
  apply lintegral_congr
  intro t
  exact lintegral_map (mF.comp (measurable_prodMk_left (x:=t))) (measurable_prodMk_left (x:=e))

include law in
theorem prefix_step (n : ℕ) (x : X) (hx : Active C x)
    {F : MarkedPrefix X (n + 1) → ℝ≥0∞} (mF : Measurable F) :
    (∫⁻ z,F (readPrefix (n+1) z) ∂postPin C P x)=
      ∑ e,∫⁻ t,∫⁻ z,F (consPrefix x (t,readPrefix n z)) ∂postPin C P e ∂gap C x e := by
  let v (p : ℝ×X×PositiveRay X) := F (consPrefix x (p.1,readPrefix n p.2.2))
  have mv : Measurable v := mF.comp ((consPrefix_meas x n).comp
    (measurable_fst.prodMk ((prefix_meas n).comp measurable_snd.snd)))
  have u := step_payoff C P law x hx mv
  calc
    _=(∫⁻ z,v (firstRec x z) ∂postPin C P x) := by
      apply lintegral_congr_ae
      filter_upwards [pin_start_ray C P x] with z pin
      simp only [readPrefix,step,jointFirst,consPrefix,v,pin]
    _=_ := u

/-- Integrate over successive jump destinations and holding times, ending with the pinned
residual path. -/
def chronological :
    (n : ℕ) → X → (MarkedPrefix X n→ℝ≥0∞) → ℝ≥0∞
  | 0,x,F => ∫⁻ z,F (Fin.elim0,z) ∂postPin C P x
  | n+1,x,F => ∑ e,∫⁻ t,chronological n e (fun z=>F (consPrefix x (t,z))) ∂gap C x e

include law in
/-- Every measurable function of the actual finite microscopic prefix and
actual remaining continuous ray has the iterated heterogeneous gap law.
No reciprocity or global positivity is needed; inactive branches vanish. -/
theorem raw_prefix_law (n : ℕ) (x : X) (hx : Active C x) {F : MarkedPrefix X n → ℝ≥0∞}
    (mF : Measurable F) :
    (∫⁻ z,F (readPrefix n z) ∂postPin C P x)=chronological C P n x F := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [prefix_step C P law n x hx mF,chronological]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : Active C e
    · exact lintegral_congr (fun t=>ih e he (mF.comp
      ((consPrefix_meas x n).comp measurable_prodMk_left)))
    · rw [active_gap C x e hx he]
      simp

include law in
theorem step_safe (x : X) (hx : Active C x) {G : Set (PositiveRay X)} (mG : MeasurableSet G)
    (aG : ∀ e, Active C e → ∀ᵐ z ∂postPin C P e, z ∈ G) :
    ∀ᵐ z ∂postPin C P x,0<(step z).1 ∧ (step z).2.2∈G := by
  let Q : Set (ℝ×X×PositiveRay X) := {p | 0<p.1 ∧ p.2.2∈G}
  have mQ : MeasurableSet Q := by
    have m₁ : MeasurableSet {p : ℝ×X×PositiveRay X |
      0<p.1} := measurableSet_lt measurable_const measurable_fst
    exact m₁.inter (mG.preimage measurable_snd.snd)
  change ∀ᵐ z ∂postPin C P x,step z∈Q
  rw [←ae_map_iff step_meas.aemeasurable (p:=fun p=>p∈Q) mQ,step_measure C P law x hx,firstKernel,
    ae_finsetSum_measure_iff]
  intro e _
  by_cases he : Active C e
  · let _ : IsFiniteMeasure (postPin C P e) := postPin_finite C P law e
    apply (Measure.ae_prod_mem_iff_ae_ae_mem mQ).mpr
    filter_upwards [gap_positive C x e] with t t0
    rw [ae_map_iff measurable_prodMk_left.aemeasurable
      ((measurable_prodMk_left (x:=t)) mQ)]
    exact (aG e he).mono (fun z p=>⟨t0,p⟩)
  · rw [active_gap C x e hx he,Measure.zero_prod]
    simp

include law in
theorem all_finite_ready (x : X) (hx : Active C x) : ∀ᵐ z ∂postPin C P x,∀ n,ready n z := by
  apply ae_all_iff.mpr
  intro n
  induction n generalizing x with
  | zero => exact ae_of_all _ (fun _=>trivial)
  | succ n ih => exact step_safe C P law x hx (ready_meas n) ih

include law in
theorem all_finite_literal (x : X) (hx : Active C x) :
    ∀ᵐ f ∂rawPin C P x,∀ n,literal n f (readPrefix n (wholeMovie f)) := by
  have h := all_finite_ready C P law x hx
  have mg : MeasurableSet {z : PositiveRay X | ∀ n,ready n z} := by
    rw [show {z : PositiveRay X | ∀ n,ready n z}=⋂ n,{z | ready n z} by ext z; simp]
    exact MeasurableSet.iInter ready_meas
  rw [postPin,ae_map_iff wholeMovie_meas.aemeasurable (p:=fun z=>∀ n,ready n z) mg] at h
  exact h.mono (fun f h n=>literal_prefix n f (h n))

/-- A jump itinerary specifying each destination and an allowed set of holding times. -/
abbrev Tape (X : Type*) := List (X×Set ℝ)

/-- Check successive positive holding times and destinations against a tape, then test the
remaining ray. -/
def tapeTest : Tape X→Set (PositiveRay X)→Set (PositiveRay X)
  | [],B => B
  | (j,S)::tail,B => step ⁻¹' ((S∩Ioi 0) ×ˢ ({j} ×ˢ tapeTest tail B))

theorem tapeTest_meas (T : Tape X) {B : Set (PositiveRay X)}
    (mT : ∀ k ∈ T, MeasurableSet k.2) (mB : MeasurableSet B) : MeasurableSet (tapeTest T B) := by
  induction T with
  | nil => exact mB
  | cons k T ih =>
    exact (((mT k List.mem_cons_self).inter measurableSet_Ioi).prod
      ((measurableSet_singleton k.1).prod (ih fun a h=>mT a
        (List.mem_cons_of_mem _ h)))).preimage step_meas

/-- Return the final destination on the tape, or the starting state if there are no jumps. -/
def terminal : X→Tape X→X
  | x,[] => x
  | _,(j,_)::tail => terminal j tail

/-- Product of the edge-specific first-jump gap masses along a tape. -/
def tapeGap : X→Tape X→ℝ≥0∞
  | _,[] => 1
  | x,(j,S)::tail => gap C x j S*tapeGap j tail

include law in
theorem tape_cylinder (x : X) (hx : Active C x) (T : Tape X)
    (mT : ∀ k ∈ T, MeasurableSet k.2) {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    postPin C P x (tapeTest T B)=tapeGap C x T * postPin C P (terminal x T) B := by
  induction T generalizing x with
  | nil => simp [tapeTest,tapeGap,terminal]
  | cons k T ih =>
    obtain ⟨j,S⟩:=k
    have mS : MeasurableSet S := mT _ List.mem_cons_self
    have ml : ∀ k∈T,MeasurableSet k.2 := fun k h => mT k (List.mem_cons_of_mem _ h)
    have m : MeasurableSet (tapeTest T B) := tapeTest_meas T ml mB
    have q := firstRecord_positive_rectangle C P law x j hx.1 mS m
    rw [actual_first_exit_kernel C P law x hx.1 hx.2,←step_measure C P law x hx,
      Measure.map_apply step_meas ((mS.inter measurableSet_Ioi).prod
        ((measurableSet_singleton j).prod m))] at q
    change postPin C P x (tapeTest ((j,S)::T) B)=_ at q
    rw [q,tapeGap,terminal]
    by_cases hj : Active C j
    · rw [ih j hj ml,mul_assoc]
    · rw [active_gap C x j hx hj]
      simp

/-- Exponential holding-time law with the total exit rate of the specified state. -/
def expHold (x : X) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun t => ENNReal.ofReal (Real.exp (-exitRate C x*t)*exitRate C x))

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem expHold_apply (x : X) {S : Set ℝ} (mS : MeasurableSet S) :
    expHold C x S=∫⁻ t in S∩Ioi 0,ENNReal.ofReal (Real.exp (-exitRate C x*t)*exitRate C x) := by
  rw [expHold,withDensity_apply _ mS,Measure.restrict_restrict mS]

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem expHold_mass (x : X) (live : 0 < exitRate C x) : expHold C x univ=1 := by
  rw [expHold_apply C x MeasurableSet.univ,univ_inter,←ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_mul_const,integral_exp_mul_Ioi (a:=-exitRate C x) (neg_neg_of_pos live) 0]
    simp [live.ne']
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos live) 0).mul_const _
  · exact ae_of_all _ (fun _=>mul_nonneg (Real.exp_pos _).le live.le)

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem edge_gap_split (x j : X) (live : 0 < exitRate C x) :
    gap C x j=ENNReal.ofReal (C.rate x j/exitRate C x) • expHold C x := by
  ext S mS
  rw [gap_apply C x j mS,smul_apply,smul_eq_mul,expHold_apply C x mS,←lintegral_const_mul]
  · apply lintegral_congr
    intro t
    rw [←ENNReal.ofReal_mul (div_nonneg (C.nonneg x j) live.le)]
    congr 1
    unfold race
    field_simp [live.ne']
  · exact ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).mul continuous_const).measurable.ennreal_ofReal

/-- Product of jump destination probabilities along a tape, ignoring its time constraints. -/
def embedded : X→Tape X→ℝ≥0∞
  | _,[] => 1
  | x,(j,_)::tail => ENNReal.ofReal (C.rate x j/exitRate C x)*embedded j tail

/-- Product of exponential holding-law masses for the time sets along a tape. -/
def clocks : X→Tape X→ℝ≥0∞
  | _,[] => 1
  | x,(j,S)::tail => expHold C x S*clocks j tail

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem tape_split (x : X) (hx : Active C x) (T : Tape X) :
    tapeGap C x T = embedded C x T * clocks C x T := by
  induction T generalizing x with
  | nil => simp [tapeGap,embedded,clocks]
  | cons k T ih =>
    obtain ⟨j,S⟩ := k
    rw [tapeGap,embedded,clocks,edge_gap_split C x j hx.2,smul_apply,smul_eq_mul]
    by_cases h : 0<C.rate x j
    · rw [ih j (arrival_active C hx.1 h)]
      ac_rfl
    · rw [show C.rate x j=0 from le_antisymm (not_lt.mp h)
      (C.nonneg ..),zero_div,ENNReal.ofReal_zero]
      simp

include law in
/-- Joint law of a fixed directed microscopic itinerary with arbitrary
per-hold duration tests and arbitrary terminal ray event. The embedded
probability factor is separate from the product of normalized exponential
clock tests, and the chosen events are literal path reads. -/
theorem tape_independent_clocks (x : X) (hx : Active C x) (T : Tape X)
    (mT : ∀ k ∈ T, MeasurableSet k.2) {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    postPin C P x (tapeTest T B) =
      embedded C x T * (clocks C x T * postPin C P (terminal x T) B) := by
  rw [tape_cylinder C P law x hx T mT mB,tape_split C x hx T,mul_assoc]

/-- Number of literal microscopic jumps to first leave the central color.
At length zero the starting state is already outside. A zero-duration
fallback is disallowed, so no reader default is a real exit. -/
def colorStop (d : X → Bool) : ℕ→Set (PositiveRay X)
  | 0 => {z | d (stateZero z)=false}
  | n+1 => {z | d (stateZero z)=true ∧ 0<(step z).1 ∧ (step z).2.2∈colorStop d n}

theorem colorStop_meas (d : X → Bool) (n : ℕ) : MeasurableSet (colorStop d n) := by
  have mv := (measurable_of_countable d).comp stateZero_meas
  induction n with
  | zero => exact measurableSet_eq_fun mv measurable_const
  | succ n ih =>
    exact (measurableSet_eq_fun mv measurable_const).inter
      ((measurableSet_lt measurable_const step_meas.fst).inter (ih.preimage step_meas.snd.snd))

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem colorStop_disjoint (d : X → Bool) : Pairwise (fun n m=>Disjoint (colorStop d n)
    (colorStop d m)) := by
  intro n
  induction n with
  | zero =>
    intro m nm
    cases m with
    | zero => exact (nm rfl).elim
    | succ m =>
      exact disjoint_left.mpr (fun _ (a : d (stateZero _)=false) (b : d (stateZero _)=true ∧
        _)=>by simp [a] at b)
  | succ n ih =>
    intro m nm
    cases m with
    | zero =>
      exact disjoint_left.mpr (fun _ (a : d (stateZero _)=true ∧ _) (b : d
        (stateZero _)=false)=>by simp [b] at a)
    | succ m =>
      exact disjoint_left.mpr (fun z
        (a : d (stateZero z)=true ∧ 0<(step z).1 ∧ (step z).2.2∈colorStop d n)
        (b : d (stateZero z)=true ∧ 0<(step z).1 ∧ (step z).2.2∈colorStop d m)=>
        disjoint_left.mp (ih (fun h=>nm (congrArg Nat.succ h))) a.2.2 b.2.2)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem step_next_readZero (z : PositiveRay X) : stateZero (step z).2.2 = (step z).2.1 := by
  simp [step,jointFirst,firstRec,stateZero,moveRay]

/-- The observed labels remain true before the terminal state, whose label is false. -/
def colorPlan (d : X → Bool) : X→Tape X→Prop
  | x,[] => d x = false
  | x,(j,_)::T => d x = true ∧ colorPlan d j T

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem tape_color_stop (d : X → Bool) (x : X) (T : Tape X) {B : Set (PositiveRay X)}
    {z : PositiveRay X} (h : z ∈ tapeTest T B) (start : stateZero z = x) :
    z∈colorStop d T.length ↔ colorPlan d x T := by
  induction T generalizing x z with
  | nil => simp [colorStop,colorPlan,start]
  | cons a T ih =>
    obtain ⟨j,S⟩:=a
    change (step z).1∈S∩Ioi 0 ∧ (step z).2.1∈({j}:Set X) ∧ (step z).2.2∈tapeTest T B at h
    have next : stateZero (step z).2.2=j := (step_next_readZero z).trans (mem_singleton_iff.mp
      h.2.1)
    change (d (stateZero z)=true ∧ 0<(step z).1 ∧ (step z).2.2∈colorStop d T.length) ↔
      d x=true ∧ colorPlan d j T
    have z0 : 0<(step z).1 := h.1.2
    rw [start,ih j h.2.2 next,and_iff_right z0]

include law in
/-- A stopped central-color cylinder has the exact same conditional
heterogeneous clock product, including the clock that ends at the
real color-changing step, not merely the interior ones. -/
theorem stopped_clock_cylinder (d : X → Bool) (x : X) (hx : Active C x)
    (T : Tape X) (legal : colorPlan d x T) (mT : ∀ k ∈ T, MeasurableSet k.2)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    postPin C P x (tapeTest T B ∩ colorStop d T.length)=
      embedded C x T * (clocks C x T * postPin C P (terminal x T) B) := by
  have eq : (tapeTest T B ∩ colorStop d T.length) =ᵐ[postPin C P x] tapeTest T B := by
    filter_upwards [pin_start_ray C P x] with z hz
    simp only [mem_inter_iff]
    exact ⟨And.left,fun m=>⟨m,(tape_color_stop d x T m hz).mpr legal⟩⟩
  rw [measure_congr eq,tape_independent_clocks C P law x hx T mT mB]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Every finite stopped stratum terminates at the first actual
color departure, including the held clock that ends there. -/
theorem color_stop_literal (d : X → Bool) (n : ℕ) (f : RegularPath X)
    (h : wholeMovie f ∈ colorStop d n) :
    ∃ t : ℝ, 0≤t ∧ (0<t ↔ 0<n) ∧ d (f.val t)=false ∧
      ∀ s∈Ico 0 t,d (f.val s)=true := by
  induction n generalizing f with
  | zero =>
    refine ⟨0,le_rfl,by simp,?_,?_⟩
    · exact h
    · intro s hs
      exact (hs.1.not_gt hs.2).elim
  | succ n ih =>
    change d (f.val 0)=true ∧ 0<(step (wholeMovie f)).1 ∧
      (step (wholeMovie f)).2.2∈colorStop d n at h
    obtain ⟨t,e,ft,read⟩:=step_native_of_pos f h.2.1
    have tail := h.2.2
    rw [read] at tail
    obtain ⟨s,s0,_,es,prior⟩:=ih (timeShift t f) tail
    have z : 0<t+s := add_pos_of_pos_of_nonneg ft.1.1 s0
    have endColor : d (f.val (t+s))=false := by
      change d (f.val (s+t))=false at es
      rwa [add_comm] at es
    refine ⟨t+s,z.le,iff_of_true z (Nat.succ_pos _),endColor,?_⟩
    intro u hu
    by_cases early : u<t
    · rcases hu.1.eq_or_lt with q|q
      · simpa [←q] using h.1
      · rw [ft.2.2.2.2 u q early]
        exact h.1
    · have pr := prior (u-t) ⟨sub_nonneg.mpr (le_of_not_gt early),by linarith [hu.2]⟩
      change d (f.val (u-t+t))=true at pr
      simpa using pr

/-- Union over all finite stopping indices of the color-stopping events. -/
def stoppedUnion (d : X → Bool) : Set (PositiveRay X) := ⋃ n,colorStop d n

theorem stoppedUnion_meas (d : X → Bool) : MeasurableSet (stoppedUnion d) :=
  MeasurableSet.iUnion (colorStop_meas d)

theorem stoppedUnion_mass (μ : Measure (PositiveRay X)) (d : X → Bool) :
    μ (stoppedUnion d)=∑' n,μ (colorStop d n) :=
  measure_iUnion (colorStop_disjoint d) (colorStop_meas d)

theorem stopped_default_and_mass (μ : Measure (PositiveRay X)) [IsProbabilityMeasure μ] (d :
    X → Bool) :
    (∑' n,μ (colorStop d n)) + μ (stoppedUnion d)ᶜ=1 := by
  rw [←stoppedUnion_mass μ d]
  exact (measure_add_measure_compl (stoppedUnion_meas d)).trans measure_univ

/-- All jump times on a path between time zero, excluded, and the given horizon, included. -/
def jumpSites (f : RegularPath X) (T : ℝ) : Set ℝ :=
  {s | s∈Ioc 0 T ∧ ∃ x e,Jump f x e s}

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem jumpSites_finite [Finite X]
    (f : RegularPath X) (T : ℝ) (hT : 0 ≤ T) : (jumpSites f T).Finite := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have H (x e : X) : {s : ℝ | s∈Ioc 0 T ∧ Jump f x e s}.Finite := by
    apply (interval_jump_finite f 0 (T+1) (by linarith) x e).subset
    intro s hs
    exact ⟨⟨hs.1.1,by linarith [hs.1.2]⟩,hs.2⟩
  have eq : jumpSites f T = ⋃ x : X,⋃ e : X,{s | s∈Ioc 0 T ∧ Jump f x e s} := by
    ext t
    simp only [jumpSites,mem_ofPred_eq,mem_iUnion]
    aesop
  rw [eq]
  exact Set.finite_iUnion (fun x=>Set.finite_iUnion (H x))

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem shifted_fewer_jumps [Finite X]
    (f : RegularPath X) (T s : ℝ) (hT : 0 ≤ T) (hs : s ∈ jumpSites f T) :
    (jumpSites (timeShift s f) (T-s)).ncard < (jumpSites f T).ncard := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let S := jumpSites (timeShift s f) (T-s)
  let g := fun t : ℝ => t+s
  have si : Function.Injective g := fun _ _ h=>add_right_cancel h
  rw [←Set.ncard_image_of_injective S si]
  apply Set.ncard_lt_ncard _ (jumpSites_finite f T hT)
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    change (u∈Ioc 0 (T-s) ∧ _) at hu
    obtain ⟨⟨lo,hi⟩,x,e,j⟩:=hu
    exact ⟨⟨by linarith [hs.1.1],by linarith⟩,⟨x,e,shift_jump.mp j⟩⟩
  · intro eq
    have h : s∈g '' S := eq.symm ▸ hs
    obtain ⟨u,hu,e⟩:=h
    change u+s=s at e
    exact (not_lt_of_ge (show u≤0 by linarith)) hu.1.1

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- The countable stopping strata capture every actual first departure
from the color on the physical regular path, not only some finite depth
or some observation grid. The unclassified complement never departs. -/
theorem raw_stopped_exhaustion (d : X → Bool) (f : RegularPath X) :
    wholeMovie f∈stoppedUnion d ↔ ∃ t≥0,d (f.val t)=false := by
  constructor
  · intro h
    obtain ⟨n,hn⟩:=mem_iUnion.mp h
    obtain ⟨t,ht,_,hc,_⟩:=color_stop_literal d n f hn
    exact ⟨t,ht,hc⟩
  · rintro ⟨T,hT,endC⟩
    apply mem_iUnion.mpr
    have aux (N : ℕ) : ∀ (f : RegularPath X) (T : ℝ), 0≤T →
        (jumpSites f T).ncard=N → d (f.val T)=false → ∃ n,wholeMovie f∈colorStop d n := by
      induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro f T T0 size endC
        by_cases start : d (f.val 0)=false
        · exact ⟨0,start⟩
        · have trueStart : d (f.val 0)=true := Bool.eq_true_of_not_eq_false start
          have mismatch : f.val T≠f.val 0 := fun h=>start (h ▸ endC)
          have TT : 0<T := lt_of_le_of_ne T0 (fun eq=>mismatch (by rw [←eq]))
          obtain ⟨s,e,first⟩:=first_exists_mismatch (f:=f) (a:=0) (b:=T+1) (x:=f.val 0) rfl
            ⟨T,⟨TT,by linarith⟩,mismatch⟩
          have ts : s≤T := by
            by_contra! le
            exact mismatch (first.2.2.2.2 T TT le)
          have hs : s∈jumpSites f T := ⟨⟨first.1.1,ts⟩,⟨f.val 0,e,first_is_jump first⟩⟩
          have less := shifted_fewer_jumps f T s T0 hs
          rw [size] at less
          have endS : d ((timeShift s f).val (T-s))=false := by
            change d (f.val (T-s+s))=false
            simpa using endC
          obtain ⟨n,hn⟩:=ih _ less (timeShift s f) (T-s) (sub_nonneg.mpr ts) rfl endS
          have read : step (wholeMovie f)=(s,(e,wholeAfter s f)) := firstRec_native _ f first
          refine ⟨n+1,?_⟩
          change d (f.val 0)=true ∧ 0<(step (wholeMovie f)).1 ∧ (step
            (wholeMovie f)).2.2∈colorStop d n
          rw [read]
          exact ⟨trueStart,first.1.1,hn⟩
    exact aux _ f T hT rfl endC

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem default_iff_never_departs (d : X → Bool) (f : RegularPath X) :
    wholeMovie f∈(stoppedUnion d)ᶜ ↔ ∀ t≥0,d (f.val t)=true := by
  rw [mem_compl_iff,raw_stopped_exhaustion]
  push Not
  simp only [Bool.not_eq_false]

/-- Future rays that never meet the finite color stopping rule after state `e` is restored at
zero. -/
def eternalMark (d : X → Bool) (e : X) : Set (FutureRay X) := extendZero e ⁻¹' (stoppedUnion d)ᶜ

theorem eternalMark_meas (d : X → Bool) (e : X) : MeasurableSet (eternalMark d e) :=
  (stoppedUnion_meas d).compl.preimage (extendZero_meas e)

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem postRay_extend_actual [Finite X] (f : RegularPath X) (t : ℝ) (e : X) (pin : f.val t = e) :
    extendZero e (postRay t f)=wholeMovie (timeShift t f) := by
  let : Fintype X := Fintype.ofFinite X
  have eq : postRay t f=postRay 0 (timeShift t f) := by
    funext u
    change f.val (u.val+t)=f.val (u.val+0+t)
    rw [add_zero]
  rw [eq]
  apply extendZero_agrees
  change f.val (0+t)=e
  simpa only [zero_add] using pin

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem postRay_shift_actual (f : RegularPath X) (t s : ℝ) :
    postRay t (timeShift s f)=postRay (t+s) f := by
  funext u
  change f.val (u.val+t+s)=f.val (u.val+(t+s))
  rw [add_assoc]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem no_later_entrance (d : X → Bool) (f : RegularPath X) (x e : X) (pre : d x = false)
    {t s : ℝ} (ts : t < s) (stay : ∀ u ≥ 0, d (f.val (u + t)) = true)
    (J : Jump f x e s) : False := by
  obtain ⟨_,_,a,as',left⟩:=J
  obtain ⟨q,low,high⟩ := exists_between (max_lt ts as')
  have qt : t<q := (le_max_left ..).trans_lt low
  have aq : a<q := (le_max_right ..).trans_lt low
  have good := stay (q-t) (sub_nonneg.mpr qt.le)
  rw [sub_add_cancel,left q aq high,pre] at good
  exact Bool.false_ne_true good

/-- Directed jump times in the shifted cell with an eternally nonstopping future mark. -/
def markedCell (d : X → Bool) (x e : X) (f : RegularPath X) (n : ℕ) : Set ℝ :=
  jumpSet (timeShift n f) x e ∩ {t | postRay t (timeShift n f)∈eternalMark d e}

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem markedCell_spec (d : X → Bool) (x e : X) (f : RegularPath X) (n : ℕ)
    {t : ℝ} (hit : t ∈ markedCell d x e f n) :
    t∈Ioo 0 1 ∧ Jump f x e (t+n) ∧ ∀ u≥0,d (f.val (u+(t+n)))=true := by
  have j := shift_jump.mp hit.1.2
  refine ⟨hit.1.1,j,?_⟩
  have m : extendZero e (postRay t (timeShift n f))∈(stoppedUnion d)ᶜ := hit.2
  rw [postRay_shift_actual,postRay_extend_actual f _ e j.2.1,default_iff_never_departs] at m
  exact m

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem markedCell_times_unique (d : X → Bool) (x e : X) (f : RegularPath X) (pre : d x = false)
    {n m : ℕ} {s t : ℝ} (one : s ∈ markedCell d x e f n) (two : t ∈ markedCell d x e f m) :
    s+n=t+m := by
  have ⟨_,j₁,k₁⟩ := markedCell_spec d x e f n one
  have ⟨_,j₂,k₂⟩ := markedCell_spec d x e f m two
  rcases lt_trichotomy (s+n : ℝ) (t+m : ℝ) with left|same|right
  · exact (no_later_entrance d f x e pre left k₁ j₂).elim
  · exact same
  · exact (no_later_entrance d f x e pre right k₂ j₁).elim

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem markedCell_index_unique (d : X → Bool) (x e : X) (f : RegularPath X) (pre : d x = false)
    {n m : ℕ} {s t : ℝ} (one : s ∈ markedCell d x e f n) (two : t ∈ markedCell d x e f m) :
    n=m := by
  have h := markedCell_times_unique d x e f pre one two
  have ⟨h₁,_,_⟩ := markedCell_spec d x e f n one
  have ⟨h₂,_,_⟩ := markedCell_spec d x e f m two
  rcases lt_trichotomy n m with mn|eq|nm
  · have z : (n:ℝ)+1≤m := by exact_mod_cast mn
    linarith [h₁.2,h₂.1]
  · exact eq
  · have z : (m:ℝ)+1≤n := by exact_mod_cast nm
    linarith [h₂.2,h₁.1]

theorem eternal_sum_le_one (d : X → Bool) (x e : X) (pre : d x = false) (N : ℕ) (f :
    RegularPath X) :
    (∑ n∈Finset.range N,pointMeasure x e (timeShift n f) (eternalMark d e))≤1 := by
  simp_rw [pointMeasure_apply x e _ (eternalMark_meas d e)]
  change (∑ n∈Finset.range N, ((markedCell d x e f n).ncard:ℝ≥0∞))≤1
  by_cases h : ∃ n∈Finset.range N,(markedCell d x e f n).Nonempty
  · obtain ⟨n,hn,s,hs⟩:=h
    rw [Finset.sum_eq_single_of_mem n hn]
    · have single : (markedCell d x e f n).Subsingleton := fun t ht u hu =>
        add_right_cancel (markedCell_times_unique d x e f pre ht hu)
      have lim := (Set.ncard_le_one ((finite_jumpSet _ x e).inter_of_left _)).mpr single
      exact_mod_cast lim
    · intro m _ mn
      have no : ¬(markedCell d x e f m).Nonempty :=
        fun ⟨u,hu⟩=>mn (markedCell_index_unique d x e f pre hu hs)
      rw [Set.not_nonempty_iff_eq_empty.mp no,Set.ncard_empty,Nat.cast_zero]
  · have eq (n : ℕ) (hn : n∈Finset.range N) : (markedCell d x e f n)=∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun near=>h ⟨n,hn,near⟩)
    rw [Finset.sum_eq_zero (fun n hn=>by rw [eq n hn,Set.ncard_empty,Nat.cast_zero])]
    exact bot_le

include law in
theorem eternal_intensity_zero (d : X → Bool) (x e : X) (pre : d x = false) :
    rayIntensity C P law x e (eternalMark d e)=0 := by
  let b := eternalMark d e
  let A := rayIntensity C P law x e b
  have am : AEMeasurable (fun f=>pointMeasure x e f
    b) P := pointMeasure_ae C P law x e (eternalMark_meas d e)
  have A_fin : A≠∞ :=
    ne_top_of_le_ne_top (by rw [intensity_mass]; exact ENNReal.ofReal_ne_top)
      (measure_mono (subset_univ b))
  have stat (n : ℕ) := raw_stationary C P law (n:ℝ)
  have mass : (∫⁻ f,pointMeasure x e f b ∂P)=A := by
    change _=rayIntensity C P law x e b
    unfold rayIntensity
    rw [Measure.ofMeasurable_apply _ (eternalMark_meas d e)]
  have bound (N : ℕ) : (N:ℝ≥0∞)*A≤1 := by
    have ze : (∫⁻ f, ∑ n∈Finset.range N,pointMeasure x e (timeShift n f) b ∂P)≤1 := by
      simpa only [lintegral_const,measure_univ,mul_one] using
        (lintegral_mono (μ:=P) (g:=fun _=>1) (fun f=>eternal_sum_le_one d x e pre N f))
    let F (n : ℕ) := (fun f=>pointMeasure x e f b) ∘ timeShift n
    change (∫⁻ f,∑ n∈Finset.range N,F n f ∂P)≤1 at ze
    rw [lintegral_finsetSum' _ (fun n _=>am.comp_quasiMeasurePreserving
      (stat n).quasiMeasurePreserving)] at ze
    have eq (n : ℕ) : (∫⁻ f,F n f ∂P)=A := ((stat n).lintegral_comp' am).trans mass
    have w : (∑ n∈Finset.range N,∫⁻ f,F n f ∂P)=(N:ℝ≥0∞)*A := by
      calc
        _ = ∑ _n∈Finset.range N,A := Finset.sum_congr rfl (fun n _=>eq n)
        _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    change (∑ n∈Finset.range N,∫⁻ f,F n f ∂P)≤1 at ze
    rwa [w] at ze
  by_contra az
  have az' : 0<A.toReal := ENNReal.toReal_pos az A_fin
  obtain ⟨N,hN⟩ := exists_nat_gt (1/A.toReal)
  have m : 1<(N:ℝ)*A.toReal := (div_lt_iff₀ az').mp hN
  have q := ENNReal.toReal_mono ENNReal.one_ne_top (bound N)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one] at q
  exact (not_lt_of_ge q) m

include law in
omit [IsProbabilityMeasure P] in
theorem palm_window_from_pin (x e : X) (flow : 0 < C.π x * C.rate x e) :
    (rayIntensity C P law x e).map (extendZero e) =
      ENNReal.ofReal (C.π x*C.rate x e) • postPin C P e := by
  have q := genuine_stopped_readout C P law x e id measurable_id flow
  simpa only [Function.id_comp,postPin] using q

include law in
/-- A stationary count-Palm entrance from outside cannot be the last
entrance into an eternal central visit with positive intensity. -/
theorem palm_color_stop_total (d : X → Bool) (x e : X) (pre : d x = false)
    (flow : 0 < C.π x * C.rate x e) :
    (∑' n,postPin C P e (colorStop d n))=1 := by
  let _ : IsProbabilityMeasure (rawPin C P e) :=
      pin_probability C P law e (dest_positive C x e flow)
  let _ : IsProbabilityMeasure (postPin C P e) := by unfold postPin; infer_instance
  have zero := eternal_intensity_zero C P law d x e pre
  change rayIntensity C P law x e (extendZero e ⁻¹' (stoppedUnion d)ᶜ)=0 at zero
  rw [←Measure.map_apply (extendZero_meas e) (stoppedUnion_meas d).compl,
    palm_window_from_pin C P law x e flow,smul_apply,smul_eq_mul] at zero
  have z : postPin C P e (stoppedUnion d)ᶜ=0 :=
    (mul_eq_zero.mp zero).resolve_left (ENNReal.ofReal_pos.mpr flow).ne'
  simpa only [z,add_zero] using stopped_default_and_mass (postPin C P e) d

include law in
theorem palm_stopped_clocks (d : X → Bool) (a x : X) (flow : 0 < C.π a * C.rate a x) (T : Tape X)
    (legal : colorPlan d x T) (mT : ∀ k ∈ T, MeasurableSet k.2)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    ((rayIntensity C P law a x).map (extendZero x)) (tapeTest T B ∩ colorStop d T.length) =
      ENNReal.ofReal (C.π a*C.rate a x) *
        (embedded C x T * (clocks C x T * postPin C P (terminal x T) B)) := by
  rw [palm_window_from_pin C P law a x flow,smul_apply,smul_eq_mul,
    stopped_clock_cylinder C P law d x ⟨dest_positive C a x flow,arrival_live C a x
      flow⟩ T legal mT mB]

/-- Keep all destinations in a tape but erase the holding-time constraints. -/
def untimed : Tape X→Tape X
  | [] => []
  | (e,_)::T => (e,univ)::untimed T

/-- Every successive edge in the tape has strictly positive transition rate. -/
def positivePlan : X→Tape X→Prop
  | _,[] => True
  | x,(e,_)::T => 0<C.rate x e ∧ positivePlan e T

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem untimed_shape (d : X → Bool) (x : X) (T : Tape X) :
    (untimed T).length=T.length ∧ terminal x (untimed T)=terminal x T ∧
      (colorPlan d x (untimed T)↔colorPlan d x T) := by
  induction T generalizing x with
  | nil => simp [untimed,terminal]
  | cons a T ih =>
    obtain ⟨e,S⟩:=a
    obtain ⟨len,ter,col⟩:=ih e
    simp [untimed,terminal,colorPlan,len,ter,col]

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem untimed_meas (T : Tape X) : ∀ a∈untimed T,MeasurableSet a.2 := by
  induction T with
  | nil => simp [untimed]
  | cons a T ih =>
    obtain ⟨e,S⟩:=a
    intro a m
    rw [untimed,List.mem_cons] at m
    rcases m with rfl|rest
    · exact MeasurableSet.univ
    · exact ih a rest

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem untimed_embedded (x : X) (T : Tape X) : embedded C x (untimed T)=embedded C x T := by
  induction T generalizing x with
  | nil => rfl
  | cons a T ih =>
    obtain ⟨e,S⟩:=a
    simp [untimed,embedded,ih]

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem positive_plan_factors (x : X) (hx : Active C x) (T : Tape X) (good : positivePlan C x T) :
    0<embedded C x T ∧ clocks C x (untimed T)=1 ∧ Active C (terminal x T) := by
  induction T generalizing x with
  | nil => exact ⟨by simp [embedded],rfl,hx⟩
  | cons a T ih =>
    obtain ⟨e,S⟩:=a
    have add : 0<C.rate x e ∧ positivePlan C e T := good
    obtain ⟨p,one,active⟩:=ih e (arrival_active C hx.1 add.1) add.2
    constructor
    · exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (div_pos add.1 hx.2)).ne' p.ne'
    · exact ⟨by simp [untimed,clocks,expHold_mass C x hx.2,one],active⟩

include law in
/-- Normalized conditional rectangular clock law on a possible exact
stopped itinerary. The unfiltered itinerary probability is strictly
positive and multiplies normalized heterogeneous clock probabilities
and the genuine postexit ray probability. -/
theorem conditional_stopped_product (d : X → Bool) (x : X) (hx : Active C x)
    (T : Tape X) (legal : colorPlan d x T) (good : positivePlan C x T)
    (mT : ∀ k ∈ T, MeasurableSet k.2) {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    let U := tapeTest (untimed T) (univ : Set (PositiveRay X)) ∩ colorStop d T.length
    0<postPin C P x U ∧
      postPin C P x (tapeTest T B ∩ colorStop d T.length)=
        postPin C P x U * (clocks C x T * postPin C P (terminal x T) B) := by
  dsimp only
  obtain ⟨len,ter,yes⟩ := untimed_shape d x T
  obtain ⟨weight,one,active⟩ := positive_plan_factors C x hx T good
  let _ : IsProbabilityMeasure (rawPin C P (terminal x T)) :=
    pin_probability C P law _ active.1
  let _ : IsProbabilityMeasure (postPin C P (terminal x T)) := by unfold postPin; infer_instance
  have h := stopped_clock_cylinder C P law d x hx (untimed T) (yes.mpr legal)
    (untimed_meas T) (B:=univ) MeasurableSet.univ
  rw [len,ter,untimed_embedded C x T,one,measure_univ,mul_one,mul_one] at h
  rw [h,stopped_clock_cylinder C P law d x hx T legal mT mB]
  exact ⟨weight,rfl⟩

end C195.RawStopped
