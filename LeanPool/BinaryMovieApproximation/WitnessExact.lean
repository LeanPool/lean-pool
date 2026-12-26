/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.JoinedRates

/-! # Exact physical observables for the frozen approximation-rate law

The rate bounds share the native hidden path law with the occupancy, reversal,
and signed-Palm conclusions. The ideal observables use the canonical film.
-/

@[expose] public section
noncomputable section
namespace C195.WitnessExact
open Set Filter MeasureTheory
open A62U12.Ideal A62U12.Family A62U12.Flow A62U12.Path A62U12.Physical
open A62U12.Palm A62U12.Mark A62U12.Accuracy A62U12.Work
open U12B145 U12B176 U12FiniteWitness C195.JoinedRates C195.RawDirectedCount
open scoped ENNReal NNReal Topology

/-- Stationary-time occupancy is a sum of Green occupation rewards,
not an inference from equality of the exit fluxes. -/
theorem mark_filtered_occupation {W M L : Type*}
    [Fintype W] [Fintype M] [DecidableEq M] [Fintype L]
    {X : M → L → Type*} [∀ m l, Fintype (X m l)]
    (A : Machine W M L X) (chooseMark : M → Prop) [DecidablePred chooseMark] :
    (∑ x : Site A,if chooseMark (A.mark x.1.1) then rho A x else 0)=
      ∑ m, if chooseMark m then ∑ l,∑ i,(A.D m l).occ i else 0 := by
  let R (m : M) := if chooseMark m then ∑ l,∑ i,(A.D m l).occ i else 0
  have same (w : W) :
      (∑ l,∑ i,if chooseMark (A.mark w) then A.π w l i else 0)=
        A.ν w/A.p (A.mark w)*R (A.mark w) := by
    by_cases h : chooseMark (A.mark w)
    · simp only [R,h,ite_true,Machine.π,Finset.mul_sum]
    · simp [R,h]
  rw [sum_site]
  change (∑ w,∑ l,∑ i,if chooseMark (A.mark w) then A.π w l i else 0)=∑ m,R m
  simp_rw [same]
  have split (w : W) : ∑ m,(if A.mark w=m then A.ν w else 0)*(R m/A.p m)=
        A.ν w/A.p (A.mark w)*R (A.mark w) := by simp [ite_mul];ring
  simp_rw [←split]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [←Finset.sum_mul,A.markLaw]
  field_simp [(A.ppos m).ne']

section Occupancy
variable {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}

theorem native_color_stationary_weight_half (T : NativeWordTier k c hc) (b : Bool) :
    (∑ x : Site T.machine, if T.color x=b then (tierRates T).π x else 0)=(1/2:ℝ) := by
  let A := T.machine
  let u := s2 k c hc
  let J := T.depth
  let B : ℕ := 2^(4*J)
  let hb : 0<B := by dsimp [B];positivity
  let ha := minMass_pos k
  let G := T.guarantees
  let D := (u b).D
  let g := (u b).g
  let F := iidReg (target g) (marginal_prob (u b).prob (u b).meas)
  let N := machine B J D g ha (G b) (u b).low F
  let L := (assemble (workInputs B J D g ha (G b) (u b).low F hb (u b).prob (u b).meas)).lift
  have full : (∑ m,∑ l,∑ i,(N.D m l).occ i)=1 := by
    rw [←N.pi_mass]
    exact (stationary_palm_certificate N _ _ L.init L.gen L.part).1.1
  have align (x : Site A) : T.color x = (A.mark x.1.1).1 := rfl
  simp_rw [(tierRate_exact T).1,align]
  rw [mark_filtered_occupation A (fun m=>m.1=b),Fintype.sum_sigma]
  have term (m : alphabet k b) (l : Fin (J+1)) (i : states B l) :
      (A.D ⟨b,m⟩ l).occ i=(1/2:ℝ)*(N.D m l).occ i := by
    change (weightBranch (N.D m l) (1/2) (by norm_num)).occ i=_
    simp only [Branch.occ,weightBranch,mul_left_comm]
  have each (r : Bool) : (∑ m : alphabet k r,if r=b then ∑ l,∑ i,(A.D ⟨r,m⟩ l).occ i else 0) =
      if r=b then (1/2:ℝ) else 0 := by
    by_cases e : r=b
    · subst r
      simp only [ite_true]
      simp_rw [term,←Finset.mul_sum]
      rw [full,mul_one]
    · simp [e]
  simp_rw [each]
  simp

/-- One actual stationary binary movie coordinate at any physical time,
read from the same epsilon-tier hidden law. -/
theorem native_color_time_half (T : NativeWordTier k c hc)
    (H : Measure (RegularPath (Site T.machine)))
    (law : rawHiddenLaw (tierRates T) (H.map Subtype.val)) (b : Bool) (t : ℝ) :
    H {f | T.color (f.val t)=b}=(1/2:ℝ≥0∞) := by
  let E : ℝ→Set (Site T.machine) := fun _=>{x | T.color x=b}
  have e := law [t] (by simp) E
  rw [Measure.map_apply measurable_subtypeVal (coordEvent_meas E [t])] at e
  have read : Subtype.val ⁻¹' coordEvent E [t] =
      {f : RegularPath (Site T.machine) | T.color (f.val t) = b} := by
    ext f
    simp [coordEvent,E]
  rw [read,rawFrames] at e
  rw [e]
  trans ∑ x : Site T.machine,ENNReal.ofReal (if T.color x=b then (tierRates T).π x else 0)
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : T.color x=b <;> simp [E,h,rawFrames,rawStep]
  · rw [←ENNReal.ofReal_sum_of_nonneg (fun x _=>by split <;>
      first | exact (tierRates T).weight_nonneg x | exact le_rfl),
      native_color_stationary_weight_half,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

end Occupancy

section LeftReversal
variable {X : Type*}

/-- The trajectory equals the specified value on an open interval ending at the given time. -/
def LeftConst (f : RegularPath X) (t : ℝ) (x : X) : Prop :=
  ∃ a < t, ∀ s, a < s → s < t → f.val s = x

theorem exists_left (f : RegularPath X) (t : ℝ) : ∃ x, LeftConst f t x := by
  obtain ⟨a,at',x,e⟩:=(f.property t).2
  exact ⟨x,a,at',e⟩

/-- The value attained immediately to the left of a time on a regular path. -/
def leftValueCore (f : RegularPath X) (t : ℝ) : X :=
  (exists_left f t).choose

/-- The left value in the exported reversal-model interface. -/
abbrev leftValue [_fintype : Fintype X] [_decEq : DecidableEq X]
    [_measurable : MeasurableSpace X] [_singletons : MeasurableSingletonClass X]
    (f : RegularPath X) (t : ℝ) : X :=
  leftValueCore f t

theorem leftValue_is (f : RegularPath X) (t : ℝ) : LeftConst f t (leftValueCore f t) :=
  (exists_left f t).choose_spec

theorem leftUnique {f : RegularPath X} {t : ℝ} {x y : X}
    (hx : LeftConst f t x) (hy : LeftConst f t y) : x = y := by
  obtain ⟨a,at',eq⟩:=hx
  obtain ⟨b,bt,e⟩:=hy
  obtain ⟨s,L,R⟩:=exists_between (max_lt at' bt)
  exact (eq s ((le_max_left ..).trans_lt L) R).symm.trans
    (e s ((le_max_right ..).trans_lt L) R)

variable [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [Fintype X] [DecidableEq X] in
theorem leftValue_meas [Countable X] (t : ℝ) :
    Measurable (fun f : RegularPath X => leftValueCore f t) := by
  apply measurable_to_countable'
  intro x
  have E : (fun f : RegularPath X => leftValueCore f t) ⁻¹' {x} =
      ⋃ N : ℕ, ⋂ n : ℕ, {f : RegularPath X | f.val (approaching t (N+n))=x} := by
    ext f
    constructor
    · intro e
      obtain ⟨a,at',p⟩:=leftValue_is f t
      obtain ⟨N,h⟩:=eventually_atTop.mp ((approaching_lim t).eventually (Ioi_mem_nhds at'))
      apply mem_iUnion.mpr
      refine ⟨N,mem_iInter.mpr ?_⟩
      intro n
      change f.val (approaching t (N+n))=x
      exact (p _ (h _ (Nat.le_add_right _ _)) (approaching_lt ..)).trans e
    · intro e
      obtain ⟨N,h⟩:=mem_iUnion.mp e
      obtain ⟨a,at',p⟩:=leftValue_is f t
      obtain ⟨M,hh⟩:=eventually_atTop.mp ((approaching_lim t).eventually (Ioi_mem_nhds at'))
      have r := p _ (hh (N+M) (Nat.le_add_left _ _)) (approaching_lt ..)
      exact r.symm.trans (mem_iInter.mp h M)
  rw [E]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    measurableSet_eq_fun ((measurable_pi_apply (approaching t (N + n))).comp measurable_subtypeVal)
      measurable_const

/-- On the regular carrier the reversal reads the actual limiting
value from the left. Reversing right values directly would not give
a right-continuous trajectory at a switch. -/
def reverseProper (f : RegularPath X) : RegularPath X :=
  ⟨fun t=>leftValue f (-t),by
    intro t
    obtain ⟨a,at',L⟩:=leftValue_is f (-t)
    obtain ⟨b,bt,R⟩:=(f.property (-t)).1
    refine ⟨⟨-a,by linarith,?_⟩,⟨-b,by linarith,f.val (-t),?_⟩⟩
    · intro s ts sa
      rcases ts.eq_or_lt with e|e
      · rw [e]
      · apply leftUnique (leftValue_is f (-s))
        exact ⟨a,by linarith,fun v av vs=>L v av (by linarith)⟩
    · intro s bs st
      apply leftUnique (leftValue_is f (-s))
      exact ⟨-t,by linarith,fun v av vs=>R v av.le (by linarith)⟩⟩

theorem reverseProper_meas : Measurable (reverseProper (X:=X)) :=
  (Measurable.of_eval fun t=>leftValue_meas (-t)).subtype_mk

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem leftValue_colorFilm (d : X → Bool) (f : RegularPath X) (t : ℝ) :
    leftValueCore (U12B213.colorFilm d f) t = d (leftValueCore f t) := by
  have p := leftValue_is f t
  obtain ⟨a,h,eq⟩:=p
  exact leftUnique (leftValue_is _ _) ⟨a,h,fun s A B=>congrArg d (eq s A B)⟩

theorem raw_left_ae (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (t : ℝ) :
    ∀ᵐ f ∂P,leftValue f t=f.val t := by
  have safe : ∀ᵐ f ∂P,∀ i j : X,¬ Jump f i j t := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact raw_no_deterministic_jump C P (pairLaw_of_raw C P law) i j t
  filter_upwards [safe] with f h
  by_contra n
  apply h (leftValue f t) (f.val t)
  exact ⟨n,rfl,leftValue_is f t⟩

end LeftReversal

theorem proper_reverse_from_coordinates (P : Measure (RegularPath Bool)) [IsProbabilityMeasure P]
    (ae_left : ∀ t, ∀ᵐ f ∂P, leftValue f t = f.val t)
    (rev : (P.map Subtype.val).map backwards = P.map Subtype.val) :
    P.map reverseProper = P := by
  apply regular_law_ext
  rw [Measure.map_map measurable_subtypeVal reverseProper_meas,←rev,
    Measure.map_map backwards_meas measurable_subtypeVal]
  let V := P.map (backwards ∘ Subtype.val)
  let fam (I : Finset ℝ) := V.map (I.restrict (π:=fun _ : ℝ => Bool))
  have lim : IsProjectiveLimit (α:=fun _ : ℝ => Bool) V fam := fun _=>rfl
  apply IsProjectiveLimit.unique _ lim
  intro I
  change (P.map (Subtype.val ∘ reverseProper)).map I.restrict=
    (P.map (backwards ∘ Subtype.val)).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I)
      (measurable_subtypeVal.comp reverseProper_meas),
    Measure.map_map (Finset.measurable_restrict I) (backwards_meas.comp measurable_subtypeVal)]
  apply Measure.map_congr
  have h : ∀ᵐ f ∂P,∀ i : I,leftValue f (-(i:ℝ))=f.val (-(i:ℝ)) :=
    ae_all_iff.mpr (fun i=>ae_left (-(i:ℝ)))
  exact h.mono (fun f hf=>funext hf)

/-- The same result is on the canonical local-J1 Borel sigma algebra,
by equality with the coordinate sigma algebra on regular films. -/
theorem canonical_reversal_event (P : Measure (RegularPath Bool)) (rev : P.map reverseProper = P) :
    ∀ E : Set U12B206.Film,@MeasurableSet U12B206.Film
      (@borel U12B206.Film U12B229.nativeTopology) E→P (reverseProper ⁻¹' E)=P E := by
  intro E e
  have E' : MeasurableSet E := U12B232.borel_le_coordinate _ e
  rw [←Measure.map_apply reverseProper_meas E',rev]

theorem native_reverse_proper {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)) :
    (H.map (U12B213.colorFilm T.color)).map reverseProper=H.map (U12B213.colorFilm T.color) := by
  let Q:=H.map (U12B213.colorFilm T.color)
  have bp : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff
      (U12B213.colorFilm_measurable T.color).aemeasurable).mpr inferInstance
  apply proper_reverse_from_coordinates
  · intro t
    apply (ae_map_iff (U12B213.colorFilm_measurable T.color).aemeasurable
      (measurableSet_eq_fun (leftValue_meas t)
        ((measurable_pi_apply t).comp measurable_subtypeVal))).mpr
    filter_upwards [raw_left_ae (tierRates T) H (tier_raw_law T H law) t] with f h
    change leftValueCore (U12B213.colorFilm T.color f) t = T.color (f.val t)
    rw [leftValue_colorFilm]
    exact congrArg T.color h
  · let project : (ℝ→Site T.machine)→A62U12.Ideal.Film := fun f t=>T.color (f t)
    have mproject : Measurable project :=
      Measurable.of_eval (fun t=>(measurable_of_countable T.color).comp (measurable_pi_apply t))
    have eq : Q.map Subtype.val=(H.map Subtype.val).map (fun f t=>T.color (f t)) := by
      change Q.map Subtype.val=(H.map Subtype.val).map project
      dsimp only [Q]
      rw [Measure.map_map measurable_subtypeVal (U12B213.colorFilm_measurable T.color),
        Measure.map_map mproject measurable_subtypeVal]
      rfl
    rw [eq]
    exact tier_exact_reversal T H law

theorem ideal_phase_left_ae (k c hc b t) :
    ∀ᵐ f ∂(ordinary k c hc b).map (U12B303.filmOf b),leftValue f t=f.val t := by
  apply (ae_map_iff (U12B303.filmOf_meas b).aemeasurable
    (measurableSet_eq_fun (leftValue_meas t)
      ((measurable_pi_apply t).comp measurable_subtypeVal))).mpr
  filter_upwards [physical_good k c hc b,ae_all_iff.mpr (misses_edge k c hc b t)] with p good no
  rcases p with ⟨v,a⟩
  let f := U12B303.filmOf b (v,a)
  change leftValue f t=f.val t
  by_contra ne
  have j : Jump f (leftValue f t) (f.val t) t := ⟨ne,rfl,leftValue_is f t⟩
  obtain ⟨n,nc⟩:=(U12B303.physical_edges good b a t).mp ⟨_,_,j⟩
  exact no n (by linarith)

theorem ideal_reverse_proper (k c hc) :
    (U12B303.idealPath k c hc).map reverseProper=U12B303.idealPath k c hc := by
  apply proper_reverse_from_coordinates
  · intro t
    unfold U12B303.idealPath
    exact (ae_add_measure_iff.mpr
      ⟨Measure.ae_smul_measure (ideal_phase_left_ae k c hc false t) _,
       Measure.ae_smul_measure (ideal_phase_left_ae k c hc true t) _⟩)
  · rw [U12B303.idealPath_coordinate]
    exact physical_reversal k c hc

section SignedPalm
open U12B182 U12B191
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

theorem native_palm_matched_map (seed : X) (d e : X → Bool) {F G : Points X → ℝ}
    (mf : Measurable F) (mg : Measurable G) (cov : EquivariantPoint F)
    (matched : ∀ᵐ f ∂P, MatchLine d e F G f) :
    (sampledAnchor C P law seed d).map (phaseAction F)=sampledAnchor C P law seed e := by
  ext B mB
  rw [Measure.map_apply (phaseAction_meas mf) mB,
    sampledAnchor_apply C P law seed d (mB.preimage (phaseAction_meas mf)),
    sampledAnchor_apply C P law seed e mB]
  exact native_phase_transport C P law seed d e mf mg cov matched mB

theorem actual_previous_even (seed : X) (d : X → Bool) (n : ℕ) :
    (sampledAnchor C P law seed d).map (phaseAction (walk d false n)) =
      sampledAnchor C P law seed d := by
  have all : ∀ᵐ f ∂P,Bilateral d f :=
    ae_all_iff.mpr (fun fw=>native_recurrent C P law seed d fw)
  apply native_palm_matched_map C P law seed d d (walk_meas d false n) (walk_meas d true n)
    (walk_eqv d false n)
  exact all.mono (fun f h=>⟨(walk_pair d n h).backward,(walk_pair d n h).forward⟩)

theorem actual_previous_odd (seed : X) (d : X → Bool) (n : ℕ) :
    (sampledAnchor C P law seed (opp d)).map (phaseAction (toOuter d n)) =
      sampledAnchor C P law seed d := by
  apply native_palm_matched_map C P law seed (opp d) d (toOuter_meas d n) (toCentral_meas d n)
    (toOuter_eqv d n)
  exact (physical_reroot_ae C P law seed d n).mono (fun _ h=>⟨h.backward,h.forward⟩)

/-- The directed color at the prescribed crossing lag, determined by its parity. -/
def phaseColor (d : X → Bool) (n : ℕ) : X → Bool := if n%2=0 then d else opp d

/-- This is a literal path shift to an earlier actual crossing.
The even case takes previous crossings of the same orientation,
and the odd case takes the matched previous opposite orientation. -/
def previousPhase (d : X → Bool) (n : ℕ) : Points X → ℝ :=
  if n%2=0 then walk d false (n/2) else toOuter (opp d) (n/2)

omit [DecidableEq X] in
theorem previousPhase_meas (d : X → Bool) (n : ℕ) : Measurable (previousPhase d n) := by
  unfold previousPhase
  split
  · exact walk_meas ..
  · exact toOuter_meas ..

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem opposite_involution (d : X → Bool) : opp (opp d)=d := by
  funext x
  unfold opp
  cases d x <;> decide

/-- Exact signed-window Palm transport, based on the actual path at
the previous crossing. The lag is prespecified and may be arbitrarily
large. There is no length bias or independence premise. -/
theorem actual_palm_map_to_prior (seed : X) (d : X → Bool) (n : ℕ) :
    (sampledAnchor C P law seed d).map (phaseAction (previousPhase d n))=
      sampledAnchor C P law seed (phaseColor d n) := by
  by_cases e : n%2=0
  · simp only [phaseColor,previousPhase,e,ite_true]
    exact actual_previous_even C P law seed d (n/2)
  · simp only [phaseColor,previousPhase,e,ite_false]
    simpa only [opposite_involution] using actual_previous_odd C P law seed (opp d) (n/2)

end SignedPalm

theorem ideal_ergodic_actual (k c hc) {E : Set U12B206.Film} (mE : MeasurableSet E)
    (inv : ∀ d : ℝ,timeShift d ⁻¹' E=ᵐ[U12B303.idealPath k c hc] E) :
    U12B303.idealPath k c hc E=0 ∨ U12B303.idealPath k c hc E=1 := by
  obtain ⟨B,mB,exactE⟩ := mE
  let P := U12B303.idealPath k c hc
  have Eeq : P E=idealFilm k c hc B := by
    rw [←exactE,←Measure.map_apply measurable_subtypeVal mB,U12B303.idealPath_coordinate]
  rw [Eeq]
  apply original_correlated_film_ergodic k c hc mB.nullMeasurableSet
  intro d
  rw [←U12B303.idealPath_coordinate]
  have mg : MeasurableSet {t : A62U12.Ideal.Film | (t∈slide d ⁻¹' B)↔(t∈B)} :=
    (mB.preimage (slide_meas d)).iff mB
  have ae : ∀ᵐ t ∂P.map Subtype.val,(t∈slide d ⁻¹' B)↔(t∈B) := by
    apply (ae_map_iff measurable_subtypeVal.aemeasurable mg).mpr
    have e := inv d
    rw [←exactE] at e
    filter_upwards [e] with f h
    exact h
  filter_upwards [ae] with f h
  exact h

theorem ideal_short_movie_exact (k c hc) (τ : ℝ) (τ0 : 0 ≤ τ) (τlo : τ ≤ lo c) :
    (U12B303.idealPath k c hc).map (readWindow id 0 τ ∘ Subtype.val)=
      equilibriumUnitTelegraph.map (restrictFilm τ) := by
  rw [←Measure.map_map (readWindow_meas ..) measurable_subtypeVal,U12B303.idealPath_coordinate,
    translated_ideal,native_short_window_telegraph k c hc τ τ0 τlo]

section ChronologicalBinding
open U12B179 U12B182 U12B191
variable {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}

theorem tier_rival_law (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)) :
    hiddenLaw (rivalSkeleton (tierRival T)) (H.map Subtype.val) := by
  unfold tierRival wordRival
  exact array_law _ _ _ _ _ _ law

/-- Orient the visible binary color so that true denotes entry into the chosen color. -/
def intoColor (T : NativeWordTier k c hc) (b : Bool) : Site T.machine→Bool :=
  if b then T.color else opp T.color

theorem intoColor_exact (T : NativeWordTier k c hc) (b : Bool) (x : Site T.machine) :
    intoColor T b x=true ↔ T.color x=b := by
  unfold intoColor opp
  cases b <;> cases h : T.color x <;> simp [h]

theorem intoColor_opp (T : NativeWordTier k c hc) (b : Bool) :
    opp (intoColor T b)=intoColor T (!b) := by
  cases b
  · exact opposite_involution T.color
  · rfl

theorem phaseColor_label (T : NativeWordTier k c hc) (b : Bool) (n : ℕ) :
    phaseColor (intoColor T b) n=intoColor T (if n%2=0 then b else !b) := by
  by_cases e : n%2=0 <;> simp [phaseColor,e,intoColor_opp]

theorem native_cross_exact (T : NativeWordTier k c hc) (x y : Site T.machine) :
    (if T.color x≠T.color y then physical T.machine x y else 0)=cross T.machine x y := by
  by_cases s : T.color x=T.color y
  · have z : T.machine.reg x.1.1 y.1.1=0 := by
      apply le_antisymm _ (T.machine.reg0 ..)
      apply le_of_not_gt
      intro p
      have q : 0<move (appendPerm (2*k+1) (Word k)) T.depth x.1.1 y.1.1 := p
      exact ((opposite_support ..).mp q) s.symm
    simp [s,cross,z]
  · have diff : y.1≠x.1 := by
      intro e
      exact s (congrArg (fun z => z.1.1) e.symm)
    simp [s,physical,A62U12.Physical.inner,baseInner,diff]

/-- Incoming physical flow of the actual tier is the exact weight
in the native chronological entering-mixture Palm law. -/
theorem native_entering_flux (T : NativeWordTier k c hc) (b : Bool)
    (e : Inside (intoColor T b)) :
    entering (tierRival T) (intoColor T b) e=
      ∑ z : Site T.machine,rho T.machine z*cross T.machine z e.val := by
  have eB := (intoColor_exact T b e.val).mp e.property
  unfold entering
  apply Finset.sum_congr rfl
  intro x _
  by_cases s : T.color x=b
  · have yes := (intoColor_exact T b x).mpr s
    have zero := (native_cross_exact T x e.val).symm
    rw [ite_eq_left yes,zero]
    simp [s,eB]
  · have no : intoColor T b x=false := Bool.eq_false_of_not_eq_true
      (fun t=>s ((intoColor_exact T b x).mp t))
    have z := (native_cross_exact T x e.val).symm
    rw [z]
    have neq : T.color x≠T.color e.val := by rw [eB];exact s
    rw [show (if T.color x≠T.color e.val then physical T.machine x e.val else 0)=
      physical T.machine x e.val from ite_eq_left neq]
    simp only [no,Bool.false_eq_true,ite_false]
    rfl

theorem complete_band_meas (E : List (Set ℝ)) (b : Bool) (me : ∀ u ∈ E, MeasurableSet u) :
    MeasurableSet (completeBandEvent 0 b E) := by
  unfold completeBandEvent
  apply MeasurableSet.iUnion
  intro n
  apply hits_meas measurable_id measurable_const
  intro q hq
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hq
  exact ⟨Nat.cast_nonneg _ ,me u hu⟩

theorem uncapped_same_forward {m n : A62U12.Ideal.Film}
    (agree : ∀ t, 0 < t → m t = n t) (b : Bool) (E : List (Set ℝ)) :
    m∈completeBandEvent 0 b E ↔ n∈completeBandEvent 0 b E := by
  have q (j : ℕ) : 0≤capHorizon 0 E j := by
    unfold capHorizon
    have g : 0≤budget (cappedBands E j) :=
      C195.MovieBin.budget_nn _ (fun p hp=>by
        obtain ⟨e,he,rfl⟩:=List.mem_map.mp hp
        exact Nat.cast_nonneg _)
    positivity
  simp only [completeBandEvent,mem_iUnion]
  exact exists_congr (fun i=>hits_local _ _ (q i) (fun t t0 _=>agree t t0) _ _)

/-- The complete band event read on the positive future ray of the actual hidden path. -/
def futureTest (T : NativeWordTier k c hc) (b : Bool) (E : List (Set ℝ)) :
    Set (PositiveRay (Site T.machine)) :=
  C195.ActualFlank.outwardFuture T.color ⁻¹' completeBandEvent 0 b E

theorem futureTest_meas (T : NativeWordTier k c hc) (b : Bool) (E : List (Set ℝ))
    (me : ∀ e ∈ E, MeasurableSet e) : MeasurableSet (futureTest T b E) :=
  (complete_band_meas E b me).preimage (C195.ActualFlank.outwardFuture_meas _)

theorem ordinaryBand_future (T : NativeWordTier k c hc) (b : Bool) (E : List (Set ℝ)) :
    wholeMovie ⁻¹' futureTest T b E=observeReg T.color ⁻¹' completeBandEvent 0 b E := by
  ext f
  change C195.ActualFlank.outwardFuture T.color (wholeMovie f)∈completeBandEvent 0 b E ↔
    observeReg T.color f∈completeBandEvent 0 b E
  exact uncapped_same_forward
    (fun t ht => by simp [C195.ActualFlank.outwardFuture, ht.le, wholeMovie, ray, observeReg]) b E

/-- The normalized Palm measure of actual crossings into the chosen visible color. -/
def physicalPalm (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
    (seed : Site T.machine) (b : Bool) : Measure (RegularPath (Site T.machine)) :=
  (2:ℝ≥0∞) • sampledAnchor (tierRival T) H (tier_rival_law T H law) seed (intoColor T b)

theorem real_chronological_Palm (T : NativeWordTier k c hc)
    (H : Measure (RegularPath (Site T.machine)))
    [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
    (seed : Site T.machine) (b : Bool) (E : List (Option (Set ℝ)))
    (me : ∀ e, some e ∈ E → MeasurableSet e) :
    physicalPalm T H law seed b
      (observeReg T.color ⁻¹' completeBandEvent 0 b (E.map (fun e=>e.getD univ)))=
    tierPalm T H E b 0 := by
  let Es:=E.map (fun e=>e.getD univ)
  have ES : ∀ e∈Es,MeasurableSet e := by
    intro x hx
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
    cases e with
    | none => exact MeasurableSet.univ
    | some e => exact me e he
  let B:=futureTest T b Es
  have mB : MeasurableSet B := futureTest_meas T b Es ES
  let r := tier_rival_law T H law
  have a : (sampledAnchor (tierRival T) H r seed (intoColor T b))
      (wholeMovie ⁻¹' B)=∑ e : Inside (intoColor T b),
        ENNReal.ofReal (entering (tierRival T) (intoColor T b) e) *
          (pinnedFuture (tierRival T) H e) B := by
    rw [sampledAnchor_apply _ _ _ _ _ (mB.preimage wholeMovie_meas)]
    exact native_outer_future_mean (tierRival T) H r (intoColor T b) mB
  change physicalPalm T H law seed b (observeReg T.color ⁻¹' completeBandEvent 0 b Es)=_
  rw [←ordinaryBand_future,physicalPalm,smul_apply,smul_eq_mul,a,Finset.mul_sum]
  let p (e : Site T.machine) :=
    ENNReal.ofReal (2*∑ z : Site T.machine,rho T.machine z*cross T.machine z e)*
      pinned (tierRival T) H 0 e (observeReg T.color ⁻¹' completeBandEvent 0 b Es)
  have term (e : Inside (intoColor T b)) :
      (2:ℝ≥0∞)*(ENNReal.ofReal (entering (tierRival T) (intoColor T b) e) *
        pinnedFuture (tierRival T) H e B)=p e.val := by
    unfold p
    rw [native_entering_flux,pinnedFuture,Measure.map_apply wholeMovie_meas mB]
    have eB : wholeMovie ⁻¹' B = observeReg T.color ⁻¹' completeBandEvent 0 b Es :=
      ordinaryBand_future T b Es
    rw [eB,←mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
  simp_rw [term]
  rw [←Finset.sum_subtype (Finset.univ.filter (fun e : Site T.machine=>intoColor T b e=true))
    (by simp) p,Finset.sum_filter,Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_prod_type]
  let F (v : Bool) : ℝ≥0∞ := ∑ w : Buffer k,∑ l,∑ i,
    if intoColor T b ⟨((v,w),l),i⟩=true then p ⟨((v,w),l),i⟩ else 0
  change (∑ v : Bool,F v)=_
  have eq (v : Bool) : F v=if v=b then ∑ w : Buffer k,∑ l,∑ i,p ⟨((v,w),l),i⟩ else 0 := by
    unfold F
    have q (w : Buffer k) (l) (i) :
        intoColor T b ⟨((v,w),l),i⟩=true ↔ v=b := intoColor_exact T b _
    simp_rw [q]
    by_cases h : v=b <;> simp [h]
  simp_rw [eq]
  cases b <;> simp [p, tierPalm, Es]

/-- Arbitrarily many visit indices to the left of the fixed Palm root
are allowed: take the earlier actual crossing first, preserving the
normalized physical Palm law, then read a complete chronological word
with any prespecified omitted coordinates. -/
theorem native_signed_Palm_product (T : NativeWordTier k c hc)
    (H : Measure (RegularPath (Site T.machine)))
    [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
    (seed : Site T.machine) (b : Bool) (before : ℕ) (E : List (Option (Set ℝ)))
    (me : ∀ e, some e ∈ E → MeasurableSet e) :
    let e:=if before%2=0 then b else !b
    (inspectedColors e E).length≤2*(k+1) ∨ (∃ q,∀ r∈inspectedColors e E,r=q) →
    (physicalPalm T H law seed b)
      ((phaseAction (previousPhase (intoColor T b) before)) ⁻¹'
        (observeReg T.color ⁻¹' completeBandEvent 0 e (E.map (fun x=>x.getD univ))))=
      (E.map (fun x=>x.elim 1 expBand)).prod := by
  intro e sel
  have m (a : Set ℝ) (ha : a∈E.map (fun x=>x.getD univ)) : MeasurableSet a := by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    cases x with
    | none => exact MeasurableSet.univ
    | some x => exact me x hx
  have measurableEvent := (complete_band_meas _ e m).preimage (observeReg_meas T.color)
  have mshift := phaseAction_meas (previousPhase_meas (intoColor T b) before)
  have mass :
      (physicalPalm T H law seed b).map (phaseAction (previousPhase (intoColor T b) before)) =
      physicalPalm T H law seed e := by
    unfold physicalPalm
    rw [Measure.map_smul,actual_palm_map_to_prior,phaseColor_label]
    exact mshift.aemeasurable
  rw [←Measure.map_apply mshift measurableEvent,mass,real_chronological_Palm T H law seed e E me]
  exact tier_palm_selected T H law E e 0 le_rfl sel me

theorem physicalPalm_probability (T : NativeWordTier k c hc)
    (H : Measure (RegularPath (Site T.machine)))
    [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
    (seed : Site T.machine) (b : Bool) : IsProbabilityMeasure (physicalPalm T H law seed b) where
  measure_univ := by
    have h := real_chronological_Palm T H law seed b [] (by simp)
    have t := tier_palm_selected T H law [] b 0 le_rfl (by left;simp [inspectedColors]) (by simp)
    have full : completeBandEvent 0 b []=Set.univ := by
      ext f
      simp [completeBandEvent,cappedBands,hits]
    simpa [full] using h.trans t

end ChronologicalBinding

theorem slot_recovers (b : Bool) (n : ℤ) :
    2*(slot b n).2+(if (slot b n).1 then 1 else 0)=n+(if b then 1 else 0) := by
  have exactSlot (j : ℤ) : 2*(j/2)+(if j%2=1 then 1 else 0)=j := by
    split <;> omega
  simpa [slot] using exactSlot (n+(if b then 1 else 0))

theorem slot_inj (b : Bool) : Function.Injective (slot b) := by
  intro a z e
  have a' := slot_recovers b a
  have z' := slot_recovers b z
  rw [e] at a'
  omega

/-- Embed the finite signed window into the ideal alternating coordinate index. -/
def idealSignedIx (l r : ℕ) : Fin (l + r) ↪ Ix :=
  ⟨fun i=>slot true ((i.val:ℤ)-l),fun i j e=>Fin.ext (by
    have v := slot_inj true e
    omega)⟩

/-- Exact complete, physically counted arbitrary signed-coordinate
rectangles at the ideal's true-direction Palm root. No latent-array
identification is assumed; it is the native Campbell identity. -/
theorem ideal_signed_Palm_product (k c hc) (l r : ℕ) (I : Finset (Fin (l + r)))
    (E : Fin (l + r) → Set ℝ) (mE : ∀ i, MeasurableSet (E i))
    (sel : I.card ≤ 2 * (k + 1) ∨ ∃ b : Bool, ∀ i ∈ I, (idealSignedIx l r i).1 = b) :
    (2:ℝ≥0∞)*ENNReal.ofReal
      (U12B216.wholeMean (U12B303.idealPath k c hc) l r ((I : Set (Fin (l + r))).pi E))=
      ∏ i∈I,expLaw ((fun t : ℝ≥0=>(t:ℝ)) ⁻¹' E i) := by
  classical
  let M:=idealSignedIx l r
  let J := I.map M
  let A (x : Ix) := if p : ∃ i,M i=x then (fun t : ℝ≥0=>(t:ℝ)) ⁻¹' E p.choose else univ
  have Aeq (i : Fin (l + r)) : A (M i)=(fun t : ℝ≥0=>(t:ℝ)) ⁻¹' E i := by
    let p : ∃ j,M j=M i := ⟨i,rfl⟩
    dsimp only [A]
    rw [dite_eq_left p,M.injective p.choose_spec]
  have mm (i : Ix) : MeasurableSet (A i) := by
    unfold A
    split
    · exact (mE _).preimage measurable_coe_nnreal_real
    · exact MeasurableSet.univ
  have arity : colorSites true J=∅ ∨ (colorSites false J).card<2*(k+1) := by
    rcases sel with h|⟨b,h⟩
    · apply order_bound k
      simpa [J] using h
    · have all (x : Ix) (hx : x∈J) : x.1=b := by
        obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
        exact h i hi
      have zero (q : Bool) (ne : q≠b) : colorSites q J=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨x,hx,_⟩:=Finset.mem_image.mp hi
        obtain ⟨xm,xc⟩:=Finset.mem_filter.mp hx
        exact ne (xc.symm.trans (all x xm))
      cases b
      · exact Or.inl (zero true (by decide))
      · right
        rw [zero false (by decide)]
        simp
  let rect := ((I : Set (Fin (l + r))).pi E)
  have rect_m : MeasurableSet rect := MeasurableSet.pi I.countable_toSet (fun i _=>mE i)
  have exactP : center true ⁻¹' (U12B308.rootPacket l r ⁻¹' rect)=((J : Set Ix).pi A) := by
    ext f
    constructor
    · intro h x hx
      change x∈J at hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
      rw [Aeq]
      exact h i hi
    · intro h i hi
      change (f (M i):ℝ)∈E i
      have hx := h (M i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
      rwa [Aeq] at hx
  have rooted : atCross k c hc true (U12B308.rootPacket l r ⁻¹' rect)=∏ x∈J,expLaw (A x) := by
    rw [atCross,Measure.map_apply (center_meas _) (rect_m.preimage (U12B308.root_packet_meas l r)),
      exactP,low_order_rectangle k c hc J arity A mm]
  rw [U12B308.ideal_whole_packet_measure k c hc l r rect_m,rooted,←mul_assoc]
  rw [ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num),one_mul]
  rw [show J=I.map M from rfl,Finset.prod_map]
  exact Finset.prod_congr rfl (fun i _=>congrArg expLaw (Aeq i))

section CrossingRate
variable {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}

theorem native_entering_total_half (T : NativeWordTier k c hc) (b : Bool) :
    (∑ e : Inside (intoColor T b),entering (tierRival T) (intoColor T b) e)=(1/2:ℝ) := by
  simp_rw [native_entering_flux]
  rw [Finset.sum_comm]
  have eq (z : Site T.machine) :
      (∑ e : Inside (intoColor T b),rho T.machine z*cross T.machine z e.val)=
        if T.color z = (!b) then
          (tierRates T).π z * ∑ e : Site T.machine, cross T.machine z e
        else 0 := by
    let f (e : Site T.machine) := rho T.machine z*cross T.machine z e
    change (∑ e : Inside (intoColor T b),f e.val)=_
    rw [←Finset.sum_subtype (Finset.univ.filter (fun e : Site T.machine=>intoColor T b e=true))
      (by simp) f,Finset.sum_filter]
    have r (e : Site T.machine) : (if intoColor T b e=true then f e else 0)=
        if T.color z=(!b) then f e else 0 := by
      by_cases h : T.color z=(!b)
      · by_cases h' : T.color e=b
        · simp [(intoColor_exact T b e).mpr h',h]
        · have a : T.color e=(!b) := by cases b <;> cases u : T.color e <;> simp_all
          have e0 : cross T.machine z e=0 := by rw [←native_cross_exact T z e,h,a];simp
          simp [h,f,e0]
      · have a : T.color z=b := by cases b <;> cases u : T.color z <;> simp_all
        by_cases h' : intoColor T b e=true
        · have d := (intoColor_exact T b e).mp h'
          have e0 : cross T.machine z e=0 := by rw [←native_cross_exact T z e,d,a];simp
          simp [h,h',f,e0]
        · simp [h,h']
    simp_rw [r]
    by_cases h : T.color z=(!b)
    · rw [ite_eq_left h, (tierRate_exact T).1,Finset.mul_sum]
      simp [h,f]
    · simp [h]
  simp_rw [eq]
  exact native_cross_flux_half T (!b)

theorem native_actual_directional_intensity_half (T : NativeWordTier k c hc)
    (H : Measure (RegularPath (Site T.machine))) [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)) (b : Bool) :
    let V:=H.map (U12B213.colorFilm (intoColor T b))
    Integrable U12B206.trueCount V ∧
      (∫ f,U12B206.trueCount f ∂V)=(1/2:ℝ) := by
  have e := U12B216.actual_color_count_flux (tierRival T) (intoColor T b) H (tier_rival_law T H law)
  dsimp only at e ⊢
  exact ⟨e.1,e.2.trans (native_entering_total_half T b)⟩

end CrossingRate

/-- The measured ideal parity-gate value in the specified outward time bin. -/
def idealParityBin (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (D : Set ℝ) : ℝ :=
  let V := U12B303.idealPath k c hc
  U12B220.observedBin V (k:=k+1) (by omega) (U12B314.evenOutward k) D
    (∫ f,U12B206.trueCount f ∂V)

/-- The actual signed ideal parity observable cannot be a product with its time marginal. -/
def idealPhysicalNonproduct (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) : Prop :=
  ¬∃ p : ℝ,0≤p ∧
    idealParityBin k c hc (Ioc c (hi c))=p*expLaw.real (times c (hi c)) ∧
    idealParityBin k c hc (Ioc (hi c) (hi c+Real.log 2))=
      p*expLaw.real (times (hi c) (hi c+Real.log 2))

/-- The actual counted signed ideal parity gate reads the specified
2m+1 complete visits. It is not a product gate: the late bin has
positive mass, the early bin has zero mass, and the latter has
strictly positive unit-exponential marginal mass. -/
theorem ideal_physical_nonproduct (k c hc) : idealPhysicalNonproduct k c hc := by
  have P := U12B314.native_cp54_all_degree_signal k c hc
  change idealParityBin k c hc (Ioc c (hi c))=0 ∧
    idealParityBin k c hc (Ioc (hi c) (hi c+Real.log 2))=Real.exp (-c)/16 at P
  have w : 0<Real.log 2 := Real.log_pos (by norm_num)
  have cp : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have cb : c<hi c := by unfold hi;linarith
  have pExp : 0<Real.exp (-c)-Real.exp (-(hi c)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have e : 0<expLaw.real (times c (hi c)) := by
    unfold Measure.real
    rw [C195.IdealMovie.exponential_band_exact cp cb.le,ENNReal.toReal_ofReal pExp.le]
    exact pExp
  intro h
  obtain ⟨q,_,l,r⟩:=h
  rw [P.1] at l
  rcases mul_eq_zero.mp l.symm with q0|absurd
  · rw [P.2,q0,zero_mul] at r
    exact (ne_of_gt (by positivity : 0<Real.exp (-c)/16)) r
  · exact e.ne' absurd

/-- Exact ideal observable law on the same carrier as the native read.
The statement uses the explicit canonical local-J1 Borel hard check. -/
structure IdealChecks (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (τ : ℝ) : Prop where
  sameFilm : (U12B303.idealPath k c hc).map Subtype.val=idealFilm k c hc
  stationarity : U12B206.lineStationary (U12B303.idealPath k c hc)
  correctReverse : (U12B303.idealPath k c hc).map reverseProper=U12B303.idealPath k c hc
  canonicalErgodic : ∀ E : Set U12B206.Film,
    @MeasurableSet U12B206.Film (@borel U12B206.Film U12B229.nativeTopology) E →
    (∀ d : ℝ,timeShift d ⁻¹' E=ᵐ[U12B303.idealPath k c hc] E) →
    U12B303.idealPath k c hc E=0 ∨ U12B303.idealPath k c hc E=1
  shortMovie : (U12B303.idealPath k c hc).map (readWindow id 0 τ ∘ Subtype.val)=
      equilibriumUnitTelegraph.map (restrictFilm τ)
  nativeNonproduct : idealPhysicalNonproduct k c hc
  signedPalm : ∀ (l r : ℕ) (I : Finset (Fin (l + r))) (E : Fin (l + r) → Set ℝ),
    (∀ i, MeasurableSet (E i)) →
    (I.card ≤ 2 * (k + 1) ∨ ∃ b : Bool, ∀ i ∈ I, (idealSignedIx l r i).1 = b) →
    (2:ℝ≥0∞)*ENNReal.ofReal
      (U12B216.wholeMean (U12B303.idealPath k c hc) l r ((I : Set (Fin (l + r))).pi E))=
      ∏ i∈I,expLaw ((fun t : ℝ≥0=>(t:ℝ)) ⁻¹' E i)

theorem ideal_checks (k c hc τ) (pτ : 0 ≤ τ) (τlo : τ ≤ lo c) : IdealChecks k c hc τ :=
  ⟨U12B303.idealPath_coordinate k c hc,U12B303.ideal_native_stationary k c hc,
    ideal_reverse_proper k c hc,fun _ me inv=>ideal_ergodic_actual k c hc
      (U12B232.borel_le_coordinate _ me) inv,ideal_short_movie_exact k c hc τ pτ τlo,
    ideal_physical_nonproduct k c hc, fun l r I E m=>ideal_signed_Palm_product k c hc l r I E m⟩

/-- Physical occupancy, crossing, movie and Palm checks for the same hidden tier law. -/
structure NativeChecks {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
    (τ ε : ℝ) : Prop where
  correctReverse :
    (H.map (U12B213.colorFilm T.color)).map reverseProper = H.map (U12B213.colorFilm T.color)
  occupancy : ∀ b t,H {f | T.color (f.val t)=b}=(1/2:ℝ≥0∞)
  actualDirectionalRate : ∀ b,let V:=H.map (U12B213.colorFilm (intoColor T b))
    Integrable U12B206.trueCount V ∧ (∫ f,U12B206.trueCount f ∂V)=(1/2:ℝ)
  shortMovie : eventTV (equilibriumUnitTelegraph.map (restrictFilm τ))
      (rawMovie H T.color τ)≤ENNReal.ofReal ε
  palmNormalized : ∀ seed b,IsProbabilityMeasure (physicalPalm T H law seed b)
  signedPalm : ∀ seed b before (E : List (Option (Set ℝ))),
    (∀ e, some e ∈ E → MeasurableSet e) →
    let e:=if before%2=0 then b else !b
    (inspectedColors e E).length≤2*(k+1) ∨ (∃ q,∀ r∈inspectedColors e E,r=q) →
    (physicalPalm T H law seed b)
      ((U12B191.phaseAction (previousPhase (intoColor T b) before)) ⁻¹'
        (observeReg T.color ⁻¹' completeBandEvent 0 e (E.map (fun x=>x.getD univ))))=
        (E.map (fun x=>x.elim 1 expBand)).prod

theorem native_checks {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
    (τ ε W : ℝ) (τ0 : 0 ≤ τ) (τlo : τ ≤ lo c) (τW : τ ≤ W)
    (tv : eventTV (targetMovie k c hc W) (rawMovie H T.color W) ≤ ENNReal.ofReal ε) :
    NativeChecks T H law τ ε :=
  ⟨native_reverse_proper T H law,native_color_time_half T H (tier_raw_law T H law),
    native_actual_directional_intensity_half T H law,same_one_window_telegraph T H τ0 τlo τW tv,
    physicalPalm_probability T H law,native_signed_Palm_product T H law⟩

/-- The frozen matched Eq. (5) with canonical ideal, measured Palm,
actual occupancy and the same literal epsilon-dependent upper CTMC. -/
theorem frozenRateWithExactObservables (k c hc u v z τ) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (τ0 : 0 < τ)
    (τlo : τ < lo c) (zτ : z ≤ τ) :
    IdealChecks k c hc τ ∧
    ∃ Cσ CK CΛ δ : ℝ,0<Cσ ∧ 0<CK ∧ 0<CΛ ∧ 0<δ ∧
    (0<sigmaLower k u v z c ∧ 0<jumpLower k u v z c ∧ 0<peakLower k u v z c) ∧
    ∀ ε : ℝ,0<ε→ε≤δ→
    let W:=paperWidth k u v z c
    let I:=targetMovie k c hc W
    (ENNReal.ofReal (sigmaLower k u v z c/ε)≤optCost I ε Competitor.diss ∧
      optCost I ε Competitor.diss≤ENNReal.ofReal (Cσ/ε)) ∧
    (ENNReal.ofReal (jumpLower k u v z c/ε)≤optCost I ε Competitor.jumps ∧
      optCost I ε Competitor.jumps≤ENNReal.ofReal (CK/ε)) ∧
    (ENNReal.ofReal (peakLower k u v z c/ε^2)≤optCost I ε Competitor.peak ∧
      optCost I ε Competitor.peak≤ENNReal.ofReal (CΛ/ε^2)) ∧
    ∃ (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
      (pH : IsProbabilityMeasure H)
      (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)),
      let M:=exactNativeModel T H pH law
      eventTV I (M.movie W)≤ENNReal.ofReal ε ∧
      M.diss ≤ ENNReal.ofReal (Cσ / ε) ∧ M.jumps ≤ ENNReal.ofReal (CK / ε) ∧
      M.peak ≤ ENNReal.ofReal (CΛ / ε^2) ∧
      ((((H.map Subtype.val).map (fun f t=>T.color (f t))).map backwards)=
        (H.map Subtype.val).map (fun f t=>T.color (f t))) ∧ WitnessExtras T H W ε ∧
      @NativeChecks k c hc T H pH law τ ε := by
  refine ⟨ideal_checks k c hc τ τ0.le τlo.le,?_⟩
  obtain ⟨CS, CJ, CP, δ, s, j, p, r, pos, rate⟩ :=
    raw_rate_core k c hc u v z hu hv hcut hz (zτ.trans τlo.le)
  refine ⟨CS,CJ,CP,δ,s,j,p,r,pos,?_⟩
  intro ε ε0 small
  obtain ⟨ES,EK,EP,T,H,pH,law,movie,hs,hj,hp,rev,extras⟩ := rate ε ε0 small
  let _ : IsProbabilityMeasure H := pH
  have v0 : 0<v := hu.trans hv
  have wp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have L : 0≤reach k v z := by unfold reach;positivity
  have width : τ≤paperWidth k u v z c := by
    unfold paperWidth hi
    unfold lo at τlo
    have q := Real.log_pos (by norm_num : (1:ℝ)<3/2)
    linarith
  exact ⟨ES,EK,EP,T,H,pH,law,movie,hs,hj,hp,rev,extras,
    native_checks T H law τ ε (paperWidth k u v z c) τ0.le τlo.le width movie⟩

end C195.WitnessExact
