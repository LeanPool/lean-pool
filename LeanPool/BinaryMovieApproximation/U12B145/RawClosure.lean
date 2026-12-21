/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.Lumping

/-! Extend the original lower bound to a finite stationary CTMC *without*
positive stationary weights, positive exit clocks, or reciprocal support
as fields. Irreversible positive stationary flow has infinite entropy. -/

@[expose] public section
namespace U12B145
open Finset Set MeasureTheory A62U12.Ideal A62U12.Flow A62U12.Path A62U12.Family U12B105
open scoped Matrix.Norms.Operator ENNReal NNReal
noncomputable section


variable {X : Type*} [Fintype X] [DecidableEq X] (C : StationaryRates X)

open Classical in
/-- Stationary initial row without a prior, or a raw propagator entry given a prior. -/
def rawStep (p : Option (ℝ × X)) (t : ℝ) (j : X) : ℝ≥0∞ :=
  match p with
  | none=>ENNReal.ofReal (C.π j)
  | some (a,i)=>ENNReal.ofReal (propM (rawGenerator C) (t-a) i j)

open Classical in
/-- Probability of satisfying frame masks under the raw stationary transition family. -/
def rawFrames (F : ℝ → Set X) (p : Option (ℝ × X)) : List ℝ→ℝ≥0∞
  | []=>1
  | t::l=>∑ x,rawStep C p t x*(if x∈F t then rawFrames F (some (t,x)) l else 0)

open Classical in
/-- The path measure agrees with the raw transition family on all strictly ordered cylinders. -/
def rawHiddenLaw [MeasurableSpace X] (P : Measure (ℝ → X)) : Prop :=
  ∀ l : List ℝ,l.Pairwise (·<·) → ∀ F : ℝ→Set X,
    P (coordEvent F l)=rawFrames C F none l

open Classical in
theorem fiber_fold {Y : Type*} [Fintype Y] (f : Y → X) (a : Y → ℝ≥0∞) (b : X → ℝ≥0∞) :
    (∑ i,a i*b (f i))=∑ j,(∑ i,if f i=j then a i else 0)*b j := by
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

open Classical in
theorem ofReal_select {Y : Type*} [Fintype Y] (f : Y → ℝ) (p : Y → Prop)
    [DecidablePred p] (nn : ∀ i, 0 ≤ f i) :
    (∑ i,if p i then ENNReal.ofReal (f i) else 0) =
      ENNReal.ofReal (∑ i,if p i then f i else 0) := by
  have e (i : Y) : 0≤(if p i then f i else 0) := by split <;> first | exact nn i | rfl
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>e i)]
  exact Finset.sum_congr rfl (fun i _=>by split_ifs <;> simp)

open Classical in
theorem lump_step (recip : supportedReciprocal C) (p : Option (ℝ × Lifted C)) (t : ℝ)
    (prior : ∀ a i, p = some (a, i) → a ≤ t) (j : X) :
    (∑ v, if forget C v = j then (rivalSkeleton (liftRival C recip)).step p t v else 0) =
      rawStep C (p.map (fun u => (u.1, forget C u.2))) t j := by
  cases p with
  |
    none =>
    change
      (∑ v, if forget C v = j then ENNReal.ofReal ((liftRival C recip).π v) else 0) =
        ENNReal.ofReal (C.π j)
    rw [ofReal_select _ _ (fun i => ((liftRival C recip).positive i).le), lift_initial]
  | some p =>
    obtain ⟨a, i⟩ := p
    let G := generatorQ (liftRival C recip)
    have ge : 0 ≤ t - a := sub_nonneg.mpr (prior a i rfl)
    change
      (∑ v, if forget C v = j then ENNReal.ofReal (propM G (t - a) i v) else 0) =
        ENNReal.ofReal (propM (rawGenerator C) (t - a) (forget C i) j)
    rw [ofReal_select _ _ (fun v => (native_flow (liftRival C recip) _ ge i).1 v),
      lift_semigroup C recip]

open Classical in
theorem lump_frames (recip : supportedReciprocal C) (F : ℝ → Set X)
    (p : Option (ℝ × Lifted C)) (l : List ℝ) (ordered : l.Pairwise (· < ·))
    (prior : ∀ t ∈ l, ∀ a i, p = some (a, i) → a ≤ t) :
    frameWeight (rivalSkeleton (liftRival C recip)) (fun t => forget C ⁻¹' F t) p l =
      rawFrames C F (p.map (fun u => (u.1, forget C u.2))) l := by
  induction l generalizing p with
  | nil => rfl
  | cons t ls
    ih =>
    have eq (v : Lifted C) :=
      ih (some (t, v)) ordered.of_cons
        (fun a ha r j e => by
          obtain ⟨rfl, rfl⟩ := Option.some.inj e |> Prod.mk.inj
          exact ((List.pairwise_cons.mp ordered).1 a ha).le)
    simp only [frameWeight, rawFrames, Set.mem_preimage, eq, Option.map_some]
    rw [fiber_fold (forget C) (fun x => (rivalSkeleton (liftRival C recip)).step p t x)
        (fun x => if x ∈ F t then rawFrames C F (some (t, x)) ls else 0)]
    apply Finset.sum_congr rfl
    intro j _
    rw [lump_step C recip p t (prior t List.mem_cons_self) j]

variable [MeasurableSpace X] [MeasurableSingletonClass X]

open Classical in
/-- Project a lifted path to its original state at every time. -/
def eraseAux (f : ℝ → Lifted C) : ℝ→X := forget C ∘ f

open Classical in
omit [MeasurableSingletonClass X] [DecidableEq X] in
theorem eraseAux_meas [MeasurableSpace (Lifted C)] [MeasurableSingletonClass (Lifted C)] :
    Measurable (eraseAux C) :=
  Measurable.of_eval (fun t=>(measurable_of_countable (forget C)).comp (measurable_pi_apply t))

open Classical in
theorem raw_law_unique (P Q : Measure (ℝ → X)) [IsFiniteMeasure P]
    (p : rawHiddenLaw C P) (q : rawHiddenLaw C Q) : P=Q := by
  apply atom_ext
  intro I v
  rw [atom,cylinder_assignment,p _ (ordered_timeList I),q _ (ordered_timeList I)]

open Classical in
theorem lifted_projects (recip : supportedReciprocal C)
    [MeasurableSpace (Lifted C)] [MeasurableSingletonClass (Lifted C)]
    (P : Measure (ℝ → Lifted C)) (pl : hiddenLaw (rivalSkeleton (liftRival C recip)) P) :
    rawHiddenLaw C (P.map (eraseAux C)) := by
  intro l ls F
  rw [Measure.map_apply (eraseAux_meas C) (coordEvent_meas F l)]
  have E : eraseAux C ⁻¹' coordEvent F l=coordEvent (fun t=>forget C ⁻¹' F t) l := rfl
  rw [E,pl l ls,lump_frames C recip _ none l ls (by simp)]
  rfl


open Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem reciprocal_stationary_flow :
    supportedReciprocal C ↔ ∀ i j,0<C.π i*C.rate i j→0<C.π j*C.rate j i := by
  constructor
  · intro recip i j e
    have pi : 0<C.π i := pos_of_mul_pos_left e (C.nonneg i j)
    have q : 0<C.rate i j := pos_of_mul_pos_right e (C.weight_nonneg i)
    have pj : 0<C.π j := by
      by_contra h
      rw [rate_closed C ⟨i,pi⟩ h] at q
      exact lt_irrefl _ q
    exact mul_pos pj (recip ⟨i,pi⟩ ⟨j,pj⟩ q)
  · intro r i j e
    exact pos_of_mul_pos_right (r i j (mul_pos i.property e)) (C.weight_nonneg j)

open Classical in
/-- Finite stationary-flow KL, with the conventional infinite value when
the reverse stationary flow of a positive edge is absent. -/
def extendedEntropy : ℝ≥0∞ :=
  if supportedReciprocal C then ENNReal.ofReal (rawDissipation C) else ⊤

open Classical in
omit [DecidableEq X] in
theorem lift_window {T L : ℝ} [MeasurableSpace (Lifted C)] [MeasurableSingletonClass (Lifted C)]
    (b : X → Bool) (H : Measure (RegularPath (Lifted C))) (P : Measure (ℝ → X))
    (eq : (H.map Subtype.val).map (eraseAux C) = P) :
    H.map (readWindow (b ∘ forget C) (-L) T ∘ Subtype.val)=P.map (readWindow b (-L) T) := by
  rw [←eq,Measure.map_map (readWindow_meas ..) (eraseAux_meas C),
    Measure.map_map ((readWindow_meas ..).comp (eraseAux_meas C)) measurable_subtype_coe]
  rfl


open Classical in
theorem stationary_lift_exists (p : supportedReciprocal C)
    [MeasurableSpace (Lifted C)] [MeasurableSingletonClass (Lifted C)]
    (P : Measure (ℝ → X)) (pl : rawHiddenLaw C P) :
    ∃ H : Measure (RegularPath (Lifted C)),IsProbabilityMeasure H ∧
      hiddenLaw (rivalSkeleton (liftRival C p)) (H.map Subtype.val) ∧
        (H.map Subtype.val).map (eraseAux C)=P := by
  have ne : ∃ i,0<C.π i := by
    by_contra! h
    have z (i : X) : C.π i=0 := weight_outside C (not_lt_of_ge (h i))
    simpa [z] using C.total
  obtain ⟨i,h⟩ := ne
  obtain ⟨H,ps,ls,_,_⟩ := rival_cadlag_law (liftRival C p) ((⟨i,h⟩:Support C),false)
  let _ : IsProbabilityMeasure H := ps
  let _ : IsFiniteMeasure ((H.map Subtype.val).map (eraseAux C)) := inferInstance
  exact ⟨H,ps,ls,raw_law_unique C _ P (lifted_projects C p _ ls) pl⟩

open Classical in
/-- Original uncapped lower for any finite stationary CTMC law and
ordinary binary W-movie, even if support is proper or contains absorbing
states. No normalization, clock, or rate restriction is a premise. -/
theorem arbitrary_finite_uncapped_W_lower (k c hc u v z) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) :
    let L := reach k v z
    let W := L+outerR k u v z c
    ∃ εmax : ℝ,0<εmax ∧ ∀ ε,0<ε→ε≤εmax→
       ∀ (A : StationaryRates X) (b : X→Bool) (P : Measure (ℝ→X)), IsProbabilityMeasure P →
         rawHiddenLaw A P →
         eventTV ((idealFilm k c hc).map (readWindow id (-L) W))
           (P.map (readWindow b (-L) W))≤ENNReal.ofReal ε →
         ENNReal.ofReal ((inverseNumerator k u v z c/2)/ε)≤extendedEntropy A := by
  intro L W
  obtain ⟨εmax,pos,lower⟩ := original_uncapped_W_lower k c hc u v z hu hv hcut hz hshort
  refine ⟨εmax,pos,?_⟩
  intro ε ε0 εsm A b P prob law tv
  by_cases p : supportedReciprocal A
  · let _ : IsProbabilityMeasure P := prob
    let _ : MeasurableSpace (Lifted A) := ⊤
    let _ : MeasurableSingletonClass (Lifted A) := ⟨fun _=>trivial⟩
    obtain ⟨H,ps,ls,eq⟩ := stationary_lift_exists A p P law
    let _ : IsProbabilityMeasure H := ps
    rw [←lift_window A b H P eq] at tv
    have h := lower ε ε0 εsm (liftRival A p) (b ∘ forget A) H ls tv
    rw [extendedEntropy,ite_eq_left p,←lift_entropy A p]
    exact ENNReal.ofReal_le_ofReal h
  · rw [extendedEntropy,ite_eq_right p]
    exact le_top

open Classical in
/-- Forget the extra rival hypotheses, retaining only its stationary weights and jump rates. -/
def nativeRates (A : Rival X) : StationaryRates X :=
  ⟨A.π,A.rate,(fun i=>(A.positive i).le),A.norm,A.nonneg,A.loop,A.stationary⟩

open Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem nativeRates_gen (A : Rival X) : rawGenerator (nativeRates A)=generatorQ A := by
  ext i j
  rw [generator_entry]
  rfl

open Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem nativeRates_frames (A : Rival X) (F : ℝ → Set X) (p : Option (ℝ × X)) (l : List ℝ) :
    rawFrames (nativeRates A) F p l=frameWeight (rivalSkeleton A) F p l := by
  have step (p : Option (ℝ×X)) (t : ℝ) (x : X) :
      rawStep (nativeRates A) p t x=(rivalSkeleton A).step p t x := by
    cases p with
    | none=>rfl
    | some q =>
      rcases q with ⟨a,i⟩
      unfold rawStep
      rw [nativeRates_gen]
      rfl
  induction l generalizing p with
  | nil=>rfl
  | cons t l ih=>simp only [rawFrames,frameWeight,step,ih]

open Classical in
/-- The finite part of the admissible raw entropy set; infinite-cost
irreversible arrays are covered by the lower inequality and do not change
the infimum in the presence of the finite upper witness. -/
def rawFiniteCosts {W : ℝ} (target : Measure (Icc 0 W → Bool)) (start ε : ℝ) : Set ℝ :=
  {q | ∃ (Y : Type) (F : Fintype Y) (dec : DecidableEq Y) (m : MeasurableSpace Y),
    let _ := F; let _ := dec; let _ := m
    ∃ singles : MeasurableSingletonClass Y,
    let _ := singles
    ∃ (A : StationaryRates Y) (b : Y→Bool) (P : Measure (ℝ→Y)),
    IsProbabilityMeasure P ∧ rawHiddenLaw A P ∧
      eventTV target (P.map (readWindow b start W))≤ENNReal.ofReal ε ∧
      supportedReciprocal A ∧ q=rawDissipation A}

open Classical in
theorem raw_native_costs_eq {W : ℝ} (target : Measure (Icc 0 W → Bool)) (d ε : ℝ) :
    rawFiniteCosts target d ε = nativeCosts target d ε := by
  ext q
  constructor
  · rintro ⟨Y,F,dec,m,sing,A,b,P,prob,law,tv,rec,price⟩
    let _ := F; let _ := dec; let _ := m; let _ := sing; let _ := prob
    let _ : MeasurableSpace (Lifted A) := ⊤
    let _ : MeasurableSingletonClass (Lifted A) := ⟨fun _=>trivial⟩
    obtain ⟨H,ps,ls,eq⟩ := stationary_lift_exists A rec P law
    have movie := lift_window A (L:=-d) b H P eq (T:=W)
    rw [neg_neg] at movie
    exact ⟨Lifted A,inferInstance,inferInstance,inferInstance,inferInstance,
      liftRival A rec,b ∘ forget A,H,ps,ls,movie ▸ tv,price.trans (lift_entropy A rec).symm⟩
  · rintro ⟨Y,F,dec,m,sing,A,b,H,prob,law,tv,price⟩
    let _ := F; let _ := dec; let _ := m; let _ := sing; let _ := prob
    let P := H.map Subtype.val
    let C := nativeRates A
    have Hprob : IsProbabilityMeasure P := inferInstance
    have ls : rawHiddenLaw C P := by
      intro l sorted Fs
      rw [nativeRates_frames A]
      exact law l sorted Fs
    have rc : supportedReciprocal C := fun i j=>A.reciprocal i j
    have obs : P.map (readWindow b d W)=H.map (readWindow b d W ∘ Subtype.val) :=
      Measure.map_map (readWindow_meas ..) measurable_subtype_coe
    exact ⟨Y,F,dec,m,sing,C,b,P,Hprob,ls,obs.symm ▸ tv,rc,price⟩

open Classical in
/-- Original S6 optimal observed entropy, without any microscopic peak,
jump intensity, support, irreducibility, or positive-exit condition on
the competing finite stationary CTMC. -/
theorem original_uncapped_entropy_theta (k c hc u v z) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) :
    let L := reach k v z
    let W := L+outerR k u v z c
    let P := (idealFilm k c hc).map (readWindow id (-L) W)
    ∃ a A εmax : ℝ,0<a ∧ 0<A ∧ 0<εmax ∧ ∀ ε : ℝ,0<ε→ε≤εmax→
        a/ε≤sInf (rawFiniteCosts P (-L) ε) ∧ sInf (rawFiniteCosts P (-L) ε)≤A/ε := by
  simp_rw [raw_native_costs_eq]
  exact native_uncapped_entropy_theta k c hc u v z hu hv hcut hz hshort

end
end U12B145
