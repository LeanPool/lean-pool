/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.MarkedKL

/-! Supports the binary-movie formalization, beginning with `Entry`. -/

@[expose] public section
noncomputable section
namespace C195.AggregateKL
open Set Filter MeasureTheory InformationTheory
open A62U12.Path A62U12.Ideal U12B145 U12B176 U12B179 U12B184
open C195.ActualJump C195.RawDirectedCount C195.PalmAllocation C195.RawPalm C195.RawFirst
  C195.RawStopped
open C195.TwoPalm C195.ActualFlank C195.MovieBin C195.MarkedKL
open scoped Topology ENNReal NNReal





variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : StationaryRates X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : rawHiddenLaw C (P.map Subtype.val))

/-- False-to-true directed edges with strictly positive stationary flux. -/
abbrev Entry (d : X → Bool) :=
  {p : X×X // d p.1=false ∧ d p.2=true ∧ 0<C.π p.1*C.rate p.1 p.2}

/-- An entrance edge together with an admissible positive itinerary from its arrival state. -/
abbrev Tag (d : X → Bool) := Σ p : Entry C d,GoodWord C d p.val.2

/-- Tagged ray pairs whose future realizes the itinerary with total clock time at most `H`. -/
def cappedTag (d : X → Bool) (i : Tag C d) (H : ℝ) : Set (RayPair X) :=
  (univ : Set (PastRay X)) ×ˢ (extendZero i.1.val.2 ⁻¹'
    (wordStop d i.2.val ∩ {z | (blockClock i.2.val.length z).1≤H}))

theorem cappedTag_meas (d : X → Bool) (i : Tag C d) (H : ℝ) :
    MeasurableSet (cappedTag C d i H) :=
  MeasurableSet.univ.prod (((wordStop_meas d i.2.val).inter
    (measurableSet_le (blockClock_meas
      (X:=X) i.2.val.length).fst measurable_const)).preimage (extendZero_meas i.1.val.2))

/-- Jump times on the tagged edge satisfying the capped two-sided ray test. -/
def entrySites (d : X → Bool) (i : Tag C d) (H : ℝ) (f : RegularPath X) : Set ℝ :=
  jumpSet f i.1.val.1 i.1.val.2 ∩ {t | bothRay t f∈cappedTag C d i H}

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem entrySites_finite (d : X → Bool) (i : Tag C d) (H : ℝ) (f : RegularPath X) :
    (entrySites C d i H f).Finite :=
  (finite_jumpSet f i.1.val.1 i.1.val.2).inter_of_left _

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem site_shifted (d : X → Bool) (i : Tag C d) (H : ℝ) (f : RegularPath X)
    {t : ℝ} (h : t ∈ entrySites C d i H f) :
    wholeMovie (timeShift t f)∈wordStop d i.2.val ∧
    (blockClock i.2.val.length (wholeMovie (timeShift t f))).1≤H := by
  have HH : extendZero i.1.val.2 (postRay t f)∈wordStop d i.2.val ∩
      {z | (blockClock i.2.val.length z).1≤H} := h.2.2
  rw [C195.RawStopped.postRay_extend_actual f t i.1.val.2 h.1.2.2.1] at HH
  exact HH

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem same_site_tag (d : X → Bool) (i j : Tag C d) (H : ℝ) (f : RegularPath X)
    {t : ℝ} (hi : t ∈ entrySites C d i H f) (hj : t ∈ entrySites C d j H f) : i=j := by
  rcases i with ⟨p,S⟩
  rcases j with ⟨q,T⟩
  have labels := jump_labels_unique hi.1.2 hj.1.2
  have eq : p=q := Subtype.ext (Prod.ext labels.1 labels.2)
  subst q
  have hS := (site_shifted C d ⟨p,S⟩ H f hi).1
  have hT := (site_shifted C d ⟨p,T⟩ H f hj).1
  have he : S.val=T.val := by
    by_contra n
    exact Set.disjoint_left.mp (wordStop_disjoint d n) hS hT
  have ts : S=T := Subtype.ext he
  subst T
  rfl

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- On each realized physical path any finite subcollection of itinerary
strata, charged for every genuine hold including the real terminal
crossing, fits injectively into the already established allocation.
The root entrance and stopped word are unique at a given time. -/
theorem pathwise_partial_charge (d : X → Bool) (H : ℝ) (hH : 0 ≤ H) (f : RegularPath X)
    (tags : Finset (Tag C d)) :
    (∑ i∈tags,(i.2.val.length:ℝ≥0∞) * ((entrySites C d i H f).ncard:ℝ≥0∞))≤
      allocatedTotal d univ H f := by
  let D : Type _ := Σ i : { i // i∈tags },(entrySites C d i.val H f) × Fin i.val.2.val.length
  let B : Type _ := Σ p : X×X,Allocated d univ H 0 1 p.1 p.2 f
  let _ (i : {i // i∈tags}) : Fintype (entrySites C d i.val H f) :=
    (entrySites_finite C d i.val H f).fintype
  let _ (p : X×X) : Fintype (Allocated d univ H 0 1 p.1 p.2 f) :=
    (allocated_finite d univ H 0 1 p.1 p.2 f (by linarith)).fintype
  let _ : Fintype D := by unfold D; infer_instance
  let _ : Fintype B := by unfold B; infer_instance
  have data (i : {i // i∈tags}) (t : entrySites C d i.val H f) :
      ∃ G : Fin i.val.2.val.length→ℝ×ℝ,Function.Injective G ∧
        (∀ k,(G k).1=t.val) ∧ (∀ k,∃ x e,G k∈Allocated d univ H 0 1 x e f) := by
    have tw := site_shifted C d i.val H f t.property
    have j := t.property.1.2
    have hc : t.val∈Ico (0:ℝ) 1 := ⟨t.property.1.1.1.le,t.property.1.1.2⟩
    exact stopped_budget_injection d _ f t.val H _ _ hc
      i.val.1.property.1 i.val.1.property.2.1 j tw.1.2 tw.2
  choose G Ginj Gt Gm using data
  let F : D→B := fun q =>
    let m:=Gm q.1 q.2.1 q.2.2
    ⟨(m.choose,m.choose_spec.choose),⟨G q.1 q.2.1 q.2.2,m.choose_spec.choose_spec⟩⟩
  have FI : Function.Injective F := by
    rintro ⟨i,⟨t,k⟩⟩ ⟨j,⟨u,l⟩⟩ e
    have pair : G i t k=G j u l := congrArg (fun q : B=>q.2.val) e
    have time : t.val=u.val := by rw [←Gt i t k,←Gt j u l,pair]
    have tags' : i=j := Subtype.ext (same_site_tag C d i.val j.val H f t.property
      (time.symm ▸ u.property))
    subst j
    have tu : t=u := Subtype.ext time
    subst u
    have kl := Ginj i t pair
    subst l
    rfl
  have card := Fintype.card_le_of_injective F FI
  have CD : Fintype.card D = ∑ i∈tags, i.2.val.length*(entrySites C d i H f).ncard := by
    change Fintype.card (Σ i : {i // i∈tags},(entrySites C d i.val H f) × Fin i.val.2.val.length)=_
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod,Fintype.card_fin,Set.fintypeCard_eq_ncard]
    have un : (Finset.univ : Finset {i // i∈tags})=tags.attach := by ext i;simp
    rw [un]
    simpa only [mul_comm] using (Finset.sum_attach tags (fun i : Tag C d=>
      i.2.val.length*(entrySites C d i H f).ncard))
  have CB : Fintype.card B =
      ∑ x : X,∑ e : X,(Allocated d univ H 0 1 x e f).ncard := by
    change Fintype.card (Σ p : X×X,Allocated d univ H 0 1 p.1 p.2 f)=_
    rw [Fintype.card_sigma]
    simp only [Set.fintypeCard_eq_ncard]
    exact Fintype.sum_prod_type (fun p : X×X=>(Allocated d univ H 0 1 p.1 p.2 f).ncard)
  rw [CD,CB] at card
  unfold allocatedTotal allocatedCount
  exact_mod_cast card


/-- Stationary entrance flux times the embedded probability weight of the tagged itinerary. -/
def tagWeight (d : X → Bool) (i : Tag C d) : ℝ≥0∞ :=
  positiveWeight C i.1.val.1 i.1.val.2 i.2.val

include law in
/-- Two-sided intensity of the tagged entrance restricted by the duration cap. -/
def cappedWeight (d : X → Bool) (i : Tag C d) (H : ℝ) : ℝ≥0∞ :=
  twoIntensity C P law i.1.val.1 i.1.val.2 (cappedTag C d i H)

include law in
theorem capped_is_count (d : X → Bool) (i : Tag C d) (H : ℝ) :
    cappedWeight C P law d i H=∫⁻ f,((entrySites C d i H f).ncard:ℝ≥0∞) ∂P :=
  twoIntensity_apply C P law i.1.val.1 i.1.val.2 (cappedTag_meas C d i H)

include law in
omit [IsProbabilityMeasure P] in
theorem capped_count_ae (d : X → Bool) (i : Tag C d) (H : ℝ) :
    AEMeasurable (fun f=>((entrySites C d i H f).ncard:ℝ≥0∞)) P := by
  have v := bothPoint_ae C P law i.1.val.1 i.1.val.2 (cappedTag_meas C d i H)
  apply v.congr
  exact Filter.Eventually.of_forall (fun f => bothPoint_apply _ _ f (cappedTag_meas C d i H))

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem cap_mono (d : X → Bool) (i : Tag C d) : Monotone (cappedTag C d i) := by
  intro H K hk p pm
  exact ⟨pm.1,pm.2.1,pm.2.2.trans hk⟩

include law in
theorem cappedWeight_mono (d : X → Bool) (i : Tag C d) : Monotone (cappedWeight C P law d i) :=
  fun _ _ h=>measure_mono (cap_mono C d i h)

include law in
theorem finite_tags_capped_budget (d : X → Bool) (tags : Finset (Tag C d)) (H : ℝ) (hH : 0 ≤ H) :
    (∑ i∈tags,(i.2.val.length:ℝ≥0∞)*cappedWeight C P law d i H)≤
      ENNReal.ofReal (centralTraffic C d+entrance C d) := by
  have h : (∑ i∈tags,(i.2.val.length:ℝ≥0∞)*cappedWeight C P law d i H)=
      ∫⁻ f,∑ i∈tags,(i.2.val.length:ℝ≥0∞)*((entrySites C d i H f).ncard:ℝ≥0∞) ∂P := by
    rw [lintegral_finsetSum' _ (fun i _=>(capped_count_ae C P law d i H).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_const_mul'' _ (capped_count_ae C P law d i H),capped_is_count C P law d i H]
  rw [h]
  exact (lintegral_mono (fun f=>pathwise_partial_charge C d H hH f tags)).trans
    (measurable_central_hold_budget C P law d univ MeasurableSet.univ H hH)

/-- Tagged itinerary event with unrestricted past and no time cap. -/
def plainTag (d : X → Bool) (i : Tag C d) : Set (RayPair X) :=
  (univ : Set (PastRay X)) ×ˢ (extendZero i.1.val.2 ⁻¹' wordStop d i.2.val)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem cap_exhaust (d : X → Bool) (i : Tag C d) :
    (⋃ k : ℕ,cappedTag C d i k)=plainTag C d i := by
  ext p
  constructor
  · intro hp
    obtain ⟨k,hk⟩:=mem_iUnion.mp hp
    exact ⟨hk.1,hk.2.1⟩
  · intro hp
    obtain ⟨k,hk⟩:=exists_nat_gt (blockClock i.2.val.length (extendZero i.1.val.2 p.2)).1
    exact mem_iUnion.mpr ⟨k,hp.1,hp.2,hk.le⟩

include law in
theorem plainTag_mass (d : X → Bool) (i : Tag C d) :
    twoIntensity C P law i.1.val.1 i.1.val.2 (plainTag C d i)=tagWeight C d i := by
  rw [tagWeight,actual_weight_is_mass C P law d i.1.val.1 i.1.val.2 i.1.property.2.2 i.2,
    enteredPair,Measure.map_apply (measurable_id.prodMap (extendZero_meas i.1.val.2))
      (MeasurableSet.univ.prod (wordStop_meas d i.2.val))]
  congr 1

include law in
theorem cap_weight_exhaust (d : X → Bool) (i : Tag C d) :
    (⨆ H : ℕ,cappedWeight C P law d i H)=tagWeight C d i := by
  have mm : Monotone (fun H : ℕ=>cappedTag C d i H) :=
    fun _ _ h=>cap_mono C d i (by exact_mod_cast h)
  unfold cappedWeight
  rw [←mm.measure_iUnion,cap_exhaust C d i,plainTag_mass C P law d i]

include law in
/-- No externally supplied moment: the full measured expected number of
genuine central hold ends is bounded by exact stationary central
traffic plus the actual entrance intensity. This includes termination. -/
theorem actual_global_hold_charge (d : X → Bool) :
    (∑' i : Tag C d,(i.2.val.length:ℝ≥0∞)*tagWeight C d i) ≤
      ENNReal.ofReal (centralTraffic C d+entrance C d) := by
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro tags
  simp_rw [←cap_weight_exhaust C P law d _,ENNReal.mul_iSup]
  have M (i : Tag C d) : Monotone (fun H :
    ℕ=>(i.2.val.length:ℝ≥0∞)*cappedWeight C P law d i H) := by
    intro a b h
    have ar : (a:ℝ)≤(b:ℝ) := by exact_mod_cast h
    exact mul_le_mul_right (cappedWeight_mono C P law d i ar) _
  rw [ENNReal.finsetSum_iSup_of_monotone M]
  exact iSup_le (fun H=>finite_tags_capped_budget C P law d tags H (Nat.cast_nonneg _))


/-- Extended nonnegative stationary flux on the indicated directed edge. -/
def entryFlux (p : X × X) : ℝ≥0∞ := ENNReal.ofReal (C.π p.1*C.rate p.1 p.2)

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem entrance_nn (d : X → Bool) : 0≤entrance C d := by
  unfold entrance
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split <;> first | exact mul_nonneg (C.weight_nonneg x) (C.nonneg x y) | exact le_rfl

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Subtype over positive edges may omit zero rates, which contribute
exactly zero in the whole finite color-crossing sum. -/
theorem sum_positive_entries (d : X → Bool) :
    (∑ p : Entry C d,entryFlux C p.val)=ENNReal.ofReal (entrance C d) := by
  classical
  let ok (p : X×X) := d p.1=false ∧ d p.2=true ∧ 0<C.π p.1*C.rate p.1 p.2
  let Fok : Fintype (Subtype ok) := inferInstanceAs (Fintype (Entry C d))
  let A := Finset.univ.filter ok
  have h := Finset.sum_subtype (p:=ok) (F:=Fok) A (by intro p; simp [A]) (entryFlux C)
  change (∑ p∈A,entryFlux C p) = ∑ p : Entry C d,entryFlux C p.val at h
  rw [←h]
  unfold A
  rw [Finset.sum_filter]
  have code (p : X×X) : (if ok p then entryFlux C p else 0)=
      ENNReal.ofReal (if d p.1=false ∧ d p.2=true then C.π p.1*C.rate p.1 p.2 else 0) := by
    by_cases color : d p.1=false ∧ d p.2=true
    · by_cases plus : 0<C.π p.1*C.rate p.1 p.2
      · simp [ok,color,plus,entryFlux]
      · have z : C.π p.1*C.rate p.1 p.2=0 :=
          le_antisymm (not_lt.mp plus) (mul_nonneg (C.weight_nonneg _) (C.nonneg _ _))
        simp [ok,color,z]
    · have z : ¬ok p := fun h=>color ⟨h.1,h.2.1⟩
      simp only [ite_eq_right z,ite_eq_right color,ENNReal.ofReal_zero]
  change (∑ p : X×X,if ok p then entryFlux C p else 0)=_
  have eq : (∑ p : X×X,if ok p then entryFlux C p else 0)=
      ∑ p : X×X,ENNReal.ofReal (if d p.1=false ∧ d p.2=true then C.π p.1*C.rate p.1 p.2 else 0) :=
    Finset.sum_congr rfl (fun p _=>code p)
  rw [eq]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun p _=>by
    split <;> first | exact mul_nonneg (C.weight_nonneg _) (C.nonneg _ _) | exact le_rfl)]
  congr 1
  exact Fintype.sum_prod_type (fun p : X×X=>if d p.1=false ∧
    d p.2=true then C.π p.1*C.rate p.1 p.2 else 0)

include law in
theorem global_weights_mass (d : X → Bool) :
    (∑' i : Tag C d, tagWeight C d i) = ENNReal.ofReal (entrance C d) := by
  calc
    _ =
        ∑' p : Entry C d,
          ∑' S : GoodWord C d p.val.2, positiveWeight C p.val.1 p.val.2 S.val :=
      tsum_sigma' (fun i : Tag C d => tagWeight C d i)
    _ = ∑' p : Entry C d, entryFlux C p.val := by
      apply tsum_congr
      intro p
      exact
        actual_stop_weight_total C P law d p.val.1 p.val.2 p.property.1 p.property.2.1
          p.property.2.2
    _ = _ := by rw [tsum_fintype, sum_positive_entries C d]

/-- Tagged record consisting of the past, the itinerary holding times and the residual future. -/
abbrev GlobalTrack (d : X → Bool) (i : Tag C d) :=
  PastRay X×(HoldVector i.2.val.length×PositiveRay X)

include law in
/-- Record law obtained by restricting the actual entrance-pair measure and reading the holding
times. -/
def actualTagRecord (d : X → Bool) (i : Tag C d) : Measure (GlobalTrack C d i) :=
  ((enteredPair C P law i.1.val.1 i.1.val.2).restrict (univ ×ˢ wordStop d i.2.val)).map
    (Prod.map id (holdRead i.2.val.length))

/-- Product reference measure for the marked track on the specified entrance and itinerary. -/
def tagFiber (d : X → Bool) (i : Tag C d) : Measure (GlobalTrack C d i) :=
  markedFiber C P i.1.val.1 i.1.val.2 i.2.val

include law in
theorem actualTag_eq (d : X → Bool) (i : Tag C d) :
    actualTagRecord C P law d i=tagWeight C d i • tagFiber C P d i :=
  actual_both_flank_stratum C P law d i.1.val.1 i.1.val.2 i.2.val
    i.1.property.2.2 i.2.property.1 i.2.property.2

include law in
/-- Combine the actual record measures over the disjoint union of all tags. -/
def globalActualRecord (d : X → Bool) : Measure (Sigma (GlobalTrack C d)) :=
  Measure.sum (fun i : Tag C d => (actualTagRecord C P law d i).map (Sigma.mk i))

include law in
theorem globalActualRecord_bundle (d : X → Bool) :
    globalActualRecord C P law d=bundle (tagWeight C d) (tagFiber C P d) := by
  unfold globalActualRecord bundle
  congr 1
  funext i
  rw [actualTag_eq C P law d i,Measure.map_smul _ (sigma_mk_meas i).aemeasurable]

include law in
theorem globalRecord_mass (d : X → Bool) :
    globalActualRecord C P law d univ=ENNReal.ofReal (entrance C d) := by
  let _ (i : Tag C d) : IsProbabilityMeasure (tagFiber C P d i) :=
    markedFiber_prob C P law i.1.val.1 i.1.val.2 i.2.val i.1.property.2.2 i.2.property.1
  rw [globalActualRecord_bundle C P law d,bundle_mass,global_weights_mass C P law d]

include law in
theorem globalRecord_finite (d : X → Bool) :
    IsFiniteMeasure (globalActualRecord C P law d) := by
  constructor
  rw [globalRecord_mass C P law d]
  exact ENNReal.ofReal_lt_top

/-- Scale holding times within each tag, leaving the tag and both outside rays unchanged. -/
def globalScale (d : X → Bool) (c : ℝ) : Sigma (GlobalTrack C d)→Sigma (GlobalTrack C d) :=
  fun q=>⟨q.1,scaleMarked q.1.2.val.length c q.2⟩

omit [DecidableEq X] [MeasurableSingletonClass X] in
theorem globalScale_meas (d : X → Bool) (c : ℝ) : Measurable (globalScale C d c) :=
  sigma_measurable (fun i=>(sigma_mk_meas i).comp (scaleMarked_meas i.2.val.length c))

include law in
theorem globalActualRecord_kl (d : X → Bool) {c : ℝ} (hc : 0 < c) :
    klDiv ((globalActualRecord C P law d).map (globalScale C d c)) (globalActualRecord C P law d)=
      (∑' i : Tag C d, (i.2.val.length:ℝ≥0∞)*tagWeight C d i)*ENNReal.ofReal (c-1-Real.log c) := by
  let w := tagWeight C d
  let μ := tagFiber C P d
  let μc (i : Tag C d) := (μ i).map (scaleMarked i.2.val.length c)
  let _ (i : Tag C d) : IsProbabilityMeasure (μ i) :=
    markedFiber_prob C P law i.1.val.1 i.1.val.2 i.2.val i.1.property.2.2 i.2.property.1
  let _ (i : Tag C d) : IsProbabilityMeasure (μc i) :=
    (Measure.isProbabilityMeasure_map_iff
      (scaleMarked_meas i.2.val.length c).aemeasurable).mpr inferInstance
  have M : (bundle w μ).map (globalScale C d c)=bundle w μc := by
    rw [bundle_map w μ (globalScale_meas C d c),bundle]
    congr 1
    funext i
    rw [show globalScale C d c ∘ Sigma.mk i=Sigma.mk i ∘ scaleMarked i.2.val.length c from rfl,
      ←Measure.map_map (sigma_mk_meas i) (scaleMarked_meas i.2.val.length c)]
  have Fi : (∑' i,w i)≠⊤ := by
    change (∑' i,tagWeight C d i)≠⊤
    rw [global_weights_mass C P law d]
    exact ENNReal.ofReal_ne_top
  have KL (i : Tag C d) := markedFiber_scale C P law i.1.val.1 i.1.val.2 i.2.val
    i.1.property.2.2 i.2.property.1 hc
  rw [globalActualRecord_bundle C P law d,M,same_weight_kl w μc μ Fi (fun i=>(KL i).1),
    ←ENNReal.tsum_mul_right]
  apply tsum_congr
  intro i
  have e : klDiv (μc i) (μ i)=(i.2.val.length:ℝ≥0∞)*ENNReal.ofReal (c-1-Real.log c) := (KL i).2
  rw [e,←mul_assoc,mul_comm (w i)]

/-- Read total duration and the two exterior-flank indicators from a globally tagged record. -/
def globalRead (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (q : Sigma (GlobalTrack C d)) : ℝ×Bool×Bool :=
  keptMark d k u v z L closed q.1.2.val.length q.2

omit [DecidableEq X] in
theorem globalRead_meas (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) : Measurable (globalRead C d k u v z L closed) :=
  sigma_measurable (fun i=>keptMark_meas d k u v z L closed i.2.val.length hv hz)

include law in
/-- Push the combined entrance-record intensity onto duration and the two observed flank bits. -/
def sharedMarkedIntensity (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool) : Measure
    (ℝ×Bool×Bool) :=
  (globalActualRecord C P law d).map (globalRead C d k u v z L closed)

include law in
/-- Eq. (68) on the common physical selected mark/central duration
law of unrestricted stationary rivals, in intensity units. Both real
flank bits are held fixed; only central clocks scale. This is not a
sum of relative entropies of separately kept visible edge categories. -/
theorem global_marked_Eq68 (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) {c : ℝ} (hc : 0 < c) :
    let A:=sharedMarkedIntensity C P law d k u v z L closed
    klDiv (A.map (Prod.map (c*·) id)) A ≤
      ENNReal.ofReal (centralTraffic C d+entrance C d)*ENNReal.ofReal (c-1-Real.log c) := by
  let μ:=globalActualRecord C P law d
  let Read:=globalRead C d k u v z L closed
  let Scale:=globalScale C d c
  let Dilate:=Prod.map (c*·) (id : Bool×Bool→Bool×Bool)
  let _ : IsFiniteMeasure μ := globalRecord_finite C P law d
  have mr : Measurable Read := globalRead_meas C d k u v z L closed hv hz
  have ms : Measurable Scale := globalScale_meas C d c
  have md : Measurable Dilate := (measurable_const_mul _).prodMap measurable_id
  have co : Read ∘ Scale=Dilate ∘ Read := by
    funext q
    exact Prod.ext (itineraryEnd_scale q.1.2.val.length q.2.2.1 c) rfl
  have joined : (μ.map Read).map Dilate=(μ.map Scale).map Read := by
    rw [Measure.map_map md mr,Measure.map_map mr ms,co]
  change klDiv ((μ.map Read).map Dilate) (μ.map Read)≤_
  rw [joined]
  refine (klDiv_map_le (μ.map Scale) μ mr).trans ?_
  change klDiv ((globalActualRecord C P law d).map
    (globalScale C d c)) (globalActualRecord C P law d)≤_
  rw [globalActualRecord_kl C P law d hc]
  exact mul_le_mul_left (actual_global_hold_charge C P law d) _


include law in
theorem shared_marked_mass (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) :
    sharedMarkedIntensity C P law d k u v z L closed univ=ENNReal.ofReal (entrance C d) := by
  rw [sharedMarkedIntensity,Measure.map_apply (globalRead_meas C d k u v z L closed hv
    hz) MeasurableSet.univ,
    preimage_univ,globalRecord_mass C P law d]

include law in
theorem sharedMark_measure_sum (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) {S : Set (ℝ × Bool × Bool)} (mS : MeasurableSet S) :
    sharedMarkedIntensity C P law d k u v z L closed S=
      ∑ p : Entry C d,observedIntensity C P law d p.val.1 p.val.2 k u v z L closed S := by
  let f:=globalRead C d k u v z L closed
  have mf : Measurable f := globalRead_meas C d k u v z L closed hv hz
  let term (i : Tag C d) : ℝ≥0∞ :=
    ((actualTagRecord C P law d i).map (Sigma.mk i : GlobalTrack C d i→Sigma
      (GlobalTrack C d))) (f ⁻¹' S)
  change ((globalActualRecord C P law d).map f) S=_
  rw [Measure.map_apply mf mS,globalActualRecord,Measure.sum_apply _ (mf mS)]
  change (∑' i,term i)=_
  rw [tsum_sigma',tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _
  let g:=observedRecordMark C d p.val.2 k u v z L closed
  have mg : Measurable g := observedRecordMark_meas C d p.val.2 k u v z L closed hv hz
  change _=((enteredRecord C P law d p.val.1 p.val.2).map g) S
  rw [Measure.map_apply mg mS,enteredRecord,Measure.sum_apply _ (mg mS)]
  apply tsum_congr
  intro i
  let ν:=actualTagRecord C P law d (⟨p,i⟩:Tag C d)
  change (ν.map (Sigma.mk (⟨p,i⟩:Tag C d))) (f ⁻¹' S)=(ν.map (Sigma.mk i)) (g ⁻¹' S)
  rw [Measure.map_apply (sigma_mk_meas _) (mf mS),Measure.map_apply (sigma_mk_meas _) (mg mS)]
  rfl

include law in
theorem all_actual_palm_bin (d : X → Bool) (k : ℕ) (u v z L H l r : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) :
    sharedMarkedIntensity C P law d k u v z L closed (visibleBin H l r) =
      ∑ p : X × X, edgeBinIntensity C P law d k u v z L H l r closed p := by
  rw [sharedMark_measure_sum C P law d k u v z L closed hv hz (visibleBin_meas H l r)]
  have ep (p : Entry C d) :=
    observed_intensity_is_palm_bin C P law d p.val.1 p.val.2 k u v z L H l r closed hv hz
      p.property.1 p.property.2.1 p.property.2.2
  simp_rw [ep]
  classical
  let ok (p : X × X) := d p.1 = false ∧ d p.2 = true ∧ 0 < C.π p.1 * C.rate p.1 p.2
  let Fok : Fintype (Subtype ok) := inferInstanceAs (Fintype (Entry C d))
  let A := Finset.univ.filter ok
  let base (p : X × X) := twoIntensity C P law p.1 p.2 (palmBin d p.2 k u v z L H l r closed)
  have t := Finset.sum_subtype (p := ok) (F := Fok) A (by intro p; simp [A]) base
  change (∑ p ∈ A, base p) = ∑ p : Entry C d, base p.val at t
  change (∑ p : Entry C d, base p.val) = _
  rw [← t]
  unfold A
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  change (if ok p then base p else 0) = _
  by_cases color : d p.1 = false ∧ d p.2 = true
  · by_cases plus : 0 < C.π p.1 * C.rate p.1 p.2
    · simp [ok, color, plus, edgeBinIntensity, base]
    · have zero : C.π p.1 * C.rate p.1 p.2 = 0 :=
        le_antisymm (not_lt.mp plus) (mul_nonneg (C.weight_nonneg _) (C.nonneg _ _))
      simp [ok, color, plus, edgeBinIntensity, base,
        concrete_zero_bin C P law d k u v z L H l r closed _ _ zero]
  · have z : ¬ok p := fun h => color ⟨h.1, h.2.1⟩
    simp only [ite_eq_right z, edgeBinIntensity, ite_eq_right color]

include law in
/-- The exact common Eq. (68) marks are the ones that the genuine
shortened finite Boolean movie reads for both early and late bins. -/
theorem shared_marked_short_window_pair (d : X → Bool) (k : ℕ) (u v z b w s : ℝ)
    (closed : Bool) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hL : 0 < reach k v z) (hb : 0 ≤ b)
    (hs : 0 < s) (width : s ≤ w / 2) :
    let L := reach k v z
    let W' := 2 * L + u + b + w - w / 2
    let H := b + w / 2 + L
    let Q := P.map (readWindow d 0 W' ∘ Subtype.val)
    let A := sharedMarkedIntensity C P law d k u v z L closed
    Q (OrdinaryBin W' L k u v z L H (b - s) b closed) =
        ENNReal.ofReal u * A (visibleBin H (b - s) b) ∧
      Q (OrdinaryBin W' L k u v z L H b (b + s) closed) =
        ENNReal.ofReal u * A (visibleBin H b (b + s)) := by
  intro L W' H Q A
  have w := ordinary_short_window_pair C P law d k u v z b w s closed hu hv hz hL hb hs width
  change
    Q (OrdinaryBin W' L k u v z L H (b - s) b closed) =
        ENNReal.ofReal u *
          (∑ p : X × X, edgeBinIntensity C P law d k u v z L H (b - s) b closed p) ∧
      Q (OrdinaryBin W' L k u v z L H b (b + s) closed) =
        ENNReal.ofReal u *
          (∑ p : X × X, edgeBinIntensity C P law d k u v z L H b (b + s) closed p) at w
  rw [← all_actual_palm_bin C P law d k u v z L H (b - s) b closed hv hz, ←
    all_actual_palm_bin C P law d k u v z L H b (b + s) closed hv hz] at w
  exact w


include law in
theorem sharedIntensity_finite (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool) :
    IsFiniteMeasure (sharedMarkedIntensity C P law d k u v z L closed) := by
  let _ : IsFiniteMeasure (globalActualRecord C P law d) := globalRecord_finite C P law d
  unfold sharedMarkedIntensity
  infer_instance

include law in
theorem sharedIntensity_zero (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (zero : entrance C d = 0) :
    sharedMarkedIntensity C P law d k u v z L closed=0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [shared_marked_mass C P law d k u v z L closed hv hz,zero,ENNReal.ofReal_zero]

include law in
/-- Eq. (68) in the paper's normalized form r D(P_c || P).
A zero entrance flow is handled separately by the zero intensity,
never by normalizing a null Palm law. -/
theorem normalized_marked_Eq68 (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (positive : 0 < entrance C d) {c : ℝ} (hc : 0 < c) :
    let r:=Real.toNNReal (entrance C d)
    let B:=r⁻¹ • sharedMarkedIntensity C P law d k u v z L closed
    IsProbabilityMeasure B ∧
      (r:ℝ≥0∞)*klDiv (B.map (Prod.map (c*·) id)) B≤
        ENNReal.ofReal (centralTraffic C d+entrance C d)*ENNReal.ofReal (c-1-Real.log c) := by
  intro r B
  let A:=sharedMarkedIntensity C P law d k u v z L closed
  let T:=Prod.map (c*·) (id : Bool×Bool→Bool×Bool)
  let _ : IsFiniteMeasure A := sharedIntensity_finite C P law d k u v z L closed
  have r0 : r≠0 := by
    change (entrance C d).toNNReal≠0
    exact (Real.toNNReal_pos.mpr positive).ne'
  have aU : A univ=(r:ℝ≥0∞) := shared_marked_mass C P law d k u v z L closed hv hz
  have bp : IsProbabilityMeasure B := by
    constructor
    change (r⁻¹ • A) univ=1
    rw [smul_apply,aU]
    change ((r⁻¹:ℝ≥0):ℝ≥0∞)*(r:ℝ≥0∞)=1
    exact_mod_cast inv_mul_cancel₀ r0
  let _ : IsProbabilityMeasure B := bp
  have ea : r • B=A := by
    change r • (r⁻¹ • A)=A
    rw [smul_smul,mul_inv_cancel₀ r0,one_smul]
  have mt : Measurable T := (measurable_const_mul c).prodMap measurable_id
  have scaled : A.map T=r • B.map T := by
    rw [←ea,Measure.map_smul r mt.aemeasurable]
  refine ⟨bp,?_⟩
  have w := global_marked_Eq68 C P law d k u v z L closed hv hz hc
  change klDiv (A.map T) A≤_ at w
  rw [scaled,←ea,klDiv_smul_same r] at w
  exact w


include law in
/-- No supplied KL or hold budget. Once the early/late inequalities on
the literal observable film are supplied, the exact printed kinetic
coefficient follows for every raw stationary competitor. The external
ideal-target step is needed to supply those two observational bounds. -/
theorem kinetic_floor_from_ordinary_bin_contrast (d : X → Bool) (k : ℕ) (u v z b w m ε : ℝ)
    (closed : Bool) (hu : 0 < u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hL : 0 < reach k v z) (hb : 0 < b)
    (hm : 0 < m) (he : 0 < ε) (width : 4 * ε / (u * m) ≤ w / 2) :
    let s := 4 * ε / (u * m)
    let L := reach k v z
    let W' := 2 * L + u + b + w - w / 2
    let H := b + w / 2 + L
    let Q := P.map (readWindow d 0 W' ∘ Subtype.val)
    Q.real (OrdinaryBin W' L k u v z L H (b - s) b closed) ≤ ε →
      3 * ε ≤ Q.real (OrdinaryBin W' L k u v z L H b (b + s) closed) →
        b ^ 2 * u * m ^ 2 * (3 * Real.log 3 - 2) / (8 * ε) ≤ traffic C := by
  intro s L W' H Q early late
  have hs : 0 < s := by dsimp [s]; positivity
  let A := sharedMarkedIntensity C P law d k u v z L closed
  let E := visibleBin H (b - s) b
  let J := visibleBin H b (b + s)
  let c := b / (b + s)
  let T := Prod.map (c * ·) (id : Bool × Bool → Bool × Bool)
  have cp : 0 < c := div_pos hb (add_pos hb hs)
  have mt : Measurable T := (measurable_const_mul c).prodMap measurable_id
  let _ : IsFiniteMeasure A := sharedIntensity_finite C P law d k u v z L closed
  let _ : IsFiniteMeasure (A.map T) := by infer_instance
  have mE : MeasurableSet E := visibleBin_meas _ _ _
  obtain ⟨er, lr⟩ :=
    shared_marked_short_window_pair C P law d k u v z b w s closed hu.le hv hz hL hb.le hs
      width
  have ex := congrArg ENNReal.toReal er
  have ly := congrArg ENNReal.toReal lr
  change
    Q.real (OrdinaryBin W' L k u v z L H (b - s) b closed) =
      (ENNReal.ofReal u * A E).toReal at ex
  change
    Q.real (OrdinaryBin W' L k u v z L H b (b + s) closed) =
      (ENNReal.ofReal u * A J).toReal at ly
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le] at ex ly
  have xy : A.real E ≤ ε / u := by
    apply (le_div_iff₀ hu).mpr
    rw [ex] at early
    simpa [measureReal_def, mul_comm] using early
  have yj : 3 * (ε / u) ≤ A.real J := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hu).mpr
    rw [ly] at late
    simpa [measureReal_def, mul_comm] using late
  have Jsub : J ⊆ T ⁻¹' E := by
    intro p hp
    have B : c * p.1 ∈ Ioc (b - s) b := scaled_late_bin_subset hb hs ⟨p.1, hp.1.2, rfl⟩
    have Bcap : c * p.1 < H := by
      have sp := B.2
      dsimp [H, L]
      linarith
    exact ⟨⟨Bcap, B⟩, hp.2⟩
  have yl : A.real J ≤ (A.map T).real E := by
    unfold Measure.real
    rw [Measure.map_apply mt mE]
    exact ENNReal.toReal_mono (measure_ne_top A _) (measure_mono Jsub)
  have yp : 0 < (A.map T).real E := (by positivity : 0 < 3 * (ε / u)).trans_le (yj.trans yl)
  let q := Real.log (1 + s / b) - (s / b) / (1 + s / b)
  have atom : c - 1 - Real.log c = q := by
    dsimp [q]
    have h : 0 < 1 + s / b := by positivity
    have ce : c = (1 + s / b)⁻¹ := by dsimp [c]; field_simp
    have diff : (1 + s / b)⁻¹ - 1 = -(s / b) / (1 + s / b) := by field_simp; ring
    rw [ce, Real.log_inv, diff]
    ring
  have q0 : 0 ≤ q := by rw [← atom]; linarith [Real.log_le_sub_one_of_pos cp]
  have K0 := traffic_nonneg C
  have C0 : 0 ≤ centralTraffic C d + entrance C d := by
    rw [← outgoing_central_eq C d]
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro j _
    split <;>
      first
      | exact mul_nonneg (C.weight_nonneg _) (C.nonneg _ _)
      | exact le_rfl
  have KL := global_marked_Eq68 C P law d k u v z L closed hv hz cp
  change klDiv (A.map T) A ≤ _ at KL
  have F : klDiv (A.map T) A ≤ ENNReal.ofReal (traffic C * q) := by
    rw [atom, ← ENNReal.ofReal_mul C0] at KL
    exact
      KL.trans
        (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (central_add_entrance_le C d) q0))
  obtain ⟨xp, Pois⟩ := poisson_event_le_budget (A.map T) A mE (mul_nonneg K0 q0) F yp
  exact A62U12.inverse_traffic_floor K0 hb hu hm he xp yp rfl xy (yj.trans yl) Pois

end C195.AggregateKL
