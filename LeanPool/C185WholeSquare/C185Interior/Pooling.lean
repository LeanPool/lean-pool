/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Interior.Dictionary

/-! Pool and refill the actual interior mark law. The refill depends on the
placement cardinalities, not on the material or even on an observed rate. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset C185Poisson
open C185General C185Fine C185Native C185Refill
open scoped NNReal Topology
namespace C185Interior

section Product
variable {L : Type*} [Fintype L] {I : L → Type*} [∀ l, Fintype (I l)]

/-- Product law of independent Poisson counts indexed first by group and then by position. -/
def grouped (r : (l : L) → I l → ℝ≥0) : Measure ((l : L)→I l→ℕ) :=
  Measure.pi (fun l=>poissonLaw (r l))

/-- Sum the counts across positions within each group. -/
def groupTotal (x : (l : L) → I l → ℕ) : L→ℕ := fun i=>total (x i)

/-- Product of uniform allocation masses for the given totals in the separate groups. -/
def splitRow (n : L → ℕ) (x : (l : L) → I l → ℕ) : ℝ :=
  ∏ l, splitMass (n l) (x l)

variable [∀ l, Nonempty (I l)]

theorem row_nonnegative (n : L → ℕ) (x : (l : L) → I l → ℕ) : 0≤splitRow n x :=
  prod_nonneg fun _ _=>split_nonnegative _ _

theorem row_support (n : L → ℕ) (x : (l : L) → I l → ℕ) (h : groupTotal x ≠ n) :
    splitRow n x=0 := by
  have : ∃ l, total (x l)≠n l := by by_contra! z;exact h (funext z)
  obtain ⟨l,hl⟩ := this
  exact prod_eq_zero (mem_univ l) (split_support _ _ hl)

theorem row_normalized (n : L → ℕ) : HasSum (splitRow (I:=I) n) 1 := by
  classical
  let F (l : L) := piAntidiag (univ : Finset (I l)) (n l)
  have zs (l : L) (x : I l→ℕ) (h : x∉F l) : splitMass (n l) x=0 :=
    split_support _ _ (by simpa [F,total] using h)
  have ts (l : L) : ∑ x ∈ F l, splitMass (n l) x=1 :=
    (hasSum_sum_of_ne_finset_zero (L:=.unconditional _) (zs l)).unique (split_normalized (n l))
  have zr (x : (l : L)→I l→ℕ) (h : x∉Fintype.piFinset F) : splitRow n x=0 := by
    simp only [Fintype.mem_piFinset] at h
    push Not at h
    obtain ⟨l,hl⟩ := h
    exact prod_eq_zero (mem_univ l) (zs l _ hl)
  have eq : ∑ x ∈ Fintype.piFinset F, splitRow n x=1 := by
    simp only [splitRow,←prod_univ_sum,ts,prod_const_one]
  simpa only [eq] using hasSum_sum_of_ne_finset_zero (L:=.unconditional _) zr

/-- Group rate obtained by multiplying a common position rate by the number of positions. -/
def multRate (r : L → ℝ≥0) (l : L) : ℝ≥0 := (Fintype.card (I l):ℝ≥0)*r l

theorem grouped_push (r : L → ℝ≥0) :
    MeasurePreserving (groupTotal (I:=I)) (grouped (fun l _=>r l))
      (poissonLaw (multRate (I:=I) r)) := by
  apply measurePreserving_pi
  exact fun l=>equal_poisson_push (I:=I l) (r l)

theorem grouped_factor (r : L → ℝ≥0) (x : (l : L) → I l → ℕ) :
    (grouped (fun l _=>r l)).real {x} =
      pois (multRate (I:=I) r) (groupTotal x) * splitRow (groupTotal x) x := by
  simp only [grouped,pois,poissonLaw,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  rw [splitRow,←prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  simpa only [pois,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod,scalar,multRate,
    groupTotal] using equal_poisson_factor (I:=I l) (r l) (x l)

theorem grouped_refill (r : L → ℝ≥0) (x : (l : L) → I l → ℕ) :
    C185Fine.runK (pois (multRate (I:=I) r)) splitRow x = (grouped (fun l _=>r l)).real {x} := by
  rw [C185Fine.runK,tsum_eq_single (groupTotal x),grouped_factor]
  intro n hn
  rw [row_support n x hn.symm,mul_zero]

end Product

section Reindex
variable {L J : Type*} [Fintype L] [Fintype J] {I : L → Type*} [∀ l, Fintype (I l)]

/-- Measurable reindexing of a flat count vector by its group and within-group position. -/
def recode (E : (Σ l, I l) ≃ J) : (J→ℕ) ≃ᵐ ((l : L)→I l→ℕ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : J=>ℕ) E).symm.trans
    (MeasurableEquiv.piCurry (fun _ _ => ℕ))

omit [Fintype L] [Fintype J] [∀ l, Fintype (I l)] in
theorem recode_at (E : (Σ l, I l) ≃ J) (x : J → ℕ) (l : L) (t : I l) :
    recode E x l t=x (E ⟨l,t⟩) := rfl

theorem recode_product (E : (Σ l, I l) ≃ J) (r : J → ℝ≥0) :
    MeasurePreserving (recode E) (poissonLaw r) (grouped (fun l t=>r (E ⟨l,t⟩))) := by
  let : ∀ l, SigmaFinite (poissonLaw (fun t : I l=>r (E ⟨l,t⟩))) := by
    intro l
    unfold poissonLaw
    infer_instance
  refine ⟨(recode E).measurable,?_⟩
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (recode E).measurable (measurableSet_singleton _)]
  have F : recode E ⁻¹' {x} = {(recode E).symm x} := by
    ext y
    change recode E y=x ↔ y=(recode E).symm x
    exact (recode E).toEquiv.eq_symm_apply.symm
  rw [F,poissonLaw,grouped,Measure.pi_singleton,Fintype.prod_equiv E.symm _
    (fun lt=>poissonMeasure (r (E lt)) {(recode E).symm x (E lt)})]
  · rw [Fintype.prod_sigma,Measure.pi_singleton]
    apply prod_congr rfl
    intro l _
    rw [poissonLaw,Measure.pi_singleton]
    apply prod_congr rfl
    intro t _
    have e := congrFun (congrFun ((recode E).apply_symm_apply x) l) t
    rw [recode_at] at e
    rw [e]
  · intro j
    simp

end Reindex

/-- Nonnegative part of the fourth-order coefficient for the eight-collared label. -/
def beta (P : Pair) (v : Bool) (u : Labels P) : ℝ≥0 :=
  Real.toNNReal (coeffAt P v (radiusWord u.val.2 8) 4)

theorem beta_true_rate (P : Pair) (M : submatch P) (v : Bool) (u : Labels P) :
    (beta P v u:ℝ)=coeffAt P v (radiusWord u.val.2 8) 4 := by
  let w := radiusWord u.val.2 8
  have h : lowBlank P w := (Classical.not_not.mp u.property.2).1
  have z : ∀ j<4,coeffAt P v w j=0 :=
    fun j hj=>(low_transfer P M v w j hj).symm.trans (h j hj)
  exact Real.coe_toNNReal _ (coeff_nonnegative w (P v).tail 4 le_rfl z)

/-- Poisson rate for a single placement of the label at period `q`. -/
def onePosition (P : Pair) (q : ℕ) (B : ℝ≥0) (v : Bool) (u : Labels P) : ℝ≥0 :=
  B^2/q*beta P v u

theorem actual_position_rate (P : Pair) (M : submatch P) (q : ℕ) (B : ℝ≥0) (v : Bool)
    (u : Labels P) (t : Pos (q - 1) u.val) :
    means P q B v (dictionary P M q ⟨u,t⟩).val = onePosition P q B v u := by
  change B^2/q*Real.toNNReal (coeffAt P v (place u.val t) 4)=_
  rw [(place_rare_and_rate P M _ u t).2 v]
  rfl

/-- Count vectors indexed by an interior label and one of its admissible placements. -/
abbrev Reorg (P : Pair) (q : ℕ) := (u : Labels P) → Pos (q-1) u.val → ℕ

/-- Convert interior marks to labelled placements and add the counts for each label. -/
def pooled (P : Pair) (M : submatch P) (q : ℕ) (x : Interior P q → ℕ) : Labels P→ℕ :=
  groupTotal (recode (dictionary P M q) x)

/-- Mass assigned to an interior count vector by uniformly splitting each label total. -/
def refill (P : Pair) (M : submatch P) (q : ℕ) (n : Labels P → ℕ) (x : Interior P q → ℕ) : ℝ :=
  splitRow n (recode (dictionary P M q) x)

/-- Finite-period Poisson rate of a label summed over its allowed placements. -/
def pooledRate (P : Pair) (q : ℕ) (B : ℝ≥0) (v : Bool) (u : Labels P) : ℝ≥0 :=
  (Fintype.card (Pos (q-1) u.val):ℝ≥0)*onePosition P q B v u

theorem pos_nonempty (P : Pair) (q : ℕ) (hq : 25 ≤ q) (u : Labels P) :
    Nonempty (Pos (q-1) u.val) := by
  have h := u.val.1.isLt
  exact ⟨⟨0,by omega⟩⟩

open scoped Classical in
theorem recode_actual (P : Pair) (M : submatch P) (q : ℕ) (B : ℝ≥0) (v : Bool) :
    MeasurePreserving (recode (dictionary P M q))
      (poissonLaw (fun i : Interior P q => means P q B v i.val))
      (grouped (fun (u : Labels P) (_ : Pos (q-1) u.val) => onePosition P q B v u)) := by
  simpa only [actual_position_rate P M q B v] using
    recode_product (dictionary P M q) (fun i => means P q B v i.val)

open scoped Classical in
/-- Pushforward from the complete fixed-period B70 mark experiment:
remove the already identified boundary marks and pool the remaining
actual placements by their unique oriented label. -/
theorem native_pooled_push (P : Pair) (M : submatch P) (q : ℕ) (hq : 25 ≤ q) (B : ℝ≥0) (v : Bool) :
    MeasurePreserving (pooled P M q ∘ kept (atBoundary P q))
      (poissonLaw (means P q B v)) (poissonLaw (pooledRate P q B v)) := by
  let : ∀ u, Nonempty (Pos (q-1) (u : Labels P).val) := pos_nonempty P q hq
  exact (grouped_push (onePosition P q B v)).comp
    ((recode_actual P M q B v).comp (kept_marginal (atBoundary P q) _))

open scoped Classical in
/-- This single reverse count kernel reconstructs the law of the retained
integer counts exactly for either material, even at one-sided zero rates. -/
theorem native_pooled_refill (P : Pair) (M : submatch P) (q : ℕ) (hq : 25 ≤ q) (B : ℝ≥0)
    (v : Bool) :
    (∀ n, (∀ x, 0≤refill P M q n x) ∧ HasSum (refill P M q n) 1) ∧
    C185Fine.runK (pois (pooledRate P q B v)) (refill P M q) =
      pois (fun i : Interior P q=>means P q B v i.val) := by
  let : ∀ u, Nonempty (Pos (q-1) (u : Labels P).val) := pos_nonempty P q hq
  constructor
  · intro n
    refine ⟨fun x=>row_nonnegative _ _,?_⟩
    exact (recode (dictionary P M q)).toEquiv.hasSum_iff.mpr (row_normalized n)
  · funext x
    have f := grouped_refill (onePosition P q B v) (recode (dictionary P M q) x)
    change _ = (poissonLaw (fun i : Interior P q=>means P q B v i.val)).real {x}
    rw [show C185Fine.runK (pois (pooledRate P q B v)) (refill P M q) x = _
      from f]
    have r := recode_actual P M q B v
    rw [←r.measureReal_preimage (measurableSet_singleton _).nullMeasurableSet]
    congr 1
    ext y
    change recode (dictionary P M q) y=recode (dictionary P M q) x ↔ y=x
    exact (recode (dictionary P M q)).injective.eq_iff

/-- Limiting Poisson rate of an interior label, `B ^ 2` times its coefficient `beta`. -/
def shapeRate (P : Pair) (B : ℝ≥0) (v : Bool) (u : Labels P) : ℝ≥0 :=
  B^2*beta P v u

theorem positions_card (q : ℕ) (u : ShortWord) :
    Fintype.card (Pos (q-1) u)=q-(16+u.1.val) := by
  rw [Fintype.card_fin]
  have h := u.1.isLt
  omega

theorem pooled_rate_gap (P : Pair) (q : ℕ) (hq : 25 ≤ q) (B : ℝ≥0) (v : Bool) (u : Labels P) :
    |(pooledRate P q B v u:ℝ)-(shapeRate P B v u:ℝ)| =
      ((B:ℝ)^2/(q:ℝ))*((16:ℝ)+(u.val.1.val:ℝ))*(beta P v u:ℝ) := by
  have hL := u.val.1.isLt
  have hsub : 16+u.val.1.val≤q := by omega
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (by omega : q≠0)
  simp only [pooledRate,onePosition,shapeRate,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,
    NNReal.coe_natCast,positions_card,Nat.cast_sub hsub,Nat.cast_add,Nat.cast_ofNat]
  have e : ((q:ℝ)-(16+(u.val.1.val:ℝ))) * ((B:ℝ)^2/(q:ℝ)*(beta P v u:ℝ)) -
      (B:ℝ)^2*(beta P v u:ℝ) =
      -(((B:ℝ)^2/(q:ℝ))*(16+(u.val.1.val:ℝ))*(beta P v u:ℝ)) := by
    field_simp; ring
  rw [e,abs_neg,abs_of_nonneg (by positivity)]

/-- The exact finite-period pooled experiment tends in TV to one fixed
shape alphabet, after the already separate boundary channel. No
width/period diagonal limit is used in this Poisson-side conclusion. -/
theorem pooled_poisson_tv_limit (P : Pair) (B : ℝ≥0) (v : Bool) :
    Tendsto (fun q : ℕ => tv (pois (pooledRate P q B v)) (pois (shapeRate P B v)))
      atTop (𝓝 0) := by
  let K : ℝ := ∑ u : Labels P, ((16:ℝ)+(u.val.1.val:ℝ))*(beta P v u:ℝ)
  have L := (tendsto_const_div_atTop_nhds_zero_nat ((B:ℝ)^2)).mul_const K
  rw [zero_mul] at L
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L
  · exact Eventually.of_forall fun q => div_nonneg (tsum_nonneg fun _=>abs_nonneg _) (by norm_num)
  · filter_upwards [eventually_ge_atTop 25] with q hq
    have h := poisson_tv_common_excess (pooledRate P q B v) (shapeRate P B v)
    simp_rw [pooled_rate_gap P q hq B v, mul_assoc, ←Finset.mul_sum] at h
    exact h.trans (by linarith only [Real.add_one_le_exp (-(((B:ℝ)^2/(q:ℝ))*K))])

end C185Interior
