/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185CutScan.Readout

/-! Actual observed collared counts converge, in total variation, to the
period-independent shape law. This is a forward statistical claim; a
common raw-data decoder is a separate obligation. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset C185Square C185Collar C185Refill C185Poisson
open C185General C185Interior C185Fine C185Complete C185Multi C185Mix
open scoped Topology NNReal
namespace C185CutScan

/-- Sum the weights of all inputs sent to the output `y` by `g`. -/
def fiberPush {X Y : Type*} (g : X → Y) (u : X → ℝ) (y : Y) : ℝ :=
  ∑' x : g ⁻¹' {y}, u x.val

theorem fiber_push_law {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → X} (hf : Measurable f)
    {g : X → Y} (hg : Measurable g) :
    fiberPush g (law μ f)=law μ (g ∘ f) := by
  classical
  funext y
  let ν := μ.map f
  have h := Measure.tsum_indicator_apply_singleton ν (g ⁻¹' ({y}:Set Y))
    (hg (measurableSet_singleton _))
  rw [←_root_.tsum_subtype] at h
  have t : (∑' x : g ⁻¹' ({y}:Set Y), (ν {x.val}).toReal) =
      (ν (g ⁻¹' ({y}:Set Y))).toReal := by
    calc
      _ = (∑' x : g ⁻¹' ({y}:Set Y), ν {x.val}).toReal :=
        (ENNReal.tsum_toReal_eq
          (f:=fun x : g ⁻¹' ({y}:Set Y)=>ν {x.val}) (fun _=>measure_ne_top _ _)).symm
      _ = _ := congrArg ENNReal.toReal h
  have el (x : X) : (ν {x}).toReal=law μ f x := by
    rw [show ν=μ.map f from rfl, Measure.map_apply hf (measurableSet_singleton _)]
    rfl
  simp_rw [el] at t
  rw [show ν=μ.map f from rfl, Measure.map_apply hf (hg (measurableSet_singleton _))] at t
  exact t

theorem fiber_push_contract {X Y : Type*} (g : X → Y) {u v : X → ℝ}
    (hu : Summable u) (hv : Summable v) :
    tv (fiberPush g u) (fiberPush g v) ≤ tv u v := by
  have b (y : Y) : |fiberPush g u y-fiberPush g v y| ≤
      ∑' x : g ⁻¹' {y}, |u x.val-v x.val| := by
    have A : Summable (fun x : g ⁻¹' {y}=>u x.val) := hu.comp_injective Subtype.val_injective
    have B : Summable (fun x : g ⁻¹' {y}=>v x.val) := hv.comp_injective Subtype.val_injective
    rw [fiberPush,fiberPush,← A.tsum_sub B]
    let z (x : g ⁻¹' ({y}:Set Y)) := u x.val-v x.val
    change |∑' x,z x| ≤ ∑' x,|z x|
    have hz : Summable z := A.sub B
    have po := hz.tsum_le_tsum (fun x=>le_abs_self (z x)) hz.abs
    have ng := hz.neg.tsum_le_tsum (fun x=>neg_le_abs (z x)) hz.abs
    rw [hz.hasSum.neg.tsum_eq] at ng
    exact abs_le.mpr ⟨by linarith only [ng],po⟩
  have h := (hu.sub hv).abs.hasSum.tsum_fiberwise g
  have d := Summable.of_nonneg_of_le (fun _=>abs_nonneg _) b h.summable
  exact div_le_div_of_nonneg_right ((d.tsum_le_tsum b h.summable).trans_eq h.tsum_eq) (by norm_num)

theorem count_tv_triangle {X : Type*} {a b c : X → ℝ}
    (ha : Summable a) (hb : Summable b) (hc : Summable c) :
    tv a c ≤ tv a b+tv b c := by
  have F (x : X) : |a x-c x| ≤ |a x-b x|+|b x-c x| := by
    simpa using abs_add_le (a x-b x) (b x-c x)
  have Q := (ha.sub hb).abs.add (hb.sub hc).abs
  have h := (ha.sub hc).abs.tsum_le_tsum F Q
  rw [Summable.tsum_add (ha.sub hb).abs (hb.sub hc).abs] at h
  unfold tv
  rw [←add_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- Atom masses of pooled interior counts read on the actual square. -/
def blockPooledLaw (P : Pair) (M : submatch P) {N q : ℕ} (hq : 21 ≤ q) (v : Bool) (s : ℝ) :
    (Labels P→ℕ)→ℝ := law (grid N (P v).μ) (blockPooled P M hq ∘ squareField N s)

theorem scan_law_close (P : Pair) (M : submatch P) {N q : ℕ} (hq : 21 ≤ q) (v : Bool) (s : ℝ) :
    tv (scanLaw P N v s) (blockPooledLaw P M (N:=N) hq v s) ≤ bankMismatch P M (N:=N) hq v s := by
  have a : Measurable (collared P ∘ squareField N s) :=
    (measurable_of_finite _).comp (field_measurable N s)
  have b : Measurable (blockPooled P M hq ∘ squareField N s) :=
    (measurable_of_finite _).comp (field_measurable N s)
  exact countable_tv_coupled _ a b ((measurableSet_eq_fun a b).compl) (fun _ h=>of_not_not h)

/-- Drop boundary marks and sum interior counts over placements of each label. -/
def dropPool (P : Pair) (M : submatch P) (q : ℕ) (x : Mark P q → ℕ) : Labels P→ℕ :=
  pooled P M q (kept (atBoundary P q) x)

theorem actual_pool_law (P : Pair) (M : submatch P) {N q : ℕ} (hq : 21 ≤ q) (v : Bool) (s : ℝ) :
    fiberPush (dropPool P M q) (counting P N q v s)=blockPooledLaw P M (N:=N) hq v s := by
  let f := squareField N s
  let g := @C185Complete.read N q hq
  let k := observe (ordinary P (m:=q-1)) (n:=copies N q)
  have hf : Measurable f := field_measurable N s
  have hg : Measurable g := measurable_of_finite _
  have hk : Measurable k := measurable_of_finite _
  have h1 := push_observe (grid N (P v).μ) f (fun _=>hf (measurableSet_singleton _)) g
  have h2 := push_observe (grid N (P v).μ) (g ∘ f)
    (fun _=> (hg.comp hf) (measurableSet_singleton _)) k
  have A := observed_counts P N q hq v s
  change push k (push g (law (grid N (P v).μ) f)) = _ at A
  rw [h1,h2] at A
  rw [← A,fiber_push_law _ (hk.comp (hg.comp hf)) (Measurable.of_discrete : Measurable
    (dropPool P M q))]
  rfl

theorem poisson_pool_law (P : Pair) (M : submatch P) (q : ℕ) (hq : 25 ≤ q) (B : ℝ≥0) (v : Bool) :
    fiberPush (dropPool P M q) (pois (means P q B v))=pois (pooledRate P q B v) := by
  let A := poissonLaw (means P q B v)
  let : IsProbabilityMeasure A := by unfold A poissonLaw; infer_instance
  have h := fiber_push_law A (measurable_id (α:=Mark P q→ℕ))
    (Measurable.of_discrete : Measurable (dropPool P M q))
  change _ = law A (dropPool P M q) at h
  change fiberPush (dropPool P M q) (law A id)=_
  rw [h]
  change law A (dropPool P M q)=_
  funext y
  exact (native_pooled_push P M q hq B v).measureReal_preimage (measurableSet_singleton
    y).nullMeasurableSet

/-- Three proved inputs: same-square overlap, fixed-period Poisson
approximation of the actual block counts, and the B141 shape-rate limit.
Period is chosen first, then N tends to infinity. -/
theorem observed_collared_poisson_limit (P : Pair) (M : submatch P) (v : Bool)
    {s : ℕ → ℝ} {B : ℝ≥0}
    (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 (B:ℝ))) :
    Tendsto (fun N=>tv (scanLaw P N v (s N)) (pois (shapeRate P B v))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _=>ha.trans_le
      (div_nonneg (tsum_nonneg fun _=>abs_nonneg _) (by norm_num))
  · intro e he
    have w := (tendsto_const_div_atTop_nhds_zero_nat ((B:ℝ)^2)).mul_const (weightedSpan P v)
    rw [zero_mul] at w
    obtain ⟨q,hq,hcost,hshape⟩ :=
      ((eventually_ge_atTop 25).and ((w.eventually_lt_const (show 0<e/4 by positivity)).and
        ((pooled_poisson_tv_limit P B v).eventually_lt_const (show 0<e/4 by positivity)))).exists
    let hq' : 21≤q := by omega
    have b := readout_critical_bound P M q hq v hs h0 hB (show 0<e/4 by positivity)
    have c := ((fixed_poisson P M q hq' v h0 (Eventually.of_forall hs) hB).1).eventually_lt_const
      (show 0<e/4 by positivity)
    filter_upwards [b,c] with N hb hc
    have sa : Summable (scanLaw P N v (s N)) :=
      (countable_atom_mass _ ((measurable_of_finite _).comp (field_measurable N (s N)))).summable
    have sb : Summable (blockPooledLaw P M (N:=N) hq' v (s N)) :=
      (countable_atom_mass _ ((measurable_of_finite _).comp (field_measurable N (s N)))).summable
    have sm : Summable (counting P N q v (s N)) := by
      rw [show counting P N q v (s N) =
        law (grid N (P v).μ) (observe (ordinary P (m:=q-1)) ∘
          (@C185Complete.read N q hq') ∘ squareField N (s N)) from ?_]
      · exact (countable_atom_mass _
          ((measurable_of_finite _).comp ((measurable_of_finite _).comp (field_measurable N (s
            N))))).summable
      · rw [←observed_counts P N q hq' v (s N)]
        rw [show fullMass N (P v).μ (s N)=law (grid N (P v).μ) (squareField N (s N)) from rfl]
        rw [push_observe _ _ (fun _=>field_measurable N (s N) (measurableSet_singleton _))]
        exact push_observe _ _ (fun _=>((measurable_of_finite (@C185Complete.read N q hq')).comp
          (field_measurable N (s N))) (measurableSet_singleton _)) _
    have hp : tv (blockPooledLaw P M (N:=N) hq' v (s N)) (pois (pooledRate P q B v)) <
        e/4 := by
      have F := fiber_push_contract (dropPool P M q) sm (pois_hasSum (means P q B v)).summable
      rw [actual_pool_law P M hq',poisson_pool_law P M q hq B v] at F
      exact F.trans_lt hc
    have x := scan_law_close P M (N:=N) hq' v (s N)
    have t := count_tv_triangle sa sb (pois_hasSum (shapeRate P B v)).summable
    have r := count_tv_triangle sb (pois_hasSum (pooledRate P q B v)).summable
      (pois_hasSum (shapeRate P B v)).summable
    linarith only [t,r,x,hp,hb,hcost,hshape]

end C185CutScan
