/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.SupConv

/-! # A measurable version of the recentered composition

`supConvCentered f S` is `y ↦ (f ◇ S)(y) - (f ◇ S)(0)` when this is continuous and `0` otherwise.
On the measurable set `GoodPair` (rational quadrangle inequalities and rational localization at
`y = ±b` for every `b ∈ ℕ`), `continuous_supConv` applies, so `supConvCentered` agrees there with
a measurable map (`measurable_goodVersion`). Hence it is almost everywhere measurable under every
law that charges `GoodPair` fully (`aemeasurable_supConvCentered`). -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZIdentification.StationaryHorizon

/-- Rational quadrangle inequalities and rational localization at every `±b`, `b ∈ ℕ`. -/
@[expose] def GoodPair : Set (C(ℝ, ℝ) × C(ℝ × ℝ, ℝ)) :=
  {p | (∀ a b c d : ℚ, a ≤ b → c ≤ d →
      p.2 ((a : ℝ), (d : ℝ)) + p.2 ((b : ℝ), (c : ℝ)) ≤
        p.2 ((a : ℝ), (c : ℝ)) + p.2 ((b : ℝ), (d : ℝ))) ∧
    ∀ b : ℕ, ∃ M : ℕ, ∀ q : ℚ, (M : ℝ) < |(q : ℝ)| →
      convIntegrand p.1 p.2 b q ≤ convIntegrand p.1 p.2 b 0 ∧
        convIntegrand p.1 p.2 (-b) q ≤ convIntegrand p.1 p.2 (-b) 0}

theorem measurableSet_goodPair : MeasurableSet GoodPair := by
  have hev (z : ℝ × ℝ) : Measurable fun p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) => p.2 z :=
    (ContinuousMap.measurable_eval z).comp measurable_snd
  change MeasurableSet ({p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) | _} ∩ {p | _})
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter
      fun c => MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_le ((hev _).add (hev _)) ((hev _).add (hev _))
  · simp only [Set.ofPred_forall, Set.ofPred_exists]
    refine MeasurableSet.iInter fun b => MeasurableSet.iUnion fun M => MeasurableSet.iInter
      fun q => MeasurableSet.iInter fun _ => ?_
    change MeasurableSet ({x : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) |
        convIntegrand x.1 x.2 b q ≤ convIntegrand x.1 x.2 b 0} ∩
      {x | convIntegrand x.1 x.2 (-b) q ≤ convIntegrand x.1 x.2 (-b) 0})
    exact (measurableSet_le (measurable_convIntegrand _ _) (measurable_convIntegrand _ _)).inter
      (measurableSet_le (measurable_convIntegrand _ _) (measurable_convIntegrand _ _))

/-- A closed condition on a continuous function holding at rational points of an open set holds
on the whole open set. -/
private theorem le_of_rat {g : ℝ → ℝ} (hg : Continuous g) {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ q : ℚ, (q : ℝ) ∈ U → g q ≤ 0) {x : ℝ} (hx : x ∈ U) : g x ≤ 0 := by
  obtain ⟨q, -, -, hq⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have hev : ∀ᶠ n in atTop, ((q n : ℚ) : ℝ) ∈ U := hq (hU.mem_nhds hx)
  exact le_of_tendsto ((hg.tendsto x).comp hq) (hev.mono fun n hn => h _ hn)

theorem quadrangle_of_mem_goodPair {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ)} (hp : p ∈ GoodPair) :
    Quadrangle p.2 := by
  intro x x' y y' hxx hyy
  obtain ⟨a, -, -, ha⟩ := Real.exists_seq_rat_strictMono_tendsto x
  obtain ⟨b, -, -, hb⟩ := Real.exists_seq_rat_strictMono_tendsto x'
  obtain ⟨c, -, -, hc⟩ := Real.exists_seq_rat_strictMono_tendsto y
  obtain ⟨d, -, -, hd⟩ := Real.exists_seq_rat_strictMono_tendsto y'
  have hax : Tendsto (fun n => ((min (a n) (b n) : ℚ) : ℝ)) atTop (𝓝 x) := by
    simpa only [Rat.cast_min, min_eq_left hxx] using ha.min hb
  have hbx : Tendsto (fun n => ((max (a n) (b n) : ℚ) : ℝ)) atTop (𝓝 x') := by
    simpa only [Rat.cast_max, max_eq_right hxx] using ha.max hb
  have hcy : Tendsto (fun n => ((min (c n) (d n) : ℚ) : ℝ)) atTop (𝓝 y) := by
    simpa only [Rat.cast_min, min_eq_left hyy] using hc.min hd
  have hdy : Tendsto (fun n => ((max (c n) (d n) : ℚ) : ℝ)) atTop (𝓝 y') := by
    simpa only [Rat.cast_max, max_eq_right hyy] using hc.max hd
  have hs := p.2.continuous
  apply le_of_tendsto_of_tendsto
    ((hs.tendsto _ |>.comp (hax.prodMk_nhds hdy)).add (hs.tendsto _ |>.comp (hbx.prodMk_nhds hcy)))
    ((hs.tendsto _ |>.comp (hax.prodMk_nhds hcy)).add (hs.tendsto _ |>.comp (hbx.prodMk_nhds hdy)))
  exact Eventually.of_forall fun n => hp.1 _ _ _ _ min_le_max min_le_max

theorem loc_of_mem_goodPair {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ)} (hp : p ∈ GoodPair) (b : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ FarBelow p.1 p.2 b M ∧ FarBelow p.1 p.2 (-b) M := by
  obtain ⟨M, hM⟩ := hp.2 b
  have hU : IsOpen {x : ℝ | (M : ℝ) < |x|} := isOpen_lt continuous_const continuous_abs
  have hcont (y : ℝ) : Continuous fun x => convIntegrand p.1 p.2 y x - convIntegrand p.1 p.2 y 0 :=
    by unfold convIntegrand; fun_prop
  refine ⟨M, Nat.cast_nonneg M, fun x hx => ?_, fun x hx => ?_⟩
  · have := le_of_rat (hcont b) hU (fun q hq => by linarith [(hM q hq).1]) hx
    linarith
  · have := le_of_rat (hcont (-b)) hU (fun q hq => by linarith [(hM q hq).2]) hx
    linarith

theorem continuous_supConv_of_mem_goodPair {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ)} (hp : p ∈ GoodPair) :
    Continuous (supConv p.1 p.2) :=
  continuous_supConv (quadrangle_of_mem_goodPair hp) (loc_of_mem_goodPair hp)

theorem supConvCentered_apply_of_mem_goodPair {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ)} (hp : p ∈ GoodPair)
    (y : ℝ) : supConvCentered p.1 p.2 y = supConv p.1 p.2 y - supConv p.1 p.2 0 := by
  have hc : Continuous fun y => supConv p.1 p.2 y - supConv p.1 p.2 0 :=
    (continuous_supConv_of_mem_goodPair hp).sub continuous_const
  simp only [supConvCentered, dite_eq_left_of_eq_true (eq_true hc), ContinuousMap.coe_mk]

/-- The measurable version: `supConvCentered` on `GoodPair`, `0` elsewhere. -/
@[expose] noncomputable def goodVersion (p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ)) : C(ℝ, ℝ) :=
  open Classical in if p ∈ GoodPair then supConvCentered p.1 p.2 else 0

theorem measurable_goodVersion : Measurable goodVersion := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun y => ?_
  have h : (fun p => goodVersion p y) =
      fun p => if p ∈ GoodPair then supConv p.1 p.2 y - supConv p.1 p.2 0 else 0 := by
    funext p
    by_cases hp : p ∈ GoodPair
    · simp only [goodVersion, hp, ite_true, supConvCentered_apply_of_mem_goodPair hp]
    · simp only [goodVersion, hp, ite_false, ContinuousMap.zero_apply]
  rw [h]
  exact Measurable.ite measurableSet_goodPair ((measurable_supConv y).sub (measurable_supConv 0))
    measurable_const

/-- The recentered composition is almost everywhere measurable when `GoodPair` is conull. -/
theorem aemeasurable_supConvCentered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → C(ℝ, ℝ) × C(ℝ × ℝ, ℝ)} (hX : AEMeasurable X μ) (h : ∀ᵐ ω ∂μ, X ω ∈ GoodPair) :
    AEMeasurable (fun ω => supConvCentered (X ω).1 (X ω).2) μ := by
  classical
  refine ⟨goodVersion ∘ hX.mk X, measurable_goodVersion.comp hX.measurable_mk, ?_⟩
  filter_upwards [h, hX.ae_eq_mk] with ω hω hmk
  simp only [Function.comp_apply, ← hmk, goodVersion, hω, ite_true]

end KPZIdentification.StationaryHorizon
