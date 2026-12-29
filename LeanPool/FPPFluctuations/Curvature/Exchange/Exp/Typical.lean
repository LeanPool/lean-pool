/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Measurable
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Measurability of the typical set for the exchange argument (pl:5036–5047). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem exp_fullWalk_countable (L m : ℕ) : Countable (FullWalk L m) := by
  let encode (W : FullWalk L m) :
      Σ y₀ : ℤ, Σ y₁ : ℤ, (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L m y₁) :=
    ⟨W.y₀, W.y₁, W.walk⟩
  apply Function.Injective.countable (f := encode)
  rintro ⟨y₀, y₁, p, hp⟩ ⟨z₀, z₁, q, hq⟩ h
  change encode ⟨y₀, y₁, p, hp⟩ = encode ⟨z₀, z₁, q, hq⟩ at h
  dsimp only [encode] at h
  cases h
  rfl

private theorem exp_measurable_attainment (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls)
    (hArrival : ∀ y : ℤ, Measurable (fun ω : Config 1 => arrival μ t L pr J ω 0 y))
    (hMin : Measurable (fun ω : Config 1 => levelMin μ t L pr J ω)) :
    Measurable (fun ω : RSample =>
      (∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W) ∧
        levelMin μ t L pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t L pr J (primaryField ω) ≠ ⊤) := by
  let : Countable (FullWalk L pr.m) := exp_fullWalk_countable L pr.m
  have hm := hMin.comp measurable_primaryField
  have hprim (W : FullWalk L pr.m) : Measurable (fun ω : RSample =>
      fullValue μ t L pr J (primaryField ω) W = levelMin μ t L pr J (primaryField ω)) := by
    have hc := (CurvatureVariance.Infra.FPP.measurable_walkCost W.walk).comp measurable_primaryField
    have hv : Measurable (fun ω : RSample => fullValue μ t L pr J (primaryField ω) W) :=
      (((hArrival W.y₀).comp measurable_primaryField).add
        (hc.coe_nnreal_real.sub_const _).coe_real_ereal).add_const _
    exact measurableSet_setOfPred.mp (measurableSet_eq_fun hv hm)
  have hsec (W : FullWalk L pr.m) :=
    (CurvatureVariance.Infra.FPP.measurable_walkCost W.walk).comp measurable_secondaryField
  have hlex (W : FullWalk L pr.m) : Measurable (fun ω : RSample => IsLexOptimal μ t L pr J ω W) :=
    (hprim W).and (Measurable.forall fun V => (hprim V).imp
      (measurableSet_setOfPred.mp (measurableSet_le (hsec W) (hsec V))))
  have hu : Measurable (fun ω : RSample => ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W) :=
    by
    unfold ExistsUnique
    exact Measurable.exists fun W => (hlex W).and
      (Measurable.forall fun V => (hlex V).imp measurable_const)
  exact hu.and ((hm.eq_const ⊥).not.and (hm.eq_const ⊤).not)

private theorem exp_measurable_kernelCost (μ : PtNorm 1) (t : ℝ) {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) :
    Measurable (fun ω : Config 1 => kernelCost μ t ω π) :=
  (CurvatureVariance.Infra.FPP.measurable_walkCost_real π).sub_const _

private theorem exp_measurable_optionField (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ)
    (κ : OptionKind) :
    Measurable (fun ω : RSample => κ.field L t d i (primaryField ω) (auxField ω)) := by
  cases hcut : κ.cut with
  | none => simpa only [OptionKind.field, hcut] using measurable_primaryField
  | some z =>
    simp only [OptionKind.field, hcut]
    refine Measurable.of_eval fun e => ?_
    unfold modLayer
    split
    · split
      · exact measurable_primaryField.eval
      · split
        · exact measurable_auxField.eval
        · exact measurable_primaryField.eval
    · exact measurable_primaryField.eval

private theorem exp_optionWalk_countable (L d m i : ℕ) (κ : OptionKind) :
    Countable (OptionWalk L d m i κ) := by
  let encode (W : OptionWalk L d m i κ) :
      Σ y₀ y₁ y₂ y₃ : ℤ,
        (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L i y₁) ×
        (latticeGraph 1).Walk (cutSite L i (y₁ - boolShift d κ.dispCut)) (cutSite L (i + 1) y₂) ×
        (latticeGraph 1).Walk (cutSite L (i + 1) (y₂ - boolShift d κ.dispNext)) (cutSite L m y₃) :=
    ⟨W.y₀, W.y₁, W.y₂, W.y₃, W.pre, W.mid, W.post⟩
  apply Function.Injective.countable (f := encode)
  rintro ⟨y₀, y₁, y₂, y₃, p, q, r, hp, hq, hr⟩ ⟨z₀, z₁, z₂, z₃, p', q', r', hp', hq', hr'⟩ h
  dsimp only [encode] at h
  cases h
  rfl

private instance exp_countable_cls : Countable Cls :=
  Function.Injective.countable (f := fun J => match J with | .A => false | .B => true) (by
    intro J J' h
    cases J <;> cases J' <;> first | rfl | contradiction)

private theorem exp_short_iff (v m : EReal) (a : ℝ) :
    (∃ x y : ℝ, v = (x : EReal) ∧ m = (y : EReal) ∧ x ≤ y + a) ↔
      (v ≠ ⊤ ∧ v ≠ ⊥) ∧ (m ≠ ⊤ ∧ m ≠ ⊥) ∧ v.toReal ≤ m.toReal + a := by
  constructor
  · rintro ⟨x, y, rfl, rfl, h⟩
    exact ⟨⟨EReal.coe_ne_top x, EReal.coe_ne_bot x⟩, ⟨EReal.coe_ne_top y, EReal.coe_ne_bot y⟩,
      by simpa only [EReal.toReal_coe] using h⟩
  · rintro ⟨⟨hvt, hvb⟩, ⟨hmt, hmb⟩, h⟩
    exact ⟨v.toReal, m.toReal, (EReal.coe_toReal hvt hvb).symm, (EReal.coe_toReal hmt hmb).symm, h⟩

private theorem exp_measurable_shortOption (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (pr : LayerProblem) (bL : ℝ) (J : Cls) {i : ℕ} {κ : OptionKind}
    (W : OptionWalk L d pr.m i κ) :
    Measurable (fun ω : RSample => IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W)
      := by
  have hv : Measurable (fun ω : RSample => optionValue μ t L d pr J (primaryField ω) (auxField ω)
    W) :=
    (((((measurable_arrival μ t L pr J 0 W.y₀).comp measurable_primaryField).add
      ((exp_measurable_kernelCost μ t W.pre).comp measurable_primaryField).coe_real_ereal).add
      ((exp_measurable_kernelCost μ t W.mid).comp
        (exp_measurable_optionField L t d i κ)).coe_real_ereal).add
      ((exp_measurable_kernelCost μ t W.post).comp
        measurable_primaryField).coe_real_ereal).add_const _
  have hm := (measurable_levelMin μ t L pr J).comp measurable_primaryField
  simp only [IsShortOption, exp_short_iff]
  exact ((hv.eq_const ⊤).not.and (hv.eq_const ⊥).not).and
    (((hm.eq_const ⊤).not.and (hm.eq_const ⊥).not).and
      (measurableSet_setOfPred.mp (measurableSet_le (measurable_ereal_toReal.comp hv)
        ((measurable_ereal_toReal.comp hm).add_const _))))

private theorem exp_measurable_shortConfined
    (hcount : ∀ cell : Finset ℤ, Countable {κ : OptionKind // κ.IsAdmissible cell}) (μ : PtNorm 1)
      (t : ℝ) (L d : ℕ)
    (pr : LayerProblem) (bL : ℝ) (o : Site) (c₁ c₂ : ℕ) (W₁ W₂ : Set ℤ) (E : Set (Edge 1)) :
    Measurable (ShortConfined μ t L d pr bL o c₁ c₂ W₁ W₂ E) := by
  let _ := hcount (siteCell d o.2)
  unfold ShortConfined
  refine Measurable.forall fun J => ?_
  simp_rw [Subtype.forall' (p := fun κ : OptionKind => κ.IsAdmissible (siteCell d o.2))]
  refine Measurable.forall fun κ : {κ : OptionKind // κ.IsAdmissible (siteCell d o.2)} => ?_
  let _ := exp_optionWalk_countable L d pr.m o.1 κ.val
  exact Measurable.forall fun (W : OptionWalk L d pr.m o.1 κ.val) =>
    (exp_measurable_shortOption μ t L d pr bL J W).imp measurable_const

private theorem exp_measurableSet_guardInterval
    (hcount : ∀ cell : Finset ℤ, Countable {κ : OptionKind // κ.IsAdmissible cell}) (μ : PtNorm 1)
      (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D : ℝ) (o ō : Site) (I : ℤ × ℤ) (r : ℕ) :
    MeasurableSet (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r) := by
  have hstat (e : Bool) : Measurable (shellStat μ t k c₁ uStar ε Cε o ō I e) := by
    let cell := siteCell (respShift μ k t) (pairSite o ō e).2
    let _ : Countable {κ : OptionKind // κ.IsAdmissible cell} := hcount cell
    unfold shellStat
    refine Measurable.max ((measurable_intervalZ ..).comp
      (measurable_primaryField.comp (measurable_sampleOf e))) ?_
    let kinds : Set OptionKind := {κ | I = (0, 1) ∧ κ.IsAdmissible cell}
    let _ : Countable kinds :=
      Function.Injective.countable (f := fun κ : kinds => (⟨κ.val, κ.property.2⟩ :
        {κ : OptionKind // κ.IsAdmissible cell})) (fun _ _ h => Subtype.ext (congrArg (fun x : {κ :
          OptionKind // κ.IsAdmissible cell} => x.val) h))
    let f (κ : OptionKind) (z : PairSample) :=
      intervalZ μ t ((((pairSite o ō e).2 * respShift μ k t : ℤ) : ℝ) -
        t * (((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ))) (k ^ 19)
        (pairSite o ō e).1 ((pairSite o ō e).1 + 1) c₁ uStar ε Cε
        (κ.field (k ^ 19) t (respShift μ k t) (pairSite o ō e).1 (primaryField (sampleOf e z))
          (auxField (sampleOf e z)))
    change Measurable (fun z => ⨆ κ, ⨆ (_ : κ ∈ kinds), f κ z)
    simp_rw [← iSup_subtype'' kinds]
    exact Measurable.iSup fun κ : kinds => (measurable_intervalZ ..).comp
      ((exp_measurable_optionField _ _ _ _ κ.val).comp (measurable_sampleOf e))
  unfold intervalTest arrangementTest
  refine measurableSet_setOfPred.mpr (Measurable.forall fun A => measurable_const.imp
    (Measurable.forall fun e => measurableSet_setOfPred.mp (measurableSet_le ?_ measurable_const)))
  exact (hstat e).comp (measurable_regionSwap _ _)

private theorem exp_measurable_shellTestOn
    (hcount : ∀ cell : Finset ℤ, Countable {κ : OptionKind // κ.IsAdmissible cell})
    (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (Nstar c₁ uStar ε Cε lam Z r : ℝ) (o : Site) :
    Measurable (ShellTestOn μ t L d Nstar c₁ uStar ε Cε lam Z r (fun _ => True) o) := by
  let _ := hcount (siteCell d o.2)
  unfold ShellTestOn
  refine Measurable.and (Measurable.forall fun I => measurable_const.imp (measurable_const.imp ?_))
    (measurable_const.imp ?_)
  · exact measurableSet_setOfPred.mp (measurableSet_le
      ((measurable_intervalZ ..).comp measurable_primaryField) measurable_const)
  · simp_rw [Subtype.forall' (p := fun κ : OptionKind => κ.IsAdmissible (siteCell d o.2))]
    refine Measurable.forall fun κ : {κ : OptionKind // κ.IsAdmissible (siteCell d o.2)} => ?_
    exact measurableSet_setOfPred.mp (measurableSet_le
      ((measurable_intervalZ ..).comp (exp_measurable_optionField _ _ _ _ κ.val)) measurable_const)

private theorem exp_measurable_optionFloor
    (hcount : ∀ cell : Finset ℤ, Countable {κ : OptionKind // κ.IsAdmissible cell})
    (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site) (ρ : ℝ) :
    Measurable (OptionFloor μ t L d pr o ρ) := by
  let _ := hcount (siteCell d o.2)
  unfold OptionFloor
  refine Measurable.forall fun J => ?_
  simp_rw [Subtype.forall' (p := fun κ : OptionKind => κ.IsAdmissible (siteCell d o.2))]
  refine Measurable.forall fun κ : {κ : OptionKind // κ.IsAdmissible (siteCell d o.2)} =>
    Measurable.forall fun y => Measurable.forall fun w => ?_
  exact measurableSet_setOfPred.mp (measurableSet_le
    ((measurable_levelMin μ t L pr J).comp measurable_primaryField)
    ((measurable_optionMin μ t L d pr J o.1 κ.val y w).add_const _))

private theorem exp_measurable_layerEndsAt (μ : PtNorm 1) (t : ℝ) (L : ℕ) (R ρQ ρW : ℝ) :
    Measurable (LayerEndsAt μ t L R ρQ ρW) := by
  have hcost {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) :
      Measurable (fun ω : Config 1 => reducedCost μ t (deriv (slopeCost μ) t) ω π) :=
    (CurvatureVariance.Infra.FPP.measurable_walkCost_real π).sub_const _
  unfold LayerEndsAt
  refine Measurable.forall fun i => Measurable.forall fun v => measurable_const.imp
    (measurable_const.imp (measurable_const.imp (measurable_const.imp (Measurable.and ?_ ?_))))
  all_goals
    refine Measurable.exists fun π => measurable_const.and
      ((measurableSet_setOfPred.mp (measurableSet_le (hcost π) measurable_const)).and
        measurable_const)

private theorem exp_measurable_segmentReduced (μ : PtNorm 1) (t : ℝ)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (i j : ℕ) :
    Measurable (fun ω : Config 1 => segmentReduced μ t ω π i j) := by
  unfold segmentReduced segmentCost
  suffices h : ∀ ds : List (latticeGraph 1).Dart,
      Measurable (fun ω : Config 1 => (ds.map fun d => (ω ⟨d.edge, d.edge_mem⟩ : ℝ)).sum) from
    (h _).sub_const _
  intro ds
  induction ds with
  | nil => exact measurable_const
  | cons d ds ih =>
    exact (measurable_pi_apply (⟨d.edge, d.edge_mem⟩ : Edge 1)).coe_nnreal_real.add ih

private theorem exp_measurable_centerBound (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (pr : LayerProblem) (o : Site) (r D₁ : ℝ) :
    Measurable (CenterBound μ t L d pr o r D₁) := by
  let _ := exp_fullWalk_countable L pr.m
  unfold CenterBound
  refine Measurable.forall fun J => Measurable.forall fun W => ?_
  have hfull : Measurable (fun ω : RSample => fullValue μ t L pr J (primaryField ω) W) :=
    (((measurable_arrival μ t L pr J 0 W.y₀).comp measurable_primaryField).add
      ((exp_measurable_kernelCost μ t W.walk).comp
        measurable_primaryField).coe_real_ereal).add_const _
  refine (measurableSet_setOfPred.mp (measurableSet_le hfull
    (((measurable_levelMin μ t L pr J).comp measurable_primaryField).add_const _))).imp
    (measurable_const.imp (measurable_const.and (Measurable.and ?_ measurable_const)))
  refine Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp
    (measurable_const.imp (measurable_const.imp (measurable_const.imp ?_)))
  exact measurableSet_setOfPred.mp (measurableSet_le
    (continuous_abs.measurable.comp ((exp_measurable_segmentReduced μ t W.walk i j).comp
      measurable_primaryField)) measurable_const)

private theorem exp_measurable_sampleInput
    (hcount : ∀ cell : Finset ℤ, Countable {κ : OptionKind // κ.IsAdmissible cell})
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (o : Site) :
    Measurable (SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o) := by
  let _ := hcount (siteCell (respShift μ k t) o.2)
  unfold SampleInput
  refine (exp_measurable_shellTestOn hcount ..).and ((Measurable.forall fun J =>
    exp_measurable_attainment μ t _ pr J (measurable_arrival μ t _ pr J 0)
      (measurable_levelMin μ t _ pr J)).and ((exp_measurable_optionFloor hcount ..).and
    (((exp_measurable_layerEndsAt ..).comp measurable_primaryField).and
    (Measurable.and ?_ ((exp_measurable_centerBound ..).and (Measurable.and ?_ ?_))))))
  · simp_rw [Subtype.forall' (p := fun κ : OptionKind => κ.IsAdmissible (siteCell (respShift μ k t)
    o.2))]
    exact Measurable.forall fun κ : {κ : OptionKind // κ.IsAdmissible (siteCell (respShift μ k t)
      o.2)} =>
      (exp_measurable_layerEndsAt ..).comp (exp_measurable_optionField _ _ _ _ κ.val)
  · exact (measurableSet_setOfPred.mp (measurableSet_isEncounter ..)).comp measurable_primaryField
  · exact Measurable.exists fun j : ℕ => measurable_const.and
      (((measurableSet_setOfPred.mp (measurableSet_radiusSharesEdges ..)).comp
        measurable_primaryField).and
      ((measurableSet_setOfPred.mp (measurableSet_radiusDiameter ..)).comp measurable_primaryField))

private theorem exp_measurable_matchInput
    (hcount : ∀ cell : Finset ℤ, Countable {κ : OptionKind // κ.IsAdmissible cell})
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b : ℝ) (r : ℕ) (o ō : Site) :
    Measurable (MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō) := by
  unfold MatchInput
  refine (Measurable.forall fun e => (exp_measurable_sampleInput hcount ..).comp
    (measurable_sampleOf e)).and (Measurable.and ?_ ?_)
  · refine Measurable.forall fun e => Measurable.forall fun f => ?_
    refine (exp_measurable_shellTestOn hcount ..).comp ?_
    unfold assignment
    split
    · exact measurable_sampleOf e
    · exact (measurable_sampleOf e).comp (measurable_regionSwap _ _)
  · exact Measurable.forall fun e => (measurableSet_setOfPred.mp
      (measurableSet_arraysAttained μ t _ _)).comp (measurable_sampleOf e)

private theorem exp_measurable_filterCard {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (p : ι → Ω → Prop) [∀ i z, Decidable (p i z)]
    (hp : ∀ i ∈ s, Measurable (p i)) (c : ℝ) :
    Measurable (fun z => (((s.filter fun i => p i z).card : ℕ) : ℝ) ≤ c) := by
  have hm : Measurable (fun z => ∑ i ∈ s, if p i z then (1 : ℝ) else 0) :=
    Finset.measurable_sum _ fun i hi => Measurable.ite (measurableSet_setOfPred.mpr (hp i hi))
      measurable_const measurable_const
  refine measurableSet_setOfPred.mp (measurableSet_le ?_ measurable_const)
  convert hm using 1
  funext z
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem exp_measurable_guardSafe
    (hcount : ∀ cell : Finset ℤ, Countable {κ : OptionKind // κ.IsAdmissible cell})
    (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D : ℝ) (B : ℕ) (pstar : ℝ) (o ō : Site) (r : ℕ)
    {S : Set (Bool × RCoord)} {CT : ℝ≥0∞}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) S CT) :
    MeasurableSet (guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r T) := by
  have hguard : MeasurableSet (guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r) := by
    apply measurableSet_setOfPred.mpr
    exact Measurable.forall fun s : ℕ => measurable_const.imp (measurable_const.imp
      (Measurable.forall fun I => measurable_const.imp (measurableSet_setOfPred.mp
        (exp_measurableSet_guardInterval hcount μ t k h₀ c₁ uStar ε Cε lam Z D o ō I s))))
  exact hguard.inter (measurableSet_le (measurable_measure_prodMk_left
    (T.measurable_toFun hguard.compl) (ν := freshLaw)) measurable_const)

/-- Measurability of the typical event given the interval and admissible-kind interfaces. -/
theorem measurableSet_typicalSet_of_inputs
    (h_xDefs_admissible_countable : ∀ cell : Finset ℤ,
      Countable {κ : OptionKind // κ.IsAdmissible cell})
    (h_measurableSet_intervalTest : ∀ (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D : ℝ)
    (_hZ : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
      →
      ∀ h : ℝ, Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε))
    (o ō : Site) {I : ℤ × ℤ} (_hI : I ∈ centerShells k) (r : ℕ),
      MeasurableSet (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r))
    (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ)
    (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ)
    (B : ℕ) (pstar : ℝ) (o ō : Site) (Test : ℕ → Set PairSample) {CT : ℝ≥0∞}
    (T : (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (hTest : ∀ r ∈ markRadii h₀ k, MeasurableSet (Test r)) :
    MeasurableSet (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar
      o ō
      Test T) := by
  classical
  have hShell (r : ℕ) : Measurable (fun z => z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r) :=
    by
    unfold shellTest
    refine Measurable.forall fun I => ?_
    by_cases hI : I ∈ centerShells k
    · exact measurable_const.imp (measurableSet_setOfPred.mp
        (h_measurableSet_intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D
          (fun a b _ _ h => measurable_intervalZ μ t h _ a b c₁ uStar ε Cε) o ō hI r))
    · simp only [hI, false_implies]
      exact measurable_const
  have hTypicalAt : Measurable
      (TypicalAt μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h (1 / 200) o ō) := by
    unfold TypicalAt
    refine Measurable.and (Measurable.forall fun e => Measurable.forall fun J =>
      (exp_measurable_attainment μ t _ _ J (measurable_arrival μ t _ _ J 0)
        (measurable_levelMin μ t _ _ J)).comp (measurable_sampleOf e))
      (Measurable.and ?_ (Measurable.and ?_ ?_))
    · exact Measurable.forall fun r => measurable_const.imp ((hShell r).imp
        (Measurable.forall fun e => (exp_measurable_shortConfined h_xDefs_admissible_countable
          ..).comp
          (measurable_sampleOf e)))
    · exact exp_measurable_filterCard _ _ (fun r _ => (hShell r).not) _
    · exact exp_measurable_filterCard _ _ (fun r _ => (hShell r).and
        (exp_measurable_matchInput h_xDefs_admissible_countable ..).not) _
  let P (r : ℕ) (z : PairSample) := z ∉ Test r
  let Q (r : ℕ) (z : PairSample) :=
    z ∉ guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r (T r)
  let c : ℝ := 1 / 200 * (markRadii h₀ k).card
  have hp : ∀ r ∈ markRadii h₀ k, Measurable (P r) :=
    fun r hr => (measurableSet_setOfPred.mp (hTest r hr)).not
  have hq : ∀ r ∈ markRadii h₀ k, Measurable (Q r) := fun r _ =>
    (measurableSet_setOfPred.mp (exp_measurable_guardSafe h_xDefs_admissible_countable
      F μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r (T r))).not
  exact measurableSet_setOfPred.mpr (hTypicalAt.and
    ((exp_measurable_filterCard (markRadii h₀ k) P hp c).and
      (exp_measurable_filterCard (markRadii h₀ k) Q hq c)))

end FPPCurvature
