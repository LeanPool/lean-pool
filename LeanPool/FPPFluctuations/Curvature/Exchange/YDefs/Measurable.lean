/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Measurability of the shell and attainment conditions for admissible completions. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem yDefs_measurable_assignment (S : Set RCoord) (a : Vertex 1) (e f : Bool) :
    Measurable (assignment S a e f) := by
  unfold assignment
  split
  · exact measurable_sampleOf e
  · exact (measurable_sampleOf e).comp (measurable_regionSwap S a)

private theorem yDefs_measurable_optionField (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ)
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

private theorem yDefs_shell_length {L : ℕ} {N : ℝ} (hLN : (L : ℝ) ≤ N)
    {I : ℤ × ℤ} (hI : I ∈ shellIntervals (shellCount L N)) :
    I.1 < I.2 ∧ (((I.2 - I.1 : ℤ) : ℝ) * L) ≤ N := by
  have hdyadic (j : ℕ) (hj : j < shellCount L N) : (2 : ℝ) ^ j * L ≤ N := by
    change j < Nat.clog 2 ⌈N / L⌉₊ at hj
    have hp : (2 : ℝ) ^ j < N / L := by
      exact_mod_cast (Nat.lt_ceil.mp ((Nat.lt_clog_iff_pow_lt (by decide)).mp hj))
    have hL : (0 : ℝ) < L := by
      by_contra! h
      rw [le_antisymm h (Nat.cast_nonneg L), div_zero] at hp
      exact (not_lt_of_ge (by positivity)) hp
    exact ((lt_div_iff₀ hL).mp hp).le
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · norm_num
    exact hLN
  · norm_num
    exact hLN
  · have hp : (0 : ℤ) < 2 ^ j := by positivity
    constructor
    · simp only [pow_succ]
      omega
    · push_cast
      simp only [pow_succ]
      nlinarith only [hdyadic j hj]
  · have hp : (0 : ℤ) < 2 ^ j := by positivity
    constructor
    · simp only [pow_succ]
      omega
    · push_cast
      simp only [pow_succ]
      nlinarith only [hdyadic j hj]

private theorem yDefs_layer_le_shell_range (k : ℕ) :
    ((k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
  by_cases hk : k = 0
  · subst k
    simp only [zero_pow (by decide : (19 : ℕ) ≠ 0), Nat.cast_zero]
    positivity
  · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    rw [Nat.cast_pow]
    calc
      (k : ℝ) ^ 19 ≤ (k : ℝ) ^ 20 := pow_le_pow_right₀ hkR (by decide)
      _ ≤ ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
        nth_rw 1 [← Real.rpow_one ((k : ℝ) ^ (20 : ℕ))]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hkR) (by norm_num)
      _ ≤ _ := by
        have hnonneg : 0 ≤ ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by positivity
        linarith only [hnonneg]

private theorem yDefs_measurable_shellTestOn (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (Nstar c₁ uStar ε Cε lam Z r : ℝ) (sel : ℤ × ℤ → Prop) (o : Site)
    (hLN : (L : ℝ) ≤ Nstar)
    (hInterval : ∀ a b : ℤ, a < b → ((b - a) * L : ℝ) ≤ 2 * Nstar →
      ∀ h : ℝ, Measurable (intervalZ μ t h L a b c₁ uStar ε Cε)) :
    Measurable (fun ω : RSample => ShellTestOn μ t L d Nstar c₁ uStar ε Cε lam Z r sel o ω) := by
  unfold ShellTestOn
  have hN : 0 ≤ Nstar := (Nat.cast_nonneg L).trans hLN
  refine Measurable.and (Measurable.forall fun I => ?_) (measurable_const.imp ?_)
  · by_cases hI : I ∈ shellIntervals (shellCount L Nstar)
    · obtain ⟨hlt, hle⟩ := yDefs_shell_length hLN hI
      have ha : (o.1 : ℤ) + I.1 < (o.1 : ℤ) + I.2 := add_lt_add_right hlt _
      have hb : ((((o.1 : ℤ) + I.2 : ℤ) : ℝ) - (((o.1 : ℤ) + I.1 : ℤ) : ℝ)) * L ≤
          2 * Nstar := by
        push_cast at hle ⊢
        linarith only [hle, hN]
      exact measurable_const.imp (measurable_const.imp (measurableSet_setOfPred.mp
        (measurableSet_le ((hInterval _ _ ha hb _).comp measurable_primaryField) measurable_const)))
    · simp only [hI, false_implies]
      exact measurable_const
  · have hb : (((o.1 : ℤ) + 1 : ℤ) - (o.1 : ℤ)) * (L : ℝ) ≤ 2 * Nstar := by
      push_cast
      linarith only [hLN, hN]
    have hCentral := hInterval o.1 ((o.1 : ℤ) + 1) (by omega) hb
    let below (κ : OptionKind) (ω : RSample) : Prop :=
      intervalZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L)) L o.1 (o.1 + 1) c₁ uStar ε Cε
          (κ.field L t d o.1 (primaryField ω) (auxField ω)) ≤
        ENNReal.ofReal (Z * chiRatio (L : ℝ) r ^ lam)
    have hbelow (κ : OptionKind) : Measurable (below κ) :=
      measurableSet_setOfPred.mp (measurableSet_le
        ((hCentral _).comp (yDefs_measurable_optionField L t d o.1 κ)) measurable_const)
    have hKinds :
        (fun ω : RSample => ∀ κ, κ.IsAdmissible (siteCell d o.2) → below κ ω) =
          fun ω => (∀ b : Bool, below ⟨none, false, b⟩ ω) ∧
            ∀ z : ℤ, z ∈ siteCell d o.2 → ∀ b : Bool, below ⟨some ((z : ℝ) : EReal), b, false⟩ ω :=
              by
      funext ω
      apply propext
      constructor
      · intro hak
        exact ⟨fun b => hak _ (Or.inl ⟨rfl, rfl⟩),
          fun z hz b => hak _ (Or.inr ⟨z, hz, rfl, rfl⟩)⟩
      · rintro ⟨hn, hz⟩ ⟨cut, dispCut, dispNext⟩ (⟨hc, hd⟩ | ⟨z, hcell, hc, hd⟩)
        · change cut = none at hc
          change dispCut = false at hd
          subst cut
          subst dispCut
          exact hn dispNext
        · change cut = some ((z : ℝ) : EReal) at hc
          change dispNext = false at hd
          subst cut
          subst dispNext
          exact hz z hcell dispCut
    change Measurable (fun ω : RSample => ∀ κ, κ.IsAdmissible (siteCell d o.2) → below κ ω)
    rw [hKinds]
    exact (Measurable.forall fun b => hbelow ⟨none, false, b⟩).and
      (Measurable.forall fun z => measurable_const.imp
        (Measurable.forall fun b => hbelow ⟨some ((z : ℝ) : EReal), b, false⟩))

private theorem yDefs_fullWalk_countable (L m : ℕ) : Countable (FullWalk L m) := by
  let encode (W : FullWalk L m) :
      Σ y₀ : ℤ, Σ y₁ : ℤ, (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L m y₁) :=
    ⟨W.y₀, W.y₁, W.walk⟩
  apply Function.Injective.countable (f := encode)
  rintro ⟨y₀, y₁, p, hp⟩ ⟨z₀, z₁, q, hq⟩ h
  change encode ⟨y₀, y₁, p, hp⟩ = encode ⟨z₀, z₁, q, hq⟩ at h
  dsimp only [encode] at h
  cases h
  rfl

private theorem yDefs_measurable_attainment (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls)
    (hArrival : ∀ y : ℤ, Measurable (fun ω : Config 1 => arrival μ t L pr J ω 0 y))
    (hMin : Measurable (fun ω : Config 1 => levelMin μ t L pr J ω)) :
    Measurable (fun ω : RSample =>
      (∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W) ∧
        levelMin μ t L pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t L pr J (primaryField ω) ≠ ⊤) := by
  let : Countable (FullWalk L pr.m) := yDefs_fullWalk_countable L pr.m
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

/-- (CX-YDEFS3, AUD-P4d P4) Measurability of the attainment of the arrays: countably many walks
(between fixed vertices) and starts, measurable arrivals, continuations, kernel costs and secondary
costs (`secArrival`, `secContinuation` are countable infima of measurable functions). -/
theorem measurableSet_arraysAttained (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) :
    MeasurableSet {ω : RSample | ArraysAttained μ t L pr ω} := by
  classical
  have measurableAttainment {ι : ℤ → Type} [∀ z, Countable (ι z)]
      (layered : (z : ℤ) → ι z → Prop) (value : RSample → EReal)
      (primary secondary : (z : ℤ) → ι z → RSample → EReal)
      (hv : Measurable value) (hp : ∀ z i, Measurable (primary z i))
      (hs : ∀ z i, Measurable (secondary z i)) :
      Measurable (fun ω : RSample =>
        ∃ (a : ℝ) (z : ℤ) (i : ι z), value ω = (a : EReal) ∧ layered z i ∧
          primary z i ω = (a : EReal) ∧
          (⨅ (z' : ℤ) (i' : ι z') (_ : layered z' i' ∧ primary z' i' ω = value ω),
            secondary z' i' ω) = secondary z i ω) := by
    let best (ω : RSample) :=
      ⨅ (z : ℤ) (i : ι z) (_ : layered z i ∧ primary z i ω = value ω), secondary z i ω
    have hcandidate (z : ℤ) (i : ι z) :
        Measurable (fun ω => layered z i ∧ primary z i ω = value ω) :=
      measurable_const.and ((hp z i).eq hv)
    have hbest : Measurable best := by
      refine Measurable.iInf fun z => Measurable.iInf fun i => ?_
      have hite : Measurable (fun ω =>
          if layered z i ∧ primary z i ω = value ω then secondary z i ω else ⊤) :=
        Measurable.ite (measurableSet_setOfPred.mpr (hcandidate z i)) (hs z i) measurable_const
      convert hite using 1
      funext ω
      by_cases h : layered z i ∧ primary z i ω = value ω
      · rw [ite_eq_left h]
        exact le_antisymm (iInf_le _ h) (le_iInf fun _ => le_rfl)
      · rw [ite_eq_right h]
        exact top_unique (le_iInf fun h' => (h h').elim)
    have hfinite := (hv.eq_const ⊤).not.and (hv.eq_const ⊥).not
    have hwitness := Measurable.exists fun z => Measurable.exists fun i =>
      (hcandidate z i).and (hbest.eq (hs z i))
    convert hfinite.and hwitness using 1
    funext ω
    apply propext
    constructor
    · rintro ⟨a, z, i, ha, hl, hp, hs⟩
      exact ⟨⟨fun h => EReal.coe_ne_top a (ha.symm.trans h),
        fun h => EReal.coe_ne_bot a (ha.symm.trans h)⟩, z, i, ⟨hl, hp.trans ha.symm⟩, hs⟩
    · rintro ⟨⟨htop, hbot⟩, z, i, ⟨hl, hp⟩, hs⟩
      have ha := (EReal.coe_toReal htop hbot).symm
      exact ⟨(value ω).toReal, z, i, ha, hl, hp.trans ha, hs⟩
  have hkernel {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :
      Measurable (fun ω : RSample => (kernelCost μ t (primaryField ω) π : EReal)) :=
    (((CurvatureVariance.Infra.FPP.measurable_walkCost_real π).comp
      measurable_primaryField).sub_const _).coe_real_ereal
  have hsecondary {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :
      Measurable (fun ω : RSample => ((walkCost (secondaryField ω) π : ℝ) : EReal)) :=
    ((CurvatureVariance.Infra.FPP.measurable_walkCost_real π).comp
      measurable_secondaryField).coe_real_ereal
  let : Countable Cls := Function.Injective.countable
    (f := fun J => match J with | .A => false | .B => true) (by
      intro J J' h
      cases J <;> cases J' <;> first | rfl | contradiction)
  apply measurableSet_setOfPred.mpr
  unfold ArraysAttained
  refine Measurable.and (Measurable.forall fun J => Measurable.forall fun c =>
    measurable_const.imp (measurable_const.imp (Measurable.forall fun y => ?_)))
    (Measurable.forall fun c => measurable_const.imp (Measurable.forall fun w => ?_))
  · exact measurableAttainment
      (fun (z : ℤ) (π : (latticeGraph 1).Walk (cutSite L 0 z) (cutSite L c y)) =>
        IsLayeredWalk L 0 c π)
      (fun ω => arrival μ t L pr J (primaryField ω) c y)
      (fun z π ω => arrival μ t L pr J (primaryField ω) 0 z +
        (kernelCost μ t (primaryField ω) π : EReal))
      (fun _ π ω => ((walkCost (secondaryField ω) π : ℝ) : EReal))
      ((measurable_arrival μ t L pr J c y).comp measurable_primaryField)
      (fun z π => ((measurable_arrival μ t L pr J 0 z).comp measurable_primaryField).add (hkernel
      π))
      (fun _ π => hsecondary π)
  · exact measurableAttainment
      (fun (z : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m z)) =>
        IsLayeredWalk L c pr.m π)
      (fun ω => continuation μ t L pr (primaryField ω) c w)
      (fun z π ω => (kernelCost μ t (primaryField ω) π : EReal) +
        ((-((pr.q - deriv (slopeCost μ) t) * z) : ℝ) : EReal))
      (fun _ π ω => ((walkCost (secondaryField ω) π : ℝ) : EReal))
      ((measurable_continuation μ t L pr c w).comp measurable_primaryField)
      (fun _ π => (hkernel π).add_const _) (fun _ π => hsecondary π)

/-- The completion predicate is measurable (P6): y:Z on the hole shells of the four assignments
(`intervalZ` measurable by `hZ` at each shell, composed with the measurable
assignments and, on the central layer, the measurable modified fields `OptionKind.field`,
  finitely many
admissible kinds), attainment (countably many full walks) and finiteness (`measurable_levelMin`). -/
theorem measurableSet_admissibleCompletion_of_inputs
    (h_measurable_arrival : ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
      (i : ℕ) (y : ℤ), Measurable (fun ω : Config 1 => arrival μ t L pr J ω i y))
    (h_measurable_levelMin : ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls),
      Measurable (fun ω : Config 1 => levelMin μ t L pr J ω))
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ)
    (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h : ℝ)
    (hZ : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
      ∀ h : ℝ, Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε))
    (r : ℕ) (o ō : Site) :
    MeasurableSet
      {y : PairSample | AdmissibleCompletion μ t k h₀ pr c₁ uStar ε Cε lam Z D h r o ō y} := by
  apply measurableSet_setOfPred.mpr
  unfold AdmissibleCompletion
  refine Measurable.forall fun e => Measurable.forall fun f => ?_
  have hassignment := yDefs_measurable_assignment
    (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
    (siteShift (k ^ 19) (respShift μ k t) o ō) e f
  refine (Measurable.comp (yDefs_measurable_shellTestOn μ t (k ^ 19) (respShift μ k t)
    (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam Z r
    (InHole (k ^ 19) h r) (pairSite o ō e) (yDefs_layer_le_shell_range k)
    (fun a b hab hlen => hZ a b hab (by simpa only [Nat.cast_pow] using hlen))) hassignment).and ?_
  let : Countable Cls := Function.Injective.countable
    (f := fun J => match J with | .A => false | .B => true) (by
      intro J J' h
      cases J <;> cases J' <;> first | rfl | contradiction)
  exact (Measurable.forall fun J => (yDefs_measurable_attainment μ t (k ^ 19)
    (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
    (h_measurable_arrival μ t (k ^ 19) _ J 0) (h_measurable_levelMin μ t (k ^ 19) _ J)).comp
      hassignment).and ((measurableSet_setOfPred.mp (measurableSet_arraysAttained μ t (k ^ 19)
        (pairProblem pr (refProblem μ t (h₀ / 100) k) e))).comp hassignment)

end FPPCurvature
