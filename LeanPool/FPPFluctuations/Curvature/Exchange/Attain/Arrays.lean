/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Transport
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Attainment
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Level
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Set.Finite.Lemmas

/-! Almost sure attainment of the primary and secondary arrival and continuation arrays
(pl:4675). -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem arrays_layered_bypass {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p) :
    IsLayeredWalk L i j p.bypass :=
  ⟨fun d hd => hp.1 d (p.darts_bypass_subset_darts hd),
    hp.2.sublist (p.darts_bypass_sublist_darts.map _)⟩

private theorem arrays_layeredTime_exists_path {L : ℕ} {i j y w : ℤ} (ω : RSample)
    (hfin : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v |
        q.2.IsPath ∧ walkCost (primaryField ω) q.2 ≤ M}.Finite)
    (htop : layeredTime L i j (primaryField ω) y w ≠ ⊤) :
    ∃ p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w),
      IsLayeredWalk L i j p ∧ p.IsPath ∧
        layeredTime L i j (primaryField ω) y w = (walkCost (primaryField ω) p : ℝ≥0∞) := by
  classical
  let T := layeredTime L i j (primaryField ω) y w
  let M := T.toNNReal + 1
  let S := {p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w) |
    IsLayeredWalk L i j p ∧ p.IsPath ∧ walkCost (primaryField ω) p ≤ M}
  have hs : S.Finite := by
    refine ((hfin (cutSite L i y) M).preimage
      (f := fun p => ⟨cutSite L j w, p⟩) ?_).subset ?_
    · intro p _ q _ h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · exact fun p hp => ⟨hp.2.1, hp.2.2⟩
  have hM : T < (M : ℝ≥0∞) := by
    change T < ((T.toNNReal + 1 : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal htop]
    exact ENNReal.lt_add_right htop (by simp)
  have hnonempty : S.Nonempty := by
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp hM
    obtain ⟨hp, hc⟩ := iInf_lt_iff.mp hp
    exact ⟨p.bypass, arrays_layered_bypass hp, p.bypass_isPath,
      (walkCost_bypass_le _ _).trans (ENNReal.coe_le_coe.mp hc.le)⟩
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image S (walkCost (primaryField ω)) hs hnonempty
  refine ⟨p, hp.1, hp.2.1, (layeredTime_le_walkCost _ hp.1).antisymm ?_⟩
  refine le_iInf₂ fun q hq => ENNReal.coe_le_coe.mpr ?_
  by_cases hb : walkCost (primaryField ω) q ≤ M
  · exact (hmin _ ⟨arrays_layered_bypass hq, q.bypass_isPath,
      (walkCost_bypass_le _ _).trans hb⟩).trans (walkCost_bypass_le _ _)
  · exact hp.2.2.trans (le_of_not_ge hb)

-- Induction on the length bound as in Found/Sample/Attainment.
private theorem arrays_finite_walk_length_le (n : ℕ) (u : Vertex 1) :
    {q : Σ v, (latticeGraph 1).Walk u v | q.2.length ≤ n}.Finite := by
  induction n generalizing u with
  | zero =>
    apply (Set.finite_singleton (⟨u, Walk.nil⟩ :
      Σ v, (latticeGraph 1).Walk u v)).subset
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Set.mem_singleton _
    | cons h q => exact (Nat.not_succ_le_zero _ hp).elim
  | succ n ih =>
    let prepend (a : (latticeGraph 1).neighborSet u)
        (q : Σ v, (latticeGraph 1).Walk a.val v) : Σ v, (latticeGraph 1).Walk u v :=
      ⟨q.1, q.2.cons a.property⟩
    have hfinite : (⋃ a : (latticeGraph 1).neighborSet u,
        prepend a '' {q : Σ v, (latticeGraph 1).Walk a.val v | q.2.length ≤ n}).Finite :=
      Set.finite_iUnion (fun a => (ih a.val).image (prepend a))
    refine ((Set.finite_singleton ⟨u, Walk.nil⟩).union hfinite).subset ?_
    rintro ⟨v, p⟩ hp
    cases p with
    | nil => exact Or.inl (Set.mem_singleton _)
    | @cons _ x _ h q =>
      exact Or.inr (mem_iUnion.mpr ⟨⟨x, h⟩, ⟨⟨_, q⟩, Nat.le_of_succ_le_succ hp, rfl⟩⟩)

private theorem arrays_length_le_walkCost (σ : Config 1) (hσ : ∀ e, 1 ≤ σ e)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : (p.length : ℝ≥0) ≤ walkCost σ p := by
  induction p with
  | nil => simp only [Walk.length_nil, Nat.cast_zero, walkCost, Walk.darts_nil,
      List.map_nil, List.sum_nil, le_refl]
  | cons h p ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, walkCost_cons, add_comm]
    exact add_le_add (hσ ⟨_, h⟩) ih

private theorem arrays_exists_min_of_finite_sublevel {α : Type*} (S : Set α) (cost : α → ℝ≥0)
    (a : α) (ha : a ∈ S) (hfinite : {b ∈ S | cost b ≤ cost a}.Finite) :
    ∃ b ∈ S, ∀ b' ∈ S, cost b ≤ cost b' := by
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image _ cost hfinite ⟨a, ha, le_rfl⟩
  refine ⟨b, hb.1, fun b' hb' => ?_⟩
  by_cases h : cost b' ≤ cost a
  · exact hmin b' ⟨hb', h⟩
  · exact hb.2.trans (le_of_not_ge h)

private theorem arrays_arrival_primary {L c : ℕ} (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : RSample) (y : ℤ)
    (hfin : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v |
        q.2.IsPath ∧ walkCost (primaryField ω) q.2 ≤ M}.Finite)
    (htop : arrival μ t L pr J (primaryField ω) c y ≠ ⊤) :
    ∃ (z : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 z) (cutSite L c y)),
      IsLayeredWalk L 0 c p ∧
      arrival μ t L pr J (primaryField ω) 0 z + (kernelCost μ t (primaryField ω) p : EReal) =
        arrival μ t L pr J (primaryField ω) c y := by
  classical
  let price (z : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 z) (cutSite L c y)) :=
    arrival μ t L pr J (primaryField ω) 0 z + (kernelCost μ t (primaryField ω) p : EReal)
  let value (z : ℤ) := ⨅ p, ⨅ _ : IsLayeredWalk L 0 c p, price z p
  have harr : arrival μ t L pr J (primaryField ω) c y = ⨅ z, value z :=
    arrival_eq_iInf_layeredWalk μ t L pr J (primaryField ω) c y
  have hno (z : ℤ) (hz : z ∉ pr.grp J) : value z = ⊤ := by
    simp [value, price, arrival, hz]
  obtain ⟨z₀, hz₀⟩ := iInf_lt_iff.mp (harr ▸ lt_top_iff_ne_top.mpr htop)
  have hz₀mem : z₀ ∈ pr.grp J := by
    by_contra hn
    exact hz₀.ne (hno _ hn)
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image (↑(pr.grp J) : Set ℤ) value
    (pr.grp J).finite_toSet ⟨z₀, hz₀mem⟩
  have hv : value z < ⊤ := (hmin z₀ hz₀mem).trans_lt hz₀
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp hv
  obtain ⟨hq, _⟩ := iInf_lt_iff.mp hq
  have htime := (layeredTime_le_walkCost (primaryField ω) hq).trans_lt ENNReal.coe_lt_top
  obtain ⟨p, hp, _, hcost⟩ := arrays_layeredTime_exists_path ω hfin htime.ne
  have hprice : price z p = value z := by
    refine le_antisymm (le_iInf₂ fun q hq => ?_) (iInf₂_le p hp)
    have hle := layeredTime_le_walkCost (primaryField ω) hq
    rw [hcost] at hle
    exact add_le_add_right (EReal.coe_le_coe_iff.mpr (sub_le_sub_right
      (NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hle)) _)) _
  refine ⟨z, p, hp, hprice.trans ?_⟩
  rw [harr]
  refine le_antisymm (le_iInf fun z' => ?_) (iInf_le _ z)
  by_cases hz' : z' ∈ pr.grp J
  · exact hmin _ hz'
  · rw [hno _ hz']
    exact le_top

private theorem arrays_suffix_price_eq {L c : ℕ} (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : Config 1) (w z : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m z)) :
    kernelCost μ t ω p + -((pr.q - deriv (slopeCost μ) t) * z) =
      ((walkCost ω p : ℝ) - pr.q * ((z : ℝ) - w)) +
        (-((pr.q - deriv (slopeCost μ) t) * w) -
          dualSlopeCost μ (deriv (slopeCost μ) t) * ((pr.m : ℝ) * L - (c : ℝ) * L)) := by
  simp only [kernelCost, kernelPrice, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

private theorem arrays_layeredTime_translate_cut {L c m : ℕ} (hL : 1 ≤ L) (hc : c ≤ m)
    (ω : Config 1) (w z : ℤ) :
    layeredTime L c m ω w z = layeredTime L 0 (m - c : ℕ)
      (CurvatureVariance.Infra.FPP.translate (vtx ((c : ℤ) * L) 0) ω) w z := by
  have he : ((m - c : ℕ) : ℤ) + c = m := by omega
  simpa only [zero_add, add_zero, he] using layeredTime_translate hL 0 (m - c : ℕ) c 0 w z ω

private theorem arrays_continuation_primary {L c : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : RSample) (hc : c ≤ pr.m) (w : ℤ)
    (hfin : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v |
        q.2.IsPath ∧ walkCost (primaryField ω) q.2 ≤ M}.Finite)
    (hprof : c < pr.m → ∃ z : ℤ,
      layeredProfile L (pr.m - c) pr.q
        (CurvatureVariance.Infra.FPP.translate (vtx ((c : ℤ) * L) 0) (primaryField ω)) w =
        (layeredTime L c pr.m (primaryField ω) w z : EReal) +
          ((-(pr.q * ((z : ℝ) - w)) : ℝ) : EReal) ∧
      layeredTime L c pr.m (primaryField ω) w z ≠ ⊤) :
    ∃ (z : ℤ) (p : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m z)),
      IsLayeredWalk L c pr.m p ∧
      (kernelCost μ t (primaryField ω) p : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * z) : ℝ) : EReal) =
        continuation μ t L pr (primaryField ω) c w := by
  rcases hc.eq_or_lt with rfl | hc'
  · refine ⟨w, Walk.nil, ⟨by simp, by simp⟩, ?_⟩
    simp [continuation, contFromEnd, kernelCost, kernelPrice, walkCost]
  obtain ⟨z, hz, htop⟩ := hprof hc'
  obtain ⟨p, hp, _, hcost⟩ := arrays_layeredTime_exists_path ω hfin htop
  refine ⟨z, p, hp, ?_⟩
  rw [continuation_eq_iInf_layeredWalk μ t L pr (primaryField ω) c hc w]
  refine le_antisymm (le_iInf fun z' => le_iInf₂ fun q hq => ?_) ((iInf_le _ z).trans (iInf₂_le p
    hp))
  simp only [← EReal.coe_add, arrays_suffix_price_eq, EReal.coe_le_coe_iff, add_le_add_iff_right]
  let ω' := CurvatureVariance.Infra.FPP.translate (vtx ((c : ℤ) * L) 0) (primaryField ω)
  have hle : layeredProfile L (pr.m - c) pr.q ω' w ≤
      ((walkCost (primaryField ω) q : ℝ≥0∞) : EReal) +
        ((-(pr.q * ((z' : ℝ) - w)) : ℝ) : EReal) := by
    refine (iInf_le (fun z' : ℤ => (layeredTime L 0 (pr.m - c : ℕ) ω' w z' : EReal) +
      ((-(pr.q * ((z' : ℝ) - w)) : ℝ) : EReal)) z').trans ?_
    rw [← arrays_layeredTime_translate_cut hL hc (primaryField ω) w z']
    exact add_le_add_left
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (layeredTime_le_walkCost (primaryField ω) hq)) _
  rw [hz, hcost] at hle
  simpa only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_le_coe_iff,
    sub_eq_add_neg] using hle

-- The start set is finite for prefixes and a singleton for suffixes.
private theorem arrays_secondary_minimum (u v : ℤ → Vertex 1)
    (hinj : Function.Injective (fun z => (u z, v z))) (U : Set (Vertex 1)) (hU : U.Finite)
    (σ : Config 1) (hσ : ∀ e, 1 ≤ σ e)
    (S : Set (Σ z, (latticeGraph 1).Walk (u z) (v z)))
    (hstart : ∀ a ∈ S, u a.1 ∈ U) (a : Σ z, (latticeGraph 1).Walk (u z) (v z)) (ha : a ∈ S) :
    ∃ b ∈ S, ∀ b' ∈ S, walkCost σ b.2 ≤ walkCost σ b'.2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (walkCost σ a.2 : ℝ)
  let encode (b : Σ z, (latticeGraph 1).Walk (u z) (v z)) :
      Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y := ⟨u b.1, v b.1, b.2⟩
  have he : Function.Injective encode := by
    rintro ⟨z, p⟩ ⟨z', q⟩ hpq
    have hz : z = z' := hinj (congrArg (fun b => (b.1, b.2.1)) hpq)
    subst z'
    have he := eq_of_heq (Sigma.mk.inj_iff.mp hpq).2
    exact congrArg (Sigma.mk z) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  let embed (x : Vertex 1) (b : Σ y, (latticeGraph 1).Walk x y) :
      Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y := ⟨x, b⟩
  have := hU.fintype
  have hfinite : (⋃ x : U, embed x.val ''
      {b : Σ y, (latticeGraph 1).Walk x.val y | b.2.length ≤ n}).Finite :=
    Set.finite_iUnion fun x => (arrays_finite_walk_length_le n x).image (embed x)
  refine arrays_exists_min_of_finite_sublevel S (fun b => walkCost σ b.2) a ha
    ((hfinite.preimage he.injOn).subset ?_)
  intro b hb
  refine mem_iUnion.mpr ⟨⟨u b.1, hstart b hb.1⟩, ⟨⟨v b.1, b.2⟩, ?_, rfl⟩⟩
  have hle := (arrays_length_le_walkCost σ hσ b.2).trans hb.2
  exact_mod_cast ((NNReal.coe_le_coe.mpr hle).trans hn.le)

private theorem arrays_arrival_secondary {L c : ℕ} (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : RSample) (y : ℤ) (hσ : ∀ e, 1 ≤ secondaryField ω e)
    (htop : arrival μ t L pr J (primaryField ω) c y ≠ ⊤)
    (hprimary : ∃ (z : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 z) (cutSite L c y)),
      IsLayeredWalk L 0 c p ∧
      arrival μ t L pr J (primaryField ω) 0 z + (kernelCost μ t (primaryField ω) p : EReal) =
        arrival μ t L pr J (primaryField ω) c y) :
    ∃ (z : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 z) (cutSite L c y)),
      IsLayeredWalk L 0 c p ∧
      arrival μ t L pr J (primaryField ω) 0 z + (kernelCost μ t (primaryField ω) p : EReal) =
        arrival μ t L pr J (primaryField ω) c y ∧
      secArrival μ t L pr J ω c y = ((walkCost (secondaryField ω) p : ℝ) : EReal) := by
  classical
  let S := {b : Σ z, (latticeGraph 1).Walk (cutSite L 0 z) (cutSite L c y) |
    IsLayeredWalk L 0 c b.2 ∧
    arrival μ t L pr J (primaryField ω) 0 b.1 + (kernelCost μ t (primaryField ω) b.2 : EReal) =
      arrival μ t L pr J (primaryField ω) c y}
  have hstart (b) (hb : b ∈ S) : cutSite L 0 b.1 ∈ cutSite L 0 '' (↑(pr.grp J) : Set ℤ) := by
    refine ⟨b.1, ?_, rfl⟩
    by_contra hn
    have hn' : b.1 ∉ pr.grp J := hn
    have hp := hb.2
    simp only [arrival, ite_eq_right hn', EReal.top_add_coe] at hp
    exact htop hp.symm
  obtain ⟨z₀, p₀, hp₀⟩ := hprimary
  obtain ⟨⟨z, p⟩, hp, hmin⟩ := arrays_secondary_minimum (cutSite L 0) (fun _ => cutSite L c y)
    (fun _ _ h => congrArg (fun b : Vertex 1 × Vertex 1 => b.1.2 0) h)
    _ ((pr.grp J).finite_toSet.image _) _ hσ S hstart ⟨z₀, p₀⟩ hp₀
  refine ⟨z, p, hp.1, hp.2, ?_⟩
  unfold secArrival
  refine le_antisymm ((iInf_le _ z).trans (iInf₂_le p hp)) ?_
  exact le_iInf fun z' => le_iInf₂ fun q hq =>
    EReal.coe_le_coe_iff.mpr (NNReal.coe_le_coe.mpr (hmin ⟨z', q⟩ hq))

private theorem arrays_continuation_secondary {L c : ℕ} (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : RSample) (w : ℤ) (hσ : ∀ e, 1 ≤ secondaryField ω e)
    (hprimary : ∃ (z : ℤ) (p : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m z)),
      IsLayeredWalk L c pr.m p ∧
      (kernelCost μ t (primaryField ω) p : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * z) : ℝ) : EReal) =
        continuation μ t L pr (primaryField ω) c w) :
    ∃ (z : ℤ) (p : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m z)),
      IsLayeredWalk L c pr.m p ∧
      (kernelCost μ t (primaryField ω) p : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * z) : ℝ) : EReal) =
        continuation μ t L pr (primaryField ω) c w ∧
      secContinuation μ t L pr ω c w = ((walkCost (secondaryField ω) p : ℝ) : EReal) := by
  let S := {b : Σ z, (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m z) |
    IsLayeredWalk L c pr.m b.2 ∧ (kernelCost μ t (primaryField ω) b.2 : EReal) +
        ((-((pr.q - deriv (slopeCost μ) t) * b.1) : ℝ) : EReal) =
      continuation μ t L pr (primaryField ω) c w}
  obtain ⟨z₀, p₀, hp₀⟩ := hprimary
  obtain ⟨⟨z, p⟩, hp, hmin⟩ := arrays_secondary_minimum (fun _ => cutSite L c w) (cutSite L pr.m)
    (fun _ _ h => congrArg (fun b : Vertex 1 × Vertex 1 => b.2.2 0) h)
    _ (Set.finite_singleton (cutSite L c w)) _ hσ S
    (fun _ _ => Set.mem_singleton _) ⟨z₀, p₀⟩ hp₀
  refine ⟨z, p, hp.1, hp.2, ?_⟩
  unfold secContinuation
  refine le_antisymm ((iInf_le _ z).trans (iInf₂_le p hp)) ?_
  exact le_iInf fun z' => le_iInf₂ fun q hq =>
    EReal.coe_le_coe_iff.mpr (NNReal.coe_le_coe.mpr (hmin ⟨z', q⟩ hq))

/-- (CX-ATTAIN, AUD-P4d P4) **Almost sure attainment of the arrays** (pl:4675, as pl:3462–3464 for
the full walks, G1a X4), given h:layer. For every problem in the tilt window (and so for the
  reference
problem, at `x = 0`), almost surely under the sample law every arrival at a cut `1 ≤ c ≤
  m` and every
continuation at a cut `c ≤ m` is finite and attained, primary and secondary. -/
theorem ae_arraysAttained_of_inputs
    (h_layeredProfile_attain_moments_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      (∀ y : ℤ, ∀ᵐ ω ∂P, ∃ w : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y =
          (layeredTime (k ^ 19) 0 m ω y w : EReal) +
            ((-(respTilt μ k t x * ((w : ℝ) - y)) : ℝ) : EReal) ∧
          layeredTime (k ^ 19) 0 m ω y w ≠ ⊤) ∧
      (∀ y : ℤ, Measurable (layeredProfile (k ^ 19) m (respTilt μ k t x) · y)) ∧
      (∀ y₀ : ℤ, P.map (fun ω (y : ℤ) =>
          (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y + y₀)).toReal) =
        P.map (fun ω (y : ℤ) => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
        Integrable (fun ω => |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r) P ∧
        ∫ ω, |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r ∂P ≤
          C * ((m : ℝ) * (k : ℝ) ^ 19) ^ r)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ArraysAttained μ t (k ^ 19) pr ω := by
  obtain ⟨k₁, h₁⟩ := h_layeredProfile_attain_moments_of_useful F hU P hP μ hμ
  obtain ⟨k₂, h₂⟩ := ae_levelMin_eq_of_inputs h_layeredProfile_attain_moments_of_useful F hU P hP μ
    hμ
  refine ⟨max 2 (max k₁ k₂), fun k hk t ht x hx pr hq hm hgrp => ?_⟩
  have hk₁ : k₁ ≤ k := by omega
  have hk₂ : k₂ ≤ k := by omega
  let L := k ^ 19
  have hL : 1 ≤ L := (show 1 ≤ k by omega).trans (Nat.le_self_pow (by decide) k)
  have hall (c : ℕ) : ∀ᵐ ω ∂P, c < pr.m → ∀ w : ℤ, ∃ z : ℤ,
      layeredProfile L (pr.m - c) pr.q
        (CurvatureVariance.Infra.FPP.translate (vtx ((c : ℤ) * L) 0) ω) w =
        (layeredTime L c pr.m ω w z : EReal) + ((-(pr.q * ((z : ℝ) - w)) : ℝ) : EReal) ∧
      layeredTime L c pr.m ω w z ≠ ⊤ := by
    by_cases hc : c < pr.m
    · have hbase := (h₁ k hk₁ t ht x hx (pr.m - c) (by omega)).1
      rw [← hq] at hbase
      have hT := CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP
        (vtx ((c : ℤ) * L) 0)
      filter_upwards [hT.quasiMeasurePreserving.ae (ae_all_iff.mpr hbase)] with ω hω _ w
      obtain ⟨z, hz, htop⟩ := hω w
      have hshift := arrays_layeredTime_translate_cut hL hc.le ω w z
      exact ⟨z, by rw [hshift, hz], hshift ▸ htop⟩
    · exact ae_of_all _ fun _ hc' => (hc hc').elim
  have hp := (FPPCurvature.measurePreserving_primaryField F hP).quasiMeasurePreserving
  filter_upwards [hp.ae (h₂ k hk₂ t ht x hx pr hq hm hgrp), hp.ae (ae_all_iff.mpr hall),
    ae_finite_isPath_walkCost_le F hU.assumptionW, ae_one_le_secondaryField F] with ω ha hprof hfin
    hσ
  refine ⟨?_, ?_⟩
  · intro J c hc hcm y
    obtain ⟨hbot, htop⟩ := ha.1 J c hc hcm y
    obtain ⟨z, p, hlayered, hprimary, hsecondary⟩ :=
      arrays_arrival_secondary μ t pr J ω y hσ htop (arrays_arrival_primary μ t pr J ω y hfin htop)
    exact ⟨_, z, p, (EReal.coe_toReal htop hbot).symm, hlayered,
      hprimary.trans (EReal.coe_toReal htop hbot).symm, hsecondary⟩
  · intro c hc w
    obtain ⟨hbot, htop⟩ := ha.2.1 c hc w
    obtain ⟨z, p, hlayered, hprimary, hsecondary⟩ := arrays_continuation_secondary μ t pr ω w hσ
      (arrays_continuation_primary hL μ t pr ω hc w hfin (fun hc' => hprof c hc' w))
    exact ⟨_, z, p, (EReal.coe_toReal htop hbot).symm, hlayered,
      hprimary.trans (EReal.coe_toReal htop hbot).symm, hsecondary⟩

end FPPCurvature
