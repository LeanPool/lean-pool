/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.PowSave.Cost
import LeanPool.FPPFluctuations.Lattice.PowSave.Fresh
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Copy
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Finite fresh-edge event and replacement of a segment of the transferred route. -/

public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

private theorem powSave_translated_edge {n m : ℕ} {I J : Finset ℤ} {g₁ g₂ : ℤ → ℝ}
    {lag : ℝ} {ω : Config 1} {copy : Edge 1 → Option (Edge 1)}
    (hc : PowCopyTrace n m I J g₁ g₂ lag ω copy) {e : Edge 1}
    (hd : ∀ x ∈ (shiftDest (-(m : ℤ)) true e).val, PowStrictFirst n I J g₁ g₂ lag ω x)
    (ξ : Config 1) :
    let d := shiftDest (-(m : ℤ)) true e
    (copy d = none ∧ powFill copy ω ξ d = ξ d) ∨ powFill copy ω ξ d = ω e := by
  dsimp only
  let d := shiftDest (-(m : ℤ)) true e
  let label := edgeLabel 0 n ω (I.image (vtx 0)) (fun x => g₁ (x.2 0))
    (J.image (vtx 0)) (fun x => g₂ (x.2 0) + lag)
  have hdLabel : label d = true := powTransfer_label_eq true fun x hx => by
    rw [(powTransfer_offer_eq n I J g₁ g₂ g₁ lag ω x).1,
      (powTransfer_offer_eq n I J g₁ g₂ g₁ lag ω x).2]
    change famArrival n ω I g₁ x < famArrival n ω J (fun k => g₂ k + lag) x
    rw [powPatch_famArrival_add_lag]
    exact hd x hx
  have hinj : Function.Injective (shiftDest (-(m : ℤ)) true) :=
    (latticeShift (vtx 0 (-(m : ℤ)))).mapEdgeSet.injective
  obtain ⟨rank, _, htrace⟩ := hc
  have only (e' : Edge 1) (h : d = shiftDest (-(m : ℤ)) (label e') e') : e' = e := by
    cases hlabel : label e' with
    | false =>
      have heq : d = e' := h.trans (by simp only [hlabel, shiftDest, Bool.false_eq_true, ite_false])
      rw [← heq, hdLabel] at hlabel
      contradiction
    | true =>
      rw [hlabel] at h
      exact (hinj h).symm
  change (copy d = none ∧ powFill copy ω ξ d = ξ d) ∨ powFill copy ω ξ d = ω e
  cases hcopy : copy d with
  | none => exact Or.inl ⟨rfl, by rw [powFill, hcopy]; rfl⟩
  | some e' =>
    have heq := only e' ((htrace e' d).mp hcopy).1.2
    exact Or.inr (by rw [powFill, hcopy, heq]; rfl)

private theorem powSave_walkCost_le {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (ω ρ : Config 1) (b : ℝ)
    (h : ∀ d ∈ p.darts, (ρ ⟨d.edge, d.edge_mem⟩ : ℝ) ≤ (ω ⟨d.edge, d.edge_mem⟩ : ℝ) + b) :
    (walkCost ρ p : ℝ) ≤ (walkCost ω p : ℝ) + b * p.length := by
  rw [coe_walkCost_eq_sum, coe_walkCost_eq_sum]
  have hs : (∑ i : Fin p.darts.length, (ρ (dartEdge p i) : ℝ)) ≤
      ∑ i : Fin p.darts.length, ((ω (dartEdge p i) : ℝ) + b) :=
    Finset.sum_le_sum fun i _ => h p.darts[i.val] (List.getElem_mem i.isLt)
  simpa only [ Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Walk.length_darts, mul_comm b] using hs

/-- The extra cost of a walk is bounded by the cost in the nonnegative difference field. -/
private theorem powSave_walk_diff_le {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (ω ρ : Config 1) :
    walkCost ρ p ≤ walkCost ω p + walkCost (fun e => ρ e - ω e) p := by
  induction p with
  | nil => change (0 : ℝ≥0) ≤ 0 + 0; simp only [add_zero, le_rfl]
  | cons h p ih =>
    simp only [walkCost_cons]
    rw [add_add_add_comm]
    exact add_le_add (le_add_tsub) ih

private theorem powSave_diff_le_expense {m : ℕ} {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (ω ρ : Config 1) :
    (walkCost (fun e => translate (vtx 0 (-(m : ℤ))) ρ e - ω e) p : ℝ≥0∞) =
      ∑ j ∈ Finset.range p.length, powEdgeExcess true m ω ρ (p.getVert j) (p.getVert (j + 1)) := by
  let ρ' := translate (vtx 0 (-(m : ℤ))) ρ
  apply ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top ?_ |>.mp
  · rw [ENNReal.coe_toReal, coe_walkCost_eq_sum]
    have hterm (i : Fin p.darts.length) :
        powEdgeExcess true m ω ρ (p.getVert i) (p.getVert (i + 1)) =
          (((ρ' (dartEdge p i) - ω (dartEdge p i)) : ℝ≥0) : ℝ≥0∞) := by
      have he : (dartEdge p i).val = Sym2.mk (p.getVert i) (p.getVert (i + 1)) := by
        change p.darts[i.val].edge = _
        rw [Walk.darts_getElem_eq_getVert]
        rfl
      rw [powTransfer_edgeExcess_eq true m ω ρ he]
      change ENNReal.ofReal ((ρ' (dartEdge p i) : ℝ) - ω (dartEdge p i)) = _
      rcases le_total (ω (dartEdge p i)) (ρ' (dartEdge p i)) with h | h
      · rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub h]
      · rw [tsub_eq_zero_of_le h, ENNReal.coe_zero, ENNReal.ofReal_eq_zero.mpr
          (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h))]
    have hsum : (∑ j ∈ Finset.range p.length, powEdgeExcess true m ω ρ (p.getVert j) (p.getVert (j
      + 1))) =
        ∑ i : Fin p.darts.length, powEdgeExcess true m ω ρ (p.getVert i) (p.getVert (i + 1)) := by
      rw [Finset.sum_fin_eq_sum_range, Walk.length_darts]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dite_eq_left (Finset.mem_range.mp hj)]
    rw [hsum]
    simp_rw [hterm, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_toReal, NNReal.coe_sum]
    rfl
  · apply ENNReal.sum_ne_top.mpr
    intro j hj
    have hj' := Finset.mem_range.mp hj
    let e : Edge 1 := ⟨Sym2.mk (p.getVert j) (p.getVert (j + 1)), p.adj_getVert_succ hj'⟩
    rw [powTransfer_edgeExcess_eq true m ω ρ (e := e) rfl]
    exact ENNReal.ofReal_ne_top

/-- The saving from replacing a segment is added to the transfer charge of the original walk. -/
theorem powSave_replacement_le {n m k l : ℕ} {i y : ℤ}
    {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} (lag : ℝ) (ω ρ : Config 1)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) (hp : IsStripWalk 0 n p)
    (hi : i ∈ I) (hkl : k ≤ l) (r : (latticeGraph 1).Walk (p.getVert k) (p.getVert l))
    (hr : IsStripWalk 0 n r)
    (hs : (walkCost (translate (vtx 0 (-(m : ℤ))) ρ) r : ℝ) + 5 ≤
      (passageTime ω (p.getVert k) (p.getVert l) : ℝ))
    (hnear : ((g₁ i + (walkCost ω p : ℝ) + f y : ℝ) : EReal) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3)
    {L : ℝ≥0∞} (hL : (∑ j ∈ Finset.range p.length, powEdgeExcess true m ω ρ
      (p.getVert j) (p.getVert (j + 1))) ≤ L) :
    powShiftedTwoMin n m ρ I J g₁ g₂ f lag + 2 ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + (L : EReal) := by
  classical
  let U := (powCompetition n I J g₁ g₂ f).U ω lag
  let a := vtx 0 (-(m : ℤ))
  let ρ' := translate a ρ
  let δ : Config 1 := fun e => ρ' e - ω e
  let pre := p.take k
  let tail := p.drop k
  let mid := tail.take (l - k)
  let post := tail.drop (l - k)
  have he : tail.getVert (l - k) = p.getVert l := by rw [Walk.drop_getVert, Nat.add_sub_of_le hkl]
  let r' := r.copy rfl he.symm
  let q := pre.append (r'.append post)
  have hpre : IsStripWalk 0 n pre := by
    intro d hd
    apply hp d
    rw [← p.append_take_drop_eq k, Walk.darts_append]
    exact List.mem_append_left _ hd
  have htail : IsStripWalk 0 n tail := by
    intro d hd
    apply hp d
    rw [← p.append_take_drop_eq k, Walk.darts_append]
    exact List.mem_append_right _ hd
  have hpost : IsStripWalk 0 n post := by
    intro d hd
    exact htail d (by rw [← tail.append_take_drop_eq (l - k), Walk.darts_append]; exact
      List.mem_append_right _ hd)
  have hr' : IsStripWalk 0 n r' := fun d hd => hr d (by simpa only [r', Walk.darts_copy] using hd)
  have hq : IsStripWalk 0 n q := hpre.append (hr'.append hpost)
  have hmid : (passageTime ω (p.getVert k) (p.getVert l) : ℝ) ≤ (walkCost ω mid : ℝ) := by
    rw [← he]
    exact NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω mid)
  have hpc (π : Config 1) : (walkCost π p : ℝ) =
      (walkCost π pre : ℝ) + ((walkCost π mid : ℝ) + (walkCost π post : ℝ)) := by
    rw [← NNReal.coe_add, ← NNReal.coe_add, ← walkCost_append, tail.append_take_drop_eq,
      ← walkCost_append, p.append_take_drop_eq]
  have hr'cost : walkCost ρ' r' = walkCost ρ' r := CurvatureVariance.Infra.Geodesics.walkCost_copy
    _ _ _ _
  have hcomp : (walkCost ρ' q : ℝ) + 5 ≤ (walkCost ω p : ℝ) + (walkCost δ p : ℝ) := by
    dsimp only [q]
    rw [walkCost_append, walkCost_append, NNReal.coe_add, NNReal.coe_add, hr'cost, hpc ω, hpc δ]
    have h₁ := NNReal.coe_le_coe.mpr (powSave_walk_diff_le pre ω ρ')
    have h₂ := NNReal.coe_le_coe.mpr (powSave_walk_diff_le post ω ρ')
    rw [NNReal.coe_add] at h₁ h₂
    change _ ≤ (walkCost ω pre : ℝ) + walkCost δ pre at h₁
    change _ ≤ (walkCost ω post : ℝ) + walkCost δ post at h₂
    linarith only [h₁, h₂, hs, hmid, NNReal.coe_nonneg (walkCost δ mid)]
  have hV := powSave_shifted_min_le_route (m := m) (J := J) (g₁ := g₁) (g₂ := g₂) (f := f)
    ρ lag true q hi hq
  have hD : ((walkCost δ p : ℝ≥0∞) : EReal) ≤ (L : EReal) := by
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    rwa [powSave_diff_le_expense (m := m) p ω ρ]
  calc
    _ ≤ ((g₁ i + (walkCost ρ' q : ℝ) + f y : ℝ) : EReal) + 2 := add_le_add_left hV _
    _ ≤ ((g₁ i + (walkCost ω p : ℝ) + f y : ℝ) : EReal) + ((walkCost δ p : ℝ) : EReal) + ((-3 : ℝ)
      : EReal) := by
      rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by linarith only [hcomp])
    _ ≤ (U + 3) + ((walkCost δ p : ℝ) : EReal) + ((-3 : ℝ) : EReal) :=
      add_le_add_left (add_le_add_left hnear _) _
    _ = U + ((walkCost δ p : ℝ≥0∞) : EReal) := by
      rw [← EReal.coe_nnreal_eq_coe_real]
      have hsum : ((-3 : ℝ) : EReal) + (3 : EReal) = 0 := by
        rw [show (3 : EReal) = ((3 : ℝ) : EReal) from rfl, ← EReal.coe_add]
        norm_num
      ac_nf
      rw [hsum, add_zero]
    _ ≤ _ := add_le_add_right hD _

/-- A fixed finite detour succeeds with probability bounded below by the single-edge probability
raised to the total length. Only destinations without a donor are tested. -/
theorem powSave_fresh_detour_probability (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    {n m N : ℕ} {I J : Finset ℤ} {g₁ g₂ : ℤ → ℝ} {lag : ℝ} {ω : Config 1}
    {copy : Edge 1 → Option (Edge 1)} (hc : PowCopyTrace n m I J g₁ g₂ lag ω copy)
    {u x y v : Vertex 1} (p₁ : (latticeGraph 1).Walk u x)
    (p₂ : (latticeGraph 1).Walk x y) (p₃ : (latticeGraph 1).Walk y v)
    (hlen : p₁.length + p₂.length + p₃.length ≤ N)
    (hmid : ∀ w ∈ p₂.support, PowStrictSecond n I J g₁ g₂ lag ω w)
    (hshift : ∀ w ∈ (p₁.append (p₂.append p₃)).support,
      PowStrictFirst n I J g₁ g₂ lag ω (w + vtx 0 (-(m : ℤ))))
    (b : ℝ≥0) (e : ℝ) (he : 0 ≤ e) (hw : ∀ d : Edge 1, (b : ℝ) ≤ ω d + e) :
    F (Iic b) ^ N ≤ P {ξ : Config 1 |
      (walkCost (translate (vtx 0 (-(m : ℤ))) (powFill copy ω ξ)) (p₁.append (p₂.append p₃)) : ℝ) ≤
        ((walkCost ω p₁ : ℝ) + walkCost ω p₃) + e * (p₁.length + p₃.length) + (b : ℝ) * p₂.length}
        := by
  classical
  let r := p₁.append (p₂.append p₃)
  let dest (d : (latticeGraph 1).Dart) : Edge 1 := shiftDest (-(m : ℤ)) true ⟨d.edge, d.edge_mem⟩
  let D := (r.darts.toFinset.image dest).filter (fun d => copy d = none)
  have hcard : D.card ≤ N := by
    refine ((Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (List.toFinset_card_le
    _))).trans ?_
    simpa only [r, Walk.length_darts, Walk.length_append, Nat.add_assoc] using hlen
  calc
    _ ≤ F (Iic b) ^ D.card := pow_le_pow_right_of_le_one (prob_le_one : F (Iic b) ≤ 1) hcard
    _ = P {ξ : Config 1 | ∀ d ∈ D, ξ d ≤ b} := (powSave_measure_fresh_bound F P hP D b).symm
    _ ≤ _ := by
      apply measure_mono
      intro ξ hξ
      let ρ := translate (vtx 0 (-(m : ℤ))) (powFill copy ω ξ)
      have shifted (d : (latticeGraph 1).Dart) (hd : d ∈ r.darts) :
          ∀ w ∈ (dest d).val, PowStrictFirst n I J g₁ g₂ lag ω w := by
        intro w hw'
        have he := powTransfer_shiftDest_pair (-(m : ℤ)) true
          (e := ⟨d.edge, d.edge_mem⟩) (u := d.fst) (v := d.snd) rfl
        change w ∈ (shiftDest (-(m : ℤ)) true ⟨d.edge, d.edge_mem⟩).val at hw'
        rw [he] at hw'
        simp only [ite_true] at hw'
        rcases Sym2.mem_iff.mp hw' with rfl | rfl
        · exact hshift _ (r.dart_fst_mem_support_of_mem_darts hd)
        · exact hshift _ (r.dart_snd_mem_support_of_mem_darts hd)
      have cheap (d : (latticeGraph 1).Dart) (hd : d ∈ r.darts) (hf : copy (dest d) = none) :
          (ρ ⟨d.edge, d.edge_mem⟩ : ℝ) ≤ b := by
        have hm : dest d ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem dest
        (List.mem_toFinset.mpr hd), hf⟩
        have hp : (ξ (dest d) : ℝ) ≤ b := NNReal.coe_le_coe.mpr (hξ _ hm)
        change (powFill copy ω ξ (dest d) : ℝ) ≤ b
        rwa [powFill, hf, Option.elim_none]
      have hends (d : (latticeGraph 1).Dart) (hd : d ∈ r.darts) :
          (ρ ⟨d.edge, d.edge_mem⟩ : ℝ) ≤ (ω ⟨d.edge, d.edge_mem⟩ : ℝ) + e := by
        obtain hnew | hsame := powSave_translated_edge hc (shifted d hd) ξ
        · exact (cheap d hd hnew.1).trans (hw _)
        · change (powFill copy ω ξ (dest d) : ℝ) ≤ _
          rw [show powFill copy ω ξ (dest d) = ω ⟨d.edge, d.edge_mem⟩ from hsame]
          exact le_add_of_nonneg_right he
      have h₁ := powSave_walkCost_le p₁ ω ρ e fun d hd => hends d (by
        rw [show r = p₁.append (p₂.append p₃) from rfl, Walk.darts_append]
        exact List.mem_append_left _ hd)
      have h₃ := powSave_walkCost_le p₃ ω ρ e fun d hd => hends d (by
        rw [show r = p₁.append (p₂.append p₃) from rfl, Walk.darts_append, Walk.darts_append]
        exact List.mem_append_right _ (List.mem_append_right _ hd))
      have h₂ := powSave_walkCost_le p₂ (fun _ => 0) ρ b fun d hd => by
        have hrd : d ∈ r.darts := by
          rw [show r = p₁.append (p₂.append p₃) from rfl, Walk.darts_append, Walk.darts_append]
          exact List.mem_append_right _ (List.mem_append_left _ hd)
        have hsecond : ∀ w ∈ (⟨d.edge,
            d.edge_mem⟩ : Edge 1).val, PowStrictSecond n I J g₁ g₂ lag ω w
        := by
          intro w hw'
          rcases Sym2.mem_iff.mp hw' with rfl | rfl
          · exact hmid _ (p₂.dart_fst_mem_support_of_mem_darts hd)
          · exact hmid _ (p₂.dart_snd_mem_support_of_mem_darts hd)
        simpa only [NNReal.coe_zero, zero_add] using cheap d hrd (powSave_fresh_shiftDest hc hsecond
        (shifted d hrd))
      have hzero : (walkCost (fun _ => 0) p₂ : ℝ) = 0 := by
        rw [coe_walkCost_eq_sum]
        simp only [NNReal.coe_zero, Finset.sum_const_zero]
      change (walkCost ρ r : ℝ) ≤ _
      rw [show r = p₁.append (p₂.append p₃) from rfl, walkCost_append, walkCost_append,
      NNReal.coe_add, NNReal.coe_add]
      rw [hzero, zero_add] at h₂
      linarith only [h₁, h₂, h₃]

end FPPLattice
