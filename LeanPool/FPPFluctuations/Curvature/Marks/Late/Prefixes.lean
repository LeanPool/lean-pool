/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Late.BadEvent
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Attainment
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Late.DiscardGeometry
import LeanPool.FPPFluctuations.Curvature.Marks.Late.PrefixExchange
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.Monotone
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Combined
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import Mathlib.Data.Set.Finite.Lattice

/-! Attainment of the prefixes used in the discard estimate (pl:4333 and pl:4352). -/

public section

open MeasureTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private theorem late_layered_bypass {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L a b p) :
    IsLayeredWalk L a b p.bypass :=
  ⟨fun d hd => hp.1 d (p.darts_bypass_subset_darts hd),
    hp.2.sublist (p.darts_bypass_sublist_darts.map _)⟩

/-- At fixed endpoints a finite initial group has a minimizing prefix whenever the arrival is finite
and bounded-cost simple walks from each vertex form a finite set. -/
private theorem late_exists_minimizing_prefix (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (c : ℕ) (y : ℤ)
    (hf : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v | q.2.IsPath ∧ walkCost ω q.2 ≤ M}.Finite)
    (hbot : arrival μ t L pr J ω c y ≠ ⊥) (htop : arrival μ t L pr J ω c y ≠ ⊤) :
    ∃ (a : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L c y)),
      a ∈ pr.grp J ∧ IsLayeredWalk L 0 c p ∧
        arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) = arrival μ t L pr J ω c y := by
  classical
  let R := (arrival μ t L pr J ω c y).toReal
  let T := R + 1
  let W := Σ a : ℤ, (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L c y)
  let f (z : W) := pr.price J z.1 + (pr.q - deriv (slopeCost μ) t) * z.1 + kernelCost μ t ω z.2
  have he (z : W) (hz : z.1 ∈ pr.grp J) :
      arrival μ t L pr J ω 0 z.1 + (kernelCost μ t ω z.2 : EReal) = (f z : EReal) := by
    simp only [arrival, ite_eq_left hz, ← EReal.coe_add, f]
  have hnot (z : W) (hz : z.1 ∉ pr.grp J) :
      arrival μ t L pr J ω 0 z.1 + (kernelCost μ t ω z.2 : EReal) = ⊤ := by
    simp only [arrival, ite_eq_right hz, EReal.top_add_coe]
  have hb (z : W) : f ⟨z.1, z.2.bypass⟩ ≤ f z := by
    have hc : (walkCost ω z.2.bypass : ℝ) ≤ (walkCost ω z.2 : ℝ) := by
      exact_mod_cast walkCost_bypass_le ω z.2
    dsimp only [f, kernelCost]
    linarith only [hc]
  let S : Set W := {z | z.1 ∈ pr.grp J ∧ IsLayeredWalk L 0 c z.2 ∧ z.2.IsPath ∧ f z ≤ T}
  have hfin : S.Finite := by
    apply Set.Finite.of_finite_fibers Sigma.fst
    · exact (pr.grp J).finite_toSet.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.1)
    · intro a _ha
      let M := Real.toNNReal (T - (pr.price J a + (pr.q - deriv (slopeCost μ) t) * a) +
        kernelPrice μ t (cutSite L c y - cutSite L 0 a))
      let j : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L c y) →
          Σ v, (latticeGraph 1).Walk (cutSite L 0 a) v := fun p => ⟨cutSite L c y, p⟩
      have hj : Function.Injective j := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
      refine (((hf (cutSite L 0 a) M).preimage hj.injOn).image (Sigma.mk a)).subset ?_
      rintro ⟨b, p⟩ ⟨hp, hba⟩
      change b = a at hba
      subst b
      refine ⟨p, ⟨hp.2.2.1, ?_⟩, rfl⟩
      have hvalue : f ⟨a, p⟩ ≤ T := hp.2.2.2
      apply NNReal.coe_le_coe.mp
      exact (show (walkCost ω p : ℝ) ≤ _ by
        dsimp only [f, kernelCost] at hvalue
        linarith only [hvalue]).trans (Real.le_coe_toNNReal _)
  have hne : S.Nonempty := by
    have h : arrival μ t L pr J ω c y < (T : EReal) := by
      rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
      dsimp [T, R]
      linarith
    rw [arrival_eq_iInf_layeredWalk] at h
    obtain ⟨a, ha⟩ := iInf_lt_iff.mp h
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp ha
    obtain ⟨hl, hv⟩ := iInf_lt_iff.mp hp
    let z : W := ⟨a, p⟩
    have hz : a ∈ pr.grp J := by
      by_contra hn
      exact not_top_lt (hnot z hn ▸ hv)
    have hft : f z ≤ T := EReal.coe_le_coe_iff.mp ((he z hz).symm.trans_le hv.le)
    exact ⟨⟨a, p.bypass⟩, hz, late_layered_bypass hl, p.bypass_isPath, (hb z).trans hft⟩
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image S f hfin hne
  refine ⟨z.1, z.2, hz.1, hz.2.1, ?_⟩
  rw [he z hz.1, arrival_eq_iInf_layeredWalk]
  apply le_antisymm ?_ (iInf_le_of_le z.1 (iInf₂_le_of_le z.2 hz.2.1 (he z hz.1).le))
  refine le_iInf fun a => le_iInf₂ fun p hp => ?_
  let z' : W := ⟨a, p⟩
  by_cases ha : a ∈ pr.grp J
  · rw [show arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) =
      (f z' : EReal) from he z' ha, EReal.coe_le_coe_iff]
    by_cases hT : f z' ≤ T
    · exact (hmin _ ⟨ha, late_layered_bypass hp, p.bypass_isPath, (hb z').trans hT⟩).trans (hb z')
    · exact hz.2.2.2.trans (le_of_not_ge hT)
  · rw [show arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) = ⊤ from hnot z' ha]
    exact le_top

/-- A minimizing prefix to a site with a near-optimal split value can be continued with arbitrary
positive additional slack. -/
private theorem late_exists_suffix_of_near (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (c : ℕ) (hc : c ≤ pr.m) {a y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L c y))
    (hp : IsLayeredWalk L 0 c p)
    (hv : arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) = arrival μ t L pr J ω c y)
    (b ε : ℝ) (hε : 0 < ε)
    (hfin : continuation μ t L pr ω c y ≠ ⊤ ∧ continuation μ t L pr ω c y ≠ ⊥)
    (hnear : arrival μ t L pr J ω c y + continuation μ t L pr ω c y ≤
      levelMin μ t L pr J ω + (b : EReal)) :
    ∃ (w : ℤ) (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m w))
      (hq : IsLayeredWalk L c pr.m q),
      fullValue μ t L pr J ω ⟨a, w, p.append q, IsLayeredWalk.append (Int.natCast_nonneg _) (by
      exact_mod_cast hc) hp hq⟩ ≤
        levelMin μ t L pr J ω + ((b + ε : ℝ) : EReal) := by
  classical
  let H := (continuation μ t L pr ω c y).toReal
  have hH : (H : EReal) = continuation μ t L pr ω c y := EReal.coe_toReal hfin.1 hfin.2
  have hex : continuation μ t L pr ω c y < ((H + ε : ℝ) : EReal) := by
    rw [← hH, EReal.coe_lt_coe_iff]
    exact lt_add_of_pos_right _ hε
  rw [continuation_eq_iInf_layeredWalk μ t L pr ω c hc y] at hex
  obtain ⟨w, hw⟩ := iInf_lt_iff.mp hex
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp hw
  obtain ⟨hq, hqv⟩ := iInf_lt_iff.mp hq
  refine ⟨w, q, hq, ?_⟩
  simp only [fullValue, options_kernelCost_append, EReal.coe_add, add_assoc]
  rw [← add_assoc (arrival μ t L pr J ω 0 a), hv]
  calc
    _ ≤ arrival μ t L pr J ω c y + ((H + ε : ℝ) : EReal) := add_le_add_right hqv.le _
    _ = (arrival μ t L pr J ω c y + continuation μ t L pr ω c y) + (ε : EReal) := by
      rw [EReal.coe_add, ← add_assoc, hH]
    _ ≤ _ := by
      rw [← add_assoc]
      exact add_le_add_left hnear _

/-- A nonzero absolute contribution supplies a lag with a nonzero derivative term. -/
private theorem late_siteXabs_witness (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr : LayerProblem) (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample) (o : Site)
    (h : 0 < siteXabs μ t L d n pr bL ω o) :
    ∃ v ∈ Icc (-bL) bL,
      ContribOK μ t L d n pr bL ω o (levelGap μ t L pr (primaryField ω) + v) ∧
        dStar μ t L d n pr ω o.1 (levelGap μ t L pr (primaryField ω) + v) ≠ 0 := by
  classical
  by_contra! hnone
  have he (v : ℝ) (hv : v ∈ Icc (-bL) bL) : siteR μ t L d n pr bL ω o v = 0 := by
    unfold siteR
    split_ifs with hc
    · exact hnone v hv hc
    · rfl
  have hi : ∫ v in (-bL)..bL, |siteR μ t L d n pr bL ω o v| = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith only [hbL])]
    intro v hv
    change |siteR μ t L d n pr bL ω o v| = 0
    rw [he v hv, abs_zero]
  rw [siteXabs, hi, mul_zero] at h
  exact (lt_irrefl _ h)

theorem late_bad_of_siteLambda_pos (μ : PtNorm 1) (t tq : ℝ) {L d n : ℕ} (hL₂ : 2 ≤ L)
    (pr : LayerProblem) (htq : deriv (slopeCost μ) tq = pr.q)
    (hd : Disjoint (pr.grp .A) (pr.grp .B)) (ω : RSample) (o : Site)
    (hi : o.1 < pr.m) (htime : (pr.m * L : ℝ) / 3 < (o.1 : ℝ) * L)
    (bL s : ℝ) (hbL : 0 < bL) (htol : |levelGap μ t L pr (primaryField ω)| + (bL + bL) ≤ s)
    (hu : ∀ J : Cls, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W)
    (hfin : ∀ J : Cls, levelMin μ t L pr J (primaryField ω) ≠ ⊥ ∧
      levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    (hf : ∀ (u : Vertex 1) (M : ℝ≥0),
      {q : Σ v, (latticeGraph 1).Walk u v | q.2.IsPath ∧ walkCost (primaryField ω) q.2 ≤ M}.Finite)
    (ha : ∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
      arrival μ t L pr J (primaryField ω) i y ≠ ⊥ ∧ arrival μ t L pr J (primaryField ω) i y ≠ ⊤)
    (hH : ∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
      continuation μ t L pr (primaryField ω) i y ≠ ⊥ ∧ continuation μ t L pr (primaryField ω) i y ≠
      ⊤)
    (hsep : ∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y')
    (hpos : 0 < siteLambda μ t L d n pr bL ω o) :
    primaryField ω ∈ lateBad μ tq L pr s := by
  classical
  have hL : 1 ≤ L := by omega
  let config := primaryField ω
  have hfin' (J : Cls) : ∃ a : ℝ, levelMin μ t L pr J config = (a : EReal) :=
    ⟨_, (EReal.coe_toReal (hfin J).2 (hfin J).1).symm⟩
  have hnear (J : Cls) (W : FullWalk L pr.m) (hy : W.y₀ ∈ pr.grp J)
      (hv : fullValue μ t L pr J config W ≤ levelMin μ t L pr J config + ((bL + bL : ℝ) : EReal)) :
      pricedCost μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) config W.walk ≤
        layeredValue μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) config + (s : EReal) :=
    (late_le_combinedValue_add μ t tq L pr htq hd J config W hy hfin' _ hv).trans
      (add_le_add_right (EReal.coe_le_coe_iff.mpr htol) _)
  by_cases hx : 0 < siteXabs μ t L d n pr bL ω o
  · obtain ⟨v, _, hOk, _⟩ := late_siteXabs_witness μ t L d n pr bL hbL.le ω o hx
    obtain ⟨y, _, hy, _, _, hna, hnb⟩ := hOk.1
    let b := levelGap μ t L pr config + v
    have hi₀ : o.1 ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero, zero_mul] at htime
      exact (not_lt_of_ge (by positivity)) htime
    have hi₁ : 1 ≤ o.1 := by omega
    have hh := labelOne_iff_le_cutoff μ t L hL₂ pr hsep config o.1 hi₁
      (fun J y => ha J o.1 hi₁ hi.le y) b
    have hz : arrival μ t L pr .A config o.1 y <
        arrival μ t L pr .B config o.1 y + (b : EReal) := by
      have hh' := (hh y).mpr (by rw [hy])
      exact (hh'.resolve_left (fun h => hi₀ h.1)).2
    have hz' : arrival μ t L pr .B config o.1 (y + 1) + (b : EReal) ≤
        arrival μ t L pr .A config o.1 (y + 1) := by
      apply le_of_not_gt
      intro h
      have hh' := (hh (y + 1)).mp (.inr ⟨hi₀, h⟩)
      rw [hy, EReal.coe_le_coe_iff] at hh'
      exact (not_le_of_gt (show y < y + 1 by omega)) (by exact_mod_cast hh')
    obtain ⟨a, pA, ha', hpA, hvA⟩ :=
      late_exists_minimizing_prefix μ t L pr .A config o.1 y hf
        (ha .A o.1 hi₁ hi.le y).1 (ha .A o.1 hi₁ hi.le y).2
    obtain ⟨aB, pB, hb', hpB, hvB⟩ :=
      late_exists_minimizing_prefix μ t L pr .B config o.1 (y + 1) hf
        (ha .B o.1 hi₁ hi.le (y + 1)).1 (ha .B o.1 hi₁ hi.le (y + 1)).2
    obtain ⟨a', qA, hqA, hQA⟩ := late_exists_suffix_of_near μ t L pr .A config o.1 hi.le pA hpA hvA
      bL bL hbL ⟨(hH _ hi.le _).2, (hH _ hi.le _).1⟩ hna
    obtain ⟨b', qB, hqB, hQB⟩ := late_exists_suffix_of_near μ t L pr .B config o.1 hi.le pB hpB hvB
      bL bL hbL ⟨(hH _ hi.le _).2, (hH _ hi.le _).1⟩ hnb
    let A : FullWalk L pr.m := ⟨a, a', pA.append qA, hpA.append (Int.natCast_nonneg _) (by omega)
    hqA⟩
    let B : FullWalk L pr.m := ⟨aB, b', pB.append qB, hpB.append (Int.natCast_nonneg _) (by omega)
    hqB⟩
    exact late_bad_of_disjoint_prefixes μ tq pr hL o.1 htime config A B pA pB qA qB rfl rfl hqA hqB
      (Set.disjoint_left.mpr fun e heA heB =>
        late_prefixes_edge_disjoint μ t L o.1 pr config b (fun J y => ha J o.1 hi₁ hi.le y)
          hz hz' pA pB hpA hpB hvA hvB e.val heA heB)
      s (hnear .A A ha' hQA) (hnear .B B hb' hQB)
  · have hy : siteY μ t L d pr ω o ≠ 0 := by
      intro hz
      exact hx (by simpa only [siteLambda, hz, add_zero] using hpos)
    unfold siteY at hy
    split at hy
    · rename_i h
      obtain ⟨A, B, hA, hB, hcuts, _, _⟩ := h
      have ha' := late_isLexOptimal_start μ t pr .A ω A hA (hfin .A).2
      have hb' := late_isLexOptimal_start μ t pr .B ω B hB (hfin .B).2
      obtain ⟨pA, qA, hpqA, hpA, hqA⟩ :=
        exists_append_walkCutHeight hL (Int.natCast_nonneg o.1) (by omega) A.walk A.layered
      obtain ⟨pB, qB, hpqB, _, hqB⟩ :=
        exists_append_walkCutHeight hL (Int.natCast_nonneg o.1) (by omega) B.walk B.layered
      have hv (J : Cls) (W : FullWalk L pr.m) (hW : IsLexOptimal μ t L pr J ω W) :
          fullValue μ t L pr J config W ≤ levelMin μ t L pr J config + ((bL + bL : ℝ) : EReal) :=
        hW.1.le.trans (le_add_of_nonneg_right (by
          rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
          positivity))
      exact late_bad_of_disjoint_prefixes μ tq pr hL o.1 htime config A B pA pB qA qB
        hpqA hpqB hqA hqB
        (late_lex_disjoint_prefixes μ t pr ω hL A B hA hB ha' hb' (hu .A) o.1 hcuts pA pB qA qB hpA
        hpqA hpqB)
        s (hnear .A A ha' (hv .A A hA)) (hnear .B B hb' (hv .B B hB))
    · contradiction

end FPPCurvature
