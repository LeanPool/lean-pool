/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPFluctuations.Curvature.Exchange.Attain.Finw09
import LeanPool.FPPFluctuations.Curvature.Exchange.Local.Interval
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Invariance
import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Transport
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii

/-! The abundance of exchange opportunities on the typical set (pl:5038, 5048–5051). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

-- The empty subset and the radius singleton give the tests in each assignment.
private theorem typB_shellTests_of_innerTest (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D h : ℝ) (o ō : Site) {r : ℕ} (hr : r ∈ markRadii h₀ k)
    {z : PairSample} (hz : z ∈ innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r)
    (e f : Bool) :
    ShellTestOn μ t (k ^ 19) (respShift μ k t) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
      c₁ uStar ε Cε lam Z r (InHole (k ^ 19) h r) (pairSite o ō e)
      (assignment (swapRegion μ t k D o r) (siteShift (k ^ 19) (respShift μ k t) o ō) e f z) := by
  let a := siteShift (k ^ 19) (respShift μ k t) o ō
  let S := swapRegion μ t k D o
  let y := if e = f then z else regionSwap (S r) a z
  have ha : assignment (S r) a e f z = sampleOf e y := by rfl
  have hy : y ∈ innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r := by
    by_cases hef : e = f
    · simpa only [y, ite_eq_left hef] using hz
    · simpa only [y, ite_eq_right hef] using
        (regionSwap_mem_innerTest_iff μ t k h₀ c₁ uStar ε Cε lam Z D h o ō hr le_rfl z).mpr hz
  have hstat (I : ℤ × ℤ) (hI : I ∈ centerShells k) (hHole : InHole (k ^ 19) h r I) :
      shellStat μ t k c₁ uStar ε Cε o ō I e y ≤
        ENNReal.ofReal (Z * chiRatio (((I.2 - I.1 : ℤ) : ℝ) * (k ^ 19 : ℕ)) r ^ lam) :=
    arrangementTest_subset _ _ _ _ _ _ (hy I hI hHole) e
  rw [ha]
  refine ⟨fun I hI hHole => (le_sup_left : _ ≤ shellStat μ t k c₁ uStar ε Cε o ō I e y).trans
    (hstat I hI hHole), ?_⟩
  intro hHole κ hκ
  have hcentral : (0, 1) ∈ centerShells k := by simp [centerShells, shellIntervals]
  have hs := hstat (0, 1) hcentral hHole
  have hm := (le_iSup_of_le κ (le_iSup_of_le ⟨rfl, hκ⟩ le_rfl)).trans
    (le_sup_right.trans hs)
  simpa only [add_zero, sub_zero, Int.cast_one, one_mul] using hm

private theorem typB_arrays_match_common {W : Set ℤ} {a f g : ℤ → EReal}
    (hf : ArraysMatchOn W a f) (hg : ArraysMatchOn W a g) : ArraysMatchOn W f g := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨d - c, fun y hy => ?_⟩
  rw [hc y hy, hd y hy, add_assoc, ← EReal.coe_add]
  congr 2
  ring

private theorem typB_four_drops {a b c d A B Q : ℝ}
    (ha : |a - A| ≤ Q) (hb : |b - B| ≤ Q)
    (hc : |c - A| ≤ Q) (hd : |d - B| ≤ Q) :
    |(a - b) - (c - d)| ≤ 4 * Q := by
  rw [abs_le] at ha hb hc hd ⊢
  exact ⟨by linarith only [ha.1, hb.2, hc.2, hd.1], by linarith only [ha.2, hb.1, hc.1, hd.2]⟩

private theorem typB_success_of_match (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ)
    (pr : LayerProblem) (D h b Sstar : ℝ) (r : ℕ) (o ō : Site) {z y : PairSample}
    (hm : MatchConclusion μ t k h₀ B₀ pr D h b Sstar r o ō z y) :
    y ∈ successTest μ t k h₀ B₀ pr D h b o ō r := by
  refine ⟨fun e f => (hm e f).1, ?_, ?_, ?_⟩
  · intro f J
    have hf := (hm false f).2.2.1 J
    have ht := (hm true f).2.2.1 J
    exact ⟨typB_arrays_match_common hf.1 ht.1, typB_arrays_match_common hf.2 ht.2⟩
  · intro f
    have hf := (hm false f).2.2.2
    have ht := (hm true f).2.2.2
    exact ⟨typB_arrays_match_common hf.1 ht.1, typB_arrays_match_common hf.2 ht.2⟩
  · intro e
    exact typB_four_drops ((hm e false).2.1 .A) ((hm e false).2.1 .B)
      ((hm e true).2.1 .A) ((hm e true).2.1 .B)

private theorem typB_kept_of_match (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ)
    (pr : LayerProblem) (D h b Sstar : ℝ) (r : ℕ) (o ō : Site) {z y : PairSample}
    (hm : MatchConclusion μ t k h₀ B₀ pr D h b Sstar r o ō z y) :
    ArraysKept μ t k h₀ pr h b o ō r z y := by
  intro e J
  have he := (hm e e).2.2
  simp only [assignment_self] at he
  exact ⟨(he.1 J).1, (he.1 J).2, he.2.1, he.2.2⟩

-- The locality region also contains vertical edges on joining columns, so use closed bounds.
private theorem typB_midpoint_bounds (L : ℕ) (hL : 0 < L) (e : Edge 1) :
    (layerOf L e : ℝ) * L ≤ (edgeMidpoint e).1 ∧
      (edgeMidpoint e).1 ≤ ((layerOf L e : ℝ) + 1) * L := by
  obtain ⟨edge, he⟩ := e
  induction edge using Sym2.ind with
  | mk u v =>
    have hadj : (latticeGraph 1).Adj u v := he
    have hc : u.1 ≤ min u.1 v.1 + 1 ∧ v.1 ≤ min u.1 v.1 + 1 := by
      rcases CurvatureVariance.Infra.FPP.latticeGraph_adj.mp hadj with rfl | rfl | ⟨_,
        rfl | rfl⟩ <;>
        simp only [Prod.fst_add, Prod.fst_sub, add_zero, sub_zero] <;> omega
    let i := min u.1 v.1 / (L : ℤ)
    have hpos : (0 : ℤ) < L := by exact_mod_cast hL
    have hd : i * L ≤ min u.1 v.1 ∧ min u.1 v.1 < (i + 1) * L := by
      rw [add_mul, one_mul]
      exact (Int.ediv_eq_iff_of_pos hpos).mp (show min u.1 v.1 / (L : ℤ) = i from rfl)
    have hlo : i * L + i * L ≤ u.1 + v.1 := by omega
    have hhi : u.1 + v.1 ≤ (i + 1) * L + (i + 1) * L := by omega
    have hlo' : ((i * L + i * L : ℤ) : ℝ) ≤ ((u.1 + v.1 : ℤ) : ℝ) := by exact_mod_cast hlo
    have hhi' : ((u.1 + v.1 : ℤ) : ℝ) ≤ (((i + 1) * L + (i + 1) * L : ℤ) : ℝ) := by
      exact_mod_cast hhi
    change (i : ℝ) * L ≤ ((u.1 + v.1 : ℤ) : ℝ) / 2 ∧
      ((u.1 + v.1 : ℤ) : ℝ) / 2 ≤ ((i : ℝ) + 1) * L
    push_cast at hlo' hhi' ⊢
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩

private theorem typB_hole_layer_disjoint {L d : ℕ} (hL : 0 < L) {t r W D h : ℝ}
    (hr : 0 < r) (hh : h < 1 / 2) {o : Site} {I : ℤ × ℤ} (hI : InHole L h r I)
    {c : RCoord} (hc : c ∈ changeRegion t r W D (siteVertex L d o))
    (hBand : (o.1 : ℤ) + I.1 ≤ layerOf L c.2 ∧ layerOf L c.2 < (o.1 : ℤ) + I.2) : False := by
  let x := (edgeMidpoint c.2).1 - ((siteVertex L d o).1 : ℝ)
  have hlo : (o.1 : ℝ) + (I.1 : ℝ) ≤ (layerOf L c.2 : ℝ) := by exact_mod_cast hBand.1
  have hhi : (layerOf L c.2 : ℝ) + 1 ≤ (o.1 : ℝ) + (I.2 : ℝ) := by
    exact_mod_cast (show layerOf L c.2 + 1 ≤ (o.1 : ℤ) + I.2 by omega)
  have hxlo : (I.1 : ℝ) * L ≤ x := by
    dsimp only [x, siteVertex, cutSite, vtx]
    push_cast
    linarith only [(typB_midpoint_bounds L hL c.2).1,
      mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg L)]
  have hxhi : x ≤ (I.2 : ℝ) * L := by
    dsimp only [x, siteVertex, cutSite, vtx]
    push_cast
    linarith only [(typB_midpoint_bounds L hL c.2).2,
      mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg L)]
  have habs : |x| ≤ h * r := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hxlo, hI.1, mul_le_mul_of_nonneg_right (neg_le_abs (I.1 : ℝ)) (Nat.cast_nonneg
      L)]
    · exact hxhi.trans ((mul_le_mul_of_nonneg_right (le_abs_self (I.2 : ℝ)) (Nat.cast_nonneg
      L)).trans hI.2)
  have hchange : r / 2 ≤ |x| := by
    simp only [changeRegion, mem_union, primarySlab, mem_ofPred_eq] at hc
    rcases hc with ((⟨_, hlo, hhi, _⟩ | ⟨_, hlo, hhi, _⟩) | ⟨_, hlo, hhi, _⟩) | ⟨_, hlo, hhi, _⟩
    all_goals
      change _ ≤ x at hlo
      change x ≤ _ at hhi
      rw [le_abs]
      first | exact Or.inl (by linarith only [hlo, hr]) | exact Or.inr (by linarith only [hhi, hr])
  linarith only [hchange, habs, mul_lt_mul_of_pos_right hh hr]

private theorem typB_innerTest_change (F : Measure ℝ≥0)
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k) (h₀ c₁ uStar ε Cε lam Z D h : ℝ)
    (hh : h < 1 / 2) (o ō : Site) (r : ℕ) (hr : 0 < r) {CT : ℝ≥0∞}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (q : PairSample × Fresh)
    (hz : q.1 ∈ innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r) :
    T.toFun q ∈ innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r := by
  intro I hI hHole
  have hDisjoint {c : RCoord} (hc : c ∈ changeRegion t r (scaleW μ r t) D
      (siteVertex (k ^ 19) (respShift μ k t) o))
      (hb : (o.1 : ℤ) + I.1 ≤ layerOf (k ^ 19) c.2 ∧
        layerOf (k ^ 19) c.2 < (o.1 : ℤ) + I.2) : False :=
    typB_hole_layer_disjoint (pow_pos hk _) (by exact_mod_cast hr) hh hHole hc hb
  refine (isDeterminedOutside_intervalTest μ t k hk h₀ c₁ uStar ε Cε lam Z D o ō I r
    (T.toFun q) q.1 ?_).mpr (hz I hI hHole)
  intro c hc
  apply T.apply_of_notMem
  intro ht
  rcases not_not.mp hc with ⟨hf, hb⟩ | ⟨hf, hb⟩
  · rcases ht with ⟨_, ht⟩ | ⟨ht, _⟩
    · exact hDisjoint ht hb
    · exact Bool.false_ne_true (hf.symm.trans ht)
  · rcases ht with ⟨ht, _⟩ | ⟨_, ht⟩
    · exact Bool.false_ne_true (ht.symm.trans hf)
    · exact hDisjoint ht hb

private theorem typB_fresh_lower {E K bad : Set Fresh} {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (hE : p ≤ freshLaw E) (hbad : freshLaw bad ≤ p / 2)
    (hsub : E ≤ᵐ[freshLaw] K ∪ bad) : p / 2 ≤ freshLaw K := by
  have h := hE.trans ((measure_mono_ae hsub).trans (measure_union_le K bad))
  have hhalf : p / 2 ≠ ⊤ := ENNReal.div_ne_top hp (by norm_num)
  have hsum : p ≤ freshLaw K + p / 2 := h.trans (add_le_add_right hbad _)
  have hreal := (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
    hhalf⟩)).mpr hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) hhalf, ENNReal.toReal_div] at hreal
  apply (ENNReal.toReal_le_toReal hhalf (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_div]
  norm_num at hreal ⊢
  linarith only [hreal]

private theorem typB_opportunity_of_tests (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h η pstar : ℝ) (hh : h < 1 / 2)
    (B : ℕ) {CT : ℝ≥0∞} (hCT : CT ≠ ⊤) (Sstar : ℝ) (r : ℕ) (hr : r ∈ markRadii h₀ k)
    (o ō : Site) (Test : Set PairSample)
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (E : Set (PairSample × Fresh))
    (hm : IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
      ξ ξ' b h η pstar CT Sstar r o ō Test T E)
    (hatt : ∀ e : Bool, ∀ᵐ ω ∂sampleLaw F, (∀ J : Cls,
      (∃! W : FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m,
        IsLexOptimal μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J ω W) ∧
      levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (primaryField ω) ≠ ⊥
        ∧
      levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (primaryField ω) ≠
        ⊤) ∧
      ArraysAttained μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) ω) :
    ∀ᵐ z ∂pairLaw F, z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r →
      MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō z →
      z ∈ Test → z ∈ guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r T →
      z ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō r T := by
  let A := innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r
  let J := successTest μ t k h₀ B₀ pr D h b o ō r
  let Pr := guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r
  let K := changeSuccess F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B o ō r T
  let H := scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o)
  let a := siteShift (k ^ 19) (respShift μ k t) o ō
  have hrpos : 0 < r := by
    obtain ⟨j, _, rfl, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
    positivity
  have hrefill := Measure.ae_ae_of_ae_prod
    (ae_ae_admissibleCompletion_of_shellTest F μ t k h₀ pr c₁ uStar ε Cε lam Z D h r o ō hatt hCT T)
  have hchange := Measure.ae_ae_of_ae_prod
    (ae_admissibleCompletion_change F μ t k h₀ pr c₁ uStar ε Cε lam Z D h r o ō hatt hCT T)
  obtain ⟨_, _, _, _, _, _, hprob, hmatch⟩ := hm
  filter_upwards [hrefill, hchange] with z hzrefill hzchange hzshell hzinput hztest hzguard
  rw [shellTest_eq_inter μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r] at hzshell
  refine ⟨⟨⟨hzshell.1, hzshell.2⟩, hzguard.1⟩, ?_⟩
  apply typB_fresh_lower (E := {u | (z, u) ∈ E}) (K := {u | (z, u) ∈ K})
    (bad := {u | T.toFun (z, u) ∉ Pr}) ENNReal.ofReal_ne_top (hprob z hztest hzinput) hzguard.2
  filter_upwards [hzrefill, hzchange] with u hurefill huchange huE
  by_cases huP : T.toFun (z, u) ∈ Pr
  · left
    let y := T.toFun (z, u)
    have hAdmissible (v : PairSample) (hv : v ∈ A) := typB_shellTests_of_innerTest
      μ t k h₀ c₁ uStar ε Cε lam Z D h o ō hr hv
    -- The exceptional completions have zero mass in the defining section of condOutside.
    have hExterior : y ∈ decisionExterior F (pairRegion H a) A J := by
      change pairLaw F {ζ | completion H a y ζ ∈ A ∩ Jᶜ} = 0
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hurefill] with ζ hζ hbad
      have hmζ := hmatch z u huE hztest hzinput ζ (hζ (hAdmissible _ hbad.1))
      exact hbad.2 (typB_success_of_match μ t k h₀ B₀ pr D h b Sstar r o ō hmζ)
    have hyA : y ∈ A :=
      typB_innerTest_change F μ t k hk h₀ c₁ uStar ε Cε lam Z D h hh o ō r hrpos T (z, u) hzshell.1
    have hmy := hmatch z u huE hztest hzinput y (huchange (hAdmissible y hyA))
    rw [completion_self] at hmy
    exact ⟨hExterior, huP, typB_kept_of_match μ t k h₀ B₀ pr D h b Sstar r o ō hmy⟩
  · exact Or.inr huP

private theorem typB_card_of_four_bounds {R : Finset ℕ}
    (shell input test safe op : ℕ → Prop)
    [DecidablePred shell] [DecidablePred input] [DecidablePred test] [DecidablePred safe]
    [DecidablePred op]
    (hs : ((R.filter fun r => ¬ shell r).card : ℝ) ≤ 1 / 200 * R.card)
    (hi : ((R.filter fun r => shell r ∧ ¬ input r).card : ℝ) ≤ 1 / 200 * R.card)
    (ht : ((R.filter fun r => ¬ test r).card : ℝ) ≤ 1 / 200 * R.card)
    (hg : ((R.filter fun r => ¬ safe r).card : ℝ) ≤ 1 / 200 * R.card)
    (hgood : ∀ r ∈ R, shell r → input r → test r → safe r → op r) :
    (9 / 10 : ℝ) * R.card ≤ (R.filter op).card := by
  let s := R.filter fun r => ¬ shell r
  let i := R.filter fun r => shell r ∧ ¬ input r
  let t := R.filter fun r => ¬ test r
  let g := R.filter fun r => ¬ safe r
  have hsub : R.filter (fun r => ¬ op r) ⊆ s ∪ i ∪ t ∪ g := by
    intro r hr
    obtain ⟨hrR, hn⟩ := Finset.mem_filter.mp hr
    simp only [Finset.mem_union, s, i, t, g, Finset.mem_filter, hrR, true_and]
    by_cases hsr : shell r
    · by_cases hir : input r
      · by_cases htr : test r
        · exact Or.inr fun hgr => hn (hgood r hrR hsr hir htr hgr)
        · exact Or.inl (Or.inr htr)
      · exact Or.inl (Or.inl (Or.inr ⟨hsr, hir⟩))
    · exact Or.inl (Or.inl (Or.inl hsr))
  have hcount : (R.filter (fun r => ¬ op r)).card ≤ s.card + i.card + t.card + g.card := by
    calc
      _ ≤ (s ∪ i ∪ t ∪ g).card := Finset.card_le_card hsub
      _ ≤ (s ∪ i ∪ t).card + g.card := Finset.card_union_le _ _
      _ ≤ (s ∪ i).card + t.card + g.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hcast : ((R.filter (fun r => ¬ op r)).card : ℝ) ≤
      (s.card : ℝ) + i.card + t.card + g.card := by exact_mod_cast hcount
  have htotal : ((R.filter op).card : ℝ) + (R.filter (fun r => ¬ op r)).card = R.card := by
    exact_mod_cast R.card_filter_add_card_filter_not op
  change (s.card : ℝ) ≤ _ at hs
  change (i.card : ℝ) ≤ _ at hi
  change (t.card : ℝ) ≤ _ at ht
  change (g.card : ℝ) ≤ _ at hg
  linarith only [hcast, htotal, hs, hi, ht, hg, (Nat.cast_nonneg R.card : (0 : ℝ) ≤ R.card)]

open Classical in
/-- **Proposition x:typical, the count x:many** (pl:5038–5051): on `𝒰`, almost surely,
`L_r` holds at a fraction at least `0.9` of `𝒟` (at every radius where `E_r`, the hypotheses of
  y:main,
its tests and x:safe pass, the change gives `K_r` with fresh probability `≥ p_*/2`). -/
theorem typical_many_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (_hB₀ : 0 < B₀) :
    ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 →
    ∀ η pstar : ℝ, 0 < η → 0 < pstar → ∀ CT : ℝ≥0∞, CT ≠ ⊤ → ∀ B : ℕ, (2 : ℝ) ^ (1 - (B : ℤ)) ≤ h →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ (Test : Site → Site → ℕ → Set PairSample)
        (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
            ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19)
      (respShift μ k t) (respLayers (h₀ / 100) k),
        ∀ᵐ z ∂pairLaw F, z ∈ TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
        h B pstar o ō (Test o ō) (T o ō) →
          (9 / 10 : ℝ) * (markRadii h₀ k).card ≤ (((markRadii h₀ k).filter fun r =>
            z ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō (r) (T o
            ō (r))).card : ℝ) := by
  classical
  intro c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh
    η pstar _ _ CT hCT B _
  obtain ⟨kLex, hLex⟩ := ae_existsUnique_isLexOptimal F hU P hP μ hμ
  obtain ⟨kArr, hArr⟩ := ae_arraysAttained F hU P hP μ hμ
  refine ⟨max 1 (max kLex kArr), ?_⟩
  intro k hk t ht x hx pr hq hm _ hgrp _ _ _ _ Test T E Sstar hmatch o ho ō hō
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hk)
  have hkLex : kLex ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkArr : kArr ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hLayers : 1 ≤ respLayers (h₀ / 100) k := by
    apply Nat.ceil_pos.mpr
    have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
    exact div_pos (Real.rpow_pos_of_pos (pow_pos hkreal _) _) (pow_pos hkreal _)
  have hRefQ : (refProblem μ t (h₀ / 100) k).q = respTilt μ k t 0 := by
    simp only [refProblem, respTilt, zero_div, add_zero]
  have hRefGrp (J : Cls) : ((refProblem μ t (h₀ / 100) k).grp J).Nonempty := by
    cases J <;> exact Finset.singleton_nonempty _
  have hx0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hOrig := (hLex k hkLex t ht x hx pr hq (hLayers.trans hm) hgrp).and
    (hArr k hkArr t ht x hx pr hq (hLayers.trans hm) hgrp)
  have hRef := (hLex k hkLex t ht 0 hx0 _ hRefQ hLayers hRefGrp).and
    (hArr k hkArr t ht 0 hx0 _ hRefQ hLayers hRefGrp)
  have hgood : ∀ᵐ z ∂pairLaw F, ∀ r ∈ markRadii h₀ k,
      z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r →
      MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō z →
      z ∈ Test o ō r → z ∈ guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r (T o ō r) →
      z ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō r (T o ō r) :=
      by
    apply ae_all_iff.mpr
    intro r
    by_cases hr : r ∈ markRadii h₀ k
    · have hOp := typB_opportunity_of_tests F μ t k hkpos h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl
        D₁ D₀ D ξ ξ' b h η pstar (by linarith only [hh]) B hCT (Sstar r) r hr o ō
        (Test o ō r) (T o ō r) (E o ō r) (hmatch o ho ō hō r hr) (fun e => by
          cases e
          · exact hOrig
          · exact hRef)
      exact hOp.mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ h => (hr h).elim
  filter_upwards [hgood] with z hz htyp
  obtain ⟨⟨_, _, hs, hi⟩, ht, hg⟩ := htyp
  exact typB_card_of_four_bounds _ _ _ _ _ hs hi ht hg hz

end FPPCurvature
