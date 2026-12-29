/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Minimum
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Translation
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Transfer of short option values between matched regions (pl:3514–3516). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

private theorem transfer_split {L a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) {y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hp : IsLayeredWalk L a b p) :
    ∃ (q : (latticeGraph 1).Walk (cutSite L a y) (cutSite L c (walkCutHeight L c p)))
      (r : (latticeGraph 1).Walk (cutSite L c (walkCutHeight L c p)) (cutSite L b w)),
      p = q.append r ∧ IsLayeredWalk L a c q ∧ IsLayeredWalk L c b r := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hc (i j : ℤ) (x : ℤ) : cutSite 0 i x = cutSite 0 j x := by simp [cutSite]
    by_cases hz : c = 0
    · have h : walkCutHeight 0 c p = y := by
        have hh {u v : Vertex 1} (q : (latticeGraph 1).Walk u v) :
            walkCutHeight 0 0 q = u.2 0 := by
          cases q with
          | nil => rfl
          | cons h r => simp [walkCutHeight, Walk.darts_cons, List.findIdx_cons, layerOf]
        rw [hz, Nat.cast_zero]
        exact hh p
      refine ⟨Walk.nil.copy rfl ((hc _ _ _).trans (congrArg (cutSite 0 c) h.symm)),
        p.copy ((hc _ _ _).trans (congrArg (cutSite 0 c) h.symm)) rfl, ?_, ?_, ?_⟩
      · simp
      · simp [IsLayeredWalk]
      · simpa only [IsLayeredWalk, Walk.darts_copy, hz, Nat.cast_zero,
          show a = 0 by omega] using hp
    · have h : walkCutHeight 0 c p = w := by
        unfold walkCutHeight
        rw [List.findIdx_eq_length_of_false, Walk.length_darts, Walk.getVert_length]
        · rfl
        · intro e _
          exact decide_eq_false (by simp only [layerOf, Nat.cast_zero, Int.ediv_zero]; omega)
      refine ⟨p.copy rfl ((hc _ _ _).trans (congrArg (cutSite 0 c) h.symm)),
        Walk.nil.copy ((hc _ _ _).trans (congrArg (cutSite 0 c) h.symm)) rfl, ?_, ?_, ?_⟩
      · simp
      · refine ⟨?_, by simpa only [Walk.darts_copy] using hp.2⟩
        intro e he
        rw [Walk.darts_copy] at he
        exact ⟨(hp.1 e he).1, (hp.1 e he).2.1, by
          simp only [layerOf, Nat.cast_zero, Int.ediv_zero]; omega⟩
      · simp [IsLayeredWalk]
  · exact exists_append_walkCutHeight hL (by omega) (by omega) p hp

private theorem transfer_cutSite_shift (L : ℕ) (k s i y : ℤ) :
    latticeShift (vtx (k * L) s) (cutSite L i y) = cutSite L (i + k) (y + s) := by
  apply Prod.ext
  · change i * (L : ℤ) + k * L = (i + k) * L
    rw [add_mul]
  · rfl

private theorem transfer_dart_shift (L : ℕ) (k s : ℤ) (e : (latticeGraph 1).Dart) :
    let e' := (latticeShift (vtx (k * L) s)).toHom.mapDart e
    (IsJoiningVertical L ⟨e'.edge, e'.edge_mem⟩ ↔ IsJoiningVertical L ⟨e.edge, e.edge_mem⟩) ∧
    (1 ≤ L → layerOf L ⟨e'.edge, e'.edge_mem⟩ = layerOf L ⟨e.edge, e.edge_mem⟩ + k) := by
  have hm : min (e.fst.1 + k * L) (e.snd.1 + k * L) = min e.fst.1 e.snd.1 + k * L := by
    omega
  change ((e.fst.1 + k * L = e.snd.1 + k * L ∧ (L : ℤ) ∣ min (e.fst.1 + k * L) (e.snd.1 + k * L)) ↔
      (e.fst.1 = e.snd.1 ∧ (L : ℤ) ∣ min e.fst.1 e.snd.1)) ∧
    (1 ≤ L → min (e.fst.1 + k * L) (e.snd.1 + k * L) / (L : ℤ) =
      min e.fst.1 e.snd.1 / (L : ℤ) + k)
  rw [hm]
  constructor
  · rw [dvd_add_left (dvd_mul_left (L : ℤ) k), add_right_cancel_iff]
  · intro hL
    rw [Int.add_mul_ediv_right _ _ (by omega)]

private theorem transfer_map_piece (μ : PtNorm 1) (t : ℝ) (L : ℕ) (k s : ℤ)
    {a b a' b' y w : ℤ} (ha : a' = a + k) (hb : b' = b + k)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (φ φ' : Config 1)
    (hcost : ∀ e ∈ p.darts, φ' (edgeShift (vtx (k * L) s) ⟨e.edge, e.edge_mem⟩) =
      φ ⟨e.edge, e.edge_mem⟩) :
    ∃ p' : (latticeGraph 1).Walk (cutSite L a' (y + s)) (cutSite L b' (w + s)),
      kernelCost μ t φ' p' = kernelCost μ t φ p ∧
      (1 ≤ L → IsLayeredWalk L a b p → IsLayeredWalk L a' b' p') ∧
      (L = 0 → ∀ i j : ℤ, IsLayeredWalk L i j p → IsLayeredWalk L i j p') := by
  let f := latticeShift (vtx (k * L) s)
  have hy : f (cutSite L a y) = cutSite L a' (y + s) := by rw [ha]; exact transfer_cutSite_shift ..
  have hw : f (cutSite L b w) = cutSite L b' (w + s) := by rw [hb]; exact transfer_cutSite_shift ..
  let p' := (p.map f.toHom).copy hy hw
  refine ⟨p', ?_, ?_, ?_⟩
  · have hwalk : walkCost φ' p' = walkCost φ p := by
      rw [show p' = (p.map f.toHom).copy hy hw from rfl,
        CurvatureVariance.Infra.Geodesics.walkCost_copy, show f = latticeShift (vtx (k * L) s) from
          rfl, walkCost_map_latticeShift]
      apply walkCost_congr
      intro e he
      rw [Walk.edges_eq_map_darts] at he
      obtain ⟨d, hd, he⟩ := List.mem_map.mp he
      rw [← (show (⟨d.edge, d.edge_mem⟩ : Edge 1) = e from Subtype.ext he)]
      exact hcost d hd
    rw [kernelCost, kernelCost, hwalk, ← hw, ← hy]
    change _ - kernelPrice μ t ((cutSite L b w + _) - (cutSite L a y + _)) = _
    rw [add_sub_add_right_eq_sub]
  · intro hL hp
    simpa only [p', f, IsLayeredWalk, Walk.darts_copy, Walk.darts_map, List.forall_mem_map,
      List.pairwise_map, ha, hb, (transfer_dart_shift L k s _).1,
      (transfer_dart_shift L k s _).2 hL, add_le_add_iff_right, add_lt_add_iff_right] using hp
  · rintro rfl i j hp
    simp only [p', f, IsLayeredWalk, Walk.darts_copy, Walk.darts_map, List.forall_mem_map,
      List.pairwise_map, (transfer_dart_shift 0 k s _).1]
    simpa only [IsLayeredWalk, List.pairwise_map, layerOf, Nat.cast_zero, Int.ediv_zero] using hp

private theorem transfer_zero_layered {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk 0 a b p) (ha : 0 < a) (i j : ℤ) :
    IsLayeredWalk 0 i j p := by
  refine ⟨fun d hd => ?_, hp.2⟩
  have hh := (hp.1 d hd).2.1
  simp only [layerOf, Nat.cast_zero, Int.ediv_zero] at hh
  omega

private theorem transfer_zero_prefix_append {c i : ℕ} (hci : c ≤ i)
    {u v w : Vertex 1} {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hp : IsLayeredWalk 0 0 c p) (hq : IsLayeredWalk 0 0 i q) :
    IsLayeredWalk 0 0 i (p.append q) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rw [Walk.darts_append, List.mem_append] at hd
    exact hd.elim ((hp.mono le_rfl (by omega)).1 d) (hq.1 d)
  · simp only [Walk.darts_append, List.pairwise_map, layerOf, Nat.cast_zero, Int.ediv_zero]
    exact List.pairwise_of_forall_mem_list fun _ _ _ _ => le_rfl

private theorem transfer_arrival_le (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (φ : Config 1) {c i : ℕ} {u y : ℤ}
    (q : (latticeGraph 1).Walk (cutSite L c u) (cutSite L i y))
    (happend : ∀ {x : ℤ} (p : (latticeGraph 1).Walk (cutSite L 0 x) (cutSite L c u)),
      IsLayeredWalk L 0 c p → IsLayeredWalk L 0 i (p.append q)) :
    arrival μ t L pr J φ i y ≤ arrival μ t L pr J φ c u + (kernelCost μ t φ q : EReal) := by
  rw [arrival_eq_iInf_layeredWalk μ t L pr J φ c u, options_iInf_add_coe]
  refine le_iInf fun x => ?_
  rw [← options_walk_iInf, options_iInf_add_coe]
  refine le_iInf fun ⟨p, hp⟩ => ?_
  rw [arrival_eq_iInf_layeredWalk μ t L pr J φ i y]
  refine (iInf_le_of_le x (iInf₂_le (p.append q) (happend p hp))).trans_eq ?_
  rw [options_kernelCost_append, EReal.coe_add, add_assoc]

private theorem transfer_continuation_le (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (φ : Config 1) {i c : ℕ} (hic : i ≤ c) (hcm : c ≤ pr.m) {w v : ℤ}
    (q : (latticeGraph 1).Walk (cutSite L i w) (cutSite L c v))
    (hq : IsLayeredWalk L i c q) :
    continuation μ t L pr φ i w ≤ (kernelCost μ t φ q : EReal) + continuation μ t L pr φ c v := by
  rw [add_comm, continuation_eq_iInf_layeredWalk μ t L pr φ c hcm, options_iInf_add_coe]
  refine le_iInf fun z => ?_
  rw [← options_walk_iInf, options_iInf_add_coe]
  refine le_iInf fun ⟨r, hr⟩ => ?_
  rw [continuation_eq_iInf_layeredWalk μ t L pr φ i (hic.trans hcm)]
  refine (iInf_le_of_le z (iInf₂_le (q.append r) (hq.append (by omega) (by omega) hr))).trans_eq ?_
  simp only [options_kernelCost_append, EReal.coe_add]
  ac_rfl

private theorem transfer_one_walk (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (pr pr' : LayerProblem) (J : Cls) (φ aux φ' aux' : Config 1)
    {i i' c₁ c₂ c₁' c₂' : ℕ}
    (hc₁ : c₁ < i) (hc₂ : i + 1 < c₂) (hm : c₂ ≤ pr.m)
    (hc₁' : c₁' < i') (hc₂' : i' + 1 < c₂') (hm' : c₂' ≤ pr'.m)
    (k s : ℤ) (hi : (i' : ℤ) = i + k)
    (h₁ : (c₁' : ℤ) = c₁ + k) (h₂ : (c₂' : ℤ) = c₂ + k)
    (κ κ' : OptionKind) (hcut : κ'.dispCut = κ.dispCut) (hnext : κ'.dispNext = κ.dispNext)
    (E : Set (Edge 1)) (hprim : ∀ e ∈ E, φ' (edgeShift (vtx (k * L) s) e) = φ e)
    (hmid : ∀ e ∈ E, InLayer L i e →
      κ'.field L t d i' φ' aux' (edgeShift (vtx (k * L) s) e) = κ.field L t d i φ aux e)
    (W : OptionWalk L d pr.m i κ) (hW : W.InRegion c₁ c₂ E)
    (a aH : ℝ)
    (hA : arrival μ t L pr' J φ' c₁' (W.cutHeight c₁ + s) =
      arrival μ t L pr J φ c₁ (W.cutHeight c₁) + (a : EReal))
    (hH : continuation μ t L pr' φ' c₂' (W.cutHeight c₂ + s) =
      continuation μ t L pr φ c₂ (W.cutHeight c₂) + (aH : EReal)) :
    optionMin μ t L d pr' J φ' aux' i' κ' (W.y₁ + s) (W.y₂ + s) ≤
      optionValue μ t L d pr J φ aux W + ((a + aH : ℝ) : EReal) := by
  let u := walkCutHeight L c₁ W.pre
  let v := walkCutHeight L c₂ W.post
  have hu : W.cutHeight c₁ = u := ite_eq_left hc₁.le
  have hv : W.cutHeight c₂ = v := ite_eq_right (by omega)
  rw [hu] at hA
  rw [hv] at hH
  obtain ⟨p, q, hpq, hp, hq⟩ := transfer_split (Nat.zero_le c₁) hc₁.le W.pre W.pre_layered
  obtain ⟨r, l, hrl, hr, hl⟩ := transfer_split (show i + 1 ≤ c₂ by omega) hm W.post W.post_layered
  have hi₁ : ((i' + 1 : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) + k := by omega
  obtain ⟨q', hqcost, hqpos, hqzero⟩ := transfer_map_piece μ t L k s h₁ hi q φ φ'
    (fun e he => hprim _ (hW.1 e (by rw [hpq, Walk.darts_append]; exact List.mem_append_right _ he)
      (hq.1 e he).2.1))
  obtain ⟨m', hmcost, hmpos, hmzero⟩ := transfer_map_piece μ t L k s hi hi₁ W.mid
    (κ.field L t d i φ aux) (κ'.field L t d i' φ' aux') (fun e he => by
      have hh := W.mid_layered.1 e he
      exact hmid _ (hW.2.1 e he) ⟨hh.1, by omega⟩)
  obtain ⟨r', hrcost, hrpos, hrzero⟩ := transfer_map_piece μ t L k s hi₁ h₂ r φ φ'
    (fun e he => hprim _ (hW.2.2 e (by rw [hrl, Walk.darts_append]; exact List.mem_append_left _ he)
      (hr.1 e he).2.2))
  -- At width zero the transported prefix piece can still use layer zero even if
  -- the translated cut is positive. Its darts and the exterior darts have the same layer.
  have hap {x : ℤ} (p' : (latticeGraph 1).Walk (cutSite L 0 x) (cutSite L c₁' (u + s)))
      (hp' : IsLayeredWalk L 0 c₁' p') : IsLayeredWalk L 0 i' (p'.append q') := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · have hq' := hqzero rfl c₁ i hq
      have hq'' : IsLayeredWalk 0 0 i' q' := by
        refine ⟨fun e he => ⟨(hq'.1 e he).1, ?_, ?_⟩, hq'.2⟩ <;>
          simp only [layerOf, Nat.cast_zero, Int.ediv_zero] <;> omega
      exact transfer_zero_prefix_append hc₁'.le hp' hq''
    · exact hp'.append (by omega) (by omega) (hqpos hL hq)
  have hm'layer : IsLayeredWalk L i' (i' + 1) m' := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact transfer_zero_layered (hmzero rfl i (i + 1) W.mid_layered) (by omega) _ _
    · exact hmpos hL W.mid_layered
  have hr'layer : IsLayeredWalk L (i' + 1) c₂' r' := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact transfer_zero_layered (hrzero rfl (↑(i + 1 : ℕ)) c₂ hr) (by omega) _ _
    · exact hrpos hL hr
  have hA' := transfer_arrival_le μ t L pr' J φ' q' hap
  have hH' := transfer_continuation_le μ t L pr' φ' (show i' + 1 ≤ c₂' by omega) hm' r' hr'layer
  have he : cutSite L (↑(i' + 1 : ℕ)) (W.y₂ + s) = cutSite L (↑i' + 1) (W.y₂ + s) := by
    rw [Nat.cast_add, Nat.cast_one]
  let m'' := m'.copy rfl he
  have hm'' : IsLayeredWalk L i' (↑i' + 1) m'' := by
    simpa only [m'', IsLayeredWalk, Walk.darts_copy] using hm'layer
  have hmcost' : kernelCost μ t (κ'.field L t d i' φ' aux') m'' =
      kernelCost μ t (κ'.field L t d i' φ' aux') m' := by
    simp only [m'', kernelCost, CurvatureVariance.Infra.Geodesics.walkCost_copy, he]
  have hK' : layerKernel μ t L i' (κ'.field L t d i' φ' aux')
      (W.y₁ + s - boolShift d κ'.dispCut) (W.y₂ + s) ≤ (kernelCost μ t (κ.field L t d i φ aux)
        W.mid : EReal) := by
    rw [hcut, add_sub_right_comm, options_layerKernel_eq, ← hmcost, ← hmcost']
    exact iInf_le (fun p : OptionsLayerWalk L i' (↑i' + 1)
      (W.y₁ - boolShift d κ.dispCut + s) (W.y₂ + s) => (kernelCost μ t (κ'.field L t d i' φ' aux')
        p.val : EReal))
      ⟨m'', hm''⟩
  have hD : arrival μ t L pr J φ c₁ u ≤
      arrival μ t L pr J φ 0 W.y₀ + (kernelCost μ t φ p : EReal) := by
    rw [arrival_eq_iInf_layeredWalk]
    exact iInf_le_of_le W.y₀ (iInf₂_le p hp)
  have hC : continuation μ t L pr φ c₂ v ≤
      (kernelCost μ t φ l : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * W.y₃) : ℝ) : EReal) := by
    rw [continuation_eq_iInf_layeredWalk μ t L pr φ c₂ hm]
    exact iInf_le_of_le W.y₃ (iInf₂_le l hl)
  rw [hqcost, hA] at hA'
  rw [hrcost, hH] at hH'
  unfold optionMin
  rw [hnext, add_sub_right_comm W.y₂]
  refine (add_le_add (add_le_add hA' hK') hH').trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add hD le_rfl) (le_refl _)) (le_refl _))
    (add_le_add (le_refl _) (add_le_add hC le_rfl))).trans_eq ?_
  simp only [optionValue, hpq, hrl, options_kernelCost_append, EReal.coe_add]
  ac_rfl

private theorem transfer_cont_step (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (φ : Config 1) {i : ℕ} (hi : i < pr.m) (y : ℤ) :
    continuation μ t L pr φ i y =
      ⨅ w : ℤ, layerKernel μ t L i φ y w + continuation μ t L pr φ (i + 1) w := by
  have hn : pr.m - i = (pr.m - (i + 1)) + 1 := by omega
  have hz : (pr.m : ℤ) - ((↑(pr.m - (i + 1)) : ℤ) + 1) = i := by omega
  unfold continuation
  conv_lhs => rw [hn, contFromEnd, hz]

private theorem transfer_level_at_cut (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (φ : Config 1) (hbot : levelMin μ t L pr J φ ≠ ⊥) (i : ℕ) (hi : i ≤ pr.m) :
    levelMin μ t L pr J φ = ⨅ y, arrival μ t L pr J φ i y + continuation μ t L pr φ i y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih (by omega)]
    have hh := continuation_ne_bot_of_levelMin_ne_bot μ t L pr J φ hbot
    have hA := options_arrival_ne_bot μ t L pr J φ
    simp only [arrival]
    calc
      _ = ⨅ y, ⨅ w, (arrival μ t L pr J φ i y + layerKernel μ t L i φ y w) +
          continuation μ t L pr φ (i + 1) w := by
        refine iInf_congr fun y => ?_
        rw [transfer_cont_step μ t L pr φ (by omega : i < pr.m)]
        rw [add_comm, options_iInf_add _ _ (fun h => (hA i y h).elim)
          (fun _ => by rw [← transfer_cont_step μ t L pr φ (by omega : i < pr.m)]; exact hh i y)]
        exact iInf_congr fun _ => by ac_rfl
      _ = ⨅ w, ⨅ y, (arrival μ t L pr J φ i y + layerKernel μ t L i φ y w) +
          continuation μ t L pr φ (i + 1) w := iInf_comm
      _ = _ := by
        refine iInf_congr fun w => ?_
        rw [options_iInf_add _ _ (fun h => (hh _ w h).elim) (fun _ => hA (i + 1) w)]

private abbrev transferOrdinary : OptionKind := ⟨none, false, false⟩

private theorem transfer_level_eq_iInf (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (J : Cls) (φ aux : Config 1) (hbot : levelMin μ t L pr J φ ≠ ⊥) (i : ℕ) (hi : i < pr.m) :
    levelMin μ t L pr J φ =
      ⨅ W : OptionWalk L d pr.m i transferOrdinary, optionValue μ t L d pr J φ aux W := by
  rw [transfer_level_at_cut μ t L pr J φ hbot i hi.le]
  have hh := continuation_ne_bot_of_levelMin_ne_bot μ t L pr J φ hbot
  have hA := options_arrival_ne_bot μ t L pr J φ
  have he (y : ℤ) : arrival μ t L pr J φ i y + continuation μ t L pr φ i y =
      ⨅ w, optionMin μ t L d pr J φ aux i transferOrdinary y w := by
    conv_lhs => rw [transfer_cont_step μ t L pr φ hi, add_comm,
      options_iInf_add _ _ (fun h => (hA i y h).elim)
        (fun _ => by rw [← transfer_cont_step μ t L pr φ hi]; exact hh i y)]
    refine iInf_congr fun w => ?_
    simp only [optionMin, boolShift, Bool.false_eq_true, ite_false, sub_zero, OptionKind.field]
    ac_rfl
  simp_rw [he, optionMin_eq_iInf_optionValue μ t L d pr J φ aux i hi _ _ _ (hh _ _)]
  apply le_antisymm
  · exact le_iInf fun W => iInf_le_of_le W.y₁ (iInf_le_of_le W.y₂ (iInf_le_of_le W (iInf_le _ ⟨rfl,
    rfl⟩)))
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun W => le_iInf fun _ => iInf_le _ W

private theorem transfer_level_le_ordinary (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (pr : LayerProblem) (J : Cls) (φ aux : Config 1)
    (hbot : levelMin μ t L pr J φ ≠ ⊥) (i : ℕ) (hi : i < pr.m) (y w : ℤ) :
    levelMin μ t L pr J φ ≤ optionMin μ t L d pr J φ aux i transferOrdinary y w := by
  rw [transfer_level_eq_iInf μ t L d pr J φ aux hbot i hi,
    optionMin_eq_iInf_optionValue μ t L d pr J φ aux i hi _ y w
      (continuation_ne_bot_of_levelMin_ne_bot μ t L pr J φ hbot _ _)]
  exact le_iInf₂ fun W _ => iInf_le _ W

private theorem transfer_short_of_lt (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (bL : ℝ) (J : Cls) (φ aux : Config 1) {i : ℕ} {κ : OptionKind}
    (W : OptionWalk L d pr.m i κ)
    (hb : levelMin μ t L pr J φ ≠ ⊥) (ht : levelMin μ t L pr J φ ≠ ⊤)
    (hW : optionValue μ t L d pr J φ aux W < levelMin μ t L pr J φ + ((4 * bL : ℝ) : EReal)) :
    IsShortOption μ t L d pr bL J φ aux W := by
  let V := optionValue μ t L d pr J φ aux W
  let M := levelMin μ t L pr J φ
  have hM : (M.toReal : EReal) = M := EReal.coe_toReal ht hb
  have hvb : V ≠ ⊥ := by
    unfold V optionValue
    repeat' apply EReal.add_ne_bot_iff.mpr ⟨?_, EReal.coe_ne_bot _⟩
    exact options_arrival_ne_bot μ t L pr J φ 0 W.y₀
  change V < M + _ at hW
  rw [← hM, ← EReal.coe_add] at hW
  have hV : (V.toReal : EReal) = V := EReal.coe_toReal
    (hW.trans (EReal.coe_lt_top _)).ne hvb
  rw [← hV, EReal.coe_lt_coe_iff] at hW
  exact ⟨V.toReal, M.toReal, hV.symm, hM.symm, hW.le⟩

-- A strict threshold allows comparison using arbitrarily close competitors.
private theorem transfer_inf_bound {α : Type*} (f : α → EReal) (T g : EReal) (a : ℝ)
    (hf : (⨅ x, f x) < T) (hg : ∀ x, f x < T → g ≤ f x + (a : EReal)) :
    g ≤ (⨅ x, f x) + (a : EReal) := by
  by_contra! h
  have hlt : (⨅ x, f x) < g + ((-a : ℝ) : EReal) := by
    have hh := EReal.add_lt_add_right_coe h (-a)
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hh
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp (lt_min hf hlt)
  have he := (lt_min_iff.mp hx).2
  have hh := EReal.add_lt_add_right_coe he a
  rw [add_assoc g, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hh
  exact (not_lt_of_ge (hg x (lt_min_iff.mp hx).1)) hh

private theorem transfer_edge_unshift (L : ℕ) (k s : ℤ) (e : Edge 1) :
    edgeShift (vtx ((-k) * L) (-s)) (edgeShift (vtx (k * L) s) e) = e := by
  have he : vtx ((-k) * L) (-s) = -vtx (k * L) s := by rw [neg_mul]; rfl
  rw [he]
  apply Subtype.ext
  change Sym2.map (· + -vtx (k * L) s) (Sym2.map (· + vtx (k * L) s) e.val) = e.val
  simp only [Sym2.map_map, Function.comp_def, add_assoc, add_neg_cancel, add_zero, Sym2.map_id',
    id_eq]

private theorem transfer_inLayer_unshift (L : ℕ) {i i' : ℕ} (hi₀ : 0 < i') (k s : ℤ)
    (hi : (i' : ℤ) = i + k) (e : Edge 1)
    (he : InLayer L i' (edgeShift (vtx (k * L) s) e)) : InLayer L i e := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hh := he.2
    simp only [layerOf, Nat.cast_zero, Int.ediv_zero] at hh
    omega
  · obtain ⟨e, h⟩ := e
    induction e using Sym2.ind with
    | mk u v =>
      let d : (latticeGraph 1).Dart := ⟨(u,v), h⟩
      change InLayer L i' ⟨((latticeShift (vtx (k * L) s)).toHom.mapDart d).edge, _⟩ at he
      exact ⟨fun h => he.1 ((transfer_dart_shift L k s d).1.mpr h), by
        have hh := he.2
        rw [(transfer_dart_shift L k s d).2 hL, hi] at hh
        exact add_right_cancel hh⟩

/-- **Two-sided transfer lemma** (proof of i:equal, pl:3514–3516). -/
theorem optionMin_transfer (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (bL : ℝ) (hbL : 0 < bL)
    (pr pr' : LayerProblem) (ω ω' : RSample) (o o' : Site) (c₁ c₂ c₁' c₂' : ℕ)
    (hc₁ : c₁ < o.1) (hc₂ : o.1 + 1 < c₂) (hc₂m : c₂ ≤ pr.m)
    (hc₁' : c₁' + o.1 = c₁ + o'.1) (hc₂' : c₂' + o.1 = c₂ + o'.1) (hc₂m' : c₂' ≤ pr'.m)
    (W₁ W₂ : Set ℤ) (E : Set (Edge 1))
    (hconf : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
      ∀ W : OptionWalk L d pr.m o.1 κ,
        IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W →
          W.cutHeight c₁ ∈ W₁ ∧ W.cutHeight c₂ ∈ W₂ ∧ W.InRegion c₁ c₂ E)
    (hconf' : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o'.2) →
      ∀ W : OptionWalk L d pr'.m o'.1 κ,
        IsShortOption μ t L d pr' bL J (primaryField ω') (auxField ω') W →
          W.cutHeight c₁' ∈ (· + (o'.2 - o.2) * d) '' W₁ ∧
          W.cutHeight c₂' ∈ (· + (o'.2 - o.2) * d) '' W₂ ∧
          W.InRegion c₁' c₂' (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) '' E))
    (hprim : ∀ e ∈ E, primaryField ω'
        (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) e) = primaryField ω e)
    (hmod : ∀ e ∈ E, InLayer L o.1 e → ∀ z ∈ siteCell d o.2,
      modLayer L t d o'.1 (((z + (o'.2 - o.2) * d : ℤ) : ℝ) : EReal) (primaryField ω')
          (auxField ω') (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) e) =
        modLayer L t d o.1 ((z : ℝ) : EReal) (primaryField ω) (auxField ω) e)
    (a : Cls → ℝ) (aH : ℝ)
    (harr : ∀ (J : Cls), ∀ y ∈ W₁, arrival μ t L pr' J (primaryField ω') c₁' (y + (o'.2 - o.2) * d)
      =
      arrival μ t L pr J (primaryField ω) c₁ y + (a J : EReal))
    (hcont : ∀ w ∈ W₂, continuation μ t L pr' (primaryField ω') c₂' (w + (o'.2 - o.2) * d) =
      continuation μ t L pr (primaryField ω) c₂ w + (aH : EReal))
    (hfin : ∀ J : Cls, levelMin μ t L pr J (primaryField ω) ≠ ⊥ ∧
      levelMin μ t L pr J (primaryField ω) ≠ ⊤ ∧
      levelMin μ t L pr' J (primaryField ω') ≠ ⊥ ∧ levelMin μ t L pr' J (primaryField ω') ≠ ⊤) :
    (∀ J : Cls, levelMin μ t L pr' J (primaryField ω') =
      levelMin μ t L pr J (primaryField ω) + ((a J + aH : ℝ) : EReal)) ∧
    ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) → ∀ y w : ℤ,
      (optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w <
          levelMin μ t L pr J (primaryField ω) + ((4 * bL : ℝ) : EReal) ∨
        optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift ((o'.2 - o.2) * d))
            (y + (o'.2 - o.2) * d) (w + (o'.2 - o.2) * d) <
          levelMin μ t L pr' J (primaryField ω') + ((4 * bL : ℝ) : EReal)) →
      optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift ((o'.2 - o.2) * d))
          (y + (o'.2 - o.2) * d) (w + (o'.2 - o.2) * d) =
        optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w + ((a J + aH : ℝ) : EReal)
          := by
  let k : ℤ := (o'.1 : ℤ) - o.1
  let s : ℤ := (o'.2 - o.2) * d
  let S := edgeShift (vtx (k * L) s)
  let A (J : Cls) := a J + aH
  let M (J : Cls) := levelMin μ t L pr J (primaryField ω)
  let M' (J : Cls) := levelMin μ t L pr' J (primaryField ω')
  let T (J : Cls) := M J + ((4 * bL : ℝ) : EReal)
  let T' (J : Cls) := M' J + ((4 * bL : ℝ) : EReal)
  have hi : (o'.1 : ℤ) = o.1 + k := by dsimp only [k]; omega
  have h₁ : (c₁' : ℤ) = c₁ + k := by dsimp only [k]; omega
  have h₂ : (c₂' : ℤ) = c₂ + k := by dsimp only [k]; omega
  have h₁' : c₁' < o'.1 := by omega
  have h₂' : o'.1 + 1 < c₂' := by omega
  have hm : o.1 < pr.m := by omega
  have hm' : o'.1 < pr'.m := by omega
  have hfield (κ : OptionKind) (hκ : κ.IsAdmissible (siteCell d o.2)) (e : Edge 1) (he : e ∈ E)
      (hl : InLayer L o.1 e) :
      (κ.shift s).field L t d o'.1 (primaryField ω') (auxField ω') (S e) =
        κ.field L t d o.1 (primaryField ω) (auxField ω) e := by
    rcases hκ with ⟨hcut, _⟩ | ⟨z, hz, hcut, _⟩
    · simpa only [OptionKind.field, OptionKind.shift, hcut, Option.map_none] using hprim e he
    · simpa only [OptionKind.field, OptionKind.shift, hcut, Option.map_some, Int.cast_add,
        EReal.coe_add] using hmod e he hl z hz
  have hfwd (J : Cls) (κ : OptionKind) (hκ : κ.IsAdmissible (siteCell d o.2))
      (W : OptionWalk L d pr.m o.1 κ)
      (hW : optionValue μ t L d pr J (primaryField ω) (auxField ω) W < T J) :
      optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift s) (W.y₁ + s) (W.y₂ +
        s) ≤
        optionValue μ t L d pr J (primaryField ω) (auxField ω) W + (A J : EReal) := by
    obtain ⟨h₁W, h₂W, hE⟩ := hconf J κ hκ W
      (transfer_short_of_lt μ t L d pr bL J _ _ W (hfin J).1 (hfin J).2.1 hW)
    exact transfer_one_walk μ t L d pr pr' J _ _ _ _ hc₁ hc₂ hc₂m h₁' h₂' hc₂m'
      k s hi h₁ h₂ κ (κ.shift s) rfl rfl E hprim (hfield κ hκ) W hE (a J) aH
      (harr J _ h₁W) (hcont _ h₂W)
  have hrev (J : Cls) (κ : OptionKind) (hκ : κ.IsAdmissible (siteCell d o.2))
      (W : OptionWalk L d pr'.m o'.1 (κ.shift s))
      (hW : optionValue μ t L d pr' J (primaryField ω') (auxField ω') W < T' J) :
      optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ (W.y₁ - s) (W.y₂ - s) ≤
        optionValue μ t L d pr' J (primaryField ω') (auxField ω') W + ((-A J : ℝ) : EReal) := by
    obtain ⟨⟨y, hy, hy'⟩, ⟨w, hw, hw'⟩, hE⟩ := hconf' J _ (OptionKind.isAdmissible_shift d _ _ κ
      hκ) W
      (transfer_short_of_lt μ t L d pr' bL J _ _ W (hfin J).2.2.1 (hfin J).2.2.2 hW)
    have hAr : arrival μ t L pr J (primaryField ω) c₁ (W.cutHeight c₁' + -s) =
        arrival μ t L pr' J (primaryField ω') c₁' (W.cutHeight c₁') + ((-a J : ℝ) : EReal) := by
      change y + s = W.cutHeight c₁' at hy'
      rw [← hy', add_neg_cancel_right, harr J y hy, add_assoc, ← EReal.coe_add, add_neg_cancel,
        EReal.coe_zero, add_zero]
    have hHr : continuation μ t L pr (primaryField ω) c₂ (W.cutHeight c₂' + -s) =
        continuation μ t L pr' (primaryField ω') c₂' (W.cutHeight c₂') + ((-aH : ℝ) : EReal) := by
      change w + s = W.cutHeight c₂' at hw'
      rw [← hw', add_neg_cancel_right, hcont w hw, add_assoc, ← EReal.coe_add, add_neg_cancel,
        EReal.coe_zero, add_zero]
    have hh := transfer_one_walk μ t L d pr' pr J _ _ _ _ h₁' h₂' hc₂m' hc₁ hc₂ hc₂m
      (-k) (-s) (by omega) (by omega) (by omega) (κ.shift s) κ rfl rfl (S '' E)
      (fun e ⟨f, hf, he⟩ => by rw [← he, transfer_edge_unshift]; exact (hprim f hf).symm)
      (fun e ⟨f, hf, he⟩ hl => by
        rw [← he, transfer_edge_unshift]
        exact (hfield κ hκ f hf (transfer_inLayer_unshift L (by omega) k s hi f (he ▸ hl))).symm)
      W hE (-a J) (-aH) hAr hHr
    simpa only [A, neg_add_rev, add_comm (-aH) (-a J), sub_eq_add_neg] using hh
  have hMlt (J : Cls) : M J < T J := by
    have h : ((M J).toReal : EReal) = M J := EReal.coe_toReal (hfin J).2.1 (hfin J).1
    change M J < M J + _
    rw [← h, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith only [hbL]
  have hM'lt (J : Cls) : M' J < T' J := by
    have h : ((M' J).toReal : EReal) = M' J := EReal.coe_toReal (hfin J).2.2.2 (hfin J).2.2.1
    change M' J < M' J + _
    rw [← h, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith only [hbL]
  have hOrd : transferOrdinary.IsAdmissible (siteCell d o.2) := Or.inl ⟨rfl, rfl⟩
  have hM (J : Cls) : M' J = M J + (A J : EReal) := by
    have hI : M J = ⨅ W : OptionWalk L d pr.m o.1 transferOrdinary,
        optionValue μ t L d pr J (primaryField ω) (auxField ω) W :=
      transfer_level_eq_iInf μ t L d pr J _ _ (hfin J).1 _ hm
    have hI' : M' J = ⨅ W : OptionWalk L d pr'.m o'.1 transferOrdinary,
        optionValue μ t L d pr' J (primaryField ω') (auxField ω') W :=
      transfer_level_eq_iInf μ t L d pr' J _ _ (hfin J).2.2.1 _ hm'
    have hle : M' J ≤ M J + (A J : EReal) := by
      conv_rhs => rw [hI]
      refine transfer_inf_bound _ (T J) _ _ (hI ▸ hMlt J) fun W hW => ?_
      exact (transfer_level_le_ordinary μ t L d pr' J _ _ (hfin J).2.2.1 _ hm' _ _).trans
        (hfwd J transferOrdinary hOrd W hW)
    have hge : M J ≤ M' J + ((-A J : ℝ) : EReal) := by
      conv_rhs => rw [hI']
      refine transfer_inf_bound _ (T' J) _ _ (hI' ▸ hM'lt J) fun W hW => ?_
      exact (transfer_level_le_ordinary μ t L d pr J _ _ (hfin J).1 _ hm _ _).trans
        (hrev J transferOrdinary hOrd W hW)
    refine hle.antisymm ?_
    have h := add_le_add hge (le_refl (A J : EReal))
    rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at h
  refine ⟨hM, ?_⟩
  intro J κ hκ y w hshort
  let P := optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w
  let P' := optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift s) (y + s) (w + s)
  change P < T J ∨ P' < T' J at hshort
  change P' = P + (A J : EReal)
  have hI : P = ⨅ W : {W : OptionWalk L d pr.m o.1 κ // W.y₁ = y ∧ W.y₂ = w},
      optionValue μ t L d pr J (primaryField ω) (auxField ω) W.val := by
    rw [iInf_subtype]
    exact optionMin_eq_iInf_optionValue μ t L d pr J _ _ _ hm κ y w
      (continuation_ne_bot_of_levelMin_ne_bot μ t L pr J _ (hfin J).1 _ _)
  have hI' : P' = ⨅ W : {W : OptionWalk L d pr'.m o'.1 (κ.shift s) //
      W.y₁ = y + s ∧ W.y₂ = w + s},
      optionValue μ t L d pr' J (primaryField ω') (auxField ω') W.val := by
    rw [iInf_subtype]
    exact optionMin_eq_iInf_optionValue μ t L d pr' J _ _ _ hm' _ (y + s) (w + s)
      (continuation_ne_bot_of_levelMin_ne_bot μ t L pr' J _ (hfin J).2.2.1 _ _)
  have hle (h : P < T J) : P' ≤ P + (A J : EReal) := by
    rw [hI]
    refine transfer_inf_bound _ (T J) _ _ (hI ▸ h) fun ⟨W, hy, hw⟩ hW => ?_
    simpa only [P', hy, hw] using hfwd J κ hκ W hW
  have hge (h : P' < T' J) : P + (A J : EReal) ≤ P' := by
    have hh : P ≤ P' + ((-A J : ℝ) : EReal) := by
      rw [hI']
      refine transfer_inf_bound _ (T' J) _ _ (hI' ▸ h) fun ⟨W, hy, hw⟩ hW => ?_
      simpa only [P, hy, hw, add_sub_cancel_right] using hrev J κ hκ W hW
    have hh' := add_le_add hh (le_refl (A J : EReal))
    rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hh'
  have hT : T' J = T J + (A J : EReal) := by
    dsimp only [T', T]
    rw [hM, add_right_comm]
  have he : P < T J ↔ P + (A J : EReal) < T' J := by
    simp only [hT, lt_iff_not_ge, (EReal.addLECancellable_coe (A J)).add_le_add_iff_right]
  rcases hshort with h | h
  · exact (hle h).antisymm (hge ((hle h).trans_lt (he.mp h)))
  · exact (hle (he.mpr ((hge h).trans_lt h))).antisymm (hge h)

end FPPCurvature
