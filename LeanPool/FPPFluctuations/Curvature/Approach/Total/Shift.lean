/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Ring

/-! Translating cut-aligned walks and their costs to move the initial cut to zero. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

theorem encounter_shift_cutSite (L : ℕ) (s i y : ℤ) :
    latticeShift (vtx (s * L) 0) (cutSite L i y) = cutSite L (i + s) y := by
  apply Prod.ext
  · change i * (L : ℤ) + s * L = (i + s) * L
    rw [add_mul]
  · funext j
    change y + 0 = y
    exact add_zero _

theorem encounter_shift_layered {L : ℕ} (hL : 0 < L) (s i j : ℤ) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) :
    IsLayeredWalk L (i + s) (j + s) (p.map (latticeShift (vtx (s * L) 0)).toHom) ↔
      IsLayeredWalk L i j p := by
  have hn : (L : ℤ) ≠ 0 := by omega
  have hD (d : (latticeGraph 1).Dart) :
      let d' := (latticeShift (vtx (s * L) 0)).toHom.mapDart d
      layerOf L ⟨d'.edge, d'.edge_mem⟩ = layerOf L ⟨d.edge, d.edge_mem⟩ + s ∧
        (IsJoiningVertical L ⟨d'.edge, d'.edge_mem⟩ ↔ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩) :=
          by
    have hm : min (d.fst.1 + s * L) (d.snd.1 + s * L) = min d.fst.1 d.snd.1 + s * L := by
      omega
    change min (d.fst.1 + s * L) (d.snd.1 + s * L) / (L : ℤ) =
        min d.fst.1 d.snd.1 / (L : ℤ) + s ∧
      ((d.fst.1 + s * L = d.snd.1 + s * L ∧ (L : ℤ) ∣ min (d.fst.1 + s * L) (d.snd.1 + s * L)) ↔
        (d.fst.1 = d.snd.1 ∧ (L : ℤ) ∣ min d.fst.1 d.snd.1))
    have hdvd : (L : ℤ) ∣ s * L := dvd_mul_left _ _
    constructor
    · rw [hm, Int.add_mul_ediv_right _ _ hn]
    · rw [hm, dvd_add_left hdvd, add_right_cancel_iff]
  simp only [IsLayeredWalk, Walk.darts_map, List.forall_mem_map, List.pairwise_map,
    (hD _).1, (hD _).2, add_le_add_iff_right, add_lt_add_iff_right]

theorem encounter_shift_reducedCost (μ : PtNorm 1) (t : ℝ) (a : Vertex 1) (ω : Config 1)
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :
    reducedCost μ t (deriv (slopeCost μ) t) ω (π.map (latticeShift a).toHom) =
      reducedCost μ t (deriv (slopeCost μ) t) (translate a ω) π := by
  unfold reducedCost
  rw [walkCost_map_latticeShift]
  change _ - tangentLine μ t _ (v + a - (u + a)) = _ - tangentLine μ t _ (v - u)
  rw [add_sub_add_right_eq_sub]

/-- Translation on both endpoints, written in the coordinates of the cut sites. -/
@[expose] def encounterShiftWalk (L : ℕ) (s i j y w : ℤ)
    (π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) :
    (latticeGraph 1).Walk (cutSite L (i + s) y) (cutSite L (j + s) w) :=
  (π.map (latticeShift (vtx (s * L) 0)).toHom).copy
    (encounter_shift_cutSite L s i y) (encounter_shift_cutSite L s j w)

theorem encounterShiftWalk_surjective (L : ℕ) (s i j y w : ℤ) :
    Function.Surjective (encounterShiftWalk L s i j y w) := by
  intro q
  let q' := q.copy (encounter_shift_cutSite L s i y).symm (encounter_shift_cutSite L s j w).symm
  obtain ⟨p, hp⟩ := (walkShiftEquiv (vtx (s * L) 0) (cutSite L i y) (cutSite L j w)).surjective q'
  change p.map (latticeShift (vtx (s * L) 0)).toHom = q' at hp
  refine ⟨p, ?_⟩
  rw [encounterShiftWalk, hp]
  exact (q.copy_copy ..).trans q.copy_rfl_rfl

theorem encounterShiftWalk_layered {L : ℕ} (hL : 0 < L) {s i j y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) :
    IsLayeredWalk L (i + s) (j + s) (encounterShiftWalk L s i j y w p) ↔
      IsLayeredWalk L i j p := by
  simpa only [encounterShiftWalk, IsLayeredWalk, Walk.darts_copy] using
    encounter_shift_layered hL s i j p

theorem encounterShiftWalk_pricedCost (μ : PtNorm 1) (t : ℝ) (L : ℕ) (s i j y w : ℤ)
    (ω : Config 1) (f g : ℤ → EReal)
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) :
    pricedCost μ t L (i + s) (j + s) f g ω (encounterShiftWalk L s i j y w p) =
      pricedCost μ t L i j f g (translate (vtx (s * L) 0) ω) p := by
  simp only [pricedCost, encounterShiftWalk]
  congr 2
  generalize encounter_shift_cutSite L s i y = hu, encounter_shift_cutSite L s j w = hv
  revert hu hv
  generalize cutSite L (i + s) y = u', cutSite L (j + s) w = v'
  intro hu hv
  subst u'
  subst v'
  exact congrArg (fun x : ℝ => (x : EReal)) (encounter_shift_reducedCost μ t _ ω p)

theorem encounter_layeredValue_translate (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 0 < L)
    (s i j : ℤ) (ω : Config 1) (f g : ℤ → EReal) :
    layeredValue μ t L (i + s) (j + s) f g ω =
      layeredValue μ t L i j f g (translate (vtx (s * L) 0) ω) := by
  unfold layeredValue
  apply le_antisymm
  · refine le_iInf fun y => le_iInf fun w => le_iInf₂ fun p hp => ?_
    rw [← encounterShiftWalk_pricedCost μ t L s i j y w ω f g p]
    exact iInf_le_of_le y (iInf_le_of_le w (iInf_le_of_le _ (iInf_le _
      ((encounterShiftWalk_layered hL p).mpr hp))))
  · refine le_iInf fun y => le_iInf fun w => le_iInf₂ fun q hq => ?_
    obtain ⟨p, rfl⟩ := encounterShiftWalk_surjective L s i j y w q
    rw [encounterShiftWalk_pricedCost]
    exact iInf_le_of_le y (iInf_le_of_le w (iInf_le_of_le p (iInf_le _
      ((encounterShiftWalk_layered hL p).mp hq))))

theorem encounterShiftWalk_append (L : ℕ) (s i j k y z w : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j z))
    (q : (latticeGraph 1).Walk (cutSite L j z) (cutSite L k w)) :
    encounterShiftWalk L s i k y w (p.append q) =
      (encounterShiftWalk L s i j y z p).append (encounterShiftWalk L s j k z w q) := by
  simp only [encounterShiftWalk, Walk.map_append, Walk.append_copy_copy]

theorem encounterShiftWalk_cutHeight {L : ℕ} (hL : 0 < L) (s i j y w c : ℤ)
    (hc : i ≤ c) (hc' : c ≤ j)
    (π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) (hπ : IsLayeredWalk L i j π) :
    walkCutHeight L (c + s) (encounterShiftWalk L s i j y w π) = walkCutHeight L c π := by
  obtain ⟨p, q, heq, hp, hq⟩ := exists_append_walkCutHeight (by omega : 1 ≤ L) hc hc' π hπ
  conv_lhs => rw [heq, encounterShiftWalk_append]
  exact walkCutHeight_eq_of_append (by omega) _ _
    ((encounterShiftWalk_layered hL p).mpr hp) ((encounterShiftWalk_layered hL q).mpr hq)

theorem encounterShiftWalk_edge_mem {L : ℕ} {s i j y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) (e : Edge 1) :
    (latticeShift (vtx (s * L) 0)).mapEdgeSet e ∈ walkEdgeSet (encounterShiftWalk L s i j y w p) ↔
      e ∈ walkEdgeSet p := by
  simp only [encounterShiftWalk, walkEdgeSet, Set.mem_ofPred_eq, Walk.edges_copy, Walk.edges_map]
  change Sym2.map (latticeShift (vtx (s * L) 0)) e.val ∈
    p.edges.map (Sym2.map (latticeShift (vtx (s * L) 0))) ↔ e.val ∈ p.edges
  exact List.mem_map_of_injective (Sym2.map.injective (latticeShift (vtx (s * L) 0)).injective)

theorem encounter_offset_shift (t : ℝ) (L : ℕ) (s c i w h : ℤ) :
    lineOffset t 0 (cutSite L (c + s) w - cutSite L (i + s) h) =
      lineOffset t 0 (cutSite L c w - cutSite L i h) := by
  rw [← encounter_shift_cutSite, ← encounter_shift_cutSite]
  change lineOffset t 0 ((cutSite L c w + _) - (cutSite L i h + _)) = _
  rw [add_sub_add_right_eq_sub]

/-- Pull an encounter back to the translated environment, preserving its two witnesses. -/
theorem isEncounter_translate_of_shift (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 0 < L)
    (s a b i h : ℤ) (hi : a ≤ i) (hi' : i ≤ b) (f g : Fin 2 → ℤ → EReal)
    (Pstar Rstar : ℝ) (ω : Config 1)
    (H : IsEncounter μ t L (a + s) (b + s) f g Pstar Rstar (i + s) h ω) :
    IsEncounter μ t L a b f g Pstar Rstar i h (translate (vtx (s * L) 0) ω) := by
  classical
  obtain ⟨y, w, z, p, q, hw, hd⟩ := H
  choose p' hpe using fun J => encounterShiftWalk_surjective L s a i (y J) (z J) (p J)
  choose q' hqe using fun J => encounterShiftWalk_surjective L s i b (z J) (w J) (q J)
  have hp (J : Fin 2) : IsLayeredWalk L a i (p' J) :=
    (encounterShiftWalk_layered hL (p' J)).mp (hpe J ▸ (hw J).1)
  have hq (J : Fin 2) : IsLayeredWalk L i b (q' J) :=
    (encounterShiftWalk_layered hL (q' J)).mp (hqe J ▸ (hw J).2.1)
  refine ⟨y, w, z, p', q', ?_, ?_⟩
  · intro J
    obtain ⟨_, _, htop, hbot, hprice, hoff, hfar⟩ := hw J
    have happ : (p J).append (q J) =
        encounterShiftWalk L s a b (y J) (w J) ((p' J).append (q' J)) := by
      rw [encounterShiftWalk_append, hpe J, hqe J]
    rw [happ, encounterShiftWalk_pricedCost] at htop hbot hprice
    rw [encounter_layeredValue_translate μ t hL] at hprice
    rw [encounter_offset_shift] at hoff
    refine ⟨hp J, hq J, htop, hbot, hprice, hoff, ?_⟩
    intro k hk hk' hdist hdist'
    have hdiff : k + s - (i + s) = k - i := by omega
    specialize hfar (k + s) (by omega) (by omega)
    rw [hdiff] at hfar
    rw [happ, encounterShiftWalk_cutHeight hL _ _ _ _ _ _ hk hk' _
      (IsLayeredWalk.append hi hi' (hp J) (hq J)), encounter_offset_shift] at hfar
    exact hfar hdist hdist'
  · rw [Set.disjoint_left] at hd ⊢
    intro e ha hb
    exact hd ((hpe 0) ▸ (encounterShiftWalk_edge_mem _ _).mpr ha)
      ((hpe 1) ▸ (encounterShiftWalk_edge_mem _ _).mpr hb)

end FPPCurvature
