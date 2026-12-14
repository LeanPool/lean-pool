/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation

/-! Translating the channel, its test walks, and the original weight field together. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

private theorem old_translate_layer {L : ℕ} (hL : 1 ≤ L) (k s : ℤ)
    (d : (latticeGraph 1).Dart) :
    let d' := (latticeShift (cutSite L k s)).toHom.mapDart d
    layerOf L ⟨d'.edge, d'.edge_mem⟩ = layerOf L ⟨d.edge, d.edge_mem⟩ + k ∧
      (IsJoiningVertical L ⟨d'.edge, d'.edge_mem⟩ ↔ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩) := by
  have hn : (L : ℤ) ≠ 0 := by omega
  have hm : min (d.fst.1 + k * L) (d.snd.1 + k * L) = min d.fst.1 d.snd.1 + k * L := by
    omega
  change min (d.fst.1 + k * L) (d.snd.1 + k * L) / (L : ℤ) =
      min d.fst.1 d.snd.1 / (L : ℤ) + k ∧
    ((d.fst.1 + k * L = d.snd.1 + k * L ∧ (L : ℤ) ∣ min (d.fst.1 + k * L) (d.snd.1 + k * L)) ↔
      (d.fst.1 = d.snd.1 ∧ (L : ℤ) ∣ min d.fst.1 d.snd.1))
  constructor
  · rw [hm, Int.add_mul_ediv_right _ _ hn]
  · rw [hm, dvd_add_left (dvd_mul_left _ _), add_right_cancel_iff]

private theorem old_translate_layered {L : ℕ} (hL : 1 ≤ L) (k s a b : ℤ) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) :
    IsLayeredWalk L (a + k) (b + k) (p.map (latticeShift (cutSite L k s)).toHom) ↔
      IsLayeredWalk L a b p := by
  simp only [IsLayeredWalk, Walk.darts_map, List.forall_mem_map, List.pairwise_map,
    (old_translate_layer hL k s _).1, (old_translate_layer hL k s _).2,
    add_le_add_iff_right, add_lt_add_iff_right]

private theorem old_translate_reducedCost (μ : PtNorm 1) (t q : ℝ) (a : Vertex 1)
    (ω : Config 1) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    reducedCost μ t q ω (p.map (latticeShift a).toHom) = reducedCost μ t q (translate a ω) p := by
  unfold reducedCost
  rw [walkCost_map_latticeShift]
  change _ - tangentLine μ t q ((v + a) - (u + a)) = _
  rw [add_sub_add_right_eq_sub]

private theorem old_translate_cutSite (L : ℕ) (i y k s : ℤ) :
    cutSite L i y + cutSite L k s = cutSite L (i + k) (y + s) := by
  apply Prod.ext
  · change i * (L : ℤ) + k * L = (i + k) * L
    rw [add_mul]
  · rfl

private theorem old_translate_shortCut (i k : ℤ) (ℓ K j : ℕ) :
    shortCut (i + k) ℓ K j = shortCut i ℓ K j + k := by
  unfold shortCut
  abel

private theorem old_translate_offset (t : ℝ) (L : ℕ) (i y k s : ℤ) (z : Vertex 1) :
    chanOffset t L (i + k) (y + s) (z + cutSite L k s) = chanOffset t L i y z := by
  simp only [chanOffset, ← old_translate_cutSite, add_sub_add_right_eq_sub]

private theorem old_translate_box (t : ℝ) (L : ℕ) (i y k s : ℤ) (ℓ K j : ℕ) (g : ℤ)
    (w R : ℝ) (z : Vertex 1) :
    z + cutSite L k s ∈ candidateBox t L (i + k) (y + s) ℓ K j g w R ↔
      z ∈ candidateBox t L i y ℓ K j g w R := by
  simp only [candidateBox, Set.mem_ofPred_eq, old_translate_offset, Prod.fst_add, boxLo, boxHi,
    old_translate_shortCut, add_mul, add_right_comm _ (k * (L : ℤ)), add_le_add_iff_right,
    show (cutSite L k s).1 = k * L from rfl]

private theorem old_translate_neg_cutSite (L : ℕ) (k s : ℤ) :
    cutSite L (-k) (-s) = -cutSite L k s := by
  apply eq_neg_of_add_eq_zero_left
  rw [old_translate_cutSite, neg_add_cancel, neg_add_cancel]
  apply Prod.ext
  · change (0 : ℤ) * L = 0
    exact zero_mul _
  · rfl

private theorem old_translate_forward (μ : PtNorm 1) (t : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (i y k s : ℤ) (ℓ K : ℕ) (D c₁ PK w R Qs : ℝ) (Qm : ℕ → ℝ) (W : ℝ) (ω : Config 1) :
    ChannelOldTests μ t L (i + k) ℓ (y + s) K D c₁ PK w R Qs Qm W ω →
      ChannelOldTests μ t L i ℓ y K D c₁ PK w R Qs Qm W (translate (cutSite L k s) ω) := by
  let a := cutSite L k s
  let b := cutSite L (-k) (-s)
  have hb : b = -a := old_translate_neg_cutSite L k s
  have hcancel (z : Vertex 1) : z + b + a = z := by rw [hb, neg_add_cancel_right]
  have hcuts (j : ℕ) : shortCut (i + k) ℓ K j + -k = shortCut i ℓ K j := by
    rw [old_translate_shortCut, add_neg_cancel_right]
  have hanchor (j : ℕ) (v : ℤ) :
      vtx (shortCut (i + k) ℓ K j * L) (v + s) + b = vtx (shortCut i ℓ K j * L) v := by
    change cutSite L (shortCut (i + k) ℓ K j) (v + s) + b = cutSite L (shortCut i ℓ K j) v
    rw [show b = cutSite L (-k) (-s) from rfl, old_translate_cutSite, hcuts, add_neg_cancel_right]
  have hanchor' (j : ℕ) (v : ℤ) :
      vtx (shortCut i ℓ K j * L) v + a = vtx (shortCut (i + k) ℓ K j * L) (v + s) := by
    change cutSite L (shortCut i ℓ K j) v + a = cutSite L (shortCut (i + k) ℓ K j) (v + s)
    rw [show a = cutSite L k s from rfl, old_translate_cutSite, old_translate_shortCut]
  have hback {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (j j' : ℕ)
      (hp : IsLayeredWalk L (shortCut (i + k) ℓ K j) (shortCut (i + k) ℓ K j') p)
      (g : ℤ) (hs : ∀ z ∈ p.support, |chanOffset t L (i + k) (y + s) z - g * ⌊w⌋| ≤ PK * w)
      (hc : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ PK * Qs)
      {u' v' : Vertex 1} (hu : u + b = u') (hv : v + b = v') :
      ∃ q : (latticeGraph 1).Walk u' v',
        IsLayeredWalk L (shortCut i ℓ K j) (shortCut i ℓ K j') q ∧
        (∀ z ∈ q.support, |chanOffset t L i y z - g * ⌊w⌋| ≤ PK * w) ∧
        reducedCost μ t (deriv (slopeCost μ) t) (translate a ω) q ≤ PK * Qs := by
    let f := (latticeShift b).toHom
    have hu' : f u = u' := hu
    have hv' : f v = v' := hv
    clear hu hv
    subst u' v'
    refine ⟨p.map f, ?_, ?_, ?_⟩
    · simpa only [hcuts] using (old_translate_layered hL (-k) (-s) _ _ p).mpr hp
    · simp only [Walk.support_map, List.forall_mem_map]
      intro z hz
      change |chanOffset t L i y (z + b) - g * ⌊w⌋| ≤ PK * w
      have hoff := old_translate_offset t L i y k s (z + b)
      rw [hcancel] at hoff
      rw [← hoff]
      exact hs z hz
    · dsimp only [f]
      rw [old_translate_reducedCost, translate_translate, hb, neg_add_cancel, translate_zero]
      exact hc
  intro ⟨hconn, hlower⟩
  refine ⟨?_, ?_⟩
  · intro j hj g hg z hz
    have hz' := (old_translate_box t L i y k s ℓ K j g w R z).mpr hz
    obtain ⟨hin, hout⟩ := hconn j hj g hg (z + a) hz'
    have hzBack : z + a + b = z := by rw [hb, add_neg_cancel_right]
    constructor
    · intro v hv
      have hv' : |chanOffset t L (i + k) (y + s)
          (vtx (shortCut (i + k) ℓ K j * L) (v + s)) - g * ⌊w⌋| ≤ (2 * D + 3) * w := by
        rw [← hanchor', old_translate_offset]
        exact hv
      obtain ⟨p, hp, hs, hc⟩ := hin (v + s) hv'
      exact hback p j (j + 1) hp g hs hc (hanchor j v) hzBack
    · intro v hv
      have hv' : |chanOffset t L (i + k) (y + s)
          (vtx (shortCut (i + k) ℓ K (j + 1) * L) (v + s)) - g * ⌊w⌋| ≤ (2 * D + 3) * w := by
        rw [← hanchor', old_translate_offset]
        exact hv
      obtain ⟨p, hp, hs, hc⟩ := hout (v + s) hv'
      exact hback p j (j + 1) hp g hs hc hzBack (hanchor (j + 1) v)
  · intro m j hm hj u v p hp hnear
    have hp' := (old_translate_layered hL k s (shortCut i ℓ K j) (shortCut i ℓ K (j + m)) p).mpr hp
    simp only [← old_translate_shortCut] at hp'
    let f := (latticeShift (cutSite L k s)).toHom
    have h := hlower m j hm hj (f u) (f v) (p.map f) hp' (by
      change |chanOffset t L (i + k) (y + s) (u + cutSite L k s)| ≤ (D + 1) * W ∨
        |chanOffset t L (i + k) (y + s) (v + cutSite L k s)| ≤ (D + 1) * W
      simpa only [old_translate_offset] using hnear)
    rw [show f v - f u = v - u from add_sub_add_right_eq_sub v u a] at h
    simpa only [f, old_translate_reducedCost] using h

/-- Translating the field by the channel's initial point moves its tests to the origin
(AUD-P3 P20, pl:4480). -/
theorem channelOldTests_translate (μ : PtNorm 1) (t : ℝ) (L : ℕ) (hL : 1 ≤ L) (i₀ : ℤ) (ℓ : ℕ) (y₀ :
ℤ)
    (K : ℕ) (D c₁ PK w R Qs : ℝ) (Qm : ℕ → ℝ) (W : ℝ) (ω : Config 1) :
    ChannelOldTests μ t L i₀ ℓ y₀ K D c₁ PK w R Qs Qm W ω ↔
      ChannelOldTests μ t L 0 ℓ 0 K D c₁ PK w R Qs Qm W
        (CurvatureVariance.Infra.FPP.translate (cutSite L i₀ y₀) ω) := by
  constructor
  · simpa only [zero_add] using
      old_translate_forward μ t L hL 0 0 i₀ y₀ ℓ K D c₁ PK w R Qs Qm W ω
  · simpa only [add_neg_cancel, translate_translate, old_translate_neg_cutSite, neg_add_cancel,
      translate_zero] using
      old_translate_forward μ t L hL i₀ y₀ (-i₀) (-y₀) ℓ K D c₁ PK w R Qs Qm W
        (translate (cutSite L i₀ y₀) ω)

end FPPCurvature
