/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import Mathlib.Tactic.Ring

/-! Channel prescriptions depend only on their row layers and commute with lattice translation. -/

public section

open Set

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

/-- Prescriptions in one row are unchanged by modifications outside that row's layer band. -/
theorem yMain_prescribes_congr {μ : PtNorm 1} {t r α S H ε : ℝ} {L : ℕ} {i₀ : ℤ} {ℓ : ℕ}
    {y₀ : ℤ} {c : ℕ} {f : Fin c → ℝ → ℝ} {b : Fin c → ℝ} {box : Set (Vertex 1)}
    {ω ω' : Config 1}
    (hω : ∀ x ∈ layerBand L i₀ (i₀ + ℓ), ω x = ω' x)
    (h : ChannelPrescribes μ t r α S H ε L i₀ ℓ y₀ f b box ω) :
    ChannelPrescribes μ t r α S H ε L i₀ ℓ y₀ f b box ω' := by
  have hc {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
      (hp : IsLayeredWalk L i₀ (i₀ + ℓ) p) :
      reducedCost μ t (deriv (slopeCost μ) t) ω p =
        reducedCost μ t (deriv (slopeCost μ) t) ω' p := by
    unfold reducedCost
    congr 2
    apply walkCost_congr
    intro x hx
    rw [Walk.edges_eq_map_darts, List.mem_map] at hx
    obtain ⟨d, hd, he⟩ := hx
    have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = x := Subtype.ext he
    exact hω x (he' ▸ hp.1 d hd)
  constructor
  · intro l
    obtain ⟨p, hp, hn, hval⟩ := h.1 l
    exact ⟨p, hp, hn, hc p hp ▸ hval⟩
  · intro u v p hp hv hval
    rw [← hc p hp] at hval ⊢
    exact h.2 u v p hp hv hval

/-- Translating by an integer multiple of the layer width shifts the layer index by that integer
and preserves the test for an edge joining layers. -/
theorem yMain_layerOf_shift {L : ℕ} (hL : 0 < L) (k h : ℤ) (x : Edge 1) :
    let a := vtx (k * L) h
    layerOf L (edgeShift a x) = layerOf L x + k ∧
      (IsJoiningVertical L (edgeShift a x) ↔ IsJoiningVertical L x) := by
  have hn : (L : ℤ) ≠ 0 := by omega
  obtain ⟨e, he⟩ := x
  induction e using Sym2.ind with
  | mk u v =>
    have hm : min (u.1 + k * L) (v.1 + k * L) = min u.1 v.1 + k * L := by omega
    change min (u.1 + k * L) (v.1 + k * L) / (L : ℤ) =
      min u.1 v.1 / (L : ℤ) + k ∧
      ((u.1 + k * L = v.1 + k * L ∧ (L : ℤ) ∣ min (u.1 + k * L) (v.1 + k * L)) ↔
        (u.1 = v.1 ∧ (L : ℤ) ∣ min u.1 v.1))
    constructor
    · rw [hm, Int.add_mul_ediv_right _ _ hn]
    · rw [hm, dvd_add_left (dvd_mul_left _ _), add_right_cancel_iff]

/-- Images of box sites under a layer-aligned translation give exactly the images of their
changeable edges. -/
theorem yMain_edgesWithin_shift {L : ℕ} (hL : 0 < L) (k h : ℤ) (B : Set (Vertex 1))
    (x : Edge 1) :
    let a := vtx (k * L) h
    edgeShift a x ∈ edgesWithin L ((fun v => v + a) '' B) ↔ x ∈ edgesWithin L B := by
  dsimp only
  rw [edgesWithin, edgesWithin, mem_ofPred_eq, mem_ofPred_eq, (yMain_layerOf_shift hL k h x).2]
  apply and_congr_right
  intro _
  constructor
  · intro hx v hv
    have hh := hx (v + vtx (k * L) h) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
    obtain ⟨w, hw, he⟩ := hh
    exact (add_right_cancel he) ▸ hw
  · intro hx v hv
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hv
    exact ⟨w, hx w hw, rfl⟩

private theorem yMain_layeredWalk_shift {L : ℕ} (hL : 0 < L) (i j k h : ℤ)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    IsLayeredWalk L (i + k) (j + k) (p.map (latticeShift (vtx (k * L) h)).toHom) ↔
      IsLayeredWalk L i j p := by
  let F := (latticeShift (vtx (k * L) h)).toHom
  have he (d : (latticeGraph 1).Dart) :
      (⟨(F.mapDart d).edge, (F.mapDart d).edge_mem⟩ : Edge 1) =
        edgeShift (vtx (k * L) h) ⟨d.edge, d.edge_mem⟩ := rfl
  change IsLayeredWalk L (i + k) (j + k) (p.map F) ↔ _
  simp only [IsLayeredWalk, Walk.darts_map, List.forall_mem_map, List.pairwise_map, he,
    (yMain_layerOf_shift hL k h _).1, (yMain_layerOf_shift hL k h _).2,
    add_le_add_iff_right, add_lt_add_iff_right]

private theorem yMain_visits_shift {L : ℕ} (hL : 0 < L) (k h : ℤ) (B : Set (Vertex 1))
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    let a := vtx (k * L) h
    VisitsBox L ((fun v => v + a) '' B) (p.map (latticeShift a).toHom) ↔ VisitsBox L B p := by
  dsimp only
  let a := vtx (k * L) h
  let mapD := (latticeShift a).toHom.mapDart
  have hD (d : (latticeGraph 1).Dart) :
      (⟨(mapD d).edge, (mapD d).edge_mem⟩ : Edge 1) = edgeShift a ⟨d.edge, d.edge_mem⟩ := rfl
  unfold VisitsBox
  rw [Walk.darts_map]
  constructor
  · rintro ⟨d', hd', e', he', hn, hi, z', hzd', hze', hz'⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    obtain ⟨e, rfl⟩ := (edgeShift a).surjective e'
    rw [hD, (yMain_layerOf_shift hL k h _).2] at hn
    rw [hD, (yMain_layerOf_shift hL k h _).1, (yMain_layerOf_shift hL k h e).1] at hi
    obtain ⟨z, hz, rfl⟩ := (show z' ∈ (fun v => v + a) '' B from hz')
    obtain ⟨x, hx, hxz⟩ := Sym2.mem_map.mp
      (show z + a ∈ Sym2.map (· + a) d.edge from hzd')
    obtain ⟨y, hy, hyz⟩ := Sym2.mem_map.mp
      (show z + a ∈ Sym2.map (· + a) e.val from hze')
    exact ⟨d, hd, e, (yMain_edgesWithin_shift hL k h B e).mp he', hn, add_right_cancel hi,
      z, add_right_cancel hxz ▸ hx, add_right_cancel hyz ▸ hy, hz⟩
  · rintro ⟨d, hd, e, he, hn, hi, z, hzd, hze, hz⟩
    refine ⟨mapD d, List.mem_map.mpr ⟨d, hd, rfl⟩, edgeShift a e,
      (yMain_edgesWithin_shift hL k h B e).mpr he, ?_, ?_, z + a, ?_, ?_, ⟨z, hz, rfl⟩⟩
    · rw [hD, (yMain_layerOf_shift hL k h _).2]
      exact hn
    · rw [hD, (yMain_layerOf_shift hL k h _).1, (yMain_layerOf_shift hL k h e).1, hi]
    · change z + a ∈ Sym2.map (· + a) d.edge
      exact Sym2.mem_map.mpr ⟨z, hzd, rfl⟩
    · exact Sym2.mem_map.mpr ⟨z, hze, rfl⟩

/-- Translating a channel and its environment together preserves both prescriptions, with the
curve functions and cost offsets fixed in the row coordinates. -/
theorem yMain_prescribes_shift {μ : PtNorm 1} {t r α S H ε : ℝ} {L : ℕ} {i₀ : ℤ} {ℓ : ℕ}
    {y₀ : ℤ} {c : ℕ} {f : Fin c → ℝ → ℝ} {b : Fin c → ℝ} {box : Set (Vertex 1)}
    {ω : Config 1} (hL : 0 < L) (k h : ℤ)
    (hp : ChannelPrescribes μ t r α S H ε L i₀ ℓ y₀ f b box (translate (vtx (k * L) h) ω)) :
    ChannelPrescribes μ t r α S H ε L (i₀ + k) ℓ (y₀ + h) f b
      ((fun v => v + vtx (k * L) h) '' box) ω := by
  let a := vtx (k * L) h
  let F := (latticeShift a).toHom
  have hAnch (s y : ℝ) : latticeShift a (channelAnchor μ t r L i₀ y₀ s y) =
      channelAnchor μ t r L (i₀ + k) (y₀ + h) s y := by
    apply Prod.ext
    · change i₀ * (L : ℤ) + round (s * r) + k * L = (i₀ + k) * L + round (s * r)
      ring
    · funext j
      change y₀ + round _ + h = y₀ + h + round _
      ring
  have hTime (v : Vertex 1) : channelTime L r (i₀ + k) (latticeShift a v) =
      channelTime L r i₀ v := by
    unfold channelTime
    congr 2
    change v.1 + k * L - (i₀ + k) * L = v.1 - i₀ * L
    ring
  have hHeight (v : Vertex 1) : channelHeight μ t r L (i₀ + k) (y₀ + h) (latticeShift a v) =
      channelHeight μ t r L i₀ y₀ v := by
    have he : cutSite L (i₀ + k) (y₀ + h) = cutSite L i₀ y₀ + a := by
      apply Prod.ext
      · change (i₀ + k) * (L : ℤ) = i₀ * L + k * L
        exact add_mul ..
      · rfl
    simp only [channelHeight, he]
    change lineOffset t 0 ((v + a) - (cutSite L i₀ y₀ + a)) / _ = _
    rw [add_sub_add_right_eq_sub]
  have hCost {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
      reducedCost μ t (deriv (slopeCost μ) t) ω (p.map F) =
        reducedCost μ t (deriv (slopeCost μ) t) (translate a ω) p := by
    unfold reducedCost
    rw [walkCost_map_latticeShift]
    change _ - tangentLine μ t _ ((v + a) - (u + a)) = _
    rw [add_sub_add_right_eq_sub]
  have hLayer {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
      IsLayeredWalk L (i₀ + k) (i₀ + k + ℓ) (p.map F) ↔ IsLayeredWalk L i₀ (i₀ + ℓ) p := by
    rw [add_right_comm i₀ k (ℓ : ℤ)]
    exact yMain_layeredWalk_shift hL i₀ (i₀ + ℓ) k h p
  have hClose {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (l : Fin c) :
      (∀ z ∈ (p.map F).support, |channelHeight μ t r L (i₀ + k) (y₀ + h) z -
        f l (channelTime L r (i₀ + k) z)| ≤ ε) ↔
      ∀ z ∈ p.support, |channelHeight μ t r L i₀ y₀ z - f l (channelTime L r i₀ z)| ≤ ε := by
    rw [Walk.support_map, List.forall_mem_map]
    exact forall_congr' fun z => by
      change (_ → |channelHeight μ t r L (i₀ + k) (y₀ + h) (latticeShift a z) -
        f l (channelTime L r (i₀ + k) (latticeShift a z))| ≤ ε) ↔ _
      rw [hHeight, hTime]
  constructor
  · intro l
    obtain ⟨p, hl, hh, hc⟩ := hp.1 l
    rw [← hAnch, ← hAnch]
    exact ⟨p.map F, (hLayer p).mpr hl, (hClose p l).mpr hh, by rwa [hCost]⟩
  · intro u v p
    obtain ⟨u, rfl⟩ := (latticeShift a).surjective u
    obtain ⟨v, rfl⟩ := (latticeShift a).surjective v
    obtain ⟨p, rfl⟩ := (walkShiftEquiv a u v).surjective p
    intro hl hv hc
    change IsLayeredWalk L (i₀ + k) (i₀ + k + ℓ) (p.map F) at hl
    have hvisit := (yMain_visits_shift hL k h box p).mp hv
    change reducedCost μ t (deriv (slopeCost μ) t) ω (p.map F) / _ ≤ _ at hc
    rw [hCost] at hc
    obtain ⟨hu, hv, l, hh, hlower⟩ := hp.2 u v p ((hLayer p).mp hl) hvisit hc
    refine ⟨by rwa [hTime], by rwa [hTime], l, (hClose p l).mpr hh, ?_⟩
    change _ ≤ reducedCost μ t (deriv (slopeCost μ) t) ω (p.map F) / _
    rwa [hCost]

end FPPCurvature
