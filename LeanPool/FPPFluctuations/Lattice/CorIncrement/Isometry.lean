/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorMove.Geometry
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Vertical translations and reversal of the integer-chart corridor. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph
open CurvatureVariance.Infra.Percolation (latticeShift)

/-- Reversed corridor cost with a linear tilt at the starting face. -/
noncomputable def corLinearEntry (k N : ℤ) (q : ℝ) (i : ℤ) (ω : Config 1) : EReal :=
  ⨅ j : ℤ, (corTime k 0 N ω (corVtx k 0 j) (corVtx k N i) : EReal) +
    ((q * ((j : ℝ) - i) : ℝ) : EReal)

private theorem corIncrement_edge_mem_iff (k N : ℤ) (d : (latticeGraph 1).Dart) :
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ corStripEdges k 0 N ↔
      (0 ≤ corColumn k d.fst ∧ corColumn k d.fst ≤ N) ∧
      (0 ≤ corColumn k d.snd ∧ corColumn k d.snd ≤ N) ∧
      ¬ (corColumn k d.fst = 0 ∧ corColumn k d.snd = 0) ∧
      ¬ (corColumn k d.fst = N ∧ corColumn k d.snd = N) := by
  have hall (B : Vertex 1 → Prop) :
      (∀ x ∈ (d.edge : Sym2 (Vertex 1)), B x) ↔ B d.fst ∧ B d.snd := by
    constructor
    · exact fun h => ⟨h _ (Sym2.mem_mk_left _ _), h _ (Sym2.mem_mk_right _ _)⟩
    · intro h x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact h.1
      · exact h.2
  simp only [corStripEdges, mem_ofPred_eq, hall, corInStrip, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, h⟩
    exact ⟨ha, hb, fun h₀ => h ⟨0, Or.inl rfl, h₀⟩, fun hN => h ⟨N, Or.inr rfl, hN⟩⟩
  · rintro ⟨ha, hb, h₀, hN⟩
    refine ⟨⟨ha, hb⟩, ?_⟩
    rintro ⟨l, rfl | rfl, h⟩
    · exact h₀ h
    · exact hN h

private theorem corIncrement_time_transport (Φ : latticeGraph 1 ≃g latticeGraph 1)
    (k N : ℤ)
    (hΦ : ∀ (d : (latticeGraph 1).Dart),
      (⟨(Φ.toHom.mapDart d).edge, (Φ.toHom.mapDart d).edge_mem⟩ : Edge 1) ∈ corStripEdges k 0 N ↔
        (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ corStripEdges k 0 N)
    (ω : Config 1) (u v : Vertex 1) :
    corTime k 0 N (transport Φ ω) u v = corTime k 0 N ω (Φ u) (Φ v) := by
  have hwalk (p : (latticeGraph 1).Walk u v) :
      corWalkIn (corStripEdges k 0 N) (p.map Φ.toHom) ↔ corWalkIn (corStripEdges k 0 N) p := by
    constructor
    · intro hp d hd
      exact (hΦ d).mp (hp _ (by rw [Walk.darts_map]; exact List.mem_map_of_mem hd))
    · intro hp d hd
      rw [Walk.darts_map, List.mem_map] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      exact (hΦ d').mpr (hp d' hd')
  refine le_antisymm (le_iInf₂ fun q hq => ?_) (le_iInf₂ fun p hp => ?_)
  · obtain ⟨p, hp⟩ := (walkIsoEquiv Φ u v).surjective q
    change p.map Φ.toHom = q at hp
    subst q
    rw [walkCost_map_iso]
    exact corTimeIn_le_walkCost _ ((hwalk p).mp hq)
  · rw [← walkCost_map_iso]
    exact corTimeIn_le_walkCost _ ((hwalk p).mpr hp)

private theorem corIncrement_time_shift (k N σ : ℤ) (ω : Config 1) (u v : Vertex 1) :
    corTime k 0 N (translate (corVtx k 0 σ) ω) u v =
      corTime k 0 N ω (u + corVtx k 0 σ) (v + corVtx k 0 σ) := by
  refine corIncrement_time_transport (latticeShift (corVtx k 0 σ)) k N (fun d => ?_) ω u v
  rw [corIncrement_edge_mem_iff, corIncrement_edge_mem_iff]
  change ((0 ≤ corColumn k (d.fst + corVtx k 0 σ) ∧ corColumn k (d.fst + corVtx k 0 σ) ≤ N) ∧
    (0 ≤ corColumn k (d.snd + corVtx k 0 σ) ∧ corColumn k (d.snd + corVtx k 0 σ) ≤ N) ∧
    ¬ (corColumn k (d.fst + corVtx k 0 σ) = 0 ∧ corColumn k (d.snd + corVtx k 0 σ) = 0) ∧
    ¬ (corColumn k (d.fst + corVtx k 0 σ) = N ∧ corColumn k (d.snd + corVtx k 0 σ) = N)) ↔ _
  simp only [cor_move_column_add_shift]

theorem corLinearExit_translate_height (k N σ : ℤ) (q : ℝ) (i : ℤ) (ω : Config 1) :
    corLinearExit k N q i (translate (corVtx k 0 σ) ω) = corLinearExit k N q (i + σ) ω := by
  unfold corLinearExit corExit
  conv_rhs => rw [← (Equiv.addRight σ).iInf_comp]
  refine iInf_congr fun j => ?_
  change _ = (corTime k 0 N ω (corVtx k 0 (i + σ)) (corVtx k N (j + σ)) : EReal) +
    ((-(q * (((j + σ : ℤ) : ℝ) - ((i + σ : ℤ) : ℝ))) : ℝ) : EReal)
  simp only [corIncrement_time_shift, cor_move_vtx_add_shift]
  congr 2
  push_cast
  ring

private def corIncrementNegIso : latticeGraph 1 ≃g latticeGraph 1 :=
  signedPermIso (σ := Equiv.refl _) (s := fun _ => -1) (fun _ => Or.inr rfl)

private theorem corIncrementNegIso_apply (u : Vertex 1) : corIncrementNegIso u = -u := by
  change signedPerm (Equiv.refl _) (fun _ => -1) u = -u
  ext j <;> simp [signedPerm, vertexOfCoord, vertexCoord]

private def corIncrementReverseIso (k N : ℤ) : latticeGraph 1 ≃g latticeGraph 1 :=
  corIncrementNegIso.trans (latticeShift (corVtx k N 0))

private theorem corIncrementReverseIso_apply (k N : ℤ) (u : Vertex 1) :
    corIncrementReverseIso k N u = corVtx k N 0 - u := by
  change corIncrementNegIso u + corVtx k N 0 = _
  rw [corIncrementNegIso_apply, sub_eq_neg_add]

private theorem corIncrement_reverse_column (k N : ℤ) (u : Vertex 1) :
    corColumn k (corIncrementReverseIso k N u) = N - corColumn k u := by
  rw [corIncrementReverseIso_apply, corColumn_sub, corColumn_corVtx]

private theorem corIncrement_reverse_vtx (k N l j : ℤ) :
    corIncrementReverseIso k N (corVtx k l j) = corVtx k (N - l) (-j) := by
  rw [corIncrementReverseIso_apply]
  apply corVertex_ext
  · simp only [Prod.fst_sub, corVtx_fst]
    ring
  · simp only [Prod.snd_sub, Pi.sub_apply, corVtx_height, zero_sub]

private theorem corIncrement_time_reverse (k N : ℤ) (ω : Config 1) (u v : Vertex 1) :
    corTime k 0 N (transport (corIncrementReverseIso k N) ω) u v =
      corTime k 0 N ω (corIncrementReverseIso k N u) (corIncrementReverseIso k N v) := by
  refine corIncrement_time_transport _ _ _ (fun d => ?_) ω u v
  rw [corIncrement_edge_mem_iff, corIncrement_edge_mem_iff]
  change ((0 ≤ corColumn k (corIncrementReverseIso k N d.fst) ∧
      corColumn k (corIncrementReverseIso k N d.fst) ≤ N) ∧
    (0 ≤ corColumn k (corIncrementReverseIso k N d.snd) ∧
      corColumn k (corIncrementReverseIso k N d.snd) ≤ N) ∧
    ¬ (corColumn k (corIncrementReverseIso k N d.fst) = 0 ∧
      corColumn k (corIncrementReverseIso k N d.snd) = 0) ∧
    ¬ (corColumn k (corIncrementReverseIso k N d.fst) = N ∧
      corColumn k (corIncrementReverseIso k N d.snd) = N)) ↔ _
  simp only [corIncrement_reverse_column]
  omega

theorem exists_measurePreserving_corLinearEntry_eq_corLinearExit
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (k N : ℤ) :
    ∃ R : Config 1 → Config 1, MeasurePreserving R P P ∧
      ∀ q i ω, corLinearEntry k N q i (R ω) = corLinearExit k N q (-i) ω := by
  refine ⟨transport (corIncrementReverseIso k N),
    IsIIDWeights.measurePreserving_transport hP _, fun q i ω => ?_⟩
  unfold corLinearEntry corLinearExit corExit
  rw [← (Equiv.neg ℤ).iInf_comp]
  refine iInf_congr fun j => ?_
  simp only [corIncrement_time_reverse, corIncrement_reverse_vtx, sub_zero, sub_self,
    Equiv.neg_apply, neg_neg]
  rw [show corTime k 0 N ω (corVtx k N j) (corVtx k 0 (-i)) =
    corTime k 0 N ω (corVtx k 0 (-i)) (corVtx k N j) from corTimeIn_symm _ _ _ _]
  congr 2
  push_cast
  ring

end FPPLattice
