/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTopAuxRoad

/-! # Extracting an admissible crossing from a horizontal lattice word -/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Improvement.LinkLtTopAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- Two tracked walls contain the endpoints of an admissible subword. -/
theorem extract_crossing (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j k : ℤ)
    (p p' : ParametrizedWalk) (R : ℝ) (hR : R / (n : ℝ) ≤ (g.s : ℝ) / 1000)
    (h0 : ∀ u : ℝ, |scaledCoords g n (walkPoint p u) 0 - (j : ℝ) * (1 - (g.s : ℝ)^2)| ≤
      3 * ((g.s : ℝ) / 1000))
    (hs0 : ∀ lo hi : ℝ, ∃ uLo uHi : ℝ,
      scaledCoords g n (walkPoint p uLo) 1 ≤ lo ∧ hi ≤ scaledCoords g n (walkPoint p uHi) 1)
    (h1 : ∀ u : ℝ, |scaledCoords g n (walkPoint p' u) 0 - ((j + 1 : ℤ) : ℝ) * (1 - (g.s : ℝ)^2)| ≤
      3 * ((g.s : ℝ) / 1000))
    (hs1 : ∀ lo hi : ℝ, ∃ uLo uHi : ℝ,
      scaledCoords g n (walkPoint p' uLo) 1 ≤ lo ∧ hi ≤ scaledCoords g n (walkPoint p' uHi) 1)
    (a b : ℤ × ℤ) (γ : grid.Walk a b)
    (hγ : WordBounds (coordHom g n 0)
      ((j : ℝ) * (1 - (g.s : ℝ)^2) - backAllowance g / 2)
      (((j : ℝ) + 1) * (1 - (g.s : ℝ)^2) + backAllowance g / 2) (R / n) γ)
    (hy : ∀ v ∈ γ.support, |coordHom g n 1 v - rowHeight g k| ≤ R / n)
    (ha : coordHom g n 0 a ≤ (j : ℝ) * (1 - (g.s : ℝ)^2) - backAllowance g / 2 + R / n)
    (hb : ((j : ℝ) + 1) * (1 - (g.s : ℝ)^2) + backAllowance g / 2 - R / n ≤ coordHom g n 0 b) :
    ∃ (i i' : ℤ) (δ : grid.Walk (p.val.1 i) (p'.val.1 i')), IsAdmissibleCrossing g n φ j k δ := by
  classical
  have hs := WallStripAux.s_pos_real g
  have hs' := WallStripAux.s_lt_real g
  let lo := rowHeight g k - bandWidth g - 1
  let hi := rowHeight g k + bandWidth g + 1
  have hbox : ∀ v ∈ γ.support, lo < scaledCoords g n (toPlane v) 1 ∧
      scaledCoords g n (toPlane v) 1 < hi := by
    intro v hv
    have h := abs_le.1 (hy v hv)
    rw [scaledCoords_vertex]
    dsimp [lo, hi, bandWidth]
    constructor <;> linarith
  have hleft0 : scaledCoords g n (toPlane a) 0 <
      (j : ℝ) * (1 - (g.s : ℝ)^2) - 3 * ((g.s : ℝ) / 1000) := by
    rw [scaledCoords_vertex]
    dsimp [backAllowance] at ha
    linarith
  have hright1 : ((j + 1 : ℤ) : ℝ) * (1 - (g.s : ℝ)^2) + 3 * ((g.s : ℝ) / 1000) <
      scaledCoords g n (toPlane b) 0 := by
    rw [scaledCoords_vertex]
    push_cast
    dsimp [backAllowance] at hb
    linarith
  have hleft1 : scaledCoords g n (toPlane a) 0 <
      ((j + 1 : ℤ) : ℝ) * (1 - (g.s : ℝ)^2) - 3 * ((g.s : ℝ) / 1000) := by
    push_cast
    nlinarith [sq_nonneg (g.s : ℝ)]
  obtain ⟨v1, hv1, i1, he1⟩ := WallCrossingAux.wall_crossing_aux (scaledCoords g n) 0 1
    (by decide) (((j + 1 : ℤ) : ℝ) * (1 - (g.s : ℝ)^2)) (3 * ((g.s : ℝ) / 1000)) lo hi
    p' h1 (hs1 lo hi) γ hbox hleft1 hright1
  let δ := γ.takeUntil v1 hv1
  have hδsub : δ.support.Sublist γ.support := (γ.support_takeUntil_prefix_support hv1).sublist
  have hright0 : (j : ℝ) * (1 - (g.s : ℝ)^2) + 3 * ((g.s : ℝ) / 1000) <
      scaledCoords g n (toPlane v1) 0 := by
    have h := abs_le.1 (h1 (i1 : ℝ))
    rw [WallStripAux.walkPoint_intCast, he1] at h
    push_cast at h
    nlinarith [sq_nonneg (g.s : ℝ)]
  obtain ⟨v0, hv0, i0, he0⟩ := WallCrossingAux.wall_crossing_aux (scaledCoords g n) 0 1
    (by decide) ((j : ℝ) * (1 - (g.s : ℝ)^2)) (3 * ((g.s : ℝ) / 1000)) lo hi
    p h0 (hs0 lo hi) δ (fun v hv => hbox v (hδsub.subset hv)) hleft0 hright0
  let ε := δ.dropUntil v0 hv0
  have hεsub : ε.support.Sublist γ.support :=
    (δ.support_dropUntil_suffix_support hv0).sublist.trans hδsub
  have hε := hγ.sublist hεsub
  let result : grid.Walk (p.val.1 i0) (p'.val.1 i1) := ε.copy he0.symm he1.symm
  refine ⟨i0, i1, result, ?_⟩
  have hres : result.support = ε.support := SimpleGraph.Walk.support_copy _ _ _
  constructor
  · intro v hv
    have hvε : v ∈ ε.support := by rwa [hres] at hv
    have hu := hε.1 v hvε
    have hvy := abs_le.1 (hy v (hεsub.subset hvε))
    simp only [uyCoord_eq]
    change |coordHom g n 1 v - rowHeight g k| ≤ bandWidth g ∧
      (j : ℝ) * (1 - (g.s : ℝ)^2) - backAllowance g ≤ coordHom g n 0 v ∧
      coordHom g n 0 v ≤ ((j : ℝ) + 1) * (1 - (g.s : ℝ)^2) + backAllowance g
    rw [abs_le]
    dsimp [bandWidth, backAllowance] at *
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro i₁ i₂ hij
    simp only [uyCoord_eq]
    change coordHom g n 0 result.support[i₁] - backAllowance g ≤ coordHom g n 0 result.support[i₂]
    have hpw : result.support.Pairwise (fun v w => coordHom g n 0 v - 2 * (R / n) ≤ coordHom g n 0
      w) := by
      rw [hres]; exact hε.2
    rcases lt_or_eq_of_le hij with hij | hij
    · have h := List.pairwise_iff_getElem.1 hpw i₁.val i₂.val i₁.isLt i₂.isLt hij
      dsimp [backAllowance]
      linarith
    · rw [hij]
      dsimp [backAllowance]
      linarith

end AhlbergHoffman.Strict.Improvement.LinkLtTopAux
