/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PlanarCrossing
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallCrossingAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.WalkPoint
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.ContinuousInterpolation

/-!
# Planar separation for a lattice walk and a tracked road (assembly)

Helper for `wall_crossing`. The polygonal curve of the lattice walk `γ` runs from the left
face to the right face of the rectangle `[w - ρ, w + ρ] × [sLo, sHi]` (in the coordinates
`(T_t, T_{t'})`) inside its horizontal band, and a portion of the road runs from its bottom face to
its top face inside its vertical band. `planarCrossing` gives a common point of the two polygonal
curves, and two unit lattice edges sharing a point share an endpoint.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.WallCrossingAux

/-- The polygonal curve through the lattice points `g k`, affine on each `[k, k + 1]`. -/
noncomputable def polyPt (g : ℤ → ℤ × ℤ) (a : ℝ) : Plane :=
  (1 - (a - (⌊a⌋ : ℤ))) • toPlane (g ⌊a⌋) + (a - (⌊a⌋ : ℤ)) • toPlane (g (⌊a⌋ + 1))

theorem walkPoint_eq_polyPt (p : ParametrizedWalk) : walkPoint p = polyPt p.val.1 := rfl

theorem frac_mem (a : ℝ) : a - (⌊a⌋ : ℤ) ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Int.floor_le a), by linarith [Int.lt_floor_add_one a]⟩

theorem polyPt_int (g : ℤ → ℤ × ℤ) (k : ℤ) : polyPt g k = toPlane (g k) := by
  simp [polyPt]

theorem coord_polyPt (T : Plane ≃L[ℝ] (Fin 2 → ℝ)) (i : Fin 2) (g : ℤ → ℤ × ℤ) (a : ℝ) :
    T (polyPt g a) i =
      Strict.Roads.interpolateSequence (fun k => T (toPlane (g k)) i) a := by
  simp [polyPt, Strict.Roads.interpolateSequence]

theorem continuous_coord_polyPt (T : Plane ≃L[ℝ] (Fin 2 → ℝ)) (i : Fin 2) (g : ℤ → ℤ × ℤ) :
    Continuous (fun a => T (polyPt g a) i) := by
  simp only [coord_polyPt]
  exact Strict.Roads.continuous_interpolateSequence _

/-- The polygonal curve stays in a slab that contains all of its lattice points. -/
theorem coord_polyPt_mem (T : Plane ≃L[ℝ] (Fin 2 → ℝ)) (i : Fin 2) (g : ℤ → ℤ × ℤ) (lo hi : ℝ)
    (hg : ∀ k, lo < T (toPlane (g k)) i ∧ T (toPlane (g k)) i < hi) (a : ℝ) :
    T (polyPt g a) i ∈ Icc lo hi := by
  rw [coord_polyPt]
  have h := convex_comb_bounds (T (toPlane (g ⌊a⌋)) i) (T (toPlane (g (⌊a⌋ + 1))) i)
    _ (frac_mem a)
  exact ⟨(le_min (hg _).1.le (hg _).1.le).trans h.1, h.2.trans (max_le (hg _).2.le (hg _).2.le)⟩

theorem fin_two_cases {t t' : Fin 2} (h : t ≠ t') (k : Fin 2) : k = t ∨ k = t' := by
  revert t t' k; decide

/-- The vertices of a walk, extended constantly past its ends. -/
def vert {a b : ℤ × ℤ} (γ : grid.Walk a b) (k : ℤ) : ℤ × ℤ := γ.getVert k.toNat

theorem vert_edge {a b : ℤ × ℤ} (γ : grid.Walk a b) {k : ℤ} (hk : 0 ≤ k) :
    vert γ k = vert γ (k + 1) ∨ grid.Adj (vert γ k) (vert γ (k + 1)) := by
  have h1 : (k + 1).toNat = k.toNat + 1 := by omega
  simp only [vert, h1]
  by_cases h : k.toNat < γ.length
  · exact Or.inr (γ.adj_getVert_succ h)
  · exact Or.inl ((γ.getVert_of_length_le (not_lt.1 h)).trans
      (γ.getVert_of_length_le (by omega)).symm)

/-- Planar separation of a lattice walk and a tracked road, `wall_crossing` in a general form. -/
theorem wall_crossing_aux (T : Plane ≃L[ℝ] (Fin 2 → ℝ)) (t t' : Fin 2) (htt : t ≠ t')
    (w ρ sLo sHi : ℝ) (p : ParametrizedWalk)
    (hstrip : ∀ u : ℝ, |T (walkPoint p u) t - w| ≤ ρ)
    (hspan : ∃ uLo uHi : ℝ, T (walkPoint p uLo) t' ≤ sLo ∧ sHi ≤ T (walkPoint p uHi) t')
    {a b : ℤ × ℤ} (γ : grid.Walk a b)
    (hbox : ∀ y ∈ γ.support, sLo < T (toPlane y) t' ∧ T (toPlane y) t' < sHi)
    (hleft : T (toPlane a) t < w - ρ) (hright : w + ρ < T (toPlane b) t) :
    ∃ y ∈ γ.support, ∃ j : ℤ, p.val.1 j = y := by
  obtain ⟨uLo, uHi, hLo, hHi⟩ := hspan
  have hmem (k : ℤ) : vert γ k ∈ γ.support := γ.getVert_mem_support _
  let aff : ℝ → ℝ := fun x => uLo + x * (uHi - uLo)
  have haff : Continuous aff := by fun_prop
  have hα : ContinuousOn (fun x => (T (polyPt (vert γ) x) t, T (polyPt (vert γ) x) t'))
      (Icc 0 (γ.length : ℝ)) :=
    ((continuous_coord_polyPt T t _).prodMk (continuous_coord_polyPt T t' _)).continuousOn
  have hβ : ContinuousOn (fun x => (T (walkPoint p (aff x)) t, T (walkPoint p (aff x)) t'))
      (Icc 0 1) := by
    simp only [walkPoint_eq_polyPt]
    exact (((continuous_coord_polyPt T t _).comp haff).prodMk
      ((continuous_coord_polyPt T t' _).comp haff)).continuousOn
  have h0 : polyPt (vert γ) 0 = toPlane a := by
    have := polyPt_int (vert γ) 0
    rw [Int.cast_zero] at this
    rw [this]; simp [vert]
  have hn : polyPt (vert γ) ((γ.length : ℤ) : ℝ) = toPlane b := by
    rw [polyPt_int]; simp [vert]
  obtain ⟨x, hx, y, hy, hxy⟩ := planarCrossing
    (fun x => (T (polyPt (vert γ) x) t, T (polyPt (vert γ) x) t'))
    (fun x => (T (walkPoint p (aff x)) t, T (walkPoint p (aff x)) t')) 0 γ.length 0 1
    (w - ρ) (w + ρ) sLo sHi (Nat.cast_nonneg _) zero_le_one hα hβ
    (by simpa [h0] using hleft.le)
    (by have := hn; push_cast at this; simpa [this] using hright.le)
    (fun x _ => coord_polyPt_mem T t' _ sLo sHi (fun k => hbox _ (hmem k)) x)
    (by simpa [aff] using hLo)
    (by simpa [aff] using hHi)
    (fun x _ => by
      have := abs_le.1 (hstrip (aff x))
      constructor <;> linarith [this.1, this.2])
  have hP : polyPt (vert γ) x = polyPt p.val.1 (aff y) := by
    apply T.injective
    funext k
    rcases fin_two_cases htt k with rfl | rfl
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  have hx0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.2 hx.1
  have key := shared_vertex (vert_edge γ hx0) (Or.inr (p.property.1 ⌊aff y⌋)) (frac_mem x)
    (frac_mem (aff y)) hP
  rcases key with h | h | h | h
  · exact ⟨_, hmem _, _, h.symm⟩
  · exact ⟨_, hmem _, _, h.symm⟩
  · exact ⟨_, hmem _, _, h.symm⟩
  · exact ⟨_, hmem _, _, h.symm⟩

end AhlbergHoffman.Strict.Improvement.WallCrossingAux
