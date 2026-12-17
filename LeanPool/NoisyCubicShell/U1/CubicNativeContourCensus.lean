/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallComponentRealize
public import LeanPool.NoisyCubicShell.U1.ContourSupportCensus

/-! # Cubic Native Contour Census -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section

/-- A label for an integer step of coordinate size at most one. -/
abbrev CubicUnitStep :=
  Fin 3 × Fin 3 × Fin 3

/-- Decode a three-coordinate index as a lattice displacement with each coordinate in `[-1, 1]`. -/
def cubicUnitVector (i : CubicUnitStep) : Site :=
  ((i.1 : ℤ) - 1, (i.2.1 : ℤ) - 1, (i.2.2 : ℤ) - 1)

theorem all_cubicShort_one (d : Site) (hd : cubicShort 1 d) :
    ∃ i : CubicUnitStep, cubicUnitVector i = d :=
  by
  have he (x : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) : ∃ i : Fin 3, (i : ℤ) - 1 = x :=
    by
    have hh := Int.toNat_of_nonneg (show 0 ≤ x + 1 by omega)
    refine ⟨⟨(x + 1).toNat, by omega⟩, ?_⟩
    change ((x + 1).toNat : ℤ) - 1 = x
    omega
  obtain ⟨i, hi⟩ := he d.1 (hd .x)
  obtain ⟨j, hj⟩ := he d.2.1 (hd .y)
  obtain ⟨k, hk⟩ := he d.2.2 (hd .z)
  exact ⟨(i, j, k), Prod.ext hi (Prod.ext hj hk)⟩

/-- At most 54 choices, including both check types and the 27 short directions. -/
def torusCubicNeighbors (N : ℕ) (a : TypedTorusCheck N) : Finset (TypedTorusCheck N) :=
  (univ : Finset (Bool × CubicUnitStep)).image
    (fun i => (i.1, a.2 + torusProject N (cubicUnitVector i.2)))

theorem torusCubicNeighbors_card (N : ℕ) (a : TypedTorusCheck N) :
    (torusCubicNeighbors N a).card ≤ 54 :=
  by
  apply (card_image_le).trans
  simp [CubicUnitStep, Fintype.card_prod]

theorem torusShortEdge_in_neighbors (N : ℕ) (a b : TypedTorusCheck N)
    (h : shortTorusCheckEdge N a b) : b ∈ torusCubicNeighbors N a :=
  by
  obtain ⟨d, hd, he⟩ := h
  obtain ⟨i, hi⟩ := all_cubicShort_one d hd
  exact mem_image.mpr ⟨(b.1, i), mem_univ _, Prod.ext rfl (by rw [hi, ← he])⟩

theorem shortTorusCheckEdge_symm (N : ℕ) :
    ∀ ⦃a b⦄, shortTorusCheckEdge N a b → shortTorusCheckEdge N b a :=
  by
  intro a b h
  obtain ⟨d, hd, he⟩ := h
  refine ⟨-d, ?_, ?_⟩
  · intro i
    have hh := hd i
    rw [cubicAxis_neg]
    omega
  · rw [map_neg, he, add_neg_cancel_right]

/-- Actual typed torus connected contour supports of mass s containing one root
are bounded by 54^(2(s−1)), uniformly in period. -/
theorem torusRootedContour_census (N : ℕ) (a : TypedTorusCheck N) (s : ℕ)
    (X : Finset (Finset (TypedTorusCheck N)))
    (hX :
      ∀ S ∈ X,
        S.card = s ∧
          a ∈ S ∧
            ∀ b ∈ S,
              Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ shortTorusCheckEdge N x y) a
                b) :
    X.card ≤ 54 ^ (2 * (s - 1)) :=
  rooted_support_census (shortTorusCheckEdge_symm N) (torusCubicNeighbors N) 54
    (torusShortEdge_in_neighbors N) (torusCubicNeighbors_card N) a s X hX

/-- The common graph ignores inactive sites: their zero check values cannot
increase the rooted contour census. -/
theorem torusComponent_is_short_connected (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (a b : TypedTorusCheck N) (hb : b ∈ torusSyndromeComponent N s a) :
    Relation.ReflTransGen
      (fun x y =>
        x ∈ torusSyndromeComponent N s a ∧
          y ∈ torusSyndromeComponent N s a ∧ shortTorusCheckEdge N x y)
      a b :=
  by
  classical
  have hpath := (mem_filter.mp hb).2
  induction hpath with
  | refl => exact .refl
  | @tail x y hpre hedge ih =>
    obtain ⟨hx, hy, p, hxp, hyp⟩ := hedge
    have hxm : x ∈ torusSyndromeComponent N s a :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hpre⟩
    exact (ih hxm).tail ⟨hxm, hb, torusIncidentChecks_short_edge N p x y hxp hyp⟩

end
end U1.Chi
