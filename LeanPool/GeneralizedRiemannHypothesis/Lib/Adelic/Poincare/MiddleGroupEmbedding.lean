/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Bruhat.BigCell

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation
(known result; see Lib.Adelic.Poincare.BesselSubgroup).

Set-up used by: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation.

This file: Block embedding of U(k) onto the reductive part H of the Bessel subgroup. -/

@[expose] public section

namespace GRH

open Matrix

attribute [local simp] Matrix.mul_apply splitGram

attribute [local simp←] Matrix.ext_iff

/-- The embedding of the unitary group of the identity form on A^κ into the unitary group of the
whole space with middle form `Shape.middleGram` N,
acting on X₀ and fixing the other basis vectors. -/
@[local simp, simps! -isSimp apply_coe_val] noncomputable def toBesselH {A} [CommRing A] [StarRing
  A] (𝔰 : Shape) (N : A) := ((Units.map
  ⟨⟨(Matrix.fromBlocks 1 0 0 <| ·.fromBlocks 0 0 1 |>.fromBlocks 0 0 1), by simp⟩, by simp⟩).comp
  (U 1).subtype).codRestrict (𝔰.middleGram N).G (by simp [↓mem_U, middleGram])

variable {A : Type} [CommRing A] [StarRing A] {𝔰} {N : A}

@[simp] lemma toBesselH_mem u : toBesselH 𝔰 N u ∈ besselH := by aesop_cat

lemma exists_toBesselH_eq {h} (hh : h ∈ besselH) (hN : IsUnit N := by simp) : ∃ u, h =
  toBesselH 𝔰 N u := by
  let M := h.val.val
  let T := (𝔰.middleGram N).splitGram
  have fixedColumn i j (small : floorOf j < 𝔰.n) :
      M i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j :=
    floorGroup_apply hh i j (.inr small)
  have fixedRow i j (small : floorOf i < 𝔰.ϱ) :
      M i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j :=
    floorGroup_apply hh i j (.inl ⟨small.trans (Nat.lt_succ_self _), small⟩)
  have atZ i : M i 𝔰.z = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i 𝔰.z :=
    fixedColumn i _ (by simp [Shape.z, Shape.n])
  have gramAtZ i : T 𝔰.z i = if i = 𝔰.z then -N else 0 := by
    rcases i with i | ((i | ⟨⟩) | i) <;> simp [T, Shape.z, middleGram]
  have form : Mᴴ * T * M = T := h.property
  have rowZ j (different : j ≠ 𝔰.z) : M 𝔰.z j = 0 := by
    have left i : (Mᴴ * T) 𝔰.z i = T 𝔰.z i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 𝔰.z]
      · simp [conjTranspose_apply, atZ]
      · intro a _ ne
        simp [conjTranspose_apply, atZ, ne]
      · simp
    have entry := congrFun₂ form 𝔰.z j
    rw [Matrix.mul_apply, Finset.sum_eq_single 𝔰.z] at entry
    · have zero : (-N) * M 𝔰.z j = 0 := by simpa [left, gramAtZ, different] using entry
      exact (hN.neg.mul_right_eq_zero.1 zero)
    · intro a _ ne
      simp [left, gramAtZ, ne]
    · simp
  let X := M.submatrix 𝔰.indexX₀ 𝔰.indexX₀
  let B : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := Matrix.fromBlocks (1 : Matrix _ _ A) 0 0
    (X.fromBlocks 0 0 1 |>.fromBlocks 0 0 1)
  have decomposition : M = B := by
    ext i j
    rcases j with j | ((j | ⟨⟩) | j)
    · rw [fixedColumn i (.inl j) (j.isLt.trans (Nat.lt_succ_self _))]
      rcases i with i | ((i | ⟨⟩) | i) <;> simp [B]
    · rcases i with i | ((i | ⟨⟩) | i)
      · rw [fixedRow (.inl i) _ i.isLt]
        simp [B]
      · rfl
      · exact rowZ (𝔰.indexX₀ j) (by simp [Shape.z])
      · rw [fixedRow (.inr (.inr i)) _ i.isLt]
        simp [B]
    · rw [atZ i]
      rcases i with i | ((i | ⟨⟩) | i) <;> simp [B, Shape.z]
    · rw [fixedColumn i (.inr (.inr j)) (j.isLt.trans (Nat.lt_succ_self _))]
      rcases i with i | ((i | ⟨⟩) | i) <;> simp [B]
  have unitary : Xᴴ * X = 1 := by
    have preserve : Bᴴ * T * B = T := decomposition ▸ form
    ext i j
    simpa [B, T, middleGram, fromBlocks_conjTranspose, fromBlocks_multiply, -Matrix.mul_apply]
      using congrFun₂ preserve (𝔰.indexX₀ i) (𝔰.indexX₀ j)
  refine ⟨U.of (by simp) X (by simpa using unitary), ?_⟩
  apply Subtype.ext
  apply Units.ext
  exact decomposition


lemma exists_besselU_mul_toBesselH [TraceOne A] [IsHermUnit (𝔰.middleGram N).splitGram] {s} (h :
  s ∈ besselS) (hN : IsUnit N := by simp) :
  ∃ u ∈ besselU, ∃ g, s = u * toBesselH 𝔰 N g := by grind [mem_besselS, exists_toBesselH_eq]

end GRH
