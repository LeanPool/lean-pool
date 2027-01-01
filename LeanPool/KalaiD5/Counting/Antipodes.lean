/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Geometry.Polar

/-!
# Antipodal faces and evenness of `f_i(P)`

* `CentralAt.neg_ne_self`: negation has no fixed point among the nonempty proper faces of a
  polytope centred at `0`, since a face `F = -F` contains the midpoint `0` of `x` and `-x`.
* `natCard_rank_neg`, `faceCount_neg`: negation preserves the number of faces of each rank, from
  `Face.mapAffineEquiv` and `Face.rank_mapAffineEquiv`.
* `CentralAt.even_natCard_rank`: for `1 ≤ k ≤ dim P`, the number of faces of rank `k` is even,
  as `F ↦ -F` is a fixed-point-free involution (the part for `P` itself).
* `PolytopeSet.faceCount_eq_of_finrank_eq_five`: `s(P) = 2 (f_0 + f_2 + f_4) - 1` for a
  five-polytope, from `PolytopeSet.euler_five` (the dimension-five analogue of
  `faceCount_eq_of_finrank_eq_four`).
* `CentralAt.faceCount_mod_four`: `s(P) ≡ 3 (mod 4)` for a centrally symmetric five-polytope.

No polarity enters; the corresponding statement for the polar is proved elsewhere.
-/

@[expose] public section

open Set Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-! ### Negation has no fixed proper face -/

/-- Negation has no fixed point among the nonempty proper faces of a set centred at `0`: a face
`F = -F` contains `x` and `-x`, hence their midpoint `0`, hence is all of `P`. -/
theorem CentralAt.neg_ne_self (hc : CentralAt 0 P) {F : Set E} (hF : IsFaceOf F P)
    (hne : F.Nonempty) (hFP : F ≠ P) : -F ≠ F := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have hx' : -x ∈ F := by rw [← h]; simpa using hx
  have h0 : (0 : E) ∈ F := by
    have := hF.convex hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa using this
  exact hFP (hc.eq_of_zero_mem hF h0)

/-! ### Negation preserves the face counts -/

/-- Negation as an affine equivalence. -/
private noncomputable abbrev negAffine (E : Type*) [AddCommGroup E] [Module ℝ E] : E ≃ᵃ[ℝ] E :=
  (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toAffineEquiv

private theorem negAffine_image (G : Set E) : negAffine E '' G = -G := by
  ext x
  simp

/-- Negation preserves the number of faces of each rank. -/
theorem natCard_rank_neg (G : Set E) (k : ℕ) :
    Nat.card {K : Face (-G) // K.rank = k} = Nat.card {K : Face G // K.rank = k} := by
  have key : ∀ H : Set E, negAffine E '' G = H →
      Nat.card {K : Face H // K.rank = k} = Nat.card {K : Face G // K.rank = k} := by
    rintro H rfl
    refine (Nat.card_congr ((Face.mapAffineEquiv (P := G) (negAffine E)).toEquiv.subtypeEquiv
      fun F ↦ ?_)).symm
    exact (Face.rank_mapAffineEquiv (negAffine E) F ▸ Iff.rfl)
  exact key _ (negAffine_image G)

/-- Negation preserves the face count. -/
theorem faceCount_neg (G : Set E) : faceCount (-G) = faceCount G := by
  rw [← negAffine_image, faceCount_image_affineEquiv]

/-! ### Evenness -/

/-- A fixed-point-free involution forces an even cardinality. -/
private theorem even_natCard_of_involutive {α : Type*} {f : α → α} (hf : Function.Involutive f)
    (hfix : ∀ x, f x ≠ x) : Even (Nat.card α) := by
  classical
  rcases finite_or_infinite α with hfin | hinf
  · have := Fintype.ofFinite α
    have h := Equiv.Perm.card_fixedPoints_modEq (f := (f : Function.End α)) (p := 2) (n := 1)
      (hp := ⟨Nat.prime_two⟩) (by
        funext x
        exact hf x)
    have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
      have : IsEmpty (Function.fixedPoints f) := ⟨fun ⟨x, hx⟩ ↦ hfix x hx⟩
      exact Fintype.card_of_isEmpty
    rw [h0, Nat.modEq_zero_iff_dvd] at h
    rw [Nat.card_eq_fintype_card]
    exact even_iff_two_dvd.2 h
  · rw [Nat.card_eq_zero_of_infinite]
    exact ⟨0, rfl⟩

/-- **Evenness of `f_i(P)`**: for `1 ≤ k ≤ dim P`,
the faces of rank `k` of a polytope centred at `0` come in antipodal pairs `{G, -G}`. The
corresponding statement for the polar needs polarity. -/
theorem CentralAt.even_natCard_rank (hc : CentralAt 0 P) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Module.finrank ℝ (vectorSpan ℝ P)) :
    Even (Nat.card {G : Face P // G.rank = k}) := by
  let f : {G : Face P // G.rank = k} → {G : Face P // G.rank = k} := fun G ↦
    ⟨⟨-(G.val : Set E), hc.isFaceOf_neg G.val.isFaceOf⟩,
      (Face.rank_eq_of_coe_eq_neg (F := G.val) rfl).trans G.property⟩
  refine even_natCard_of_involutive (f := f) (fun G ↦ ?_) fun G h ↦ ?_
  · refine Subtype.ext (SetLike.coe_injective ?_)
    exact neg_neg (G.val : Set E)
  · have hG : (G.val : Set E).Nonempty :=
      ne_empty_iff_nonempty.1 fun h0 ↦ by
        have := (Face.rank_eq_zero_iff G.val).2 h0
        omega
    refine hc.neg_ne_self G.val.isFaceOf hG (fun hGP ↦ ?_) (congrArg (fun K ↦ (K.val : Set E)) h)
    have := Face.rank_eq_finrank_vectorSpan_add_one G.val hG
    have hGP' : (G.val : Set E) = P := hGP
    rw [hGP'] at this
    omega

/-! ### The face count of a five-polytope -/

/-- The nonempty faces of a five-polytope are those of rank `1` to `6`. -/
private theorem faceCount_eq_sum_natCard_rank_five (hX : PolytopeSet P)
    (h : Module.finrank ℝ (vectorSpan ℝ P) = 5) :
    faceCount P = ∑ k ∈ Finset.Icc 1 6, Nat.card {K : Face P // K.rank = k} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face P)
  have hcard : ∀ k, Nat.card {K : Face P // K.rank = k} =
      (Finset.univ.filter fun K : Face P ↦ K.rank = k).card := fun k ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hne : ∀ K : Face P, (K : Set E).Nonempty ↔ K.rank ≠ 0 := fun K ↦ by
    rw [Ne, Face.rank_eq_zero_iff, ← Ne, ← ne_empty_iff_nonempty]
  have h1 : faceCount P = (Finset.univ.filter fun K : Face P ↦ K.rank ≠ 0).card := by
    rw [faceCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [hne]
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := Face.rank) (t := Finset.Icc 1 6)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcard, Finset.filter_filter]
    congr 1
    ext K
    have := (Finset.mem_Icc.1 hk).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro K hK
    have := Face.rank_le hX K
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    rw [Finset.mem_Icc]
    omega

/-- **The face count of a five-polytope**:
`s(P) = 2 (f_0 + f_2 + f_4) - 1`, where `f_i` is the number of faces of rank `i + 1`. This
follows from Euler's relation `f_0 - f_1 + f_2 - f_3 + f_4 = 2` (`euler_five`) and the single face
of rank `6`. -/
theorem PolytopeSet.faceCount_eq_of_finrank_eq_five (hX : PolytopeSet P)
    (h : Module.finrank ℝ (vectorSpan ℝ P) = 5) :
    (faceCount P : ℤ) = 2 * (Nat.card {K : Face P // K.rank = 1} +
      Nat.card {K : Face P // K.rank = 3} + Nat.card {K : Face P // K.rank = 5}) - 1 := by
  have hne : P.Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by
      rw [h0, vectorSpan_empty, finrank_bot] at h; exact absurd h (by norm_num)
  have h6 : Nat.card {K : Face P // K.rank = 6} = 1 := natCard_rank_eq_finrank_add_one hX hne h
  have hE := hX.euler_five h
  rw [faceCount_eq_sum_natCard_rank_five hX h]
  rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
  simp [Finset.sum_insert, h6]
  linarith

/-- **The face-count parity**: a
centrally symmetric five-polytope has `s(P) ≡ 3 (mod 4)`, since `f_0`, `f_2`, `f_4` are even. -/
theorem CentralAt.faceCount_mod_four (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (h5 : Module.finrank ℝ (vectorSpan ℝ P) = 5) : faceCount P % 4 = 3 := by
  have h1 := hc.even_natCard_rank (k := 1) le_rfl (by omega)
  have h3 := hc.even_natCard_rank (k := 3) (by norm_num) (by omega)
  have h5' := hc.even_natCard_rank (k := 5) (by norm_num) (by omega)
  have hs := hP.faceCount_eq_of_finrank_eq_five h5
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h3
  obtain ⟨c, hc'⟩ := h5'
  rw [ha, hb, hc'] at hs
  omega

end KalaiD5
