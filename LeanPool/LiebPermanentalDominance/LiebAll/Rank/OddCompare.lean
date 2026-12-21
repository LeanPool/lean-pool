/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddMass
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddMass
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.Spectator
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddNormalize
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Gain at a prescribed target strip -/
open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

/-- The normalized slice weight times the reflected factors contributed by its mark. -/
@[expose] public def tipWeight (q : ℕ) (J Z : Finset (ℕ × ℕ)) : ℚ :=
  sliceWeight J Z * ∏ y ∈ J, ((q : ℚ) - (boxContent y : ℚ))

/-- The weight transferred between a marked slice and a transverse full strip. -/
@[expose] public def stripGain (q : ℕ) (X Y Z : Finset (ℕ × ℕ)) : ℚ :=
  sliceWeight X Y / (Y.card : ℚ) * tipWeight q X Z *
    (∏ y ∈ Y, ((q : ℚ) + (boxContent y : ℚ))) /
    (tipWeight q Y Z * q.choose Y.card)

private theorem specht_ofReal {m : ℕ} (β : Nat.Partition m) :
    ((spechtChar β 1).re : ℂ) = spechtChar β 1 := by
  rw [spechtChar_one_eq_natCast]
  simp

private theorem strip_specht {s q k : ℕ} (hkq : k ≤ q) (hqs : q ≤ s)
    (γ : Nat.Partition s) (α₀ : Nat.Partition (s - q)) (μ : Nat.Partition (s - k))
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 = q)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 < q)
    (hα₀ : YoungDiagram.ofPartition α₀ = removeDiag (YoungDiagram.ofPartition γ)
      (fullStrip (YoungDiagram.ofPartition γ)))
    {J : Finset (ℕ × ℕ)} (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hJk : J.card = k)
    (hμ : YoungDiagram.ofPartition μ = removeDiag (YoungDiagram.ofPartition γ) J) :
    let Z := fullStrip (YoungDiagram.ofPartition γ)
    let P := (∏ x ∈ Z, ((q : ℝ) - boxContent x)) / s.descFactorial q
    ((tipWeight q J Z : ℝ) : ℂ) * (spechtChar α₀ 1 / spechtChar μ 1) =
      (s.descFactorial k : ℂ) * (P : ℂ) := by
  have h := sliceWeight_mul_spechtChar_ratio hkq hqs γ α₀ μ hrow hcol hα₀ hJ hJk hμ
  dsimp only
  simp only [tipWeight, Complex.ofReal_mul, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
    Rat.cast_natCast, Rat.cast_intCast, Complex.ofReal_div, Complex.ofReal_prod,
    Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ratCast]
  rw [mul_right_comm, h, div_mul_eq_mul_div, mul_div_assoc]

private theorem shape_from_strip {γ : YoungDiagram} {s k : ℕ} (hc : γ.card = s)
    {J : Finset (ℕ × ℕ)} (hJ : IsLegalRemoval γ J) (hk : J.card = k) :
    ∃ μ : Nat.Partition (s-k), YoungDiagram.ofPartition μ = removeDiag γ J := by
  have hcard : (removeDiag γ J).card = s-k := by have := removeDiag_card hJ; omega
  exact ⟨_, YoungDiagram.ofPartition_toPartition hcard⟩

public theorem stripGain_le {n s : ℕ} (γ : Nat.Partition s)
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw' : IsSymT w)
    {X Y : Finset (ℕ × ℕ)} (hX : IsLegalRemoval (YoungDiagram.ofPartition γ) X)
    (hY : IsLegalRemoval (YoungDiagram.ofPartition γ) Y)
    (hx : X.card = 1) (hxy : X ⊆ Y) (hp : 0 < sliceWeight X Y) :
    (stripGain (n+2) X Y (fullStrip (YoungDiagram.ofPartition γ)) : ℝ) *
      sectorMass γ a w (markedContractionFactor (n+2) Y) ≤
      sectorMass γ a w (newtonCoeff (n+2) 1) := by
  let q := n+2
  let γd := YoungDiagram.ofPartition γ
  let Z := fullStrip γd
  have hz := isLegalRemoval_fullStrip γd
  have hγ := YoungDiagram.card_ofPartition γ
  have hcz : Z.card = q := (card_fullStrip γd).trans hw
  have hqs : q ≤ s := by
    have := removeDiag_card hz
    change (removeDiag γd Z).card + Z.card = γd.card at this
    change γd.card = s at hγ
    omega
  have h1 : 1 ≤ Y.card := hx ▸ card_le_card hxy
  have hbq := (card_le_rowLen_of_isLegalRemoval hY).trans hw.le
  have hbs := hbq.trans hqs
  have h1s := h1.trans hbs
  obtain ⟨β,hβ⟩ := shape_from_strip hγ hY rfl
  obtain ⟨μ,hμ⟩ := shape_from_strip hγ hX hx
  obtain ⟨α,hα⟩ := shape_from_strip hγ hz hcz
  have hh : IsHorizStripOver (YoungDiagram.ofPartition β) γd := by
    rw [hβ]; exact isHorizStripOver_removeDiag hY
  have hb : YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition μ := by
    rw [hβ, hμ, ← YoungDiagram.cells_subset_iff, removeDiag_cells hY, removeDiag_cells hX]
    exact sdiff_subset_sdiff Subset.rfl hxy
  have hm : YoungDiagram.ofPartition μ ≤ γd := by
    rw [hμ]; exact (isHorizStripOver_removeDiag hX).1
  have hcmp := marked_strip_compare h1 hbs hbq γ β μ hh hb hm a ha w hw'
  dsimp only at hcmp
  rw [hμ, hβ, sdiff_removeDiag_cells hX, sdiff_removeDiag_cells hY] at hcmp
  let V := ∏ x ∈ Y, ((q : ℚ) + boxContent x)
  let P := (∏ x ∈ Z, ((q : ℝ) - boxContent x)) / s.descFactorial q
  have hP : 0 < P := by
    refine div_pos (prod_pos fun x hx => ?_) (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hqs))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    change i < γd.rowLen 0 at this
    change γd.rowLen 0 = q at hw
    exact_mod_cast (by unfold boxContent; omega :
      (0 : ℤ) < (q : ℤ) - boxContent (γd.colLen i - 1, i))
  let p : ℚ := sliceWeight X Y / Y.card
  have hp' : 0 < (p : ℝ) := Rat.cast_pos.mpr (div_pos hp (by positivity))
  unfold stripGain
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast]
  refine oddCancellation hp' (spechtChar_one_re_pos α) (spechtChar_one_re_pos μ)
    (spechtChar_one_re_pos β)
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h1s))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hbs))
    (by positivity : (0:ℝ) < (((n+1).factorial : ℝ)^s)⁻¹) hP
    (Nat.cast_pos.mpr (Nat.choose_pos hbq)) (by positivity : (0:ℝ) < q)
    (mX := markedNormSq 1 h1s (h1.trans hbq) μ a w)
    (mB := markedNormSq Y.card hbs hbq β a w) ?_ ?_ ?_ ?_ ?_
  · rw [specht_ofReal, specht_ofReal, Complex.ofReal_natCast]
    exact strip_specht (h1.trans hbq) hqs γ α μ hw hc hα hX hx hμ
  · rw [specht_ofReal, specht_ofReal, Complex.ofReal_natCast]
    exact strip_specht hbq hqs γ α β hw hc hα hY rfl hβ
  · rw [Complex.ofReal_ratCast, specht_ofReal, specht_ofReal, Complex.ofReal_natCast]
    exact hcmp
  · simp only [Complex.ofReal_natCast, Complex.ofReal_inv, Complex.ofReal_pow]
    exact mass_one_le γ hc hw.le a ha w hw' h1s μ
  · have h := mass_marked γ hc hw.le a ha w hw' hY hbs hbq β hβ
    simp only [Complex.ofReal_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
      Rat.cast_prod, Rat.cast_add, Rat.cast_natCast, Rat.cast_intCast]
    push_cast at h ⊢
    exact h

end Lieb.Durfee
