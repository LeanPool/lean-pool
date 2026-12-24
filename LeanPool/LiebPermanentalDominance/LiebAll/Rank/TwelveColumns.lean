/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveGain
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveTail
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddPayment
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedSchmidt
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Positivity of width-twelve comparison columns -/
public section
namespace LiebAll.Rank.Twelve
open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix

variable {s : ℕ} {γ : Nat.Partition s}
    {a : (Fin s → Fin 12) → ℂ} {w : (Fin 12 → Fin 12) → ℂ}

theorem mass_add {n : ℕ} {a : (Fin s → Fin (n + 2)) → ℂ}
    {w : (Fin (n + 2) → Fin (n + 2)) → ℂ} (f g : Finset (ℕ × ℕ) → ℚ) :
    sectorMass γ a w (fun S => f S + g S) = sectorMass γ a w f + sectorMass γ a w g := by
  simp only [sectorMass,Rat.cast_add,mul_add,sum_add_distrib]

theorem ordinary_column
    (hc : (YoungDiagram.ofPartition γ).colLen 0 ≤ 10)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = 12)
    (ha : centralProj (d := 12) γ *ᵥ a = a) (hp : IsSymProd w)
    {k : ℕ} (hk : k < 12) (D : ℚ)
    (hd : let Z := fullStrip (YoungDiagram.ofPartition γ)
      (D : ℝ) * (∏ x ∈ Z, ((12 : ℝ) - boxContent x)) *
        (12 : ℕ).choose k ≤ (rootSum 12 k Z) ^ 2) :
    0 ≤ sectorMass γ a w (fun S => newtonCoeff 12 k S - D * newtonCoeff 12 12 S) := by
  have hc' := hc.trans_lt (by decide : 10 < 10+2)
  exact projected_mass_match γ hc' hw a ha w (isSymT_of_isSymProd hp) hk D
    (match_gain γ hc' hw a ha w hp hk D (by simpa using hd))

theorem simple_column
    (hc : (YoungDiagram.ofPartition γ).colLen 0 ≤ 10)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = 12)
    (ha : centralProj (d := 12) γ *ᵥ a = a) (hp : IsSymProd w)
    {k : ℕ} (hk : k < 12) :
    let Z := fullStrip (YoungDiagram.ofPartition γ)
    0 ≤ sectorMass γ a w (fun S => newtonCoeff 12 k S -
      (((12 : ℕ).choose k : ℚ)^2 / reflCoeff Z k 12) * newtonCoeff 12 12 S) := by
  intro Z
  have hs := isLegalRemoval_fullStrip (YoungDiagram.ofPartition γ)
  have ht := small_content hc hw.le hs
  have he : Z.card = 12 := (card_fullStrip _).trans hw
  refine ordinary_column hc hw ha hp hk _ ?_
  apply root_transfer (q := 12) (by simpa using ht)
  have hh := recip_square (boxContent_injOn_of_isLegalRemoval hs) ht (show k ≤ Z.card by omega)
  change ((Z.card.choose k : ℝ)^3 / _) ≤ _ at hh
  rw [he] at hh
  refine le_trans ?_ (by simpa using hh : _ ≤ (recipRoot Z k (12:ℕ))^2)
  push_cast
  exact le_of_eq (by ring)

/-- The net charge of one offer on a removal after accounting for its gain and optional filter. -/
def column (T : Finset ℕ) (b k : ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  (if b = 0 then 1 else filteredCost 12 S) *
    (newtonCoeff 12 k S - gain T b k * newtonCoeff 12 12 S)

theorem column_nonneg
    (hc : (YoungDiagram.ofPartition γ).colLen 0 ≤ 10)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = 12)
    (ha : centralProj (d := 12) γ *ᵥ a = a) (hp : IsSymProd w)
    {b k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 5)
    (hb : b = 0 ∨ b = 1 ∧ 22 ∉ (fullStrip (YoungDiagram.ofPartition γ)).image (shift 12)) :
    0 ≤ sectorMass γ a w (column ((fullStrip (YoungDiagram.ofPartition γ)).image
      (shift 12)) b k) := by
  let α := YoungDiagram.ofPartition γ
  have hs := isLegalRemoval_fullStrip α
  have hz := small_content hc hw.le hs
  rcases hb with rfl | ⟨rfl,he⟩
  · unfold column
    simp only [ite_true,one_mul]
    refine ordinary_column hc hw ha hp (by omega) _ ?_
    apply gain_bound (by decide) (shift_inj (by decide) hc hw.le hs) _ hz
      (boxContent_injOn_of_isLegalRemoval hs) ((card_fullStrip _).trans hw) hk (by omega)
    exact fun x hx => by simpa using (shift_spec (by decide) hc hw.le hs x hx).1
  have hw' := second_row hw he
  have h1 : (stripTail α).rowLen 0 = 12 := (stripTail_rowLen _ _).trans hw'
  have h2 : (stripTail α).colLen 0 ≤ 10 := by rw [tail_col]; exact (Nat.sub_le _ _).trans hc
  have h3 := isLegalRemoval_fullStrip (stripTail α)
  have h4 := boxContent_injOn_of_isLegalRemoval h3
  have h5 := tail_spec hc
  have hi : Set.InjOn (shift 11) (fullStrip (stripTail α)) := by
    intro x hx y hy h
    apply h4 hx hy
    have := h5 x hx
    have := h5 y hy
    omega
  rw [tail_image hw hw']
  refine filtered_schmidt (n := 10) γ (by omega) hw hw' a ha w hp (by omega) _ ?_
  simpa using gain_bound (by decide : 1 ≤ 1) hi h5 (small_content h2 h1.le h3) h4
    ((card_fullStrip _).trans h1) hk (by omega)

end LiebAll.Rank.Twelve
