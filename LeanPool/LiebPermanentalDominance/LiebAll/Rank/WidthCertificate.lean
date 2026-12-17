/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Jensen
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Corners

/-! # Width certificates using simultaneous comparisons at fixed removal size -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The normalized positive product in the width comparison. -/
@[expose] def posVal (q r : ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  (∏ x ∈ S, ((r : ℚ) + 2*q - 1 + boxContent x)) / up r S.card

/-- The normalized reflected product in the width comparison. -/
@[expose] def negVal (q : ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  (∏ x ∈ S, ((q : ℚ) - 1 + boxContent x)) / down q S.card

/-- The width-comparison gain at a given coefficient and removal. -/
@[expose] def widthGain (q r : ℕ) (S : Finset (ℕ × ℕ))
    (k : ℕ) : ℚ :=
  let i := S.card
  let t := q-i
  negVal q S * i.factorial * (i.choose k : ℚ)^2 *
    ((2*q-1 : ℕ) : ℚ) / ((2*q-1-i : ℕ) : ℚ) *
    ((2*q+t-1).choose i : ℚ) / ((2*q-1).choose i : ℚ) /
    (up r k * reflCoeff S k q * (q-k).choose t)

/-- A nonnegative allocation witnessing the width bound for the specified diagram. -/
@[expose] def WidthCertificate (γ : YoungDiagram) (q r : ℕ) : Prop :=
  ∃ a : ℚ, ∃ p : ℕ → ℕ → ℚ, 0 ≤ a ∧ a ≤ 1 ∧ (∀ i k, 0 ≤ p i k) ∧
    (∀ k ∈ Ico 1 q, a + ∑ i ∈ Icc (k+1) q, p i k ≤ 1) ∧
    ∀ S, IsLegalRemoval γ S → 0 < S.card → Even S.card →
      negVal q S ≤ a * posVal q r S +
        ∑ k ∈ Ico 1 S.card, p S.card k * widthGain q r S k

end LiebAll.Rank
