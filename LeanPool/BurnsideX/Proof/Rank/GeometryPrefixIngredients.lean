/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerFrames

/-! # The old prefix cap and winner endpoint localization

The inherited prefix triangle first gives a quantitative old-normal-form
bound. Actual winner normalization on that smaller margin is then localized
to a terminal seam. Neither statement assumes the new prefix triangle law.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

include hm hn hbound hr hprev in
/-- Higher, the inherited prefix cap adds less than fifteen periods to an
occurrence. The literal old cap and canonical ambient are retained, so this
is a quantitative fragment assertion rather than new-rank prefix existence. -/
theorem rank_old_prefix_normal_form_bound
    (hset : RankCanonicalSetHypotheses m n (r + 1))
    (A a p₀ e₁ e₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃) :
    ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 61) (rankCanonicalForm n r a) := by
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hp₀a : p₀.toWord <+: a.toWord := ⟨e₁.toWord, hboundary.left.symm⟩
  have hp₀A : p₀.toWord <:+: A.toWord := (hp₀a.trans ha).isInfix
  have hbounded := not_hasLargeRankPower_of_infix (hset.bounded A hA) hp₀A
  have hcap := not_hasLargeRankPower_append_powerFreeModulo_cap m n hm hn hbound
    (r + 1) (by omega) hprevCore ((n : ℚ) / 2 + 46) p₀ e₃
      (rankCanonicalForm n r a) hboundary.output hbounded
        (by simpa only [Nat.add_sub_cancel] using (IsCanonicalTriangle.free hboundary.triangle).2.2)
  simpa only [show (n : ℚ) / 2 + 46 + 15 = (n : ℚ) / 2 + 61 by ring] using hcap

include hm hn hbound hr hprev in
/-- Higher, the endpoint form of winner locality. All changed occurrences
are confined to the terminal affected block. The free output seam is an
actual literal part of the supplied winner output; raw-side freeness is
left to the inverse-product cut comparison. -/
theorem exists_rank_prefix_winner_terminal_seam
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hproducts : RankProductGeometryHypotheses m n (r + 1) triangles)
    (hset : RankCanonicalSetHypotheses m n (r + 1))
    (A a p₀ e₁ e₃ W : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n (r + 1) (rankCanonicalForm n r a) W) :
    ∃ p M₁ M₃ : FreeGroup (Fin m),
      a.toWord = p.toWord ++ M₁.toWord ∧ W.toWord = p.toWord ++ M₃.toWord ∧
      p.toWord <+: p₀.toWord ∧ IsPowerFreeModulo n (r + 1) 15 M₃ := by
  obtain ⟨p, M₁, M₃, hframe⟩ := exists_rank_prefix_winner_frame a p₀ W
    ⟨e₁.toWord, hboundary.left.symm⟩
  have hfree : IsPowerFreeModulo n (r + 1) 15 M₃ := by
    apply (isPowerFreeModulo_iff n (r + 1) 15 M₃).mpr
    intro b hb hnot hpower
    have hbad := rank_primitive_power_exponent_lt_in_prefix_winner_middle m n hm hn hbound
      r hr triangles hprev hnormal hproducts hset A a p₀ e₁ e₃ W p M₁ M₃
      hA ha hboundary hwinner hframe b hb hnot 15 hpower
    omega
  exact ⟨p, M₁, M₃, hframe.left, hframe.word, hframe.retained_prefix, hfree⟩

end BurnsideX.Proof
