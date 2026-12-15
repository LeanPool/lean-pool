/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FirstLevels
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OrderedPiecesAux

/-!
# Ordered coarse pieces

Source: Part V, Lemma 8.2 and Section 8.2 (statement Part V, Lemma 8.2, proof Part V, Section 8.2).
Deterministic geometry, written in the coordinates of
the proof. Let `E = [e₁ e₂]` where `e₁, e₂` are the boundary generators of the pointed cone `𝒞₂`,
normalized by `h(e_j) = 1`;
`p_i = (p_i¹, p_i²)` are the coordinates of the cut `x_i` in the basis `(e₁, e₂)` (so `h(x_i) = p_i¹
+ p_i²`) and
`q_i` those of the center `z_i` associated to the initial cut `x_i`. The hypotheses are exactly the
quantitative content of
the first paragraph of the proof, with the constants named:
* `K > 0` is the scale of the cuts (`K/2 ≤` max-distance between successive cuts in `(A,B)`
coordinates `≤ C K`);
* `C'` bounds `|Δp_i^r|` at every step, "uniformly by bounded coordinate conversion" (`i < m`);
* at a good step (displacement in `𝒞₁`, which lies strictly inside `𝒞₂`): `Δp_i^r ≥ κ K` (`r = 1,
2`, `κ > 0` may depend on the
  margin of `𝒞₁` in `𝒞₂`) and `Δh_i = Δp_i¹ + Δp_i² ≥ c K` (`c > 0` from `h(z) ≥ c |z|` on cones
  near `𝒞`, independent of the
  enlargement);
* `H₀` bounds `|q_i - p_i|` in each coordinate (the center is within a fixed `H₀` of the cut).
The bad steps are the indices of `bad` (displacement outside `𝒞₁`); nothing is assumed of them but
the bound `C'`.
Conclusion. There is a rule `ρ` (a function of the cuts and of the bad set alone, fixed before any
`m`, `p`, `bad` or `q`:
it keeps a good step when both first-crossing intervals of (8.5) have length at least half of the
step) giving
a set `R = ρ m p bad ⊇ bad` with `|R| ≤ (1 + 4 C'/κ) |bad|` (the paper's `C_rem = 1 + 4 C'/κ`), and
for every choice of
centers the retained centers (`i < m`, `i ∉ R`):
(i) are in `𝒞₂`-order up to the error `H = 2 C' K + 2 H₀`: `q_j - q_i ≥ -H (1, 1)` for `i < j`;
(ii) compare with the initial and terminal cuts up to `C' K + H₀`: `q_i - p_0 ≥ -(C'K + H₀)(1,1)`
and `p_m - q_i ≥ -(C'K + H₀)(1,1)`;
(iii) have multiplicity at most `1 + 4 (C' K + 2 H₀)/(c K)` (a center occurring many times has
representatives whose coordinate
sums lie in an interval of length `2 C' K + 4 H₀` and increase by `≥ cK/2` per retained step).
`H` and the multiplicity bound do not involve `κ`: this is "uniform as the final cones narrow". If
there are no retained
steps all assertions are vacuous.
Uses `firstLevels`. The passage from cones to the constants `κ, c, C'` is compactness and
homogeneity (Part V, Section 8.2).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

/-- Choosing ordered pieces (Lemma 8.3): the removed set, the pairwise order of retained centers,
the comparison with the
endpoints and the multiplicity (Part V, Lemma 8.2 and Section 8.2). -/
theorem orderedPieces (K κ c C' H₀ : ℝ) (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c) (hC' : 0 < C')
    (hH₀ : 0 ≤ H₀) :
    ∃ ρ : ℕ → (ℕ → ℝ × ℝ) → Finset ℕ → Finset ℕ,
      ∀ (m : ℕ) (p : ℕ → ℝ × ℝ) (bad : Finset ℕ), bad ⊆ Finset.range m →
        (∀ i < m, |(p (i + 1)).1 - (p i).1| ≤ C' * K ∧ |(p (i + 1)).2 - (p i).2| ≤ C' * K) →
        (∀ i < m, i ∉ bad → κ * K ≤ (p (i + 1)).1 - (p i).1 ∧ κ * K ≤ (p (i + 1)).2 - (p i).2 ∧
          c * K ≤ ((p (i + 1)).1 - (p i).1) + ((p (i + 1)).2 - (p i).2)) →
        bad ⊆ ρ m p bad ∧ ρ m p bad ⊆ Finset.range m ∧
        ((ρ m p bad).card : ℝ) ≤ (1 + 4 * C' / κ) * (bad.card : ℝ) ∧
        ∀ q : ℕ → ℝ × ℝ, (∀ i < m, |(q i).1 - (p i).1| ≤ H₀ ∧ |(q i).2 - (p i).2| ≤ H₀) →
          (∀ i ∈ Finset.range m \ ρ m p bad, ∀ j ∈ Finset.range m \ ρ m p bad, i < j →
            -(2 * C' * K + 2 * H₀) ≤ (q j).1 - (q i).1 ∧ -(2 * C' * K + 2 * H₀) ≤ (q j).2 - (q i).2)
            ∧
          (∀ i ∈ Finset.range m \ ρ m p bad,
            -(C' * K + H₀) ≤ (q i).1 - (p 0).1 ∧ -(C' * K + H₀) ≤ (q i).2 - (p 0).2 ∧
            -(C' * K + H₀) ≤ (p m).1 - (q i).1 ∧ -(C' * K + H₀) ≤ (p m).2 - (q i).2) ∧
          ∀ z : ℝ × ℝ, (((Finset.range m \ ρ m p bad).filter (fun i => q i = z)).card : ℝ) ≤
            1 + 4 * (C' * K + 2 * H₀) / (c * K) := by
  refine ⟨OrderedPiecesAux.rule, ?_⟩
  intro m p bad hbad h1 h2
  exact OrderedPiecesAux.main hK hκ hc hC' hH₀ hbad h1 h2

end AhlbergHoffman.Strict.Improvement
