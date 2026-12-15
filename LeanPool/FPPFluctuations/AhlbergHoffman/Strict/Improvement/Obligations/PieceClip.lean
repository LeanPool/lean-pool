/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceClipAux

/-!
# Clipping piece costs and summing cap weights

Source: Part V, Section 8.4 and (8.20). Deterministic and generic (no probability, no walk). For a
regular piece let `c` be its
normalized cost and `x_1, …, x_k` its `k ≤ q` normalized links, so `∑ x_i ≤ c`, and let `y = Y + E ≥
0` with `c ≥ -y` (the
negative-part bound (8.13)). With `Q ≥ q + 1`, `T ≥ 0`, `J ≥ 1` and `w = capWeight Q T J`:
(i) `∑ w(x_i) ≤ max(c, -2T) ≤ c + y 1{y > T}` (at every cutoff `M ≥ T`: if all `x_i ≥ -QM`, upper
clipping only lowers the
sum; if one `x_i < -QM` it contributes `-QM` and the other at most `q - 1` entries at most `M` each,
so the clipped sum is at
most `-(Q - q + 1) M ≤ -2M`; average the cutoffs), and `0 ≤ c + y 1{y > T} + 2T` (the empty sum of
an irregular piece
"satisfies the same final bound with an additional `2T`");
(ii) summing over a finite family of retained pieces `A`, of which the pieces of `I ⊆ A` are
irregular (empty list of
links), `∑_A ∑ w(x) ≤ ∑_A c + ∑_A y 1{y > T} + 2 T |I|`, which is (8.20) once `∑_{i ∉ R} c_i ≤ ε_n
N` and the tail
sum is bounded by `H_N(T)`.
The real numbers `x_i` are the values `link/β` (`.toReal`; the links are finite almost surely,
`link_lt_top` and
`link_negPart_mean`). Uses `capWeight`, `capClip_eq_clamp` (`Core/Cap.lean`).
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- The clipped sum of the links of a piece and the cap sum over the retained pieces (Part V,
Section 8.4 and (8.20)).
-/
theorem pieceClip (Q T : ℝ) (J q : ℕ) (hJ : 1 ≤ J) (hT : 0 ≤ T) (hQ : (q : ℝ) + 1 ≤ Q) :
    (∀ (xs : List ℝ) (c y : ℝ), xs.length ≤ q → xs.sum ≤ c → 0 ≤ y → -y ≤ c →
      (xs.map (capWeight Q T J)).sum ≤ max c (-2 * T) ∧
      max c (-2 * T) ≤ c + (if T < y then y else 0) ∧
      0 ≤ c + (if T < y then y else 0) + 2 * T) ∧
    (∀ (A I : Finset ℕ) (xs : ℕ → List ℝ) (c y : ℕ → ℝ), I ⊆ A →
      (∀ i ∈ A, (xs i).length ≤ q ∧ (xs i).sum ≤ c i ∧ 0 ≤ y i ∧ -y i ≤ c i) →
      (∀ i ∈ I, xs i = []) →
      ∑ i ∈ A, ((xs i).map (capWeight Q T J)).sum ≤
        ∑ i ∈ A, c i + ∑ i ∈ A, (if T < y i then y i else 0) + 2 * T * (I.card : ℝ)) := by
  refine ⟨fun xs c y hlen hsum hy hc => ?_, fun A I xs c y hIA hA hI => ?_⟩
  · exact PieceClipAux.piece_part hJ hT hQ xs c y hlen hsum hy hc
  · exact PieceClipAux.family_part hJ hT hQ A I xs c y hIA hA hI

end AhlbergHoffman.Strict.Improvement
