/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.
-- This file extracts the bridge between pair certificates and analytic boxes.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.LeafSound
public import LeanPool.YuHalfStability.QStab.Stage2.PairReduction

/-! # From the three Stage B certified boxes to the pair-box inequality -/

@[expose] public section

namespace QStab.Cert.Pair

open QStab.Sec9

/-- `Good` on the three root boxes of a Stage B cell gives `PairBoxCert`. -/
theorem pairBoxCert_of_good (c : Cell) (q : CellQ) (lo2 h2 : ℕ)
    (hal : (c.alpha : ℝ) = (q.aN : ℝ) / (q.aD : ℝ)) (hla : (c.Lam : ℝ) = (q.lN : ℝ) / (q.lD : ℝ))
    (hmu : (c.mu : ℝ) = (q.mN : ℝ) / (q.mD : ℝ))
    (hd0 : (c.d0 : ℝ) = (lo2 : ℝ) / 2 ^ 64) (hd1 : (c.d1 : ℝ) = ((lo2 : ℝ) + 2 * h2) / 2 ^ 64)
    (g1 : Good (evB1 q) (root12 lo2 h2)) (g2 : Good (evB2 q) (root12 lo2 h2))
    (g3 : Good (evB3 q) (root3 lo2 h2)) : PairBoxCert c := by
  refine ⟨fun u v d h => ?_, fun u v d h => ?_, fun l u d h => ?_⟩
  · obtain ⟨hu0, hu1, hv0, hv1, hd0', hd1'⟩ := h
    have hg := g1 ![u, v, d] (mem_root12 hu0 hu1 hv0 hv1 (hd0 ▸ hd0') (hd1 ▸ hd1'))
    have e : pair1R c u v d = evB1 q ℝ realArith u v d := by
      rw [pair1R, hal, hla, hmu]
      rfl
    rw [e]
    simpa using hg
  · obtain ⟨hu0, hu1, hv0, hv1, hd0', hd1'⟩ := h
    have hg := g2 ![u, v, d] (mem_root12 hu0 hu1 hv0 hv1 (hd0 ▸ hd0') (hd1 ▸ hd1'))
    have e : pair2R c u v d = evB2 q ℝ realArith u v d := by
      rw [pair2R, hal, hla, hmu]
      rfl
    rw [e]
    simpa using hg
  · obtain ⟨hl0, hl1, hu0, hu1, hd0', hd1'⟩ := h
    have hg := g3 ![l, u, d] (mem_root3 hl0 hl1 hu0 hu1 (hd0 ▸ hd0') (hd1 ▸ hd1'))
    have e : pair3R c l u d = evB3 q ℝ realArith l u d := by
      rw [pair3R, hal, hla, hmu]
      rfl
    rw [e]
    simpa using hg

end QStab.Cert.Pair
