/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22PlainCompression
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch42BlockDefect
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33NonnormalCode

/-!
# Normality and finite-state independence

Becher, Carton and Heiber, *Finite-state independence*, Theory Comput. Syst. 62 (2018).

* Theorem 2.2 (the characterization of normal streams as the incompressible ones):
  `normal_iff_incompressible`.
* Theorem 4.1 (the join of two independent normal streams is normal): `join_normal`.
  If the join were not normal, the aligned block frequencies of the pair would have a defect
  (`join_not_normal_defect`), and a defect lets the oracle compress the primary stream
  (`block_frequency_defect`), contradicting independence.
-/

@[expose] public section



namespace Agafonov.Becher

/-- A stream is normal exactly when its finite-state compression ratio is one. -/
theorem normal_iff_incompressible : normalIffIncompressibleStatement := by
  intro b hb x
  constructor
  · exact normal_rho_eq_one hb x
  · intro h
    by_contra hn
    have hlt := rho_lt_one_of_not_normal hb x hn
    rw [h] at hlt
    exact lt_irrefl _ hlt

/-- The join of two independent normal streams is normal. -/
theorem join_normal : joinNormalStatement := by
  intro b hb x y hx hy hind
  by_contra hxy
  obtain ⟨r, c, c', d, m, hr, hm, l, l', hll, h1, h2⟩ := join_not_normal_defect hb hy hxy
  have hlt := block_frequency_defect hb x y r hr c c' d m hm l l' hll h1 h2
  rw [hind.1, normal_rho_eq_one hb x hx] at hlt
  exact lt_irrefl _ hlt

end Agafonov.Becher
