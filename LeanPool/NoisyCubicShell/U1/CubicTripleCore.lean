/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTripleRigidity
public import LeanPool.NoisyCubicShell.U1.CubicGroundParity

/-! # Cubic Triple Core -/

@[expose] public section
namespace U1.Chi.Descent
open Finset Module
noncomputable section

/-- Integral height fixes termination and bounds the number of occupied dyadic scales. -/
def siteHeight (p : Site) : ℕ :=
  p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs

theorem siteHeight_nsmul (n : ℕ) (p : Site) : siteHeight (n • p) = n * siteHeight p := by
  simp [siteHeight, nsmul_eq_mul, Int.natAbs_mul, Nat.mul_add]

theorem siteHeight_pos {p : Site} (h : p ≠ 0) : 0 < siteHeight p :=
  by
  contrapose! h
  rcases p with ⟨a, b, c⟩
  simp [siteHeight] at h
  simp [h.1.1, h.1.2, h.2]

/-- Anchor a physical zero triple at its third site; no shell boundary assumption. -/
theorem triple_normalize {p q r : Site} (e : siteM p + siteM q + siteM r = 0) :
    siteM (p - r) + siteM (q - r) + 1 = 0 :=
  by
  apply (mul_eq_zero.mp ?_).resolve_right (siteM_nonzero r)
  rw [add_mul, add_mul, one_mul, ← siteM_add_cubic, ← siteM_add_cubic, sub_add_cancel,
    sub_add_cancel]
  exact e

/--
A normalized three-term relation has either two zero parity displacements or a primitive pair.
-/
theorem normalized_equal_parity {p q : Site} (e : siteM p + siteM q + 1 = 0)
    (epq : siteResidue 1 p = siteResidue 1 q) : siteResidue 1 p = 0 :=
  by
  have h0 : siteResidue 1 (0 : Site) = 0 := rfl
  by_contra h
  have hn : siteResidue 1 p ≠ siteResidue 1 (0 : Site) := by rwa [h0]
  have hl : lo q = lo p := congrArg siteM epq.symm
  have hz : lo 0 = 1 := by simp [lo, h0, siteM]
  have neq : lo p ≠ lo 0 := fun eq => hn (siteM_injective eq)
  have H : (squareIso (hi p) + squareIso (hi q)) • lo p + (1 : Sq) • lo 0 = 0 :=
    by
    rw [add_smul, one_smul, hz, squareFactor, ← hl, squareFactor]
    exact e
  exact one_ne_zero ((LinearIndepOn.pair_iff id neq).mp (parity_pair_independent hn) _ _ H).2

/--
Exact inverse dyadic scaling of an even integral site, valid also for negative coordinates. -/
theorem even_site_halve {p : Site} (he : siteResidue 1 p = 0) :
    p = (2 : ℕ) • siteQuotient 1 p :=
  by
  rcases p with ⟨a, b, c⟩
  simp [siteResidue, resolution] at he
  apply Prod.ext <;> dsimp [siteQuotient, resolution]
  · omega
  · apply Prod.ext <;> dsimp <;> omega

theorem normalized_halve {p q : Site} (e : siteM p + siteM q + 1 = 0)
    (hp : siteResidue 1 p = 0) (hq : siteResidue 1 q = 0) :
    siteM (siteQuotient 1 p) + siteM (siteQuotient 1 q) + 1 = 0 :=
  by
  let f := iterateFrobenius RF 2 1
  have z : siteM (0 : Site) = 1 := by simp [siteM]
  have hs (x : Site) (h : siteResidue 1 x = 0) : siteM x = f (siteM (siteQuotient 1 x)) :=
    by
    change siteM x = siteM (siteQuotient 1 x) ^ ((2 : ℕ) ^ 1)
    simpa only [h, z, one_mul] using shell_label_dyadic_factor 1 x
  apply f.injective
  simpa only [map_add, map_one, map_zero, ← hs p hp, ← hs q hq] using e

/-- Every anchored zero triple is an exact common power-of-two dilation of a
primitive zero triple. The exponent is bounded by the original nonzero displacement. -/
theorem normalized_primitive_core {p q : Site} (hp : p ≠ 0) (e : siteM p + siteM q + 1 = 0) :
    ∃ n : ℕ,
      ∃ a b : Site,
        (siteM a + siteM b + 1 = 0) ∧
          siteResidue 1 a ≠ siteResidue 1 b ∧
            p = (2 ^ n : ℕ) • a ∧ q = (2 ^ n : ℕ) • b ∧ 2 ^ n ≤ siteHeight p :=
  by
  generalize hm : siteHeight p = m
  induction m using Nat.strong_induction_on generalizing p q with
  | ind m ih =>
    by_cases eqpq : siteResidue 1 p = siteResidue 1 q
    · have pp := normalized_equal_parity e eqpq
      have qq := eqpq.symm.trans pp
      have P := even_site_halve pp
      have Q := even_site_halve qq
      have P0 : siteQuotient 1 p ≠ 0 := by
        intro h
        exact hp (P.trans (by rw [h, smul_zero]))
      have hh : siteHeight p = 2 * siteHeight (siteQuotient 1 p) :=
        (congrArg siteHeight P).trans (siteHeight_nsmul _ _)
      have small : siteHeight (siteQuotient 1 p) < m := by have := siteHeight_pos P0; omega
      obtain ⟨n, a, b, ee, ha, ap, bq, bd⟩ :=
        ih (siteHeight (siteQuotient 1 p)) small P0 (normalized_halve e pp qq) rfl
      refine ⟨n + 1, a, b, ee, ha, ?_, ?_, ?_⟩
      · calc
          p = (2 : ℕ) • siteQuotient 1 p := P
          _ = _ := by rw [ap, smul_smul, pow_succ, mul_comm]
      · calc
          q = (2 : ℕ) • siteQuotient 1 q := Q
          _ = _ := by rw [bq, smul_smul, pow_succ, mul_comm]
      · rw [pow_succ]
        omega
    · exact ⟨0, p, q, e, eqpq, by simp, by simp, by have := siteHeight_pos hp; simp; omega⟩

end
end U1.Chi.Descent
