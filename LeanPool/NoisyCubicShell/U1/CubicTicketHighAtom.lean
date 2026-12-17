/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTicketSpace

/-! # Cubic Ticket High Atom -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A tangent point belongs to the residue window in its negatively oriented enumeration. -/
theorem tangent_mem_reversed_fiber (origin : ℤ) (L n : ℕ) (i : Fin L) :
    (i : ℕ) ∈
      intervalResidueFiber (-origin) L (2 ^ n)
        ((-((origin - (i : ℤ)) % resolution n)) % resolution n) :=
  by
  refine mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩
  change
    (-origin + ((i : ℕ) : ℤ)) % resolution n =
      (-((origin - (i : ℤ)) % resolution n)) % resolution n
  rw [negative_residue_flip]
  congr 1
  ring

/-- The full conditional high atom bound for every realized six-face profile. -/
theorem cubicTicketHigh_atom (n R L : ℕ) (hL : 2 ^ n ≤ L) (q : CubicFace × Site)
    (hq : (profileTicketFiber (cubicTicketProfile n R L) q).Nonempty) :
    1 / ((profileTicketFiber (cubicTicketProfile n R L) q).card : ℝ) ≤
      (2 * ((2 : ℕ) ^ n : ℝ) / (L : ℝ)) ^ 2 :=
  by
  classical
  obtain ⟨⟨f, i, j⟩, h⟩ := hq
  have hp := (mem_filter.mp h).2
  subst q
  let b₁ := ((R : ℤ) - (i : ℤ)) % resolution n
  let b₂ := ((R : ℤ) - (j : ℤ)) % resolution n
  let B := faceHighFiber (R : ℤ) b₁ b₂ L n
  let S := profileTicketFiber (cubicTicketProfile n R L) (cubicTicketProfile n R L (f, i, j))
  have hpos : 0 < resolution n := by unfold resolution; positivity
  have h₁ : 0 ≤ b₁ ∧ b₁ < resolution n :=
    ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  have h₂ : 0 ≤ b₂ ∧ b₂ < resolution n :=
    ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  have hbase : ((i : ℕ), (j : ℕ)) ∈ B :=
    mem_product.mpr ⟨tangent_mem_reversed_fiber _ _ _ i, tangent_mem_reversed_fiber _ _ _ j⟩
  let e : ↥B → ↥S := fun t =>
    let a := (mem_product.mp t.property).1
    let b := (mem_product.mp t.property).2
    let a' : Fin L := ⟨t.val.1, mem_range.mp (mem_filter.mp a).1⟩
    let b' : Fin L := ⟨t.val.2, mem_range.mp (mem_filter.mp b).1⟩
    ⟨(f, a', b'),
      mem_filter.mpr
        ⟨mem_univ _,
          Prod.ext rfl
            (faceHigh_same_residue (cubicFaceAxis f) (cubicFaceNormal R f) R b₁ b₂ L n h₁ h₂
              t.property hbase)⟩⟩
  have he : Function.Injective e := by
    intro t u h'
    have hx := congrArg (fun z : ↥S => ((z.val.2.1 : ℕ), (z.val.2.2 : ℕ))) h'
    exact Subtype.ext hx
  have hcard : B.card ≤ S.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e he
  have hcard' : (B.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  have hB : 0 < (B.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨_, hbase⟩)
  have hP :=
    high_pair_ticket_atom_bound (-(R : ℤ)) (-(R : ℤ)) ((-b₁) % resolution n)
      ((-b₂) % resolution n) L (2 ^ n) (by positivity) hL
      ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
      ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  refine (one_div_le_one_div_of_le hB hcard').trans ?_
  simpa [B, faceHighFiber, Nat.cast_pow] using hP

end
end U1.Chi
