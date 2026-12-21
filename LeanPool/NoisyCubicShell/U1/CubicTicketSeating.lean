/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTwoScale

/-! # Cubic Ticket Seating -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- Each physical tangent coordinate in the centered window has an exact ticket index. -/
theorem centered_tangent_index (R : ℕ) (x : ℤ) (hx : x ∈ Finset.Icc (-(R : ℤ)) (R : ℤ)) :
    ∃ i : Fin (2 * R + 1), (R : ℤ) - (i : ℤ) = x :=
  by
  have hb := mem_Icc.mp hx
  have he := Int.toNat_of_nonneg (show 0 ≤ (R : ℤ) - x by omega)
  refine ⟨⟨((R : ℤ) - x).toNat, by omega⟩, ?_⟩
  change (R : ℤ) - (((R : ℤ) - x).toNat : ℤ) = x
  omega

theorem cubic_normal_exists (R : ℕ) (ax : Fin 3) (x : ℤ) (hx : x.natAbs = R) :
    ∃ sign : Bool, cubicFaceNormal R (ax, sign) = x :=
  by
  rcases Int.natAbs_eq_iff.mp hx with e | e
  · exact ⟨true, by simp [cubicFaceNormal, e]⟩
  · exact ⟨false, by simp [cubicFaceNormal, e]⟩

/-- Every site in the actual distinct cubic shell is represented by a native face
ticket; this is existence only, since common edge and corner points have multiple tickets. -/
theorem cubicTicketSite_covers_shell (R : ℕ) (p : Site) (hp : p ∈ sites R) :
    ∃ t : CubicTicket (2 * R + 1), cubicTicketSite R (2 * R + 1) t = p :=
  by
  rcases p with ⟨x, y, z⟩
  obtain ⟨hb, hwall⟩ := mem_filter.mp hp
  obtain ⟨hx, hyz⟩ := mem_product.mp hb
  obtain ⟨hy, hz⟩ := mem_product.mp hyz
  obtain ⟨i, hi⟩ := centered_tangent_index R x hx
  obtain ⟨j, hj⟩ := centered_tangent_index R y hy
  obtain ⟨k, hk⟩ := centered_tangent_index R z hz
  rcases hwall with h | h | h
  · obtain ⟨sg, hs⟩ := cubic_normal_exists R 0 x h
    refine ⟨((0, sg), j, k), ?_⟩
    change (cubicFaceNormal R (0, sg), (R : ℤ) - (j : ℤ), (R : ℤ) - (k : ℤ)) = (x, y, z)
    rw [hs, hj, hk]
  · obtain ⟨sg, hs⟩ := cubic_normal_exists R 1 y h
    refine ⟨((1, sg), i, k), ?_⟩
    change ((R : ℤ) - (i : ℤ), cubicFaceNormal R (1, sg), (R : ℤ) - (k : ℤ)) = (x, y, z)
    rw [hs, hi, hk]
  · obtain ⟨sg, hs⟩ := cubic_normal_exists R 2 z h
    refine ⟨((2, sg), i, j), ?_⟩
    change ((R : ℤ) - (i : ℤ), (R : ℤ) - (j : ℤ), cubicFaceNormal R (2, sg)) = (x, y, z)
    rw [hs, hi, hj]

/-- Seat each distinct physical site on one chosen face, which prevents multiplet
edge and corner tickets from altering the actual subset count. -/
def seatCubicSite (R : ℕ) : ↥(sites R) ↪ CubicTicket (2 * R + 1)
    where
  toFun p := (cubicTicketSite_covers_shell R p.val p.property).choose
  inj' := fun p q e => by
    apply Subtype.ext
    exact
      (cubicTicketSite_covers_shell R p.val p.property).choose_spec.symm.trans
        ((congrArg (cubicTicketSite R (2 * R + 1)) e).trans
          (cubicTicketSite_covers_shell R q.val q.property).choose_spec)

theorem seatCubicSite_exact (R : ℕ) (p : ↥(sites R)) :
    cubicTicketSite R (2 * R + 1) (seatCubicSite R p) = p.val :=
  (cubicTicketSite_covers_shell R p.val p.property).choose_spec

end
end U1.Chi
