/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Infix
public import Lean.Elab.Tactic.Omega

/-! # Cropping one actual long marked body at a selected correcting cut -/

@[expose] public section

namespace ART

/-- A selected short left cap permits cropping at P while retaining sixteen
periods of the SAME marked body. The remaining outside piece is a prefix of
the SAME correcting side D, hence inherits its freeness when used later. -/
theorem exists_marked_body_crop_at_short_cap {α : Type*}
    (W P D M body T cap : List α) (d : ℕ)
    (hword : W = M ++ body ++ T) (hcut : P ++ D = M ++ cap)
    (hcap : cap <+: body) (hshort : cap.length < 15 * d)
    (hlong : 31 * d < body.length) :
    ∃ E v : List α, E <+: D ∧ v <:+ body ∧
      16 * d ≤ v.length ∧ W = P ++ E ++ v ++ T := by
  have hP : P <+: W := by
    obtain ⟨tail, htail⟩ := hcap
    refine ⟨D ++ tail ++ T, ?_⟩
    calc
      P ++ (D ++ tail ++ T) = (P ++ D) ++ tail ++ T := by simp only [List.append_assoc]
      _ = (M ++ cap) ++ tail ++ T := by rw [hcut]
      _ = W := by
        rw [List.append_assoc M cap tail, htail]
        exact hword.symm
  have hM : M <+: W := ⟨body ++ T, by simpa only [List.append_assoc] using hword.symm⟩
  by_cases hsize : P.length ≤ M.length
  · obtain ⟨E, hE⟩ := List.prefix_of_prefix_length_le hP hM hsize
    have hD : D = E ++ cap := by
      apply List.append_cancel_left (as := P)
      simpa only [← hE, List.append_assoc] using hcut
    refine ⟨E, body, ⟨cap, hD.symm⟩, List.suffix_refl _, by omega, ?_⟩
    simpa only [← hE, List.append_assoc] using hword
  · obtain ⟨head, hhead⟩ := List.prefix_of_prefix_length_le hM hP (by omega)
    have hcapWord : head ++ D = cap := by
      apply List.append_cancel_left (as := M)
      simpa only [← hhead, List.append_assoc] using hcut
    have hheadBody : head <+: body :=
      (show head <+: cap from ⟨D, hcapWord⟩).trans hcap
    obtain ⟨v, hv⟩ := hheadBody
    have hlen := congrArg List.length hv
    have hcaplen := congrArg List.length hcapWord
    simp only [List.length_append] at hlen hcaplen
    refine ⟨[], v, List.nil_prefix, ⟨head, hv⟩, by omega, ?_⟩
    simpa only [← hhead, ← hv, List.nil_append, List.append_nil, List.append_assoc] using hword

end ART
