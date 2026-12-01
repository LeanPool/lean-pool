/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.RotationPowers
public import Mathlib.Tactic.Ring

/-! # Literal cyclic cuts and the two midpoint letters -/

@[expose] public section

namespace ART

/-- A period aligned at a common cut starts at the compensating cyclic
offset. Whole-cycle additions to the offset do not change its literal word. -/
theorem profile_period_eq_rotate_of_cut {α : Type*} (W V : List α)
    (p q x cycles : ℕ) (hphase : V.rotate q = W.rotate p)
    (hcut : x + q = W.length * cycles + p) : V = W.rotate x := by
  apply List.rotate_injective q
  dsimp only
  rw [hphase, List.rotate_rotate, hcut, ← List.rotate_rotate, List.rotate_length_mul]

/-- Reversing orientation changes the compensating cut's sign. The exact
integer lift is expressed using nonnegative cuts and a whole-cycle addition. -/
theorem profile_period_eq_inverse_rotate_of_cut {α : Type*} (W V : List (α × Bool))
    (p q x cycles : ℕ) (hphase : V.rotate q = (FreeGroup.invRev W).rotate p)
    (hcut : x + p = W.length * cycles + q) : V = FreeGroup.invRev (W.rotate x) := by
  cases W with
  | nil =>
    have hnil : V.rotate q = [] := by simpa only [FreeGroup.invRev_empty, List.rotate_nil] using
        hphase
    have hV : V = [] := List.rotate_eq_nil_iff.mp hnil
    simp only [hV, List.rotate_nil, FreeGroup.invRev_empty]
  | cons a W =>
    let d := (a :: W).length
    have hdpos : 0 < d := by simp only [d, List.length_cons]; omega
    have hmod : x % d < d := Nat.mod_lt x hdpos
    have hcomplete : d - x % d + x = d * (x / d + 1) := by
      calc
        _ = d - x % d + (x % d + d * (x / d)) := by rw [Nat.mod_add_div]
        _ = d + d * (x / d) := by omega
        _ = _ := by ring
    have hwhole (k : ℕ) : (FreeGroup.invRev (a :: W)).rotate (d * k) = FreeGroup.invRev
        (a :: W) := by
      simpa only [FreeGroup.invRev_length, d] using List.rotate_length_mul (FreeGroup.invRev
          (a :: W)) k
    apply List.rotate_injective q
    dsimp only
    rw [hphase, invRev_rotate, List.rotate_rotate]
    change (FreeGroup.invRev (a :: W)).rotate p =
      (FreeGroup.invRev (a :: W)).rotate (d - x % d + q)
    apply List.rotate_injective x
    dsimp only
    rw [List.rotate_rotate, List.rotate_rotate]
    have hfirst : p + x = d * cycles + q := by change x + p = d * cycles + q at hcut; omega
    have hsecond : d - x % d + q + x = d * (x / d + 1) + q := by omega
    rw [hfirst, hsecond, ← List.rotate_rotate, hwhole, ← List.rotate_rotate, hwhole]

/-- Split the cyclic word at the midpoints of two pairs of endpoint cuts.
Their sums differ by the whole word length. The two midpoint intervals have
length zero or one, and the complementary central segments have equal
length and contain the requested period when the cycle has four periods. -/
theorem exists_word_midpoint_profile_frame {α : Type*} (W : List (α × Bool))
    (startSum period : ℕ) (hperiod : 0 < period) (hlarge : 4 * period ≤ W.length) :
    ∃ u v c d : List (α × Bool),
      W.rotate ((startSum + 1) / 2) = u ++ d ++ FreeGroup.invRev v ++ c ∧
      c.length = startSum % 2 ∧ d.length = (startSum + W.length) % 2 ∧
      c.length ≤ 1 ∧ d.length ≤ 1 ∧
      u.length = (startSum + W.length) / 2 - (startSum + 1) / 2 ∧
      v.length = u.length ∧ period ≤ u.length := by
  let ulen := (startSum + W.length) / 2 - (startSum + 1) / 2
  let clen := startSum % 2
  let dlen := (startSum + W.length) % 2
  have hbalance : 2 * ulen + dlen + clen = W.length := by dsimp only [ulen, clen, dlen]; omega
  have hubig : period ≤ ulen := by dsimp only [ulen]; omega
  let Z := W.rotate ((startSum + 1) / 2)
  let u := Z.take ulen
  let rest₁ := Z.drop ulen
  let d := rest₁.take dlen
  let rest₂ := rest₁.drop dlen
  let w := rest₂.take ulen
  let c := rest₂.drop ulen
  have hZlen : Z.length = W.length := List.length_rotate _ _
  have hulen : u.length = ulen := by
    simp only [u, List.length_take, hZlen, min_eq_left (by omega : ulen ≤ W.length)]
  have hrest₁len : rest₁.length = W.length - ulen := by simp only [rest₁, List.length_drop, hZlen]
  have hdlen : d.length = dlen := by
    simp only [d, List.length_take, hrest₁len, min_eq_left (by omega : dlen ≤ W.length - ulen)]
  have hrest₂len : rest₂.length = W.length - ulen - dlen := by
    simp only [rest₂, List.length_drop, hrest₁len]
  have hwlen : w.length = ulen := by
    simp only [w, List.length_take, hrest₂len,
      min_eq_left (by omega : ulen ≤ W.length - ulen - dlen)]
  have hclen : c.length = clen := by simp only [c, List.length_drop, hrest₂len]; omega
  have hsplit : Z = u ++ d ++ w ++ c := by
    calc
      _ = u ++ rest₁ := (List.take_append_drop ulen Z).symm
      _ = u ++ (d ++ rest₂) := congrArg (u ++ ·) (List.take_append_drop dlen rest₁).symm
      _ = u ++ (d ++ (w ++ c)) := congrArg (fun t => u ++ (d ++ t))
        (List.take_append_drop ulen rest₂).symm
      _ = _ := by simp only [List.append_assoc]
  refine ⟨u, FreeGroup.invRev w, c, d, ?_, hclen, hdlen, ?_, ?_, hulen, ?_, ?_⟩
  · simpa only [FreeGroup.invRev_invRev] using hsplit
  · dsimp only [clen] at hclen
    omega
  · dsimp only [dlen] at hdlen
    omega
  · simp only [FreeGroup.invRev_length, hwlen, hulen]
  · simpa only [hulen] using hubig

end ART
