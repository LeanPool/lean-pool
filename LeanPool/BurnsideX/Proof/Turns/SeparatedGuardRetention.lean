/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeFragments

/-! # A second literal guard survives an actual free incoming side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A prefix avoiding the first full marker cannot reach the second marker.
The surviving tail and both actual cuts are constructed literally. -/
theorem second_guard_retained_after_avoiding_prefix {α : Type*}
    (cap q P first between guard tail : List α)
    (hcut : cap ++ q = P ++ first ++ between ++ guard ++ tail)
    (havoid : ¬first <:+: cap) :
    ∃ rest : List α, cap ++ rest = P ++ first ∧ rest ≠ [] ∧
      q = rest ++ between ++ guard ++ tail := by
  have hcap : cap <+: cap ++ q := List.prefix_append cap q
  have hfirst : P ++ first <+: cap ++ q :=
    ⟨between ++ guard ++ tail, by simpa only [List.append_assoc] using hcut.symm⟩
  have hshort : cap.length < (P ++ first).length := by
    by_contra hlong
    have hprefix := List.prefix_of_prefix_length_le hfirst hcap (by omega)
    have hinfix : first <:+: P ++ first := ⟨P, [], by simp only [List.append_nil]⟩
    exact havoid (hinfix.trans hprefix.isInfix)
  obtain ⟨rest, hrest⟩ := List.prefix_of_prefix_length_le hcap hfirst hshort.le
  refine ⟨rest, hrest, ?_, ?_⟩
  · intro heq
    have hlen := congrArg List.length hrest
    simp only [heq, List.length_append, List.length_nil, Nat.add_zero] at hlen
    simp only [List.length_append] at hshort
    omega
  · apply List.append_cancel_left (as := cap)
    rw [← hrest] at hcut
    simpa only [List.append_assoc] using hcut

/-- An actual incoming old correction side cannot contain fifteen periods
of a new-rank relator. Thus the second actual fifteen-period guard remains
in its outside suffix, whether or not either guard is an eligible label. -/
theorem second_rank_guard_retained_by_free_incoming_side
    {m n r : ℕ} (hn : 16 ≤ n) (hr : 0 < r)
    (a c e q : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (he : IsPowerFreeModulo n (r - 1) 15 e)
    (P between tail : List (Fin m × Bool))
    (hcut : e.toWord ++ q.toWord = P ++ (List.replicate 15 a.toWord).flatten ++
      between ++ (List.replicate 15 c.toWord).flatten ++ tail) :
    ∃ rest : List (Fin m × Bool),
      e.toWord ++ rest = P ++ (List.replicate 15 a.toWord).flatten ∧ rest ≠ [] ∧
      q.toWord = rest ++ between ++ (List.replicate 15 c.toWord).flatten ++ tail := by
  apply second_guard_retained_after_avoiding_prefix e.toWord q.toWord P
    (List.replicate 15 a.toWord).flatten between (List.replicate 15 c.toWord).flatten tail hcut
  exact (isPowerFreeModulo_iff n (r - 1) 15 e).mp he a
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1
    (relator_not_mem_earlier_of_definition n r (by omega) hr (a ^ n) ha)

/-- The actual right correction triangle therefore constructs the external
second-guard cut in the actual output word. Its selected input/output sides
remain parameters; no triangle shape or eligible sentinel is inferred. -/
theorem second_rank_guard_retained_in_triangle_output
    {m n r : ℕ} (hn : 16 ≤ n) (hr : 0 < r)
    (a c e₁ e₂ e₃ q B : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hTriangle : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (R P between tail outputPrefix : List (Fin m × Bool))
    (hRight : R = e₂.toWord ++ q.toWord)
    (hSource : R = P ++ (List.replicate 15 a.toWord).flatten ++ between ++
      (List.replicate 15 c.toWord).flatten ++ tail)
    (hOutput : B.toWord = outputPrefix ++ e₃.toWord ++ q.toWord) :
    ∃ rest outputHead : List (Fin m × Bool),
      e₂.toWord ++ rest = P ++ (List.replicate 15 a.toWord).flatten ∧ rest ≠ [] ∧
      q.toWord = rest ++ between ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      outputHead = outputPrefix ++ e₃.toWord ++ rest ++ between ∧
      B.toWord = outputHead ++ (List.replicate 15 c.toWord).flatten ++ tail := by
  obtain ⟨rest, hrest, hne, hq⟩ := second_rank_guard_retained_by_free_incoming_side
    hn hr a c e₂ q ha hTriangle.free.2.1 P between tail (hRight.symm.trans hSource)
  refine ⟨rest, outputPrefix ++ e₃.toWord ++ rest ++ between, hrest, hne, hq, rfl, ?_⟩
  simpa only [hq, List.append_assoc] using hOutput

end BurnsideX.Proof
