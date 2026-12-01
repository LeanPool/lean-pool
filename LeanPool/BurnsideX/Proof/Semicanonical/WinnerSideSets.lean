/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Semicanonical.SixSideSets
public import LeanPool.BurnsideX.Proof.Semicanonical.LetterCommutation
public import LeanPool.BurnsideX.ART.Word.CyclicContexts

/-! # The two finite word sets in the winner tie break are distinct

The proof uses one full period to exclude opposite orientations, parity to
exclude a relator square, and literal single-letter commutation for the last
case. This local argument is independent of the current-rank construction.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The two six-word sets attached to a partition of an odd relator cannot
coincide. The middle words contain at least one period. The length hypothesis
on `v` is unnecessary: equality of the sets itself forces equal middle lengths.
-/
theorem winner_side_word_sets_ne {m : ℕ} (n r : ℕ) (hn : Odd n)
    (hnpos : 0 < n) (hr : 2 ≤ r) (a : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r)
    (u v c d : List (Fin m × Bool))
    (hframe : (a ^ n).toWord = u ++ d ++ FreeGroup.invRev v ++ c)
    (hc : c.length ≤ 1) (hd : d.length ≤ 1)
    (hulen : a.toWord.length ≤ u.length) :
    ({u, FreeGroup.invRev u, c ++ u, u ++ d,
      FreeGroup.invRev u ++ FreeGroup.invRev c,
      FreeGroup.invRev d ++ FreeGroup.invRev u} : Finset (List (Fin m × Bool))) ≠
    {v, FreeGroup.invRev v, FreeGroup.invRev c ++ v, v ++ FreeGroup.invRev d,
      FreeGroup.invRev v ++ c, d ++ FreeGroup.invRev v} := by
  intro hset
  obtain ⟨haprim, hacyc⟩ := root_properties_of_pow_mem_relators n r hnpos (by omega) a ha
  have hword := word_pow_of_cyclicallyReduced a hacyc n
  have huPrefix : u <+: (a ^ n).toWord :=
    ⟨d ++ FreeGroup.invRev v ++ c, by simpa only [List.append_assoc] using hframe.symm⟩
  have huPower : u <:+: (List.replicate n a.toWord).flatten := by
    rw [← hword]
    exact huPrefix.isInfix
  have hivPower : FreeGroup.invRev v <:+: (List.replicate n a.toWord).flatten := by
    rw [← hword]
    exact ⟨u ++ d, c, hframe.symm⟩
  have huRight : u ∈ ({v, FreeGroup.invRev v, FreeGroup.invRev c ++ v,
      v ++ FreeGroup.invRev d, FreeGroup.invRev v ++ c,
      d ++ FreeGroup.invRev v} : Finset (List (Fin m × Bool))) := by
    rw [← hset]
    simp
  have hvLeft : v ∈ ({u, FreeGroup.invRev u, c ++ u, u ++ d,
      FreeGroup.invRev u ++ FreeGroup.invRev c,
      FreeGroup.invRev d ++ FreeGroup.invRev u} : Finset (List (Fin m × Bool))) := by
    rw [hset]
    simp
  have hule : u.length ≤ v.length := six_side_words_min_length u c d v hvLeft
  have horient : u = v ∨ u = FreeGroup.invRev v :=
    six_side_words_minimal_eq v (FreeGroup.invRev c) (FreeGroup.invRev d) u
      (by simpa only [FreeGroup.invRev_invRev] using huRight) hule
  rcases horient with huv | huv
  · exact haprim.ne_one (eq_one_of_inverse_period_overlap a u n n huPower
      (by simpa only [huv] using hivPower) hulen)
  have hv : v = FreeGroup.invRev u := by rw [huv, FreeGroup.invRev_invRev]
  rw [hv, FreeGroup.invRev_invRev] at hframe hset
  have haPrefix : a.toWord <+: u := by
    have hp : a.toWord <+: (a ^ n).toWord := by
      rw [hword]
      simpa only [List.replicate_one, List.flatten_singleton] using
        flatten_replicate_prefix a.toWord (show 1 ≤ n by omega)
    exact List.prefix_of_prefix_length_le hp huPrefix hulen
  have hnoSquare : ∀ e : List (Fin m × Bool),
      (a ^ n).toWord ≠ (u ++ e) ++ (u ++ e) := by
    intro e heq
    apply haprim.odd_pow_ne_square n hn hnpos (FreeGroup.mk (u ++ e))
    calc
      a ^ n = FreeGroup.mk (a ^ n).toWord := FreeGroup.mk_toWord.symm
      _ = FreeGroup.mk ((u ++ e) ++ (u ++ e)) := congrArg FreeGroup.mk heq
      _ = FreeGroup.mk (u ++ e) ^ 2 := by rw [pow_two, FreeGroup.mul_mk]
  have hdouble : (List.replicate (n + n) a.toWord).flatten =
      (a ^ n).toWord ++ (a ^ n).toWord := by
    simp only [List.replicate_add, List.flatten_append, ← hword]
  have hnoInverse : ∀ x : List (Fin m × Bool),
      x <:+: (a ^ n).toWord ++ (a ^ n).toWord →
      FreeGroup.invRev x <:+: (a ^ n).toWord ++ (a ^ n).toWord →
      a.toWord.length ≤ x.length → False := by
    intro x hx hix hlen
    apply haprim.ne_one
    exact eq_one_of_inverse_period_overlap a x (n + n) (n + n)
      (by rw [hdouble]; exact hx) (by rw [hdouble]; exact hix) hlen
  have hW : (a ^ n).toWord <:+: (a ^ n).toWord ++ (a ^ n).toWord :=
    List.infix_append_left
  have hud : u ++ d <:+: (a ^ n).toWord :=
    ⟨[], u ++ c, by simpa only [List.nil_append, List.append_assoc] using hframe.symm⟩
  have huc : u ++ c <:+: (a ^ n).toWord :=
    ⟨u ++ d, [], by simpa only [List.append_nil, List.append_assoc] using hframe.symm⟩
  have hdu : d ++ u <:+: (a ^ n).toWord :=
    ⟨u, c, by simpa only [List.append_assoc] using hframe.symm⟩
  cases d with
  | nil =>
    cases c with
    | nil =>
      apply hnoSquare []
      simpa only [List.append_nil] using hframe
    | cons γ cs =>
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at hc
        omega)
      subst cs
      have hx : [γ] ++ u ∈ ({FreeGroup.invRev u, u,
          FreeGroup.invRev [γ] ++ FreeGroup.invRev u,
          FreeGroup.invRev u ++ FreeGroup.invRev [], u ++ [γ],
          [] ++ u} : Finset (List (Fin m × Bool))) := by
        rw [← hset]
        simp
      have hxW : [γ] ++ u <:+: (a ^ n).toWord ++ (a ^ n).toWord := by
        refine ⟨u ++ [] ++ u, [] ++ u ++ [γ], ?_⟩
        simp only [hframe, List.append_assoc]
      have hxlen : a.toWord.length ≤ ([γ] ++ u).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx | hx | hx
      · have h := congrArg List.length hx
        simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length] at h
        omega
      · have h := congrArg List.length hx
        simp only [List.length_append, List.length_singleton] at h
        omega
      · apply hnoInverse ([γ] ++ u) hxW ?_ hxlen
        have hi : FreeGroup.invRev ([γ] ++ u) = u ++ [γ] := by
          rw [hx, FreeGroup.invRev_append, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev]
        rw [hi]
        exact huc.trans hW
      · have h := congrArg List.length hx
        simp only [List.length_append, List.length_singleton, List.length_nil,
          FreeGroup.invRev_length] at h
        omega
      · exact not_append_singleton_commute_of_higher_rank_period n r hnpos hr a ha u γ haPrefix
          hx.symm
      · have h := congrArg List.length hx
        simp only [List.length_append, List.length_singleton, List.length_nil] at h
        omega
  | cons δ ds =>
    have hds : ds = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_cons] at hd
      omega)
    subst ds
    have hx : u ++ [δ] ∈ ({FreeGroup.invRev u, u,
        FreeGroup.invRev c ++ FreeGroup.invRev u,
        FreeGroup.invRev u ++ FreeGroup.invRev [δ], u ++ c,
        [δ] ++ u} : Finset (List (Fin m × Bool))) := by
      rw [← hset]
      simp
    have hxlen : a.toWord.length ≤ (u ++ [δ]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · have h := congrArg List.length hx
      simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length] at h
      omega
    · have h := congrArg List.length hx
      simp only [List.length_append, List.length_singleton] at h
      omega
    · apply hnoInverse (u ++ [δ]) (hud.trans hW) ?_ hxlen
      have hi : FreeGroup.invRev (u ++ [δ]) = u ++ c := by
        rw [hx, FreeGroup.invRev_append, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev]
      rw [hi]
      exact huc.trans hW
    · apply hnoInverse (u ++ [δ]) (hud.trans hW) ?_ hxlen
      have hi : FreeGroup.invRev (u ++ [δ]) = [δ] ++ u := by
        rw [hx, FreeGroup.invRev_append, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev]
      rw [hi]
      exact hdu.trans hW
    · have hdc : [δ] = c := List.append_cancel_left hx
      apply hnoSquare [δ]
      simpa only [← hdc, List.append_assoc] using hframe
    · exact not_append_singleton_commute_of_higher_rank_period n r hnpos hr a ha u δ haPrefix hx

end BurnsideX.Proof
