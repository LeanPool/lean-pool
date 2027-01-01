/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import LeanPool.DolevYao1983.Theorem1

/-!
# Theorem 2: doubly verified protocols are insecure

If both users can decrypt some message of a protocol `T`, then `T` is insecure. As in the paper, a
secure `T` is balanced, by Theorem 1, and the reduced form of one of the words `γ` with
`Nᵢ = γ α₁(X, Y)` holds `D_A` and no `E_A`, for `A = X` or `A = Y`. That contradicts Lemma 1.
-/

@[expose] public section

namespace DolevYao1983

open FreeGroup

variable {U : Type*}

/-- If `s` holds `E_a` and no `D_a`, and the reduced form of `γ s` holds no `E_a`, then the reduced
form of `γ` holds `D_a` and no `E_a`. -/
theorem D_mem_of_cancel [DecidableEq U] {a : U} {γ s : List (Op U)} (hs : FreeGroup.IsReduced s)
    (he : E a ∈ s) (hd : D a ∉ s) (h : E a ∉ reduce (γ ++ s)) :
    D a ∈ reduce γ ∧ E a ∉ reduce γ := by
  obtain ⟨P, C, Q, h1, h2, h3⟩ := toWord_mul_eq (FreeGroup.mk γ) (FreeGroup.mk s)
  rw [toWord_mk] at h1 h2
  rw [hs.reduce_eq] at h2
  rw [mul_mk, toWord_mk] at h3
  rw [h3] at h
  simp only [h2, List.mem_append, D_mem_invRev, E_mem_invRev, not_or] at he hd h
  rw [h1]
  simp only [List.mem_append, not_or]
  exact ⟨Or.inr (he.resolve_right h.2), h.1, hd.1⟩

open Protocol

/-- **Theorem 2 of Dolev and Yao (1983).** Every doubly verified protocol is insecure. -/
theorem theorem2 [DecidableEq U] (T : Protocol) (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x)
    (hzy : z ≠ y) (h : T.DoublyVerified x y) : ¬ T.Secure x y z := by
  intro hs
  obtain ⟨hic, hb⟩ := (theorem1 T x y z hxy hzx hzy).1 hs
  obtain ⟨⟨k, hk, hNk⟩, l, hl, -, hNl⟩ := h
  have hmem := T.α_mem _ (T.α.getElem_mem T.α_pos)
  have hred := isReduced_word (T.α_reduced _ (T.α.getElem_mem T.α_pos)) hxy
  -- a message whose reduced form has lost the `E_a` of `α₁(X, Y)` contradicts Lemma 1
  have key : ∀ a, a ≠ z → E a ∈ word (T.α[0]'T.α_pos) x y → D a ∉ word (T.α[0]'T.α_pos) x y →
      ∀ m hm, E a ∉ reduce (T.N x y m hm) → False := by
    intro a haz he hd m hm hN
    obtain ⟨γ, hγ, e⟩ := T.exists_N_eq hxy z m hm
    rw [e] at hN
    obtain ⟨h1, h2⟩ := D_mem_of_cancel hred he hd hN
    exact h2 (lemma1 hxy hb haz hγ h1)
  by_cases hy : E y ∈ word (T.α[0]'T.α_pos) x y
  · refine key y hzy.symm hy (fun hd => ?_) l hl fun he => ?_
    · rcases D_mem_word.1 hd with ⟨-, h⟩ | ⟨h, -⟩
      · exact hxy h
      · exact hmem h
    · simpa [E, D, hxy.symm] using hNl _ he
  · have hx := hic.resolve_right hy
    refine key x hzx.symm hx (fun hd => ?_) k hk fun he => ?_
    · refine not_mem_both hred (a := x) (fun p hp => ?_) hd hx
      rcases mem_word_cases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
      · rfl
      · exact absurd hp hy
      · rfl
      · exact absurd h hmem
    · simpa [E, D, hxy] using hNk _ he

end DolevYao1983
