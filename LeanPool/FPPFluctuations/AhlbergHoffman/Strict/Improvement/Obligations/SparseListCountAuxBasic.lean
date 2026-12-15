/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Helpers for `sparse_list_count`: the combinatorial count

A list `l` of sites with `z₀ = 0` is determined by its increments `z_i - z_{i-1}`, flattened to a
list
of `2ℓ` integers (`enc`), and the travel cost is the sum of their absolute values (`cost_eq`). The
integer lists of length `n` with `∑ |v_i| ≤ R` are covered by the explicit finite family `ballF n R`
(choose `|v_1|`, a sign, and recurse), which has at most `2 ^ n * (R + n).choose n` members
(`card_ballF_le`; the hockey-stick identity `Nat.sum_range_add_choose`). Hence at most
`2 ^ (2ℓ) * (R + 2ℓ).choose (2ℓ)` lists have cost at most `R` (`count_le`), the bound
`4^ℓ C(R+2ℓ, 2ℓ)` of the source (Part V, Section 6.1).
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.Strict.Improvement.SparseListCount

/-- The increments `z_i - z_{i-1}` of a list of sites started from `p`, flattened to a list of
integers.
-/
def enc : ℤ × ℤ → List (ℤ × ℤ) → List ℤ
  | _, [] => []
  | p, z :: l => (z.1 - p.1) :: (z.2 - p.2) :: enc z l

theorem length_enc (p : ℤ × ℤ) (l : List (ℤ × ℤ)) : (enc p l).length = 2 * l.length := by
  induction l generalizing p with
  | nil => simp [enc]
  | cons z l ih => simp [enc, ih]; omega

/-- The travel cost of a list started from `p` is the sum of the absolute values of its flattened
increments. -/
theorem cost_eq (p : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l (p :: l)).sum =
      (((enc p l).map Int.natAbs).sum : ℕ) := by
  induction l generalizing p with
  | nil => simp [enc]
  | cons z l ih =>
    simp only [List.zipWith_cons_cons, List.sum_cons, enc, List.map_cons, ih, Nat.cast_add,
      Int.natCast_natAbs]
    ring

/-- A list of sites is determined by its flattened increments. -/
theorem enc_injective (p : ℤ × ℤ) (l l' : List (ℤ × ℤ)) (h : enc p l = enc p l') : l = l' := by
  induction l generalizing p l' with
  | nil => cases l' <;> simp_all [enc]
  | cons z l ih =>
    cases l' with
    | nil => simp [enc] at h
    | cons z' l' =>
      simp only [enc, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hz : z = z' := Prod.ext (by omega) (by omega)
      subst hz
      rw [ih z l' h3]

/-- A finite family of integer lists of length `n`, containing those with `∑ |v_i| ≤ R`:
the first entry has absolute value `k ≤ R` and either sign, and the tail has budget `R - k`. -/
def ballF : ℕ → ℕ → Finset (List ℤ)
  | 0, _ => {[]}
  | n + 1, R => (range (R + 1)).biUnion fun k =>
      ((ballF n (R - k)).image (List.cons (k : ℤ))) ∪ ((ballF n (R - k)).image (List.cons (-(k :
      ℤ))))

theorem mem_ballF (n : ℕ) : ∀ (R : ℕ) (v : List ℤ), v.length = n → (v.map Int.natAbs).sum ≤ R →
    v ∈ ballF n R := by
  induction n with
  | zero =>
    intro R v hv _
    simp [ballF, List.length_eq_zero_iff.mp hv]
  | succ n ih =>
    intro R v hv hs
    cases v with
    | nil => simp at hv
    | cons a w =>
      simp only [List.length_cons, add_left_inj, List.map_cons, List.sum_cons] at hv hs
      have hw : w ∈ ballF n (R - a.natAbs) := ih _ w hv (by omega)
      simp only [ballF, mem_biUnion, mem_range, mem_union, mem_image]
      refine ⟨a.natAbs, by omega, ?_⟩
      rcases Int.natAbs_eq a with h | h
      · exact Or.inl ⟨w, hw, by rw [← h]⟩
      · exact Or.inr ⟨w, hw, by rw [← h]⟩

theorem card_ballF_le (n : ℕ) : ∀ R : ℕ, (ballF n R).card ≤ 2 ^ n * (R + n).choose n := by
  induction n with
  | zero => intro R; simp [ballF]
  | succ n ih =>
    intro R
    calc (ballF (n + 1) R).card
        ≤ ∑ k ∈ range (R + 1), 2 * (2 ^ n * (R - k + n).choose n) := by
          refine (card_biUnion_le).trans (sum_le_sum fun k _ => ?_)
          refine (card_union_le _ _).trans ?_
          have h1 := (card_image_le (s := ballF n (R - k)) (f := List.cons (k : ℤ))).trans (ih (R -
          k))
          have h2 := (card_image_le (s := ballF n (R - k)) (f := List.cons (-(k : ℤ)))).trans
            (ih (R - k))
          omega
      _ = 2 ^ (n + 1) * ∑ j ∈ range (R + 1), (j + n).choose n := by
          rw [← sum_range_reflect (fun j => (j + n).choose n) (R + 1), mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [Nat.add_sub_cancel]
          ring
      _ = 2 ^ (n + 1) * (R + (n + 1)).choose (n + 1) := by
          rw [Nat.sum_range_add_choose R n, add_assoc]

/-- The number of lists of `ℓ` sites with travel cost at most `R` is finite and at most
`2 ^ (2ℓ) * (R + 2ℓ).choose (2ℓ)`. -/
theorem count_le (R ℓ : ℕ) :
    {l : List (ℤ × ℤ) | l.length = ℓ ∧
      (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
        (R : ℤ)}.Finite ∧
    {l : List (ℤ × ℤ) | l.length = ℓ ∧
      (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
        (R : ℤ)}.ncard ≤ 2 ^ (2 * ℓ) * (R + 2 * ℓ).choose (2 * ℓ) := by
  set S : Set (List (ℤ × ℤ)) := {l : List (ℤ × ℤ) | l.length = ℓ ∧
      (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
        (R : ℤ)} with hS
  have hmaps : Set.MapsTo (enc (0, 0)) S (ballF (2 * ℓ) R : Set (List ℤ)) := by
    intro l hl
    obtain ⟨h1, h2⟩ := hl
    rw [cost_eq] at h2
    refine mem_ballF _ _ _ (by rw [length_enc, h1]) ?_
    exact_mod_cast h2
  have hinj : Set.InjOn (enc (0, 0)) S := fun l _ l' _ h => enc_injective _ l l' h
  refine ⟨Set.Finite.of_injOn hmaps hinj (Finset.finite_toSet _), ?_⟩
  calc S.ncard ≤ (ballF (2 * ℓ) R : Set (List ℤ)).ncard :=
        Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
    _ = (ballF (2 * ℓ) R).card := Set.ncard_coe_finset _
    _ ≤ _ := card_ballF_le _ _

end AhlbergHoffman.Strict.Improvement.SparseListCount
