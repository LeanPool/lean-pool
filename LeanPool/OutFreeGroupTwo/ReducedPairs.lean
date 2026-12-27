/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Group.End
public import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Pairs of elements of a free group reduced in the sense of Nielsen

A pair `e` of elements of a free group is `Minimal` when its total length is not decreased by the
moves which multiply one element by the other or its inverse, followed by a common conjugation. For
a minimal pair without trivial element, less than the whole of a letter is cancelled between its two
neighbours in a reduced word, so that a word in the pair is at least as long as each of its letters
(`Minimal.word`). It follows that a minimal pair which is the image of the two generators of a free
group by an automorphism consists of two elements of length `1` (`norm_pair_of_minimal`).

The use of the conjugations replaces the lexicographic order of Nielsen's method.

## References

* J. Nielsen, *Die Isomorphismen der allgemeinen, unendlichen Gruppe mit zwei Erzeugenden*,
  Math. Ann. 78 (1917), 385–397.
-/

@[expose] public section

namespace LeanPool.OutFreeGroupTwo

open FreeGroup (norm)

variable {β : Type*} [DecidableEq β]

/-! ## Cancellation -/

/-- The number of letters common to the beginnings of the reduced words of `g` and `h`. -/
def canc (g h : FreeGroup β) : ℕ := g.toWord.commonPrefixLength h.toWord

private lemma norm_canc (g h : FreeGroup β) : norm (g⁻¹ * h) + 2 * canc g h = norm g + norm h :=
  FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength g h

private lemma canc_comm (g h : FreeGroup β) : canc g h = canc h g :=
  List.commonPrefixLength_comm _ _

private lemma canc_ultra (g h k : FreeGroup β) : min (canc g h) (canc h k) ≤ canc g k :=
  List.min_commonPrefixLength_le _ _ _

private lemma canc_inv_lt {g : FreeGroup β} (hg : g ≠ 1) : 2 * canc g g⁻¹ < norm g := by
  have h1 := norm_canc g g⁻¹
  rw [← mul_inv_rev, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq, ← sq] at h1
  have h2 := FreeGroup.norm_pow_eq g (n := 1) (by omega)
  have h3 := FreeGroup.norm_pow_eq g (n := 2) (by omega)
  have h4 := FreeGroup.length_reduceCyclically_toWord_pos_iff.2 hg
  rw [pow_one] at h2
  omega

/-- The common beginning of two elements. -/
private lemma exists_prefix (g h : FreeGroup β) : ∃ p : FreeGroup β, norm p = canc g h ∧
    norm (p⁻¹ * g) + canc g h = norm g ∧ norm (p⁻¹ * h) + canc g h = norm h := by
  have key : ∀ (k : FreeGroup β) (n : ℕ), n ≤ k.toWord.length →
      norm (FreeGroup.mk (k.toWord.take n)) = n ∧
        norm ((FreeGroup.mk (k.toWord.take n))⁻¹ * k) + n = norm k := by
    intro k n hn
    have h1 : (FreeGroup.mk (k.toWord.take n))⁻¹ * k = FreeGroup.mk (k.toWord.drop n) := by
      rw [inv_mul_eq_iff_eq_mul, FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
    have h2 : (k.toWord.take n) <:+: k.toWord := (List.take_prefix _ _).isInfix
    have h3 : (k.toWord.drop n) <:+: k.toWord := (List.drop_suffix _ _).isInfix
    rw [h1, FreeGroup.norm, FreeGroup.norm, FreeGroup.norm, FreeGroup.toWord_mk,
      FreeGroup.toWord_mk,
      (FreeGroup.isReduced_toWord.infix h2).reduce_eq,
      (FreeGroup.isReduced_toWord.infix h3).reduce_eq, List.length_take, List.length_drop]
    omega
  have h1 := key g (canc g h) (List.commonPrefixLength_le_length_left _ _)
  have h2 := key h (canc g h) (List.commonPrefixLength_le_length_right _ _)
  have h3 : g.toWord.take (canc g h) = h.toWord.take (canc g h) :=
    List.take_commonPrefixLength_eq _ _
  rw [← h3] at h2
  exact ⟨_, h1.1, h1.2, h2.2⟩

/-! ## Reduced pairs -/

private lemma one_sub_one_sub : ∀ b : Fin 2, 1 - (1 - b) = b := by decide

/-- The letter `(b, s)` in the pair `e`: `e b` or its inverse. -/
def letter (e : Fin 2 → FreeGroup β) (g : Fin 2 × Bool) : FreeGroup β := cond g.2 (e g.1) (e g.1)⁻¹

omit [DecidableEq β] in
lemma letter_inv (e : Fin 2 → FreeGroup β) (g : Fin 2 × Bool) :
    letter e (g.1, !g.2) = (letter e g)⁻¹ := by
  obtain ⟨b, _ | _⟩ := g
  · exact (inv_inv _).symm
  · rfl

lemma norm_letter (e : Fin 2 → FreeGroup β) (b s) : norm (letter e (b, s)) = norm (e b) := by
  cases s
  · exact FreeGroup.norm_inv_eq
  · rfl

/-- The pair `e` cannot be shortened by the moves `y ↦ yx^{±1}`, `x ↦ xy^{±1}`, up to
conjugation. -/
def Minimal (e : Fin 2 → FreeGroup β) : Prop := ∀ (b : Fin 2) (s : Bool) (a : FreeGroup β),
  norm (e b) + norm (e (1 - b)) ≤
    norm (a⁻¹ * e b * a) + norm (a⁻¹ * (e (1 - b) * letter e (b, s)) * a)

lemma Minimal.move {e : Fin 2 → FreeGroup β} (h : Minimal e) (b : Fin 2) (s t : Bool)
    (a : FreeGroup β) :
    norm (letter e (b, s)) + norm (letter e (1 - b, t)) ≤ norm (a⁻¹ * letter e (b, s) * a) +
      norm (a⁻¹ * (letter e (1 - b, t) * (letter e (b, s))⁻¹) * a) := by
  have hb : ∀ a', norm (a'⁻¹ * letter e (b, s) * a') = norm (a'⁻¹ * e b * a') := by
    intro a'
    cases s
    · rw [← FreeGroup.norm_inv_eq]
      congr 1
      simp only [letter, Bool.cond_false, mul_inv_rev, inv_inv, mul_assoc]
    · rfl
  rw [norm_letter, norm_letter, hb]
  cases t
  · have h1 := h b s ((letter e (b, s))⁻¹ * a)
    have h2 : ((letter e (b, s))⁻¹ * a)⁻¹ * e b * ((letter e (b, s))⁻¹ * a) = a⁻¹ * e b * a := by
      cases s <;> simp only [letter, Bool.cond_false, Bool.cond_true] <;> group
    have h3 : ((letter e (b, s))⁻¹ * a)⁻¹ * (e (1 - b) * letter e (b, s)) *
        ((letter e (b, s))⁻¹ * a) =
        (a⁻¹ * (letter e (1 - b, false) * (letter e (b, s))⁻¹) * a)⁻¹ := by
      simp only [letter, Bool.cond_false]
      group
    rwa [h2, h3, FreeGroup.norm_inv_eq] at h1
  · have h1 := h b (!s) a
    rwa [letter_inv e (b, s)] at h1

/-- The two conditions of Nielsen. -/
lemma Minimal.reduced {e : Fin 2 → FreeGroup β} (h : Minimal e) (he : ∀ b, e b ≠ 1) :
    (∀ g h, h ≠ g → 2 * canc (letter e g) (letter e h) ≤ norm (letter e g)) ∧
    ∀ g h k, h ≠ g → k ≠ (g.1, !g.2) →
      canc (letter e g) (letter e h) + canc (letter e g)⁻¹ (letter e k) < norm (letter e g) := by
  have he' : ∀ g, letter e g ≠ 1 := by
    rintro ⟨b, _ | _⟩
    · exact inv_ne_one.2 (he b)
    · exact he b
  have hs : ∀ b s, 2 * canc (letter e (b, s)) (letter e (b, !s)) < norm (letter e (b, s)) := by
    intro b s
    rw [letter_inv e (b, s)]
    exact canc_inv_lt (he' _)
  have h2 : ∀ b s t, 2 * canc (letter e (b, s)) (letter e (1 - b, t)) ≤ norm (letter e (b, s)) ∧
      2 * canc (letter e (b, s)) (letter e (1 - b, t)) ≤ norm (letter e (1 - b, t)) := by
    intro b s t
    have h1 := h.move b (!s) (!t) 1
    have h1' := h.move (1 - b) (!t) (!s) 1
    have h3 := norm_canc (letter e (b, s)) (letter e (1 - b, t))
    have h3' := norm_canc (letter e (1 - b, t)) (letter e (b, s))
    rw [canc_comm] at h3'
    rw [one_sub_one_sub] at h1'
    simp only [inv_one, one_mul, mul_one, letter_inv e (b, s), letter_inv e (1 - b, t), inv_inv,
      FreeGroup.norm_inv_eq] at h1 h1'
    omega
  have hcase : ∀ g h : Fin 2 × Bool, h ≠ g → h = (g.1, !g.2) ∨ ∃ t, h = (1 - g.1, t) := by decide
  have hN : ∀ g h, h ≠ g → 2 * canc (letter e g) (letter e h) ≤ norm (letter e g) := by
    intro g h hne
    rcases hcase g h hne with rfl | ⟨t, rfl⟩
    · exact (hs g.1 g.2).le
    · exact (h2 g.1 g.2 t).1
  refine ⟨hN, ?_⟩
  rintro ⟨b, s⟩ g' k h1 h1'
  have hinv := letter_inv e (b, s)
  have hn : norm (letter e (b, s))⁻¹ = norm (letter e (b, s)) := FreeGroup.norm_inv_eq
  have c1 := hN _ _ h1
  have c2 := hN _ _ h1'
  rw [hinv, hn] at c2
  rcases hcase _ _ h1 with rfl | ⟨t, rfl⟩
  · have := hs b s
    dsimp only at this c1 c2 ⊢
    omega
  rcases hcase _ _ h1' with rfl | ⟨t', rfl⟩
  · have := hs b (!s)
    rw [hinv, hn] at this
    dsimp only at this c1 c2 ⊢
    omega
  by_contra! hc
  dsimp only at hc c1 c2
  have hpos : 0 < norm (letter e (b, s)) :=
    Nat.pos_of_ne_zero fun h0 => he' (b, s) (FreeGroup.norm_eq_zero.1 h0)
  by_cases ht : t' = t
  · rw [ht] at hc c2
    have := canc_ultra (letter e (b, s)) (letter e (1 - b, t)) (letter e (b, s))⁻¹
    rw [canc_comm (letter e (1 - b, t))] at this
    have := canc_inv_lt (he' (b, s))
    omega
  · obtain rfl : t' = !t := by revert ht; cases t <;> cases t' <;> decide
    rw [letter_inv e (1 - b, t)] at hc c2
    have hle := (h2 b s t).2
    obtain ⟨p, p1, p2, p3⟩ := exists_prefix (letter e (b, s)) (letter e (1 - b, t))
    have hmv := h.move b s t p
    generalize letter e (b, s) = v at *
    generalize letter e (1 - b, t) = u at *
    -- `q = v⁻¹p`; both halves of `v` are cancelled
    have q1 : norm (v⁻¹ * p) = norm (p⁻¹ * v) := by
      rw [← FreeGroup.norm_inv_eq, mul_inv_rev, inv_inv]
    have q2 := norm_canc v⁻¹ (v⁻¹ * p)
    rw [inv_inv, mul_inv_cancel_left, hn] at q2
    have q3 := canc_ultra u⁻¹ v⁻¹ (v⁻¹ * p)
    rw [canc_comm u⁻¹] at q3
    have q4 := norm_canc (p⁻¹ * u)⁻¹ u⁻¹
    rw [inv_inv, mul_inv_cancel_right, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq,
      FreeGroup.norm_inv_eq] at q4
    have q5 := canc_ultra (p⁻¹ * u)⁻¹ u⁻¹ (v⁻¹ * p)
    have q6 := norm_canc (p⁻¹ * u)⁻¹ (v⁻¹ * p)
    rw [inv_inv, FreeGroup.norm_inv_eq] at q6
    have q7 := FreeGroup.norm_mul_le (p⁻¹ * v) p
    rw [show p⁻¹ * (u * v⁻¹) * p = p⁻¹ * u * (v⁻¹ * p) by group] at hmv
    omega

/-- A word in a reduced pair is at least as long as each of its letters. -/
lemma Minimal.word {e : Fin 2 → FreeGroup β} (h : Minimal e) (he : ∀ b, e b ≠ 1)
    (L : List (Fin 2 × Bool)) :
    ∀ t, FreeGroup.IsReduced (t :: L) →
      (∀ g ∈ t :: L, norm (letter e g) ≤ norm (((t :: L).map (letter e)).prod)) ∧
      ∀ g, g ≠ t → canc (letter e g) (((t :: L).map (letter e)).prod) =
        canc (letter e g) (letter e t) := by
  obtain ⟨hN, hR⟩ := h.reduced he
  induction L with
  | nil =>
    intro t _
    simp
  | cons t' L ih =>
    intro t hr
    obtain ⟨hr1, hr2⟩ := List.isChain_cons_cons.1 hr
    have hne : (t.1, !t.2) ≠ t' := by
      rintro rfl
      exact absurd (hr1 rfl) (by simp)
    obtain ⟨h1, h2⟩ := ih t' hr2
    rw [List.map_cons, List.prod_cons]
    generalize ((t' :: L).map (letter e)).prod = w at *
    have h3 := h2 _ hne
    rw [letter_inv] at h3
    have h4 := norm_canc (letter e t)⁻¹ w
    rw [inv_inv, FreeGroup.norm_inv_eq, h3] at h4
    have h5 := norm_canc (letter e t) (letter e t * w)
    rw [inv_mul_cancel_left] at h5
    have h6 := hN _ _ hne.symm
    rw [letter_inv, FreeGroup.norm_inv_eq] at h6
    have h7 := hN _ _ hne
    rw [letter_inv, canc_comm] at h7
    have h8 := h1 t' List.mem_cons_self
    constructor
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · omega
      · have := h1 g hg
        omega
    · intro g hg
      have h9 := hR t g t' hg hne.symm
      have u1 := canc_ultra (letter e g) (letter e t) (letter e t * w)
      have u2 := canc_ultra (letter e g) (letter e t * w) (letter e t)
      rw [canc_comm (letter e t * w)] at u2
      rw [canc_comm (letter e t)] at h9
      omega

/-! ## Minimal automorphisms -/

/-- The images of `x` and `y`. -/
def pair (φ : MulAut (FreeGroup (Fin 2))) (b : Fin 2) : FreeGroup (Fin 2) := φ (.of b)

lemma apply_eq_prod (φ : MulAut (FreeGroup (Fin 2))) (w : FreeGroup (Fin 2)) :
    φ w = (w.toWord.map (letter (pair φ))).prod := by
  have h : φ.toMonoidHom = FreeGroup.lift (pair φ) := by
    ext b
    rw [FreeGroup.lift_apply_of]
    rfl
  have h1 := DFunLike.congr_fun h w
  conv_rhs at h1 => rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  exact h1

lemma pair_ne_one (φ : MulAut (FreeGroup (Fin 2))) (b : Fin 2) : pair φ b ≠ 1 := fun h =>
  FreeGroup.of_ne_one b ((map_eq_one_iff φ φ.injective).1 h)

/-- The images of the generators by a minimal automorphism are of length `1`. -/
lemma norm_pair_of_minimal {φ : MulAut (FreeGroup (Fin 2))} (h : Minimal (pair φ)) (b : Fin 2) :
    norm (pair φ b) = 1 := by
  have h0 : 0 < norm (pair φ b) :=
    Nat.pos_of_ne_zero fun h0 => pair_ne_one φ b (FreeGroup.norm_eq_zero.1 h0)
  by_contra hc
  -- the letter `b` does not occur in the inverse images of the generators
  have h1 : ∀ c g, g ∈ (φ⁻¹ (.of c)).toWord → g.1 ≠ b := by
    intro c g hg hb
    have h2 := apply_eq_prod φ (φ⁻¹ (.of c))
    rw [MulAut.apply_inv_self] at h2
    have h3 : FreeGroup.IsReduced (φ⁻¹ (.of c)).toWord := FreeGroup.isReduced_toWord
    generalize (φ⁻¹ (.of c)).toWord = W at *
    match W with
    | [] => simp at hg
    | t :: L =>
      have h4 := (h.word (pair_ne_one φ) L t h3).1 g hg
      have h5 : norm (letter (pair φ) g) = norm (pair φ g.1) := norm_letter _ g.1 g.2
      rw [← h2, FreeGroup.norm_of, h5, hb] at h4
      omega
  have h2 : ∀ w : FreeGroup (Fin 2), (∀ g ∈ w.toWord, g.1 ≠ b) →
      w ∈ Subgroup.zpowers (FreeGroup.of (1 - b)) := by
    intro w hw
    rw [← FreeGroup.mk_toWord (x := w)]
    generalize w.toWord = W at *
    induction W with
    | nil => exact one_mem _
    | cons g W ih =>
      have h3 := ih fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')
      have h4 : g.1 = 1 - b := by
        have key : ∀ c d : Fin 2, c ≠ d → c = 1 - d := by decide
        exact key _ _ (hw g List.mem_cons_self)
      obtain ⟨g1, s⟩ := g
      subst h4
      rw [← List.singleton_append, ← FreeGroup.mul_mk]
      refine mul_mem ?_ h3
      cases s
      · exact inv_mem (Subgroup.mem_zpowers _)
      · exact Subgroup.mem_zpowers _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (h2 _ (h1 0))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (h2 _ (h1 1))
  have h3 : φ⁻¹ (.of 0 * .of 1) = φ⁻¹ (.of 1 * .of 0) := by
    rw [map_mul, map_mul, ← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  exact absurd (φ⁻¹.injective h3) (by decide)

end LeanPool.OutFreeGroupTwo
