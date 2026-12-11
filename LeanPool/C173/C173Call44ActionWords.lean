/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call40Tuple

/-! # Exact finite distributivity for the original path action powers -/
@[expose] public section
namespace C173.Call44
open C173.Call40 Lean.Grind

variable {R : Type} [Lean.Grind.CommRing R]

/-- Linear action types, including separate zero and horizon endpoints and the
signed trace slot. The sign is supplied by its literal Call 40 weight. -/
def linearKinds : List VertexKind :=
  [.endpointZero, .endpointHorizon, .force, .trace]

/-- Quadratic action type. There are no endpoint sextic slots. -/
def quadraticKinds : List VertexKind := [.sextic]

/-- Ordered lists of independent choices; repeated elements are retained. -/
def words {A : Type} : List (List A) → List (List A)
  | [] => [[]]
  | choices :: next =>
      choices.flatMap fun a => (words next).map (fun rest => a :: rest)

/-- Evaluate one ordered product, with the empty action word equal to one. -/
def wordValue {A : Type} (v : A → R) : List A → R
  | [] => 1
  | a :: as => v a * wordValue v as

private theorem sum_append_ring (xs ys : List R) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp only [List.nil_append, List.sum_nil]; grind
  | cons a as ih => simp only [List.cons_append, List.sum_cons, ih]; grind

private theorem sum_flatMap {A B : Type} (xs : List A) (g : A → List B) (f : B → R) :
    ((xs.flatMap g).map f).sum = (xs.map (fun a => ((g a).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons,List.map_append,sum_append_ring,List.map_cons,List.sum_cons,ih]

private theorem sum_mul_left {A : Type} (xs : List A) (f : A → R) (a : R) :
    (xs.map (fun x => a*f x)).sum = a*(xs.map f).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind

private theorem sum_mul_right {A : Type} (xs : List A) (f : A → R) (a : R) :
    (xs.map (fun x => f x*a)).sum = (xs.map f).sum*a := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind

/-- The distribution of a product over finite independent ordered choices. -/
theorem words_value {A : Type} (v : A → R) (kinds : List (List A)) :
    ((words kinds).map (wordValue v)).sum =
      wordValue (fun ks => (ks.map v).sum) kinds := by
  induction kinds with
  | nil => simp only [words, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wordValue]; grind
  | cons choices next ih =>
    simp only [words, sum_flatMap, List.map_map, Function.comp_def, wordValue, sum_mul_left, ih]
    rw [sum_mul_right]

/-- The slots match the exact scalar coefficient of A^r B^s, before placing the
finite Taylor factorial/sign or attaching any stochastic or graph assertion. -/
theorem mixed_action_words (v : VertexKind → R) (r s : Nat) :
    ((words (List.replicate r linearKinds ++ List.replicate s quadraticKinds)).map
      (wordValue v)).sum = ((linearKinds.map v).sum)^r * (v .sextic)^s := by
  rw [words_value]
  have hs (n : Nat) : wordValue (fun ks => (ks.map v).sum)
      (List.replicate n quadraticKinds) = (v .sextic)^n := by
    induction n with
    | zero => simp only [List.replicate_zero, wordValue]; grind
    | succ n ih =>
      rw [List.replicate_succ, wordValue, ih]
      have h : (quadraticKinds.map v).sum = v .sextic := by
        simp only [quadraticKinds, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; grind
      rw [h]
      grind
  induction r with
  | zero => simp only [List.replicate_zero, List.nil_append, hs]; grind
  | succ r ih =>
    simp only [List.replicate_succ,List.cons_append,wordValue,ih]
    grind

/-- Distributivity does not merge or split any of the ordered action slots. -/
theorem words_length {A : Type} (kinds : List (List A)) (w : List A)
    (hw : w ∈ words kinds) : w.length = kinds.length := by
  induction kinds generalizing w with
  | nil => simpa [words] using hw
  | cons ks next ih =>
    simp only [words, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨a, _, rest, hr, rfl⟩ := hw
    simpa only [List.length_cons] using congrArg Nat.succ (ih rest hr)

/-- Each generated physical A^r B^s word has r+s centers and one factor
per ordered slot. This does not say that the site assignment is injective. -/
theorem mixed_action_words_length (r s : Nat) (w : List VertexKind)
    (hw : w ∈ words (List.replicate r linearKinds ++ List.replicate s quadraticKinds)) :
    w.length = r+s := by
  simpa only [List.length_append, List.length_replicate] using words_length _ _ hw

end C173.Call44
