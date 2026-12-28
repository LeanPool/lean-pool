/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PairUniform
public import Mathlib.Data.List.OfFn

/-!
# Coded substitution blocks and column words

Positions in an iterated block correspond to words of column indices. Equal coded blocks give
agreement for all words of the prescribed length.
-/

@[expose] public section

namespace LayerCount

variable {Q C : Type} {k : ℕ}

/-- The image of one letter under r iterations of a uniform morphism,
    represented by its k columns. The zeroth power is the identity. -/
def block (φ : Q → Fin k → Q) : ℕ → Q → List Q
  | 0, x => [x]
  | r + 1, x => (List.ofFn (φ x)).flatMap (block φ r)

/-- Two initial letters give equal coded blocks at level r. -/
def Layer (φ : Q → Fin k → Q) (h : Q → C) (r : ℕ) (x y : Q) : Prop :=
  (block φ r x).map h = (block φ r y).map h

theorem layer_width (φ : Q → Fin k → Q) (r : ℕ) (x : Q) :
    (block φ r x).length = k ^ r := by
  induction r generalizing x with
  | zero => simp [block]
  | succ r ih =>
    have aux (l : List Q) : (l.flatMap (block φ r)).length = k ^ r * l.length := by
      induction l with
      | nil => simp
      | cons a l h =>
        rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.mul_succ,
          Nat.add_comm]
    rw [block, aux, List.length_ofFn, Nat.pow_succ]

theorem split_eq (g : Q → List C) (m : ℕ) (uniform : ∀ a, (g a).length = m)
    (u v : List Q) (hlen : u.length = v.length) :
    u.flatMap g = v.flatMap g ↔ u.map g = v.map g := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.flatMap_cons, List.flatMap_cons, List.map_cons, List.map_cons,
        List.cons.injEq, ← ih v hlen]
      exact ⟨fun e => List.append_inj e ((uniform _).trans (uniform _).symm),
        fun ⟨e, t⟩ => by rw [e, t]⟩

theorem layer_step (φ : Q → Fin k → Q) (h : Q → C) (r : ℕ) (x y : Q) :
    Layer φ h (r + 1) x y ↔ ∀ d, Layer φ h r (φ x d) (φ y d) := by
  unfold Layer
  rw [block, block, List.map_flatMap, List.map_flatMap,
    split_eq _ (k ^ r) (fun a => by rw [List.length_map, layer_width])
      _ _ (by rw [List.length_ofFn, List.length_ofFn]), List.map_ofFn, List.map_ofFn]
  exact ⟨fun eq d => congrFun (List.ofFn_injective eq) d,
    fun eq => congrArg List.ofFn (funext eq)⟩

theorem exact_words (φ : Q → Fin k → Q) (h : Q → C) (r : ℕ) (x y : Q) :
    Layer φ h r x y ↔ Rel φ h r x y := by
  induction r generalizing x y with
  | zero => simp [Layer, block, Rel]
  | succ r ih =>
    rw [layer_step]
    simp only [ih]
    constructor
    · intro t w hw
      cases w with
      | nil => simp at hw
      | cons a w => exact t a w (by simpa using hw)
    · exact fun t d u hu => t (d :: u) (by simp [hu])

end LayerCount
