/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.Landau
public import Mathlib.Data.List.Basic

/-!
# Extending binary witnesses to larger substitution lengths

The exact relation survives arbitrary duplication of column one.
-/

@[expose] public section

namespace NP13
variable {Q B : Type}

theorem image_length_of_uniform (φ : Q → List Q) (k : ℕ)
    (u : ∀ x, (φ x).length = k) (n : ℕ) (w : List Q) :
    (image φ n w).length = w.length * k ^ n := by
  have step (v : List Q) : (v.flatMap φ).length = v.length * k := by
    induction v with
    | nil => simp
    | cons x v ih =>
      rw [List.flatMap_cons, List.length_append, u, ih, List.length_cons, Nat.succ_mul,
        Nat.add_comm]
  unfold image
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (( _ : List Q).flatMap φ).length = _
    rw [step, ih, pow_succ, Nat.mul_assoc]

theorem image_cons (φ : Q → List Q) (n : ℕ) (x : Q) (xs : List Q) :
    image φ n (x :: xs) = image φ n [x] ++ image φ n xs :=
  image_append φ n [x] xs

theorem image_single (φ : Q → List Q) (n : ℕ) (x : Q) :
    image φ (n + 1) [x] = image φ n (φ x) := by
  unfold image
  rw [Function.iterate_succ_apply]
  simp

theorem cons_iff (φ : Q → List Q) (k : ℕ) (u : ∀ x, (φ x).length = k)
    (h : Q → B) (n : ℕ) (x y : Q) (xs ys : List Q) :
    (image φ n (x :: xs)).map h = (image φ n (y :: ys)).map h ↔
      At φ h n x y ∧ (image φ n xs).map h = (image φ n ys).map h := by
  rw [image_cons φ n x xs, image_cons φ n y ys, List.map_append, List.map_append]
  constructor
  · intro eq
    have split := List.append_inj eq (by
      simp only [List.length_map, image_length_of_uniform φ k u, List.length_singleton])
    exact split
  · rintro ⟨a, b⟩
    exact congrArg₂ List.append a b

theorem replicate_iff (φ : Q → List Q) (k : ℕ) (u : ∀ x, (φ x).length = k)
    (h : Q → B) (n m : ℕ) (x y : Q) :
    (image φ n (List.replicate (m + 1) x)).map h =
    (image φ n (List.replicate (m + 1) y)).map h ↔ At φ h n x y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ (a := y), cons_iff φ k u, ih, and_self]

/-- Keep column zero once and repeat column one a + 1 times. -/
def widen (δ : Q → Bool → Q) (a : ℕ) (x : Q) : List Q :=
  δ x false :: List.replicate (a + 1) (δ x true)

theorem widen_length (δ : Q → Bool → Q) (a : ℕ) (x : Q) :
    (widen δ a x).length = a + 2 := by simp [widen]

/-- Every exact-width relation is unchanged, including the relation at zero. -/
theorem widen_at (δ : Q → Bool → Q) (a : ℕ) (h : Q → B) (n : ℕ) :
    At (widen δ a) h n = At (binary δ) h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x y
    apply propext
    rw [at_next]
    change (image (widen δ a) (n + 1) [x]).map h = (image (widen δ a) (n + 1) [y]).map h ↔ _
    rw [image_single, image_single]
    change (image (widen δ a) n (δ x false :: List.replicate (a + 1) (δ x true))).map h =
      (image (widen δ a) n (δ y false :: List.replicate (a + 1) (δ y true))).map h ↔ _
    rw [cons_iff _ _ (widen_length δ a), replicate_iff _ _ (widen_length δ a), ih]

theorem widen_R (δ : Q → Bool → Q) (a : ℕ) (h : Q → B) :
    R (widen δ a) h = R (binary δ) h := by
  unfold R
  rw [funext (widen_at δ a h)]

theorem widen_reach (δ : Q → Bool → Q) (a n : ℕ) (z x : Q)
    (hx : x ∈ image (binary δ) n [z]) : x ∈ image (widen δ a) n [z] := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    unfold image at hx ⊢
    rw [Function.iterate_succ_apply'] at hx ⊢
    obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
    apply List.mem_flatMap_of_mem (ih b hb)
    simp only [binary, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [widen, List.replicate_succ, List.mem_cons, List.mem_cons]
    exact hx.imp_right Or.inl

/-- The lower bound holds for every n and k at least two, already with
    both output values in use and all letters reachable from z. -/
theorem lower_all (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ (φ : Fin n → List (Fin n)) (h : Fin n → Bool) (z : Fin n),
      (∀ x, (φ x).length = k) ∧
      (∃ u : List (Fin n), φ z = z :: u) ∧
      (∀ x, ∃ r, x ∈ image φ r [z]) ∧
      (h z = false ∧ ∃ x, h x = true) ∧
      (∀ s d, (∀ r, s ≤ r → ∀ x y, At φ h r x y ↔ At φ h (r + d) x y) →
        landau (n - 1) ∣ d) ∧
      landau (n - 1) ≤ R φ h := by
  obtain ⟨φ, h, z, unif, ⟨y, init⟩, reach, coded, period, low⟩ := lower_bound n hn
  have pair (x : Fin n) : ∃ b c, φ x = [b, c] := List.length_eq_two.mp (unif x)
  choose b c bc using pair
  let δ : Fin n → Bool → Fin n := fun x d => if d then c x else b x
  have eq : φ = binary δ := funext bc
  rw [eq] at init reach period low
  have head : δ z false = z := (List.cons.inj init).1
  let a := k - 2
  refine ⟨widen δ a, h, z, ?_, ?_, ?_, coded, ?_, ?_⟩
  · intro x
    rw [widen_length, Nat.sub_add_cancel hk]
  · exact ⟨_, by rw [widen, head]⟩
  · intro x
    obtain ⟨r, hr⟩ := reach x
    exact ⟨r, widen_reach δ a r z x hr⟩
  · intro s d per
    apply period s d
    intro r hr x y
    rw [← widen_at δ a, ← widen_at δ a]
    exact per r hr x y
  · rwa [widen_R]

end NP13
