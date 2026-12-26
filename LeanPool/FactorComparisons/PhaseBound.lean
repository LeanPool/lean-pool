/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.WheelBound
public import LeanPool.FactorComparisons.WheelMark

/-!
# Counting the translated phase tests

Each phase vector can be tested without a mark or with a mark on one cycle. The resulting live
residuals give a multiplier on the product bound.
-/

@[expose] public section

namespace FactorBound.Unanimity

variable {k t : ℕ} (p : Fin (t + 1) → ℕ) (hk : 2 ≤ k)

lemma shift_query (hp : ∀ i, 2 ≤ p i) (a : Option (Tag p)) :
    ∃ w : List (Col k), ∀ r, t ≤ r →
      (equalAt (seq p hk) ((w ++ zeros hk r).foldl extend initial) ↔
        language p a (fun i => (r : ZMod (p i)))) := by
  cases a with
  | none =>
    obtain ⟨b, hb⟩ := address p hk 0 0 (hp 0)
    rw [Nat.cast_zero, neg_zero] at hb
    obtain ⟨w, hw⟩ := encode hk 1 b 1
    exact ⟨w, fun r hr => (exact_test p hk w 0 b hb hw r hr).trans (diagonal p r).symm⟩
  | some a =>
    obtain ⟨b, hb⟩ := address p hk a.1 (a.2.val + 1) (hp a.1)
    obtain ⟨w, hw⟩ := encode hk 1 b 1
    exact ⟨w, fun r hr => (test p hk _ _ _ hb w hw r hr).trans (marked_test p a r)⟩

/-- An optional mark together with one phase per cycle. -/
abbrev Tracks := Option (Tag p) × Phases p

lemma probes (hp : ∀ i, 2 ≤ p i) (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (u : Tracks p) :
    ∃ w : List (Col k), ∀ r,
      (equalAt (seq p hk) ((w ++ zeros hk r).foldl extend initial) ↔
        language p u.1 (u.2 + fun i => (r : ZMod (p i)))) := by
  obtain ⟨w, hw⟩ := shift_query p hk hp u.1
  obtain ⟨d, hd⟩ := crt p hp cop (fun i => u.2 i - t)
  refine ⟨w ++ zeros hk (d + t), ?_⟩
  intro r
  have e : zeros hk (d + t + r) = zeros hk (d + t) ++ zeros hk r := List.replicate_add _ _ _
  rw [List.append_assoc, ← e, hw _ (by omega)]
  have g : (fun i => (↑(d + t + r) : ZMod (p i))) = u.2 + (fun i => (r : ZMod (p i))) := by
    funext i
    simp only [Nat.cast_add, hd, sub_add_cancel, Pi.add_apply]
  rw [g]

lemma witnesses (hp : ∀ i, 2 ≤ p i) (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (u : Tracks p) : ∃ r : ℕ, language p u.1 (u.2 + fun i => (r : ZMod (p i))) := by
  let b : Phases p := match u.1 with
    | none => 0
    | some _ => fun _ => 1
  obtain ⟨r, h⟩ := crt p hp cop (b - u.2)
  refine ⟨r, ?_⟩
  rw [show (fun i => (r : ZMod (p i))) = b - u.2 from funext h, add_sub_cancel]
  unfold b
  cases u.1 with
  | none => simp [language, same]
  | some a => exact unit_box p hp a

lemma count_probes (hp : ∀ i, 2 ≤ p i) (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (varied : ∃ i j, p i ≠ p j)
    (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool)
    (correct : ∀ w, accepts s f out w ↔ equalAt (seq p hk) (w.foldl extend initial)) :
    ((∑ i, (p i - 1) / 2) + 1) * (∏ i, p i) ≤ n := by
  let w (u) := Classical.choose (probes p hk hp cop u)
  let move (q : Option (Fin n)) (c : Col k) := q.bind (fun j => f j c)
  let finish (u) := (w u).foldl move (some s)
  have tail (u) (r : ℕ) :
      ((zeros hk r).foldl move (finish u)).any out = true ↔
        language p u.1 (u.2 + fun i => (r : ZMod (p i))) := by
    have z := (correct _).trans (Classical.choose_spec (probes p hk hp cop u) r)
    unfold accepts at z
    rw [List.foldl_append] at z
    exact z
  have fail (l : List (Col k)) : l.foldl move none = none := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have live (u) : ∃ q, finish u = some q := by
    obtain ⟨r, hr⟩ := witnesses p hp cop u
    have e := (tail u r).mpr hr
    cases a : finish u with
    | some q => exact ⟨q, rfl⟩
    | none => rw [a, fail] at e; contradiction
  let state (u) := Classical.choose (live u)
  have reach (u) : finish u = some (state u) := Classical.choose_spec (live u)
  have inj : Function.Injective state := by
    intro a b eq
    apply distinguish p hp cop varied
    intro z
    obtain ⟨r, h⟩ := crt p hp cop z
    have H := tail a r
    rw [reach, eq, ← reach, tail] at H
    rw [← show (fun i => (r : ZMod (p i))) = z from funext h]
    exact H.symm
  have : ∀ i, NeZero (p i) := fun i => ⟨by have := hp i; omega⟩
  simpa only [Tracks, Tag, Phases, Fintype.card_prod, Fintype.card_option, Fintype.card_sigma,
    Fintype.card_pi, Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective state inj

include hk in
/-- Varying the phase of the reference cycle gives additional disjoint
families of live residuals, over every input base. -/
theorem phase_lower (hp : ∀ i, 2 ≤ p i)
    (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (varied : ∃ i j, p i ≠ p j) :
    let m := (∑ i, p i) + (t + 1)
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) →
          ((∑ i, (p i - 1) / 2) + 1) * (∏ i, p i) ≤ n := by
  obtain ⟨q, δ, τ, gen⟩ := generate p hk hp
  exact ⟨seq p hk, q, δ, τ, gen, count_probes p hk hp cop varied⟩

end FactorBound.Unanimity
