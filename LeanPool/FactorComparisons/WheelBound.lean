/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.WheelProbe

/-!
# A least common multiple lower bound

With the reference phase fixed at zero, factor equality tests whether all divisibility
indicators agree. Periods of this test separate live prefixes even for repeated lengths.
-/

@[expose] public section

namespace FactorBound.Unanimity

variable {k t n : ℕ} (p : Fin (t + 1) → ℕ) (hk : 2 ≤ k)

lemma exact_test (w : List (Col k)) (i : Fin (t + 1)) (b : ℕ)
    (h : node p hk b = wheel p i 0)
    (hw : w.foldl extend initial = ⟨fun u => if u then b else 1, 1⟩)
    (r : ℕ) (hr : t ≤ r) :
    equalAt (seq p hk) ((w ++ zeros hk r).foldl extend initial) ↔ agree p r := by
  have h' : node p hk b = wheel p i (-↑(0 : ℕ)) := by simpa using h
  rw [test p hk i 0 b h' w hw r hr, Nat.zero_add]
  simp only [decide_eq_decide]
  exact ⟨fun H x y hx => (H y).mpr ((H x).mp hx), fun H l => ⟨H l i, H i l⟩⟩

/-- Shift by a whole period to realize all residues beyond the selector depth. -/
lemma residual_bound {u : ℕ} (a : Fin u → ℕ) (hp : ∀ i, 2 ≤ a i) (varied : ∃ i j, a i ≠ a j)
    (h : ℕ → Bool) (w : List (Col k)) (d : ℕ)
    (spec : ∀ r, d ≤ r → (equalAt h ((w ++ zeros hk r).foldl extend initial) ↔ agree a r))
    (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool)
    (correct : ∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) :
    Finset.univ.lcm a ≤ n := by
  let P := Finset.univ.lcm a
  have pos : 0 < P := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => by
    have := hp i; omega)
  let B := d * P
  have large : d ≤ B := Nat.le_mul_of_pos_right _ pos
  have skip (r : ℕ) : agree a (B + P + r) ↔ agree a r := by
    apply multiple
    exact fun i => dvd_trans (Finset.dvd_lcm (f := a) (Finset.mem_univ i))
      (dvd_add (dvd_mul_left _ _) dvd_rfl)
  let move (q : Option (Fin n)) (c : Col k) := q.bind (fun x => f x c)
  let endAt (x : ℕ) := (w ++ zeros hk (B + x)).foldl move (some s)
  have tail (x v : ℕ) :
      ((zeros hk v).foldl move (endAt x)).any out = true ↔ agree a (B + x + v) := by
    have e := (correct _).trans (spec (B + x + v) (by omega))
    rw [show zeros hk (B + x + v) = zeros hk (B + x) ++ zeros hk v from List.replicate_add _ _ _,
      ← List.append_assoc] at e
    unfold accepts at e
    rw [List.foldl_append] at e
    exact e
  have failed (l : List (Col k)) : l.foldl move none = none := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have defined (x : Fin P) : ∃ q, endAt x.val = some q := by
    cases e : endAt x.val with
    | some q => exact ⟨q, rfl⟩
    | none =>
      have ok := (tail x.val (P - x.val)).mpr (by
        rw [show B + x.val + (P - x.val) = B + P + 0 by omega, skip]
        simp [agree])
      rw [e, failed] at ok
      contradiction
  have diff (x y : Fin P) (lt : x.val < y.val) (eq : endAt x.val = endAt y.val) : False := by
    have per := (agree_period a varied (y.val - x.val)).mp (by
      intro r
      have g := tail x.val (P - x.val + r)
      rw [eq, tail] at g
      rw [show B + y.val + (P - x.val + r) = B + P + (r + (y.val - x.val)) by omega,
          show B + x.val + (P - x.val + r) = B + P + r by omega, skip, skip] at g
      exact g)
    have big : P ≤ y.val - x.val := Nat.le_of_dvd (by omega) per
    omega
  let visit (i) := Classical.choose (defined i)
  have seen (i) : endAt i.val = some (visit i) := Classical.choose_spec (defined i)
  have unique : Function.Injective visit := by
    intro i j e
    have same : endAt i.val = endAt j.val := by rw [seen, e, seen]
    have l := diff i j
    have r := diff j i
    apply Fin.ext
    have l' : ¬ i.val < j.val := fun h => l h same
    have r' : ¬ j.val < i.val := fun h => r h same.symm
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective visit unique

include hk in
/-- The input radix is arbitrary, and the cycles need not be relatively prime. -/
theorem lcm_lower (hp : ∀ i, 2 ≤ p i) (varied : ∃ i j, p i ≠ p j) :
    let m := (∑ i, p i) + (t + 1)
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → Finset.univ.lcm p ≤ n := by
  obtain ⟨q, δ, τ, gen⟩ := generate p hk hp
  refine ⟨seq p hk, q, δ, τ, gen, ?_⟩
  obtain ⟨b, hb⟩ := address p hk 0 0 (hp 0)
  rw [Nat.cast_zero, neg_zero] at hb
  obtain ⟨w, hw⟩ := encode hk 1 b 1
  intro n s f out correct
  exact residual_bound hk p hp varied _ w t (exact_test p hk w 0 _ hb hw) s f out correct

end FactorBound.Unanimity
