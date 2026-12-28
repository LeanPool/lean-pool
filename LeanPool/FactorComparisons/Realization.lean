/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Census
public import LeanPool.FactorComparisons.Live
public import LeanPool.FactorComparisons.Suffix
public import LeanPool.FactorComparisons.Realize

/-!
# Comparator sizes for general periods

The reachable residual count is the minimum for total and partial comparators.
-/

public section

namespace MarkerWindows
open FactorBound FactorBound.PowerTests

variable {k p : ℕ}

private lemma avoids_cap {p a b m n : ℕ} (hp : 0 < p)
    (pos : a % p = b % p) (len : min m p = min n p) :
    avoids p a m ↔ avoids p b n := by
  by_cases hm : m = 0
  · have hn : n = 0 := by omega
    simp [hm, hn, avoids]
  rw [avoids_iff hp (by omega), avoids_iff hp (by omega), pos]
  omega

/-- Reducing starts and capping the length at one period preserves all suffix answers. -/
theorem residual_of_cap (hp : 0 < p) (hk : 2 ≤ k) (q q' : Query)
    (left : q.pos false % p = q'.pos false % p)
    (right : q.pos true % p = q'.pos true % p)
    (len : min q.len p = min q'.len p) :
    residual k p q = residual k p q' := by
  apply (residual_iff hk q q').mpr
  intro r x hx y hy z hz
  have hQ : 0 < k^r := by omega
  have lm : min (k^r*q.len+z) p = min (k^r*q'.len+z) p := by
    by_cases e : q.len = q'.len
    · rw [e]
    have u := Nat.le_mul_of_pos_left q.len hQ
    have v := Nat.le_mul_of_pos_left q'.len hQ
    omega
  have a : (k^r*q.pos false+x) % p = (k^r*q'.pos false+x) % p :=
    (Nat.ModEq.mul_left (k^r) left).add_right x
  have b : (k^r*q.pos true+y) % p = (k^r*q'.pos true+y) % p :=
    (Nat.ModEq.mul_left (k^r) right).add_right y
  unfold ans
  rw [equality, equality, avoids_cap hp a lm, avoids_cap hp b lm, a, b]

/-- Every residual has a representative in a finite box of triples. -/
theorem residual_finite (hk : 2 ≤ k) (hp : 0 < p) :
    (Set.range (residual k p)).Finite := by
  let box (v : Fin p × Fin p × Fin (p+1)) : Query :=
    ⟨fun i => if i then v.2.1.val else v.1.val, v.2.2.val⟩
  apply (Set.finite_range (fun v => residual k p (box v))).subset
  rintro _ ⟨q, rfl⟩
  let v : Fin p × Fin p × Fin (p+1) :=
    (⟨q.pos false % p, Nat.mod_lt _ hp⟩, ⟨q.pos true % p, Nat.mod_lt _ hp⟩,
     ⟨min q.len p, by omega⟩)
  exact ⟨v, residual_of_cap hp hk (box v) q (by simp [box, v])
    (by simp [box, v]) (by simp [box, v])⟩

private lemma reach (hk : 2 ≤ k) (q : Query) :
    ∃ w : List (Col k), w.foldl extend FactorBound.initial = q := by
  obtain ⟨w, hw⟩ := encode hk (q.pos false) (q.pos true) q.len
  refine ⟨w, hw.trans ?_⟩
  have e : (fun u : Bool => if u then q.pos true else q.pos false) = q.pos := by
    funext u
    cases u <;> rfl
  rw [e]

/-- Each residual is reached by some word. Different residuals need different states,
even when the original deterministic transition function is partial. -/
theorem residual_lower (hp : 0 < p) (hk : 2 ≤ k) {r : ℕ} (start : Fin r)
    (f : Fin r → Col k → Option (Fin r)) (out : Fin r → Bool)
    (correct : ∀ w, accepts start f out w ↔
      equalAt (mark p) (w.foldl extend FactorBound.initial)) :
    Nat.card (Set.range (residual k p)) ≤ r := by
  have per (i : ℕ) : mark p (i+p) = mark p i := by
    simp only [mark, Nat.dvd_add_self_right]
  obtain ⟨g, _, hg⟩ := Live.totalize hk _ hp per start f out correct
  have reached (u : Set.range (residual k p)) :
      ∃ w : List (Col k), residual k p (w.foldl extend FactorBound.initial) = u.val := by
    obtain ⟨q, hq⟩ := u.property
    obtain ⟨w, hw⟩ := reach hk q
    exact ⟨w, by rw [hw, hq]⟩
  let word (u : Set.range (residual k p)) := Classical.choose (reached u)
  let code (u : Set.range (residual k p)) := (word u).foldl g start
  have read (u : Set.range (residual k p)) (v : List (Col k)) :
      u.val v ↔ out (v.foldl g (code u)) = true := by
    have eq : residual k p ((word u).foldl extend FactorBound.initial) = u.val :=
      Classical.choose_spec (reached u)
    rw [←eq]
    simpa only [List.foldl_append, code, residual] using (hg (word u ++ v)).symm
  have inj : Function.Injective code := by
    intro u t e
    apply Subtype.ext
    funext v
    apply propext
    rw [read, read, e]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_le_card_of_injective code inj

/-- A total deterministic comparator attaining the residual count. -/
theorem residual_upper (hk : 2 ≤ k) (hp : 0 < p) :
    let N := Nat.card (Set.range (residual k p))
    ∃ (start : Fin N) (step : Fin N → Col k → Fin N) (out : Fin N → Bool),
      ∀ w : List (Col k), out (w.foldl step start) = true ↔
        equalAt (mark p) (w.foldl extend FactorBound.initial) := by
  let := (residual_finite hk hp).fintype
  apply recognize (mark p) (Set.rangeFactorization (residual k p))
    Nat.card_eq_fintype_card.symm
  intro q q' h v
  have e : residual k p q = residual k p q' := congrArg Subtype.val h
  exact Iff.of_eq (congrFun e v)

end MarkerWindows
