/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Profile

/-!
# Updating the four carry cases

Split each offset into a block index and a low digit. Boundary states account for the part of
the final block left over after processing the complete blocks.
-/

@[expose] public section

namespace FactorBound
noncomputable section

variable {k m : ℕ} {A : Type} {g : ℕ → Fin m} {d : Fin m → Fin k → Fin m}
  {q r : Query}

/-- The carry out of a single digit addition. -/
def overflow (a j : Fin k) (c : Fin 2) : Fin 2 :=
  if a.val + j.val + c.val < k then 0 else 1

/-- The low digit left after carrying. -/
def lowDigit (a j : Fin k) (c : Fin 2) : Fin k :=
  if t : a.val + j.val + c.val < k then ⟨_, t⟩ else ⟨a.val + j.val + c.val - k, by omega⟩

lemma splitDigit (x i : ℕ) (a j : Fin k) (c : Fin 2) :
    x * k + a.val + (i * k + j.val) + c.val =
        (x + i + (overflow a j c).val) * k + (lowDigit a j c).val := by
  rw [Nat.add_mul, Nat.add_mul]
  unfold overflow lowDigit
  split <;> simp <;> omega

/-- The two new carries induced by the low digit of the offset. -/
def hi (z : Col k) (j : Fin k) (c : Carry) : Carry :=
  fun b => overflow (z.1 b) j (c b)

/-- Pull a colouring back along the transitions for a fixed offset digit. -/
def paint (d : Fin m → Fin k → Fin m) (z : Col k) (j : Fin k) (c : Carry)
    (f : V m → A) : V m → A :=
  fun u => f (u.1, d u.2 (lowDigit (z.1 u.1) j (c u.1)))

lemma atDigit (step : ∀ i z, g (i * k + z.val) = d (g i) z)
    (z : Col k) (j : Fin k) (i : ℕ) (c : Carry) (f : V m → A) (b : Bool) :
    f (node g (extend q z) c (i * k + j.val) b) =
    paint d z j c f (node g q (hi z j c) i b) := by
  simp only [node, extend, splitDigit, step, paint, hi]

lemma lastPair (e : profile A g q = profile A g r) (c : Carry) (b : Bool) :
    node g q c q.len b = node g r c r.len b :=
  congrArg (fun x => (b, x)) (congrFun (congrFun (congrArg Prod.fst e) b) (c b))

lemma propagate (step : ∀ i z, g (i * k + z.val) = d (g i) z)
    (e : profile A g q = profile A g r) (z : Col k) (c : Carry) (f : V m → A)
    (u : good g (extend q z) c f) : good g (extend r z) c f := by
  intro t ht
  let j : Fin k := ⟨t % k, Nat.mod_lt _ (by have := z.2.isLt; omega)⟩
  let i := t / k
  have decomp : i * k + j.val = t := Nat.div_add_mod' _ _
  change t < r.len * k + z.2.val at ht
  have p : i ≤ r.len := by
    by_contra! h
    have E := Nat.mul_le_mul_right k (show r.len + 1≤i by omega)
    rw [Nat.add_mul, one_mul] at E
    omega
  rw [← decomp, atDigit step z j i c f, atDigit step z j i c f]
  rcases p.lt_or_eq with l | rfl'
  · apply (transfer e (hi z j c) (paint d z j c f)).mp _ i l
    intro a ha
    rw [← atDigit step, ← atDigit step]
    apply u
    change a * k + j.val < q.len * k + z.2.val
    have w := Nat.mul_le_mul_right k (show a + 1≤q.len by omega)
    rw [Nat.add_mul, one_mul] at w
    omega
  · rw [rfl', ← lastPair e, ← lastPair e, ← atDigit step, ← atDigit step]
    apply u
    change q.len * k + j.val < q.len * k + z.2.val
    rw [rfl'] at decomp
    omega

theorem congr_extend (step : ∀ i z, g (i * k + z.val) = d (g i) z)
    (e : profile A g q = profile A g r) (z : Col k) :
    profile A g (extend q z) = profile A g (extend r z) := by
  apply Prod.ext
  · funext b c
    have x := congrFun (congrFun (congrArg Prod.fst e) b) (overflow (z.1 b) z.2 c)
    simp only [profile] at x
    simp only [profile, extend, splitDigit, step, x]
  · funext c
    apply congrArg (compress (A := A) (S := V m))
    funext f
    exact propext ⟨propagate step e z c f, propagate step e.symm z c f⟩

lemma congr_out {h : ℕ → A} {τ : Fin m → A} (out : ∀ i, h i = τ (g i))
    (e : profile A g q = profile A g r) : equalAt h q ↔ equalAt h r := by
  simpa only [good, node, Fin.val_zero, Nat.add_zero, equalAt, out] using
    transfer e (fun _ => 0) (fun p => τ p.2)

end
end FactorBound
