/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Silk.Pins

/-!
# Silk prover: local ring predicates
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable {F : Type*} [Field F] (R P A B : Span F)

lemma prime_mul (h : PrimeAt R P) (ha : A ≤ R) (hb : B ≤ R) (e : M A B P)
    (hna : ¬ A ≤ P) : B ≤ P := by
  intro y hy
  by_contra n
  exact hna fun x hx =>
    (h.prime (ha hx) (hb hy) (Span.mul_le.mp e hx hy)).resolve_right n

lemma prime_pow (n : ℕ) (h : PrimeAt R P) (ha : A ≤ R) (e : A ^ n ≤ P) : A ≤ P := by
  intro x hx
  have hx' : x ^ n ∈ P := e (atom_le.mp (by
    rw [atom_pow]
    exact pow_le_pow_left₀ bot_le (atom_le.mpr hx) n))
  clear e
  induction n with
  | zero =>
    rw [pow_zero] at hx'
    exact (h.proper (Span.one_le.mpr hx')).elim
  | succ n ih =>
    rw [pow_succ] at hx'
    exact (h.prime (h.box.pow_mem (ha hx) n) (ha hx) hx').elim ih id

lemma local_inv (x : F) (h : Local R P) (hx : x ∈ R) (n : x ∉ P) : x⁻¹ ∈ R :=
  h.inv hx n

lemma safe_inv (x : F) (h : Safe R) (hx : x ∈ R) : x⁻¹ ∈ R := h.inv hx

lemma local_inv' (x : F) (h : Local R P) (hx : x⁻¹ ∈ R) (n : x⁻¹ ∉ P) : x ∈ R := by
  simpa only [inv_inv] using h.inv hx n

lemma safe_inv' (x : F) (h : Safe R) (hx : x⁻¹ ∈ R) : x ∈ R := by
  simpa only [inv_inv] using h.inv hx

end

meta section
open Lean

/-- Projects the successive components of the fact wire `w` into the wires `ws`, then optionally
infers `w` back from them via `ctor`. -/
def fields (w : Wire) (name : Name) (ws : Array Wire)
    (ctor : Option Expr := none) : Asm Unit := do
  for h : i in [:ws.size] do
    project w ws[i] i name
  if let some c := ctor then infer ws w c

/-- The wire for the ternary fact `triple r m m`. -/
def over (r m : Node) : Asm Wire := triple r m m

/-- The wire for `Box r`, linked in both directions with its component facts. -/
def box (r : Node) : Asm Wire := do
  prop (← app ``Box #[r.val]) fun w => do
    fields w ``Box #[← le (← s1) r, ← over r r] (← app ``Box.mk #[r.val])

/-- The wire for `Pocket r m`, linked in both directions with its component facts `over r m` and `le
m r`. -/
def pocket (r m : Node) : Asm Wire := do
  let p := #[r.val,m.val]
  prop (← app ``Pocket p) fun w => do
    fields w ``Pocket #[← over r m, ← le m r] (← app ``Pocket.mk p)

/-- The wire for `UnitAt r x`: `x` is nonzero and both `x` and its inverse lie in `r`. -/
def unit (r : Node) (x : El) : Asm Wire := do
  let p := #[r.val,x.val]
  prop (← app ``UnitAt p) fun w => do
    fields w ``UnitAt #[(← vanishes x).neg, ← mem x r, ← mem (← eInv x) r]
      (← app ``UnitAt.mk p)

/-- The wire for `PrimeAt r m`, expanding its components and queueing `(r, m)` as a prime. -/
def prime (r m : Node) : Asm Wire := do
  prop (← app ``PrimeAt #[r.val,m.val]) fun w => do
    fields w ``PrimeAt #[← box r, ← pocket r m, (← le (← s1) m).neg]
    modifyQueue fun q => { q with roots := q.roots.push (r,m,w) }

/-- The wire for `Local r m`, which implies `prime r m`, and queues `(r, m)` as a local pair. -/
def localAt (r m : Node) : Asm Wire := do
  let p := #[r.val,m.val]
  prop (← app ``Local p) fun w => do
    infer #[w] (← prime r m) (← app ``Local.prime p)
    modifyQueue fun q => { q with locals := q.locals.push (r,m,w) }

/-- The wire for `Safe r`, implying `box r`, and queues `r` among the safe nodes. -/
def safe (r : Node) : Asm Wire := do
  prop (← app ``Safe #[r.val]) fun w => do
    fields w ``Safe #[← box r]
    modifyQueue fun q => { q with safes := q.safes.push (r,w) }

/-- The wire for `MaxAt r m`, expanding into `box r`, `pocket r m` and `1` not lying in `m`. -/
def maxAt (r m : Node) : Asm Wire := do
  prop (← app ``MaxAt #[r.val,m.val]) fun w => do
    fields w ``MaxAt #[← box r, ← pocket r m, (← le (← s1) m).neg]

/-- The wire for `Noeth r m`, which entails `over r m`. -/
def noeth (r m : Node) : Asm Wire := do
  prop (← app ``Noeth #[r.val,m.val]) fun w => do
    fields w ``Noeth #[← over r m]

/-- The node for `subfield k`, asserting that it is `Safe`. -/
def sField (k : Expr) : Asm Node := do
  node (← app ``subfield #[k]) fun a => do
    Weave.assert (← safe a) (← app ``safe_subfield #[k])

/-- Final pass adding inference rules, such as `prime_mul`, between the queued predicates and the
recorded product facts. -/
def finishPackages : Asm Unit := do
  -- Save queue pieces (don't keep the whole state alive)
  let q := (← get).layout.queue
  let products := (← get).layout.rules.prod
  for (r,m,w) in q.roots do
    for e in products do
      let a ← getNode e.d
      let b ← getNode e.e
      infer #[w, ← le a r, ← le b r, ← triple a b m, (← le a m).neg]
        (← le b m) (← app ``prime_mul #[r.val,m.val,a.val,b.val])
    for (a,n,b) in q.powers do
      infer #[w, ← le a r, ← le b m] (← le a m)
        (← app ``prime_pow #[r.val,m.val,a.val,n])
  for (x,y) in q.inverses do
    for (r,w) in q.safes do
      let a ← mem x r
      let b ← mem y r
      infer #[w,a] b (← app ``safe_inv #[r.val,x.val])
      infer #[w,b] a (← app ``safe_inv' #[r.val,x.val])
    for (r,m,w) in q.locals do
      let a ← mem x r
      let b ← mem y r
      let p := #[r.val,m.val,x.val]
      infer #[w,a,(← mem x m).neg] b (← app ``local_inv p)
      infer #[w,b,(← mem y m).neg] a (← app ``local_inv' p)

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
