/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Silk.Powers

/-!
# Silk prover: field operations
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

noncomputable section
variable {F : Type*} [Field F]

/-- The element `0` of the field `F`. -/
abbrev cz (F : Type*) [Field F] : F := 0
/-- The element `1` of the field `F`. -/
abbrev co (F : Type*) [Field F] : F := 1
/-- The natural number `n` cast into the field `F`. -/
abbrev cn (F : Type*) [Field F] (n : ℕ) : F := n
/-- The integer `n` cast into the field `F`. -/
abbrev ci (F : Type*) [Field F] (n : ℤ) : F := n
/-- The sum `x + y`. -/
abbrev plus (x y : F) := x + y
/-- The difference `x - y`. -/
abbrev minus (x y : F) := x - y
/-- The negation `-x`. -/
abbrev opp (x : F) := -x
/-- The product `x * y`. -/
abbrev times (x y : F) := x * y
/-- The inverse `x⁻¹`. -/
abbrev inv (x : F) := x⁻¹
/-- The quotient `x / y`. -/
abbrev slash (x y : F) := x / y
/-- The power `x ^ n`. -/
abbrev pow (x : F) (n : ℕ) := x ^ n
/-- The proposition `x = 0`. -/
abbrev van (x : F) := x = 0

lemma atomNat (F : Type*) [Field F] (n : ℕ) : ⌜(n:F)⌝ ≤ 1 := by
  rw [atom_le]
  rw [← nsmul_one]
  exact nsmul_mem (Span.one_le.mp le_rfl) n

lemma atomInt (F : Type*) [Field F] (n : ℤ) : ⌜(n:F)⌝ ≤ 1 := by
  rw [atom_le]
  rw [← zsmul_one]
  exact zsmul_mem (Span.one_le.mp le_rfl) n

variable (x y z : F)
lemma negEq : ⌜-x⌝ = ⌜x⌝ :=
  le_antisymm (atom_le.mpr (neg_mem (mem_atom _)))
    (atom_le.mpr (by simpa using neg_mem (mem_atom (-x))))

lemma van_iff : x ∈ (0 : Span F) ↔ van x := Span.mem_zero

lemma triangleZ (e : x + y = z) : ⌜z⌝ ≤ ⌜x⌝ + ⌜y⌝ :=
  atom_le.mpr (Span.mem_add.mpr ⟨x,mem_atom _,y,mem_atom _,e⟩)

lemma triangleX (e : x + y = z) : ⌜x⌝ ≤ ⌜z⌝ + ⌜y⌝ := by
  subst z
  exact negEq y ▸ triangleZ _ (-y) _ (by simp)

lemma triangleY (e : x + y = z) : ⌜y⌝ ≤ ⌜z⌝ + ⌜x⌝ :=
  triangleX _ _ _ ((add_comm y x).trans e)

lemma plus_eq : x + y = plus x y := rfl
lemma minus_eq : minus x y + y = x := sub_add_cancel x y

lemma slash_atom : ⌜x / y⌝ = ⌜x⌝ * ⌜y⁻¹⌝ := by rw [div_eq_mul_inv, atom_mul]

lemma inv_le : ⌜x⌝ * ⌜x⁻¹⌝ ≤ 1 := by
  by_cases h : x = 0
  · subst x; simp only [atom_zero, zero_mul]; exact bot_le
  rw [← atom_mul, mul_inv_cancel₀ h, atom_one]

lemma inv_ge (h : ¬ van x) : 1 ≤ ⌜x⌝ * ⌜x⁻¹⌝ := by
  rw [← atom_mul, mul_inv_cancel₀ h, atom_one]

lemma invVan (h : van x) : van x⁻¹ := by
  unfold van at *
  rw [h, inv_zero]

end

lemma nonzero (F : Type*) [Field F] : ¬(1 : Span F) ≤ 0 :=
  fun h => one_ne_zero (le_antisymm h bot_le)

lemma noDiv {F : Type*} [Field F] (A B : Span F) (h : M A B 0)
    (na : ¬ A ≤ 0) : B ≤ 0 :=
  (mul_eq_zero.mp (le_antisymm h bot_le) |>.resolve_left fun e => na e.le).le

meta section
open Lean

/-- Wraps a field expression `v` as a prover element whose graph node represents `atom v`. -/
def el (v : Expr) (init : Node → Asm Unit := fun _ => pure ()) : Asm El := do
  return ⟨v,← node (← app ``atom #[v]) init⟩

/-- The wire for the proposition `x = 0`, obtained from membership of `x` in the zero span. -/
def vanishes (x : El) : Asm Wire := do
  return (← mem x (← s0)).convert (← app ``van #[x.val]) (← app ``van_iff #[x.val])

/-- The prover element `0`, with its atom equated to the zero span node. -/
def eZero : Asm El := do
  el (← app ``cz #[]) fun a => do equate a (← s0) (← app ``atom_zero #[])

/-- The prover element `1`, with its atom equated to the unit span node. -/
def eOne : Asm El := do
  el (← app ``co #[]) fun a => do equate a (← s1) (← app ``atom_one #[])

/-- The prover element for the natural number cast `n`, with an edge from its atom to the unit node.
-/
def eNat (n : Expr) : Asm El := do
  el (← app ``cn #[n]) fun a => do edge a (← s1) (← app ``atomNat #[n])

/-- The prover element for the integer cast `n`, with an edge from its atom to the unit node. -/
def eInt (n : Expr) : Asm El := do
  el (← app ``ci #[n]) fun a => do edge a (← s1) (← app ``atomInt #[n])

/-- The prover element `-x`, whose atom is equated with the atom of `x`. -/
def eNeg (x : El) : Asm El := do
  el (← app ``opp #[x.val]) fun a => do equate a x.atom (← app ``negEq #[x.val])

/-- Registers the three rules relating the atoms of `x`, `y`, `z` given a proof `eq` of an additive
relation among them. -/
def triangle (x y z : El) (eq : Expr) : Asm Unit := do
  let p := #[x.val,y.val,z.val,eq]
  addRule x.atom z.atom y.atom (← app ``triangleX p)
  addRule y.atom z.atom x.atom (← app ``triangleY p)
  addRule z.atom x.atom y.atom (← app ``triangleZ p)

/-- Queues the algebraic form `f` as a description of the element `x`. -/
def record (x : El) (f : Form) : Asm Unit :=
  modifyQueue fun q => { q with forms := q.forms.push (x,f) }

/-- The prover element `x + y`, recording its additive form and the corresponding atom rules. -/
def eAdd (x y : El) : Asm El := do
  let p := #[x.val,y.val]
  let v ← app ``plus p
  el v fun a => do
    let z : El := ⟨v,a⟩
    record z (.add x y)
    triangle x y z (← app ``plus_eq p)

/-- The prover element `x - y`, recording its subtractive form and the corresponding atom rules. -/
def eSub (x y : El) : Asm El := do
  let p := #[x.val,y.val]
  let v ← app ``minus p
  el v fun a => do
    let z : El := ⟨v,a⟩
    record z (.sub x y)
    triangle z y x (← app ``minus_eq p)

/-- The prover element `x * y`, recording that its atom is the product of the atoms of `x` and `y`.
-/
def eMul (x y : El) : Asm El := do
  let p := #[x.val,y.val]
  let v ← app ``times p
  el v fun a => do
    record ⟨v,a⟩ (.mul x y)
    asProd a x.atom y.atom (← app ``atom_mul p)

/-- The prover element `x ^ n`, with its atom equated to the `n`-th power of the atom of `x`. -/
def ePow (x : El) (n : Expr) : Asm El := do
  let p := #[x.val,n]
  let v ← app ``pow p
  el v fun a => do
    record ⟨v,a⟩ (.pow x n)
    equate a (← sPow x.atom n) (← app ``atom_pow p)

/-- The prover element `x⁻¹`, with rules linking its atom to that of `x` and relating their
vanishing. -/
def eInv (x : El) : Asm El := do
  let p := #[x.val]
  let v ← app ``inv p
  el v fun a => do
    let y : El := ⟨v,a⟩
    modifyQueue fun q => { q with inverses := q.inverses.push (x,y) }
    let u ← sMul x.atom a
    let o ← s1
    let t ← vanishes x
    edge u o (← app ``inv_le p)
    infer #[t] (← vanishes y) (← app ``invVan p)
    infer #[t.neg] (← le o u) (← app ``inv_ge p)

/-- The prover element `x / y`, whose atom is the product of the atoms of `x` and `y⁻¹`. -/
def eDiv (x y : El) : Asm El := do
  let p := #[x.val,y.val]
  el (← app ``slash p) fun a => do
    asProd a x.atom (← eInv y).atom (← app ``slash_atom p)

/-- Adds the domain rules: `1` is not contained in the zero span, and a product lies in zero only if
a factor does. -/
def finishDomain : Asm Unit := do
  let z ← s0
  refute #[← le (← s1) z] (← app ``nonzero #[])
  for e in (← get).layout.rules.prod do
    let a ← getNode e.d
    let b ← getNode e.e
    infer #[← triple a b z, (← le a z).neg] (← le b z) (← app ``noDiv #[a.val,b.val])

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
