/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import Mathlib.ModelTheory.Satisfiability

/-!
# First-Order Syntax of ZFC, CH, and Erdős Problem #1127

This module defines the first-order language of set theory `ZFCLanguage`, a composable
de Bruijn formula library with verified realization lemmas, the standard axiom set `ZFC`,
the Continuum Hypothesis sentence `chSentence`, and the exact first-order sentence
`erdos1127Sentence` corresponding to Erdős Problem #1127:

> Can Euclidean space `ℝⁿ` (`n ≥ 1`) be partitioned into countably many sets such that
> within each set all pairwise distances are distinct?

It also provides the satisfiability/consistency interface (`Consistent`) and the
Downward Löwenheim–Skolem theorem producing countable models of any consistent
extension of `ZFC`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped Cardinal FirstOrder

namespace Erdos1127

/-! ### 1. The First-Order Language of Set Theory -/

/-- The language of set theory `ZFCLanguage`: no function symbols and one binary membership
relation. -/
def ZFCLanguage : Language.{0, 0} where
  Functions := fun _ => PEmpty
  Relations := fun
    | 2 => PUnit
    | _ => PEmpty

namespace ZFCLanguage

/-- The binary membership relation symbol `∈`. -/
def memRel : ZFCLanguage.Relations 2 := PUnit.unit

/-- Shorthand for membership in an `ZFCLanguage`-structure. -/
def Mem {M : Type*} [ZFCLanguage.Structure M] (x y : M) : Prop :=
  Structure.RelMap memRel ![x, y]

/-- The membership relation in the model. -/
scoped infix:50 " ∈ₘ " => Mem

/-- Bounded variable term `v i` in context `Fin n`. -/
abbrev bvar {n : ℕ} (i : Fin n) : ZFCLanguage.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Atomic membership formula `v i ∈ v j`. -/
def memF {n : ℕ} (i j : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  memRel.boundedFormula₂ (bvar i) (bvar j)

/-- Atomic equality formula `v i = v j`. -/
def eqF {n : ℕ} (i j : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  (bvar i).bdEqual (bvar j)

/-- Bounded universal quantifier `∀ x ∈ v i, φ` where `x` is bound at `Fin.last n`. -/
def ballF {n : ℕ} (i : Fin n) (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) :
    ZFCLanguage.BoundedFormula Empty n :=
  ∀' ((memF (Fin.last n) i.castSucc) ⟹ φ)

/-- Bounded existential quantifier `∃ x ∈ v i, φ` where `x` is bound at `Fin.last n`. -/
def bexF {n : ℕ} (i : Fin n) (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) :
    ZFCLanguage.BoundedFormula Empty n :=
  ∃' ((memF (Fin.last n) i.castSucc) ⊓ φ)

/-- Embed a formula `φ : ZFCLanguage.Formula (Fin m)` into context `Fin k` along `g : Fin m → Fin
k`. -/
def substVars {m k : ℕ} (g : Fin m → Fin k) (φ : ZFCLanguage.Formula (Fin m)) :
    ZFCLanguage.BoundedFormula Empty k :=
  (BoundedFormula.relabel (fun i => (Sum.inr (g i) : Empty ⊕ Fin k)) φ).castLE (by omega)

/-- Convenience index for the last bound variable in `Fin (n + 1)`. -/
abbrev z0 {n : ℕ} : Fin (n + 1) := Fin.last n

/-- Convenience index for the second-to-last bound variable in `Fin (n + 2)`. -/
abbrev z1 {n : ℕ} : Fin (n + 2) := (Fin.last n).castSucc

/-- Convenience index for the third-to-last bound variable in `Fin (n + 3)`. -/
abbrev z2 {n : ℕ} : Fin (n + 3) := ((Fin.last n).castSucc).castSucc

/-- Convenience index for the fourth-to-last bound variable in `Fin (n + 4)`. -/
abbrev z3 {n : ℕ} : Fin (n + 4) := (((Fin.last n).castSucc).castSucc).castSucc

/-- Convenience index for the fifth-to-last bound variable in `Fin (n + 5)`. -/
abbrev z4 {n : ℕ} : Fin (n + 5) := ((((Fin.last n).castSucc).castSucc).castSucc).castSucc

/-- Convenience index for the sixth-to-last bound variable in `Fin (n + 6)`. -/
abbrev z5 {n : ℕ} : Fin (n + 6) := (((((Fin.last n).castSucc).castSucc).castSucc).castSucc).castSucc

/-! ### 2. Realization Lemmas for Core Combinators -/

section RealizeCore

variable {M : Type*} [ZFCLanguage.Structure M] {v : Empty → M}

@[simp]
lemma realize_memF {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (memF i j).Realize v xs ↔ xs i ∈ₘ xs j := by
  simp [memF, bvar, Mem]

@[simp]
lemma realize_eqF {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (eqF i j).Realize v xs ↔ xs i = xs j := by
  simp [eqF, bvar]

@[simp]
lemma realize_ballF {n : ℕ} (i : Fin n) (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) (xs :
  Fin n → M) :
    (ballF i φ).Realize v xs ↔ ∀ a : M, a ∈ₘ xs i → φ.Realize v (Fin.snoc xs a) := by
  simp [ballF]

@[simp]
lemma realize_bexF {n : ℕ} (i : Fin n) (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) (xs :
  Fin n → M) :
    (bexF i φ).Realize v xs ↔ ∃ a : M, a ∈ₘ xs i ∧ φ.Realize v (Fin.snoc xs a) := by
  simp [bexF]

@[simp]
lemma realize_substVars {m k : ℕ} (g : Fin m → Fin k) (φ : ZFCLanguage.Formula (Fin m))
    (xs : Fin k → M) :
    (substVars g φ).Realize v xs ↔ φ.Realize (xs ∘ g) := by
  unfold substVars
  rw [BoundedFormula.realize_castLE_of_eq (by omega)]
  rw [BoundedFormula.realize_relabel]
  simp only [Formula.Realize]
  apply Iff.of_eq
  congr 1
  · funext i; exact Fin.elim0 i

end RealizeCore

/-! ### 3. Set-Theoretic Predicates in `ZFCLanguage` -/

/-- `v i ⊆ v j`: `∀ z ∈ v i, z ∈ v j`. -/
def subF {n : ℕ} (i j : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ballF i (memF z0 j.castSucc)

/-- `v i = ∅`: `∀ z, z ∉ v i`. -/
def emptyF {n : ℕ} (i : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∀' (∼ (memF z0 i.castSucc))

/-- `v p = {v a, v b}`: `∀ z, z ∈ v p ↔ z = v a ∨ z = v b`. -/
def pairF {n : ℕ} (p a b : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∀' ((memF z0 p.castSucc) ⇔ (eqF z0 a.castSucc ⊔ eqF z0 b.castSucc))

/-- `v s = {v a}`: `∀ z, z ∈ v s ↔ z = v a`. -/
def singF {n : ℕ} (s a : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∀' ((memF z0 s.castSucc) ⇔ eqF z0 a.castSucc)

/-- `v p = ⟨v a, v b⟩` (Kuratowski ordered pair `{{a}, {a, b}}`). -/
def opairF {n : ℕ} (p a b : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∃' (∃' (singF z1 a.castSucc.castSucc ⊓
          pairF z0 a.castSucc.castSucc b.castSucc.castSucc ⊓
          pairF p.castSucc.castSucc z1 z0))

/-- `⟨v a, v b⟩ ∈ v r`. -/
def memOpairF {n : ℕ} (r a b : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  bexF r (opairF z0 a.castSucc b.castSucc)

/-- `v f` is a function from `v X` to `v Y`. -/
def isFuncF {n : ℕ} (f X Y : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  (ballF f (bexF X.castSucc (bexF Y.castSucc.castSucc (opairF z2 z1 z0)))) ⊓
  (ballF X (bexF Y.castSucc
    (memOpairF f.castSucc.castSucc z1 z0 ⊓
     ∀' (memOpairF f.castSucc.castSucc.castSucc z2 z0 ⟹ eqF z0 z1))))

/-- `v f` is an injection from `v X` to `v Y`. -/
def isInjF {n : ℕ} (f X Y : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  isFuncF f X Y ⊓
  ballF X (ballF X.castSucc (ballF Y.castSucc.castSucc
    ((memOpairF f.castSucc.castSucc.castSucc z2 z0 ⊓
      memOpairF f.castSucc.castSucc.castSucc z1 z0) ⟹ eqF z2 z1)))

/-- `v f` is a bijection from `v X` to `v Y`. -/
def isBijF {n : ℕ} (f X Y : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  isInjF f X Y ⊓
  ballF Y (bexF X.castSucc (memOpairF f.castSucc.castSucc z0 z1))

/-- `|v X| ≤ |v Y|`: there exists an injection `f : X → Y`. -/
def cardLeF {n : ℕ} (X Y : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∃' (isInjF z0 X.castSucc Y.castSucc)

/-- `|v X| = |v Y|`: there exists a bijection `f : X → Y`. -/
def cardEqF {n : ℕ} (X Y : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∃' (isBijF z0 X.castSucc Y.castSucc)

/-- `|v X| < |v Y|`: `|X| ≤ |Y|` and `|X| ≠ |Y|`. -/
def cardLtF {n : ℕ} (X Y : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  cardLeF X Y ⊓ ∼ (cardEqF X Y)

/-- `v P = 𝒫(v X)`: `∀ z, z ∈ P ↔ z ⊆ X`. -/
def isPowerSetF {n : ℕ} (P X : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∀' ((memF z0 P.castSucc) ⇔ subF z0 X.castSucc)

/-- `v P = v X × v Y`: `∀ p, p ∈ P ↔ ∃ x ∈ X, ∃ y ∈ Y, p = ⟨x, y⟩`. -/
def isProdF {n : ℕ} (P X Y : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∀' ((memF z0 P.castSucc) ⇔ bexF X.castSucc (bexF Y.castSucc.castSucc (opairF z2 z1 z0)))

/-- `v F = (v Y)^(v X)` (set of all functions `X → Y`). -/
def isFuncSpaceF {n : ℕ} (F X Y : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∀' ((memF z0 F.castSucc) ⇔ isFuncF z0 X.castSucc Y.castSucc)

/-- `v x` is transitive: `∀ y ∈ x, y ⊆ x`. -/
def isTransitiveF {n : ℕ} (x : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ballF x (subF z0 x.castSucc)

/-- `v x` is a von Neumann ordinal (transitive and strictly linearly ordered by `∈`;
well-foundedness follows from Foundation in `ZFC`). -/
def isOrdinalF {n : ℕ} (x : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  isTransitiveF x ⊓
  ballF x (∼ (memF z0 z0)) ⊓
  ballF x (ballF x.castSucc (ballF x.castSucc.castSucc
    ((memF z2 z1 ⊓ memF z1 z0) ⟹ memF z2 z0))) ⊓
  ballF x (ballF x.castSucc (memF z1 z0 ⊔ eqF z1 z0 ⊔ memF z0 z1))

/-- `v s = v a ∪ {v a}` (ordinal successor). -/
def isSuccOrdF {n : ℕ} (s a : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∀' ((memF z0 s.castSucc) ⇔ (memF z0 a.castSucc ⊔ eqF z0 a.castSucc))

/-- `v x` is a limit ordinal: ordinal, nonempty, and closed under strict upper bounds. -/
def isLimitOrdF {n : ℕ} (x : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  isOrdinalF x ⊓
  (∃' (memF z0 x.castSucc)) ⊓
  ballF x (bexF x.castSucc (memF z1 z0))

/-- `v w` is `ω`: the least limit ordinal. -/
def isOmegaF {n : ℕ} (w : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  isLimitOrdF w ⊓ ballF w (∼ (isLimitOrdF z0))

/-- `v A` is finite: equinumerous with some `k ∈ ω`. -/
def isFiniteF {n : ℕ} (A : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∃' (isOmegaF z0 ⊓ bexF z0 (cardEqF A.castSucc.castSucc z0))

/-- `v Y` is infinite. -/
def isInfiniteF {n : ℕ} (Y : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∼ (isFiniteF Y)

/-- `v k` is a cardinal (initial ordinal). -/
def isCardinalF {n : ℕ} (k : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  isOrdinalF k ⊓ ballF k (∼ (cardEqF z0 k.castSucc))

/-- `v k` is an infinite cardinal (`ω ⊆ k`). -/
def isInfCardinalF {n : ℕ} (k : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  isCardinalF k ⊓ ∃' (isOmegaF z0 ⊓ subF z0 k.castSucc)

/-- `v s = (v k)⁺` (cardinal successor). -/
def isSuccCardF {n : ℕ} (s k : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  isCardinalF s ⊓ isCardinalF k ⊓ memF k s ⊓
  ballF s (isCardinalF z0 ⟹ subF z0 k.castSucc)

/-- `v P = [v X]^{<ω}` (set of all finite subsets of `X`). -/
def isFinSubF {n : ℕ} (P X : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∀' ((memF z0 P.castSucc) ⇔ (subF z0 X.castSucc ⊓ isFiniteF z0))

/-! ### 4. Complete Ordered Field & Squared-Distance Predicates in `ZFCLanguage` -/

/-- `v op (⟨v a, v b⟩) = v c`, i.e., `⟨⟨a, b⟩, c⟩ ∈ op`. -/
def binOpAppF {n : ℕ} (op a b c : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ∃' (opairF z0 a.castSucc b.castSucc ⊓ memOpairF op.castSucc z0 c.castSucc)

/-- `v op` is associative on `v R`. -/
def isAssocOpF {n : ℕ} (op R : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ballF R (ballF R.castSucc (ballF R.castSucc.castSucc
    (bexF R.castSucc.castSucc.castSucc (bexF R.castSucc.castSucc.castSucc.castSucc
      (bexF R.castSucc.castSucc.castSucc.castSucc.castSucc
        (binOpAppF op.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc z5 z4 z2 ⊓
         binOpAppF op.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc z2 z3 z0 ⊓
         binOpAppF op.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc z4 z3 z1 ⊓
         binOpAppF op.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc z5 z1 z0))))))

/-- `v op` is commutative on `v R`. -/
def isCommOpF {n : ℕ} (op R : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ballF R (ballF R.castSucc (bexF R.castSucc.castSucc
    (binOpAppF op.castSucc.castSucc.castSucc z2 z1 z0 ⊓
     binOpAppF op.castSucc.castSucc.castSucc z1 z2 z0)))

/-- `v mul` distributes over `v add` on `v R`: `a * (b + c) = a * b + a * c`. -/
def isDistribF {n : ℕ} (add mul R : Fin n) : ZFCLanguage.BoundedFormula Empty n :=
  ballF R (ballF R.castSucc (ballF R.castSucc.castSucc
    -- z2=a, z1=b, z0=c; then bind bc=b+c, ab=a*b, ac=a*c, res=a*(b+c)
    (bexF R.castSucc.castSucc.castSucc
      (bexF R.castSucc.castSucc.castSucc.castSucc
        (bexF R.castSucc.castSucc.castSucc.castSucc.castSucc
          (bexF R.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
            -- a=n, b=n+1, c=n+2, bc=n+3, ab=n+4, ac=n+5, res=n+6
            (binOpAppF add.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              ⟨n + 1, by omega⟩ ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ ⊓
             binOpAppF
               mul.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ⟨n + 4, by omega⟩ ⊓
             binOpAppF
               mul.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              ⟨n, by omega⟩ ⟨n + 2, by omega⟩ ⟨n + 5, by omega⟩ ⊓
             binOpAppF
               mul.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              ⟨n, by omega⟩ ⟨n + 3, by omega⟩ ⟨n + 6, by omega⟩ ⊓
             binOpAppF
               add.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              ⟨n + 4, by omega⟩ ⟨n + 5, by omega⟩ ⟨n + 6, by omega⟩)))))))

/-- `(R, add, mul, le, zero, one)` is a Dedekind-complete ordered field in `ZFCLanguage`. -/
def isCompleteOrderedFieldF {n : ℕ} (R add mul le zero one : Fin n) :
    ZFCLanguage.BoundedFormula Empty n :=
  -- 1. `add, mul : R × R → R`, `le ⊆ R × R`, `zero, one ∈ R`, `zero ≠ one`
  (∃' (isProdF z0 R.castSucc R.castSucc ⊓
       isFuncF add.castSucc z0 R.castSucc ⊓
       isFuncF mul.castSucc z0 R.castSucc ⊓
       subF le.castSucc z0)) ⊓
  memF zero R ⊓ memF one R ⊓ ∼ (eqF zero one) ⊓
  -- 2. Commutative field axioms
  isAssocOpF add R ⊓ isCommOpF add R ⊓
  isAssocOpF mul R ⊓ isCommOpF mul R ⊓
  isDistribF add mul R ⊓
  ballF R (binOpAppF add.castSucc z0 zero.castSucc z0) ⊓
  ballF R (binOpAppF mul.castSucc z0 one.castSucc z0) ⊓
  ballF R (bexF R.castSucc (binOpAppF add.castSucc.castSucc z1 z0 zero.castSucc.castSucc)) ⊓
  ballF R ((∼ (eqF z0 zero.castSucc)) ⟹
    bexF R.castSucc (binOpAppF mul.castSucc.castSucc z1 z0 one.castSucc.castSucc)) ⊓
  -- 3. Linear order `le` compatible with `add` and `mul`
  ballF R (memOpairF le.castSucc z0 z0) ⊓
  ballF R (ballF R.castSucc
    ((memOpairF le.castSucc.castSucc z1 z0 ⊓ memOpairF le.castSucc.castSucc z0 z1) ⟹
      eqF z1 z0)) ⊓
  ballF R (ballF R.castSucc (ballF R.castSucc.castSucc
    ((memOpairF le.castSucc.castSucc.castSucc z2 z1 ⊓
      memOpairF le.castSucc.castSucc.castSucc z1 z0) ⟹
      memOpairF le.castSucc.castSucc.castSucc z2 z0))) ⊓
  ballF R (ballF R.castSucc
    (memOpairF le.castSucc.castSucc z1 z0 ⊔ memOpairF le.castSucc.castSucc z0 z1)) ⊓
  -- Translation invariance: `a ≤ b → a + c ≤ b + c`
  ballF R (ballF R.castSucc (ballF R.castSucc.castSucc
    (memOpairF le.castSucc.castSucc.castSucc z2 z1 ⟹
      bexF R.castSucc.castSucc.castSucc (bexF R.castSucc.castSucc.castSucc.castSucc
        (binOpAppF add.castSucc.castSucc.castSucc.castSucc.castSucc z4 z2 z1 ⊓
         binOpAppF add.castSucc.castSucc.castSucc.castSucc.castSucc z3 z2 z0 ⊓
         memOpairF le.castSucc.castSucc.castSucc.castSucc.castSucc z1 z0))))) ⊓
  -- Nonnegative product: `0 ≤ a ∧ 0 ≤ b → 0 ≤ a * b`
  ballF R (ballF R.castSucc
    ((memOpairF le.castSucc.castSucc zero.castSucc.castSucc z1 ⊓
      memOpairF le.castSucc.castSucc zero.castSucc.castSucc z0) ⟹
      bexF R.castSucc.castSucc
        (binOpAppF mul.castSucc.castSucc.castSucc z2 z1 z0 ⊓
         memOpairF le.castSucc.castSucc.castSucc zero.castSucc.castSucc.castSucc z0))) ⊓
  -- 4. Dedekind completeness: every nonempty bounded-above subset `S ⊆ R` has a least upper bound
  ∀' ((subF z0 R.castSucc ⊓
       (∃' (memF z0 z1)) ⊓
       bexF R.castSucc (ballF z1 (memOpairF le.castSucc.castSucc.castSucc z0 z1))) ⟹
      bexF R.castSucc
        (ballF z1 (memOpairF le.castSucc.castSucc.castSucc z0 z1) ⊓
         ballF R.castSucc.castSucc
           (ballF z2 (memOpairF le.castSucc.castSucc.castSucc.castSucc z0 z1) ⟹
            memOpairF le.castSucc.castSucc.castSucc z1 z0)))

/-- `s : (n ∪ {n}) → R` is the cumulative sum-of-squares sequence `s(k) = ∑_{i<k} (x(i) - y(i))²`
for `x, y : n → R`. -/
def isSqDistSeqF {m : ℕ} (s dim R add mul zero x y : Fin m) : ZFCLanguage.BoundedFormula Empty m :=
  -- `∃ sn, isSuccOrdF sn dim ∧ isFuncF s sn R`
  -- `∧ (∀ e, emptyF e → ⟨e, zero⟩ ∈ s)`
  -- `∧ ∀ i ∈ dim, ∀ j, isSuccOrdF j i →`
  -- `  ∃ xi yi d d2 si sj ∈ R, ⟨i, xi⟩ ∈ x ∧ ⟨i, yi⟩ ∈ y ∧ yi + d = xi ∧ d * d = d2 ∧ ⟨i, si⟩ ∈ s
  -- ∧ si + d2 = sj ∧ ⟨j, sj⟩ ∈ s`
  ∃' (isSuccOrdF z0 dim.castSucc ⊓
      isFuncF s.castSucc z0 R.castSucc) ⊓
  ∀' (emptyF z0 ⟹ memOpairF s.castSucc z0 zero.castSucc) ⊓
  ballF dim (∀' (isSuccOrdF z0 z1 ⟹
    -- m = i, m+1 = j; bind xi(m+2), yi(m+3), d(m+4), d2(m+5), si(m+6), sj(m+7)
    bexF R.castSucc.castSucc
      (bexF R.castSucc.castSucc.castSucc
        (bexF R.castSucc.castSucc.castSucc.castSucc
          (bexF R.castSucc.castSucc.castSucc.castSucc.castSucc
            (bexF R.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              (bexF R.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                (memOpairF x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                  ⟨m, by omega⟩ ⟨m + 2, by omega⟩ ⊓
                 memOpairF
                   y.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                  ⟨m, by omega⟩ ⟨m + 3, by omega⟩ ⊓
                 binOpAppF
                   add.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                  ⟨m + 3, by omega⟩ ⟨m + 4, by omega⟩ ⟨m + 2, by omega⟩ ⊓
                 binOpAppF
                   mul.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                  ⟨m + 4, by omega⟩ ⟨m + 4, by omega⟩ ⟨m + 5, by omega⟩ ⊓
                 memOpairF
                   s.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                  ⟨m, by omega⟩ ⟨m + 6, by omega⟩ ⊓
                 binOpAppF
                   add.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                  ⟨m + 6, by omega⟩ ⟨m + 5, by omega⟩ ⟨m + 7, by omega⟩ ⊓
                 memOpairF
                   s.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                  ⟨m + 1, by omega⟩ ⟨m + 7, by omega⟩))))))))

/-- Squared Euclidean distance equality `∑_{i<dim} (x(i) - y(i))² = ∑_{i<dim} (u(i) - v(i))²`. -/
def sqDistEqF {m : ℕ} (dim R add mul zero x y u v : Fin m) : ZFCLanguage.BoundedFormula Empty m :=
  ∃' (∃' (bexF R.castSucc.castSucc
    (isSqDistSeqF z2 dim.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc
       add.castSucc.castSucc.castSucc mul.castSucc.castSucc.castSucc zero.castSucc.castSucc.castSucc
       x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc ⊓
     isSqDistSeqF z1 dim.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc
       add.castSucc.castSucc.castSucc mul.castSucc.castSucc.castSucc zero.castSucc.castSucc.castSucc
       u.castSucc.castSucc.castSucc v.castSucc.castSucc.castSucc ⊓
     memOpairF z2 dim.castSucc.castSucc.castSucc z0 ⊓
     memOpairF z1 dim.castSucc.castSucc.castSucc z0)))

/-- Countable distinct-distance decomposition of `R^dim` inside `ZFCLanguage`. -/
def E1127DimF {m : ℕ} (dim ω R add mul zero : Fin m) : ZFCLanguage.BoundedFormula Empty m :=
  ∃' (isFuncSpaceF z0 dim.castSucc R.castSucc ⊓
    ∃' (isFuncF z0 z1 ω.castSucc.castSucc ⊓
      -- Context: m = Rn, m+1 = c; bind x(m+2), y(m+3), u(m+4), v(m+5), k(m+6)
      ballF z1 (ballF ⟨m, by omega⟩ (ballF ⟨m, by omega⟩ (ballF ⟨m, by omega⟩
        (ballF ω.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
          ((memOpairF ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ ⟨m + 6, by omega⟩ ⊓
            memOpairF ⟨m + 1, by omega⟩ ⟨m + 3, by omega⟩ ⟨m + 6, by omega⟩ ⊓
            memOpairF ⟨m + 1, by omega⟩ ⟨m + 4, by omega⟩ ⟨m + 6, by omega⟩ ⊓
            memOpairF ⟨m + 1, by omega⟩ ⟨m + 5, by omega⟩ ⟨m + 6, by omega⟩ ⊓
            ∼ (eqF ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩) ⊓
            ∼ (eqF ⟨m + 4, by omega⟩ ⟨m + 5, by omega⟩) ⊓
            sqDistEqF dim.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              R.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              add.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              mul.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              zero.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ ⟨m + 4, by omega⟩ ⟨m + 5, by omega⟩) ⟹
           ((eqF ⟨m + 2, by omega⟩ ⟨m + 4, by omega⟩ ⊓ eqF ⟨m + 3, by omega⟩ ⟨m + 5, by omega⟩) ⊔
            (eqF ⟨m + 2, by omega⟩ ⟨m + 5, by omega⟩ ⊓ eqF ⟨m + 3, by omega⟩ ⟨m + 4,
              by omega⟩)))))))))

/-! ### 5. Standard ZFC Axioms, `chSentence`, and `erdos1127Sentence` -/

/-- Axiom of Extensionality: sets with the same elements are equal. -/
def axExt : ZFCLanguage.Sentence :=
  ∀' (∀' ((subF z1 z0 ⊓ subF z0 z1) ⟹ eqF z1 z0))

/-- Axiom of Empty Set. -/
def axEmpty : ZFCLanguage.Sentence :=
  ∃' (emptyF z0)

/-- Axiom of Pairing. -/
def axPair : ZFCLanguage.Sentence :=
  ∀' (∀' (∃' (pairF z0 z2 z1)))

/-- Axiom of Union. -/
def axUnion : ZFCLanguage.Sentence :=
  ∀' (∃' (∀' ((memF z0 z1) ⇔ bexF z2 (memF z1 z0))))

/-- Axiom of Power Set. -/
def axPower : ZFCLanguage.Sentence :=
  ∀' (∃' (∀' ((memF z0 z1) ⇔ subF z0 z2)))

/-- Axiom of Infinity. -/
def axInf : ZFCLanguage.Sentence :=
  ∃' ((∃' (emptyF z0 ⊓ memF z0 z1)) ⊓
      ballF z0 (∃' (isSuccOrdF z0 z1 ⊓ memF z0 z2)))

/-- Axiom of Foundation (Regularity). -/
def axReg : ZFCLanguage.Sentence :=
  ∀' ((∃' (memF z0 z1)) ⟹ bexF z0 (∀' (memF z0 z1 ⟹ ∼ (memF z0 z2))))

/-- Axiom Schema of Separation for a formula `φ` with `n` parameters and 1 element variable. -/
def axSep (n : ℕ) (φ : ZFCLanguage.Formula (Fin (n + 1))) : ZFCLanguage.Sentence :=
  BoundedFormula.alls (n := n) <|
    ∀' (∃' (∀' ((memF z0 z1) ⇔
      (memF z0 z2 ⊓
        substVars (fun i : Fin (n + 1) =>
          if h : i.val < n then ⟨i.val, by omega⟩ else ⟨n + 2, by omega⟩) φ))))

/-- Axiom Schema of Replacement for a formula `φ` with `n` parameters and 2 variables `(x, y)`. -/
def axRep (n : ℕ) (φ : ZFCLanguage.Formula (Fin (n + 2))) : ZFCLanguage.Sentence :=
  let φ_xy : ZFCLanguage.BoundedFormula Empty (n + 4) :=
    substVars (fun i : Fin (n + 2) =>
      if h : i.val < n then ⟨i.val, by omega⟩
      else if h2 : i.val = n then ⟨n + 1, by omega⟩
      else ⟨n + 2, by omega⟩) φ
  let φ_xz : ZFCLanguage.BoundedFormula Empty (n + 4) :=
    substVars (fun i : Fin (n + 2) =>
      if h : i.val < n then ⟨i.val, by omega⟩
      else if h2 : i.val = n then ⟨n + 1, by omega⟩
      else ⟨n + 3, by omega⟩) φ
  let φ_xy_in_B : ZFCLanguage.BoundedFormula Empty (n + 4) :=
    substVars (fun i : Fin (n + 2) =>
      if h : i.val < n then ⟨i.val, by omega⟩
      else if h2 : i.val = n then ⟨n + 3, by omega⟩
      else ⟨n + 2, by omega⟩) φ
  BoundedFormula.alls (n := n) <|
    ∀' (
      (ballF z0 (∀' (∀' ((φ_xy ⊓ φ_xz) ⟹ eqF z1 z0)))) ⟹
      ∃' (∀' ((memF z0 z1) ⇔ bexF z2 φ_xy_in_B)))

/-- Axiom of Choice (Zermelo choice function for every family of nonempty sets). -/
def axChoice : ZFCLanguage.Sentence :=
  ∀' (
    (ballF z0 (∃' (memF z0 z1))) ⟹
    ∃' (ballF z1 (∃' (memF z0 z1 ⊓ memOpairF z2 z1 z0)) ⊓
        ballF z0 (bexF z2 (bexF z0 (opairF z2 z1 z0))) ⊓
        ballF z1 (∀' (∀' ((memOpairF z3 z2 z1 ⊓ memOpairF z3 z2 z0) ⟹ eqF z1 z0)))))

/-- The first-order theory `ZFC` in `ZFCLanguage`. -/
def ZFC : ZFCLanguage.Theory :=
  {axExt, axEmpty, axPair, axUnion, axPower, axInf, axReg, axChoice} ∪
  {ψ | ∃ n φ, ψ = axSep n φ} ∪
  {ψ | ∃ n φ, ψ = axRep n φ}

/-- First-order sentence `chSentence`: the Continuum Hypothesis `|𝒫(ω)| = ω₁`. -/
def chSentence : ZFCLanguage.Sentence :=
  ∀' (∀' (∀' ((isOmegaF z2 ⊓ isPowerSetF z1 z2 ⊓ isSuccCardF z0 z2) ⟹ cardEqF z1 z0)))

/-- First-order sentence `erdos1127Sentence`: literal translation of Erdős Problem #1127 in
`ZFCLanguage` —
  for every Dedekind-complete ordered field `R` and every positive
integer `n ∈ ω \ {0}`, `Rⁿ` admits a countable coloring whose fibers have all pairwise
Euclidean distances distinct. -/
def erdos1127Sentence : ZFCLanguage.Sentence :=
  -- Context: 0=R, 1=add, 2=mul, 3=le, 4=zero, 5=one, 6=ω, 7=dim
  ∀' (∀' (∀' (∀' (∀' (∀'
    (isCompleteOrderedFieldF z5 z4 z3 z2 z1 z0 ⟹
      ∀' (isOmegaF z0 ⟹
        ballF z0 ((∼ (emptyF z0)) ⟹
          E1127DimF ⟨7, by omega⟩ ⟨6, by omega⟩ ⟨0, by omega⟩
            ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩))))))))

/-! ### 6. Realization Lemmas for Set-Theoretic Predicates -/

section RealizePreds

variable {M : Type*} [ZFCLanguage.Structure M] {v : Empty → M}

@[simp]
lemma realize_subF {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (subF i j).Realize v xs ↔ ∀ a : M, a ∈ₘ xs i → a ∈ₘ xs j := by
  simp [subF]

@[simp]
lemma realize_emptyF {n : ℕ} (i : Fin n) (xs : Fin n → M) :
    (emptyF i).Realize v xs ↔ ∀ a : M, ¬ (a ∈ₘ xs i) := by
  simp [emptyF]

@[simp]
lemma realize_pairF {n : ℕ} (p a b : Fin n) (xs : Fin n → M) :
    (pairF p a b).Realize v xs ↔ ∀ z : M, z ∈ₘ xs p ↔ z = xs a ∨ z = xs b := by
  simp [pairF]

@[simp]
lemma realize_singF {n : ℕ} (s a : Fin n) (xs : Fin n → M) :
    (singF s a).Realize v xs ↔ ∀ z : M, z ∈ₘ xs s ↔ z = xs a := by
  simp [singF]

@[simp]
lemma realize_opairF {n : ℕ} (p a b : Fin n) (xs : Fin n → M) :
    (opairF p a b).Realize v xs ↔
      ∃ s₁ s₂ : M, (∀ z, z ∈ₘ s₁ ↔ z = xs a) ∧
                   (∀ z, z ∈ₘ s₂ ↔ z = xs a ∨ z = xs b) ∧
                   (∀ z, z ∈ₘ xs p ↔ z = s₁ ∨ z = s₂) := by
  simp only [opairF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_singF,
    realize_pairF, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨s₁, s₂, ⟨h₁, h₂⟩, h₃⟩; exact ⟨s₁, s₂, h₁, h₂, h₃⟩
  · rintro ⟨s₁, s₂, h₁, h₂, h₃⟩; exact ⟨s₁, s₂, ⟨h₁, h₂⟩, h₃⟩

@[simp]
lemma realize_memOpairF {n : ℕ} (r a b : Fin n) (xs : Fin n → M) :
    (memOpairF r a b).Realize v xs ↔
      ∃ p : M, p ∈ₘ xs r ∧
        ∃ s₁ s₂ : M, (∀ z, z ∈ₘ s₁ ↔ z = xs a) ∧
                     (∀ z, z ∈ₘ s₂ ↔ z = xs a ∨ z = xs b) ∧
                     (∀ z, z ∈ₘ p ↔ z = s₁ ∨ z = s₂) := by
  simp [memOpairF]

@[simp]
lemma realize_isSuccOrdF {n : ℕ} (s a : Fin n) (xs : Fin n → M) :
    (isSuccOrdF s a).Realize v xs ↔ ∀ z : M, z ∈ₘ xs s ↔ z ∈ₘ xs a ∨ z = xs a := by
  simp [isSuccOrdF]

end RealizePreds

/-! ### 7. Consistency, Semantic Entailment, and Countable Models -/

/-- Consistency of a first-order theory in `ZFCLanguage`, defined via satisfiability (equivalent to
syntactic consistency by Gödel's Completeness Theorem). -/
def Consistent (T : ZFCLanguage.Theory) : Prop :=
  T.IsSatisfiable

theorem models_iff_not_consistent (T : ZFCLanguage.Theory) (φ : ZFCLanguage.Sentence) :
    T ⊨ᵇ φ ↔ ¬ Consistent (insert φ.not T) := by
  unfold Consistent
  rw [Theory.models_iff_not_satisfiable, Set.union_singleton]

theorem consistent_of_model (T : ZFCLanguage.Theory) (M :
  Type*) [Nonempty M] [ZFCLanguage.Structure M]
    [M ⊨ T] : Consistent T :=
  Theory.Model.isSatisfiable M

/-- Any model of `ZFC` is infinite (witnessed by Infinity, Pairing, and Regularity). -/
lemma infinite_of_models_ZFC (M : Type*) [ZFCLanguage.Structure M] [hM : M ⊨ ZFC] : Infinite M := by
  have hInf : M ⊨ axInf := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  have hPair : M ⊨ axPair := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  have hReg : M ⊨ axReg := Theory.realize_sentence_of_mem ZFC (by simp [ZFC])
  simp only [axInf, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_ballF, realize_emptyF, realize_isSuccOrdF,
    realize_memF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc] at hInf
  obtain ⟨I, ⟨e, _, heI⟩, hI_succ⟩ := hInf
  have hstep : ∀ x : M, x ∈ₘ I → ∃ s : M, (∀ z : M, z ∈ₘ s ↔ z ∈ₘ x ∨ z = x) ∧ s ∈ₘ I :=
    fun x hx => hI_succ x hx
  let seq : ℕ → {x : M // x ∈ₘ I} := Nat.rec ⟨e, heI⟩ fun _ prev =>
    ⟨Classical.choose (hstep prev.val prev.property),
      (Classical.choose_spec (hstep prev.val prev.property)).2⟩
  have hseq_succ : ∀ n (z : M), z ∈ₘ (seq (n + 1)).val ↔ z ∈ₘ (seq n).val ∨ z = (seq n).val :=
    fun n z => (Classical.choose_spec (hstep (seq n).val (seq n).property)).1 z
  have hmem_lt : ∀ {m n : ℕ}, m < n → (seq m).val ∈ₘ (seq n).val := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hseq_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact Or.inl (ih hlt)
      · exact Or.inr rfl
  have hirrefl : ∀ x : M, ¬ (x ∈ₘ x) := by
    intro x hxx
    simp only [axPair, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, realize_pairF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
      at hPair
    obtain ⟨s, hs⟩ := hPair x x
    simp only [axReg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_bexF,
      BoundedFormula.realize_not, realize_memF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
      at hReg
    have hsne : ∃ y : M, y ∈ₘ s := ⟨x, (hs x).mpr (Or.inl rfl)⟩
    obtain ⟨y, hys, hy_disj⟩ := hReg s hsne
    have hyx : y = x := by
      rcases (hs y).mp hys with rfl | rfl <;> rfl
    subst hyx
    exact hy_disj y hxx hys
  apply Infinite.of_injective (fun n => (seq n).val)
  intro m n heq
  dsimp only at heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (seq m).val ∈ₘ (seq n).val := hmem_lt hlt
    rw [heq] at hmem
    exact hirrefl _ hmem
  · have hmem : (seq n).val ∈ₘ (seq m).val := hmem_lt hgt
    rw [heq] at hmem
    exact hirrefl _ hmem

/-- Downward Löwenheim–Skolem for extensions of `ZFC`: any consistent theory `T ⊇ ZFC` admits
a countable nonempty model in `Type 0`. -/
theorem exists_countable_model_of_consistent {T : ZFCLanguage.Theory} (hZFC : ZFC ⊆ T)
    (hT : Consistent T) :
    ∃ (M : Type 0) (_ : ZFCLanguage.Structure M), Nonempty M ∧ Countable M ∧ M ⊨ T := by
  obtain ⟨M⟩ := hT
  have : M ⊨ ZFC := Theory.Model.mono (inferInstance : M ⊨ T) hZFC
  have : Infinite M := infinite_of_models_ZFC M
  have hcardL : ZFCLanguage.card ≤ ℵ₀ := by
    simp only [Language.card, Language.Symbols, ZFCLanguage, Cardinal.mk_sum, Cardinal.mk_sigma,
      Cardinal.lift_id]
    have hfn : Cardinal.sum (fun _ : ℕ => #(PEmpty : Type 0)) = 0 := by simp
    have hrel : Cardinal.sum (fun n : ℕ => #(match n with | 2 => PUnit | _ => PEmpty)) ≤ ℵ₀ := by
      calc Cardinal.sum (fun n : ℕ => #(match n with | 2 => PUnit | _ => PEmpty))
          ≤ Cardinal.sum (fun _ : ℕ => (1 : Cardinal.{0})) := by
            apply Cardinal.sum_le_sum
            intro n
            cases n with
            | zero => simp
            | succ n =>
              cases n with
              | zero => simp
              | succ n =>
                cases n with
                | zero => simp
                | succ n => simp
        _ = ℵ₀ := by simp [Cardinal.sum_const]
    rw [hfn, zero_add]
    exact hrel
  have hex := Theory.exists_model_card_eq (T := T) ⟨M, inferInstance⟩ (κ := ℵ₀)
    (by simp) (by simpa using hcardL)
  obtain ⟨N, hNcard⟩ := hex
  have hNcnt : Countable N := Cardinal.mk_le_aleph0_iff.mp (le_of_eq hNcard)
  exact ⟨N, inferInstance, inferInstance, hNcnt, inferInstance⟩

end ZFCLanguage

end Erdos1127
