/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Computability.Language
public import Mathlib.Algebra.Ring.Parity

/-!
# Two-party cascade protocols

Definitions 1-5 of Section II, doubly verified protocols (Section II) and security against an
impatient saboteur (Section IV) of

* D. Dolev and A. C. Yao, *On the security of public key protocols*, IEEE Transactions on
  Information Theory 29(2), 1983, pp. 198-208,

as the paper writes them.

An operator is a letter of Mathlib's free group on the set `U` of users: `(u, true)` is the
encryption `E_u` and `(u, false)` the decryption `D_u`. Mathlib's one-step reduction
`FreeGroup.Red.Step` deletes a factor `(u, b) (u, !b)`, which is the paper's cancellation rule
`E_u D_u = D_u E_u = 1`, and `FreeGroup.Red` is any number of such steps. `FreeGroup.reduce π` is
the reduced form of `π`, which the paper writes with a bar over `π`.
-/

@[expose] public section

namespace DolevYao1983

variable {U : Type*}

/-- An operator `E_u` or `D_u`. -/
abbrev Op (U : Type*) := U × Bool

/-- The encryption `E_u`. -/
def E (u : U) : Op U := (u, true)

/-- The decryption `D_u`. -/
def D (u : U) : Op U := (u, false)

/-- The symbols `z₁, z₂, z₃, z₄` of Definition 1, which stand for `E_X, E_Y, D_X, D_Y`. -/
inductive Sym
  | encX
  | encY
  | decX
  | decY
  deriving DecidableEq, Repr

/-- The operator a symbol stands for, given the users `X` and `Y`. -/
def Sym.inst (x y : U) : Sym → Op U
  | .encX => E x
  | .encY => E y
  | .decX => D x
  | .decY => D y

/-- `w(X, Y)`: the word of operators of a word of symbols. -/
def word (w : List Sym) (x y : U) : List (Op U) := w.map (Sym.inst x y)

/-- The pairs of symbols that cancel. -/
def Sym.cancels : Sym → Sym → Prop
  | .encX, .decX | .decX, .encX | .encY, .decY | .decY, .encY => True
  | _, _ => False

/-- Definition 1: a two-party cascade protocol `T = {α~ᵢ, β~ⱼ | 1 ≤ i ≤ t, 1 ≤ j ≤ t'}` with
`t' = t` or `t' = t - 1`, `α~ᵢ ∈ {z₁, z₂, z₃}*`, `β~ⱼ ∈ {z₁, z₂, z₄}*`, and all words in reduced
form. The lists are indexed from 0: `α[i]` is the paper's `α~ᵢ₊₁`. -/
structure Protocol where
  /-- The words sent in the first direction. -/
  α : List (List Sym)
  /-- The words sent in the second direction. -/
  β : List (List Sym)
  α_pos : 0 < α.length
  β_length : β.length = α.length ∨ β.length + 1 = α.length
  α_mem : ∀ w ∈ α, Sym.decY ∉ w
  β_mem : ∀ w ∈ β, Sym.decX ∉ w
  α_reduced : ∀ w ∈ α, w.IsChain fun a b => ¬ a.cancels b
  β_reduced : ∀ w ∈ β, w.IsChain fun a b => ¬ a.cancels b

namespace Protocol

/-- The number `t + t'` of messages. -/
def size (T : Protocol) : ℕ := T.α.length + T.β.length

/-- The word applied to obtain message `m` (from 0): `αᵢ` and `βᵢ` alternate. -/
def step (T : Protocol) (m : ℕ) (hm : m < T.size) : List Sym :=
  if h : Even m then
    T.α[m / 2]'(by have := T.β_length; unfold size at hm; omega)
  else
    T.β[m / 2]'(by
      have := T.β_length
      have := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 h)
      unfold size at hm; omega)

/-- Definition 2: `N₁ = α₁(X, Y)`, `N₂ⱼ = βⱼ(X, Y) N₂ⱼ₋₁`, `N₂ᵢ₊₁ = αᵢ₊₁(X, Y) N₂ᵢ`.
`N m` is the paper's `Nₘ₊₁`. -/
def N (T : Protocol) (x y : U) : (m : ℕ) → m < T.size → List (Op U)
  | 0, hm => word (T.step 0 hm) x y
  | m + 1, hm => word (T.step (m + 1) hm) x y ++ T.N x y m (by omega)

/-- `Σ₁(Z) = E ∪ {D_Z}`, as words of one operator. -/
def Sigma1 (z : U) : Language (Op U) :=
  {w | (∃ a, w = [E a]) ∨ w = [D z]}

/-- `Σ₂ = {αᵢ(A, B) | A ≠ B, i ≥ 2}`. -/
def Sigma2 (U : Type*) (T : Protocol) : Language (Op U) :=
  {w | ∃ (i : ℕ) (hi : i < T.α.length), 1 ≤ i ∧ ∃ a b : U, a ≠ b ∧ w = word T.α[i] a b}

/-- `Σ₃ = {βᵢ(A, B) | A ≠ B, i ≥ 1}`. -/
def Sigma3 (U : Type*) (T : Protocol) : Language (Op U) :=
  {w | ∃ (i : ℕ) (hi : i < T.β.length), ∃ a b : U, a ≠ b ∧ w = word T.β[i] a b}

/-- The words the saboteur `Z` can apply: `(Σ₁(Z) ∪ Σ₂ ∪ Σ₃)*`. -/
def admissible (T : Protocol) (z : U) : Language (Op U) :=
  KStar.kstar (Sigma1 z + Sigma2 U T + Sigma3 U T)

/-- Definition 3: `T` is secure if no admissible `γ` reduces some `γ Nᵢ(X, Y)` to the empty
word. -/
def Secure (T : Protocol) (x y z : U) : Prop :=
  ¬ ∃ γ ∈ T.admissible z, ∃ (m : ℕ) (hm : m < T.size), FreeGroup.Red (γ ++ T.N x y m hm) []

end Protocol

/-- Definition 4: `π` has the balancing property with respect to `A`. -/
def Balancing (π : List (Op U)) (a : U) : Prop := D a ∈ π → E a ∈ π

namespace Protocol

/-- Definition 5: `αᵢ(X, Y)`, `i ≥ 2`, is balanced with respect to `X`, and `βᵢ(X, Y)`, `i ≥ 1`,
with respect to `Y`. -/
def Balanced (T : Protocol) (x y : U) : Prop :=
  (∀ (i : ℕ) (hi : i < T.α.length), 1 ≤ i → Balancing (word T.α[i] x y) x) ∧
    ∀ (i : ℕ) (hi : i < T.β.length), Balancing (word T.β[i] x y) y

/-- Condition 1 of Theorem 1: `lt(α₁(X, Y)) ∩ {E_X, E_Y} ≠ ∅`. -/
def InitialCondition (T : Protocol) (x y : U) : Prop :=
  E x ∈ word (T.α[0]'T.α_pos) x y ∨ E y ∈ word (T.α[0]'T.α_pos) x y

/-- Doubly verified protocols (Section II): for some `i`, the reduced form of `Nᵢ(X, Y)` is over
`{E_Y, D_Y, D_X}`, and for some `j ≥ 2`, that of `Nⱼ(X, Y)` is over `{E_X, D_X, D_Y}`. So `Y` can
decrypt `Nᵢ` and `X` can decrypt `Nⱼ`. -/
def DoublyVerified [DecidableEq U] (T : Protocol) (x y : U) : Prop :=
  (∃ (m : ℕ) (hm : m < T.size),
      ∀ o ∈ FreeGroup.reduce (T.N x y m hm), o = E y ∨ o = D y ∨ o = D x) ∧
    ∃ (m : ℕ) (hm : m < T.size), 1 ≤ m ∧
      ∀ o ∈ FreeGroup.reduce (T.N x y m hm), o = E x ∨ o = D x ∨ o = D y

/-! ### The impatient saboteur (Section IV)

An impatient saboteur starts conversations but does not wait to be spoken to, so it cannot use the
words `αᵢ(A, B)`, `i ≥ 2`. -/

/-- The words an impatient saboteur `Z` can apply: `(Σ₁(Z) ∪ Σ₃)*`. -/
def impatientAdmissible (T : Protocol) (z : U) : Language (Op U) :=
  KStar.kstar (Sigma1 z + Sigma3 U T)

/-- `T` is secure against an impatient saboteur if no `γ ∈ (Σ₁(Z) ∪ Σ₃)*` reduces some
`γ Nᵢ(X, Y)` to the empty word. -/
def ImpatientSecure (T : Protocol) (x y z : U) : Prop :=
  ¬ ∃ γ ∈ T.impatientAdmissible z, ∃ (m : ℕ) (hm : m < T.size),
    FreeGroup.Red (γ ++ T.N x y m hm) []

/-- Condition 1 of Theorem 6: the reduced form of every `Nₖ(X, Y)` contains `E_X` or `E_Y`. -/
def MessagesEncrypted [DecidableEq U] (T : Protocol) (x y : U) : Prop :=
  ∀ (m : ℕ) (hm : m < T.size),
    E x ∈ FreeGroup.reduce (T.N x y m hm) ∨ E y ∈ FreeGroup.reduce (T.N x y m hm)

/-- Condition 2 of Theorem 6: every `βₖ(X, Y)` has the balancing property with respect to `Y`. -/
def RepliesBalanced (T : Protocol) (x y : U) : Prop :=
  ∀ (i : ℕ) (hi : i < T.β.length), Balancing (word T.β[i] x y) y

end Protocol

end DolevYao1983
