/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Defs

/-!
# Interface of pencils

Covering columns of sections, and the theorems used to extend a pencil.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

/-- A covering column of sections in the sense used for lex
modules. Universally on such modules, the column is jointly
monic, and has image given by the Koszul equations `cᵢ yⱼ = cⱼ yᵢ`. -/
structure Cover (T : Tower) (S : Finset ℕ) (d : HMat ℕ)
    {ι : Type} (c : ι → T.A) : Prop where
  width : d.Width S
  nonneg : 0 ≤ d
  mem (i) : c i ∈ T.H d
  inj {C : Sheet} {F : Pen T C} {u v} :
    F.Lex → S ⊆ F.supp → u ∈ F.dom → v - u = d →
    ∀ x, x ∈ (F.obj u).full → (∀ i, F.map u v (c i) x = 0) → x = 0
  lift {C : Sheet} {F : Pen T C} {u v} :
    F.Lex → S ⊆ F.supp → u ∈ F.dom → v - u = d →
    ∀ y : ι → C.El, (∀ i, y i ∈ (F.obj v).full) →
    (∀ i j, F.map v (v+d) (c i) (y j) = F.map v (v+d) (c j) (y i)) →
    ∃ x ∈ (F.obj u).full, ∀ i, F.map u v (c i) x = y i

/-- Width-order ingredients for pencil extension.
PSD increments are sums of small rank-one steps. -/
class Steps : Prop where
  /-- Induction between comparable widths by small steps. -/
  walk {S : Finset ℕ} {a b : HMat ℕ} (ha : a.Width S) (hb : b.Width S)
      (h : a ≤ b) {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop} (base : P a)
      (step : ∀ u d : HMat ℕ, u.Width S → d.On S → d.Step →
        d ≤ q • HMat.diagId S → a ≤ u → u+d ≤ b → P u → P (u+d)) : P b
  /-- Archimedean bound. -/
  bound {S : Finset ℕ} {a : HMat ℕ} (ha : a.On S) :
    ∃ q : ℚ, 0 < q ∧ a ≤ q • HMat.diagId S

/-- Core theorem assumptions for consumers, discharged separately.
These hold universally in Sheets, not postulates on the arithmetic
system. -/
class Laws : Prop extends Steps where
  /-- A covering column exists with uniform size. -/
  cover {T : Tower} [T.Laws] {S : Finset ℕ} {d : HMat ℕ}
      (hd : d.Width S) (h : 0 ≤ d) :
    ∃ c : Fin (2 ^ S.card) → T.A, Cover T S d c
  /-- Fill to a lex module; upper closure retains exactness. -/
  extension {T : Tower} [T.Laws] {C : Sheet} [C.Reg] {F : Pen T C} :
    F.RawLex →
    ∃ G : Pen T C, G.supp = F.supp ∧ G.dom = all F.supp ∧ G.EqOn F F.dom ∧
      G.Lex ∧ (F.RawEx → (G.over (hull F.supp F.dom)).Ex)
  /-- Extend transformations from a cofinal domain, into a lex module. -/
  hom {T : Tower} [T.Laws] {C : Sheet} {F G : Pen T C} {a D} :
    F.Act → G.Lex → F.HomOn G a D → D ⊆ F.dom ∩ G.dom → Cofinal G.supp D →
    ∃ b, F.Hom G b ∧ Set.EqOn b a D

/-! Chosen operations. Use API rather than unfolding. -/

variable {T : Tower} {C : Sheet}

/-- Predicate for extending a raw pencil module. -/
structure Fills (G F : Pen T C) : Prop extends G.EqOn F F.dom, G.Lex where
  supp : G.supp = F.supp
  dom : G.dom = all F.supp
  ex : F.RawEx → (G.over (hull F.supp F.dom)).Ex

open scoped Classical in
/-- Completion to all widths. -/
def fill (F : Pen T C) : Pen T C :=
  let G := if h : ∃ G, Fills G F then h.choose else F
  { G with supp := F.supp, dom := all F.supp }

/-- Completion to upper closure. Preferred if starting with a `RawEx`. -/
def up (F : Pen T C) : Pen T C := F.fill.over (hull F.supp F.dom)

@[simp] theorem fill_supp (F : Pen T C) : F.fill.supp = F.supp := rfl
@[simp] theorem fill_dom (F : Pen T C) : F.fill.dom = all F.supp := rfl
@[simp] theorem up_supp (F : Pen T C) : F.up.supp = F.supp := rfl
@[simp] theorem up_dom (F : Pen T C) : F.up.dom = hull F.supp F.dom := rfl

variable [T.Laws]

open scoped Classical in
/-- A chosen homomorphism extending `a` on `D` if possible. -/
def extend (F G : Pen T C) (a : HMat ℕ → C.Arr) (D : Set (HMat ℕ)) :
    HMat ℕ → C.Arr :=
  if h : ∃ b, F.Hom G b ∧ Set.EqOn b a D then h.choose else a

end OAI.NumberTheory.BSD.RADCOM.Pen
