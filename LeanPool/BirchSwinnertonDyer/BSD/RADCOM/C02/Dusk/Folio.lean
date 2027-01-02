/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Branch
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Shell
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Buy
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.ExtendAPI

/-! # Folio operations and record cost laws -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField
open scoped RealInnerProductSpace
open Witt

variable {p : Nat.Primes} {D D' : Type} [AddCommGroup D] [AddCommGroup D']

namespace Folio
variable {E E' : Type} (l k : Folio p D E)

/-- Pull rows by a homomorphism. -/
def comp (g : D' →+ D) : Folio p D' E :=
  l.map fun r => (r.1.comp g,r.2)

/-- Change profile space by pullback. -/
def pull (g : E' → E) : Folio p D E' :=
  l.map fun r => (r.1, r.2 ∘ g)

/-- Add a profile to the depths. -/
def plus (h : E → ℝ) : Folio p D E :=
  l.map fun r => (r.1, r.2+h)

/-- Plus, including full records at h. -/
def shift (h : E → ℝ) : Folio p D E :=
  l.plus h ++ full p D h

variable (u : E)

@[simp] lemma eval_nil : eval ([] : Folio p D E) u = [] := rfl

@[simp] lemma eval_cons (r) :
    eval (r :: l) u = (r.1,r.2 u) :: l.eval u := rfl

@[simp] lemma eval_append :
    eval (l ++ k) u = l.eval u ++ k.eval u := List.map_append

@[simp] lemma eval_uniform (rs : List (Row p D)) (h : E → ℝ) :
    (uniform rs h).eval u = Rows.uniform rs (h u) := by
  simp [eval,uniform,Rows.uniform,Function.comp_def]

@[simp] lemma eval_full (h : E → ℝ) :
    (full p D h).eval u = Rows.full p D (h u) := eval_uniform ..

@[simp] lemma eval_comp (g : D' →+ D) :
    (l.comp g).eval u = (l.eval u).comp g := by
  simp [eval,comp,Rows.comp,Function.comp_def]

@[simp] lemma eval_pull (g : E' → E) (u : E') :
    (l.pull g).eval u = l.eval (g u) := by
  simp [eval,pull,Function.comp_def]

@[simp] lemma eval_plus (h : E → ℝ) :
    (l.plus h).eval u = (l.eval u).plus (h u) := by
  simp [eval,plus,Rows.plus,Function.comp_def]

@[simp] lemma eval_shift (h : E → ℝ) :
    (l.shift h).eval u = (l.eval u).shift (h u) := by
  simp [shift,Rows.shift]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Every row height of the folio lies within `Ω`. -/
def On (Ω : Set E) (l : Folio p D E) := ∀ r ∈ l, Within Ω r.2

variable {Ω : Set E}

@[simp] lemma OK_nil : OK ([] : Folio p D E) := by simp [OK]

@[simp] lemma OK_cons (r) :
    OK (r :: l) ↔ Licit r.2 ∧ OK l :=
  List.forall_mem_cons

@[simp] lemma OK_append :
    OK (l ++ k) ↔ OK l ∧ OK k := by
  simp [OK,or_imp,forall_and]

lemma OK.uniform (rs : List (Row p D)) {h : E → ℝ} (i : Licit h) :
    OK (Folio.uniform rs h) := by
  rintro _ hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  exact i

lemma OK.full {h : E → ℝ} (i : Licit h) :
    OK (Folio.full p D h) := .uniform _ i

lemma OK.comp {l : Folio p D E} (i : OK l) (g : D' →+ D) :
    OK (l.comp g) := by
  rintro _ hr
  obtain ⟨_,hk,rfl⟩ := List.mem_map.mp hr
  exact i _ hk

@[simp] lemma On_nil : On Ω ([] : Folio p D E) := by simp [On]

@[simp] lemma On_cons (r) :
    On Ω (r :: l) ↔ Within Ω r.2 ∧ On Ω l :=
  List.forall_mem_cons

@[simp] lemma On_append :
    On Ω (l ++ k) ↔ On Ω l ∧ On Ω k := by
  simp [On,or_imp,forall_and]

lemma On.uniform (rs : List (Row p D)) {h : E → ℝ} (i : Within Ω h) :
    On Ω (Folio.uniform rs h) := by
  rintro _ hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  exact i

lemma On.full {h : E → ℝ} (i : Within Ω h) :
    On Ω (Folio.full p D h) := .uniform _ i

lemma On.comp {l : Folio p D E} (i : On Ω l) (g : D' →+ D) :
    On Ω (l.comp g) := by
  rintro _ hr
  obtain ⟨_,hk,rfl⟩ := List.mem_map.mp hr
  exact i _ hk

end Folio

section
variable {S : Scene} (F : Frame S)
variable {α β : Type} [Finite α] [Finite β] [Nonempty α] [Nonempty β]
variable (x : F.M)

lemma pre_ask (j : β → α) (f : α → D) {l : Folio p D F.M} (ok : l.OK) :
    pre j (ask F x f l) = ask F x (f ∘ j) l := by
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨a,b⟩ := (Folio.OK_cons ..).mp ok
    rw [ask_cons, map_add, ih b, (digitLaw F).pre _ _ _ _ a, ask_cons]
    rfl

lemma ask_comp (g : D' →+ D) (f : α → D') (l : Folio p D F.M) :
    ask F x f (l.comp g) = stamp S p (F.site x) f + ask F x (g ∘ f) l := by
  unfold ask Folio.comp
  have e : Free (stamp S p (F.site x) (g ∘ f)) (stamp S p (F.site x) f) :=
    free_iff.mpr (stamp_le _ _ _ fun _ _ => congrArg g)
  rw [List.map_map, ← add_assoc, e.eq]
  rfl

end

/-- Interface identifying the sum of the stamps at `x` and `y` with a full `ask` request along the
arrow from `x` to `y`. -/
class AskCopyAPI : Prop where
  askCopy {S : Scene} (F : Frame S) {p : Nat.Primes}
      {D : Type} [AddCommGroup D] [Finite D] (hd : Primary p D)
      {α : Type} [Finite α] [Nonempty α] {Ω} (sh : Shell p Ω)
      (x y : F.M) (f : α → D) :
    stamp S p (F.site x) f + stamp S p (F.site y) f =
      ask F x f (Folio.full p D (arrow Ω (y-x)))

export AskCopyAPI (askCopy)

/-- Interface computing the cost of an `ask` ledger as the integral of the folio's length over `Ω`.
-/
class AskCostAPI : Prop where
  cost_ask {S : Scene} (F : Frame S) {p : Nat.Primes} (d : Day S p)
      {D : Type} [AddCommGroup D] [Finite D] (hd : Primary p D)
      {Ω} (sh : Shell p Ω) (x : F.M)
      {l : Folio p D F.M} (ok : l.OK) (w : l.On Ω) :
    cost d (ask F x id l) = ↑(∫ u in Ω, (l.eval u).len ∂Λ _)

export AskCostAPI (cost_ask)

end OAI.NumberTheory.BSD.RADCOM.Dusk
