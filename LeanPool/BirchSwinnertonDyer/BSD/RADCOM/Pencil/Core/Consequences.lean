/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws

/-! # Consequences of `Laws` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet}

variable [T.Laws]

lemma RawLex.fills [C.Reg] {F : Pen T C} (h : F.RawLex) : F.fill.Fills F := by
  obtain ⟨G, hS, hD, hEq, hL, hE⟩ := Laws.extension h
  have ex : ∃ G, Fills G F := ⟨G, { hEq, hL with supp := hS, dom := hD, ex := hE }⟩
  have eq : F.fill = ex.choose := by
    unfold fill
    rw [dite_eq_left ex]
    exact (show ∀ X : Pen T C, X.Fills F →
      { X with supp := F.supp, dom := all F.supp } = X from fun X hX => by
        rw [← hX.dom, ← hX.supp]) ex.choose ex.choose_spec
  exact eq.symm ▸ ex.choose_spec

lemma HomOn.extend {F G : Pen T C} {a : HMat ℕ → C.Arr} {D : Set (HMat ℕ)}
    (ha : F.HomOn G a D) (hF : F.Act) (hG : G.Lex)
    (hD : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) :
    F.Hom G (F.extend G a D) ∧ Set.EqOn (F.extend G a D) a D := by
  have h := Laws.hom hF hG ha hD hc
  rw [Pen.extend, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.BSD.RADCOM.Pen
