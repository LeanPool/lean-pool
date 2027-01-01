/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Virtual.Acquire

/-!
# Pullback of signals and tapes along surjections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β γ : Type} [Field K] {v : K →+* L} {z w : Sig S L α}
  {t u : Tape S L α} {f : β → α} {g : γ → β}

open scoped Classical in
/-- The pullback of a tape along `f`, applied to each extra. -/
def copy (f : β → α) (t : Tape S L α) : Tape S L β := t.map (Extra.pull f)

open scoped Classical in
lemma used_mono (h : t ≤ u) : used t ⊆ used u :=
  iUnion_mono fun _ => iUnion_mono' fun hx => ⟨Multiset.mem_of_le h hx,subset_rfl⟩

open scoped Classical in
lemma used_fin (t : Tape S L α) : (used t).Finite :=
  (t.finite_toSet).biUnion fun e _ => by
    cases e with
    | tap z => exact z.vars.finite_toSet
    | split r z => exact z.vars.finite_toSet.insert _

open scoped Classical in
lemma sig_id (z : Sig S L α) : signalPull id z = z := MvPolynomial.map_id z

open scoped Classical in
lemma sig_comp (f : β → α) (g : γ → β) (z : Sig S L α) :
    signalPull g (signalPull f z) = signalPull (f ∘ g) z := by
  rw [signalPull,signalPull,MvPolynomial.map_map]
  rfl

open scoped Classical in
lemma sig_vars (hf : Function.Surjective f) (z : Sig S L α) : vars (signalPull f z) = vars z := by
  rw [vars,vars,signalPull,MvPolynomial.vars_map_of_injective]
  intro a b h
  exact funext fun i => by obtain ⟨j,rfl⟩ := hf i; exact congrFun h j

open scoped Classical in
lemma sig_leaf (f : β → α) (a : α → L) :
    signalPull f (ofFun a : Sig S L α) = ofFun (a ∘ f) := MvPolynomial.map_C _ _

open scoped Classical in
lemma sig_var (f : β → α) (r : Row S L) :
    signalPull f (variableAt r : Sig S L α) = variableAt r := MvPolynomial.map_X _ _

open scoped Classical in
lemma copy_id (t : Tape S L α) : copy id t = t := by
  unfold copy
  rw [show Extra.pull (S:=S) (R:=Row S L) (L:=L) (id : α → α) = id from
    funext fun e => by cases e <;> simp [Extra.pull,sig_id], Multiset.map_id]

open scoped Classical in
lemma copy_comp (f : β → α) (g : γ → β) (t : Tape S L α) :
    copy g (copy f t) = copy (f ∘ g) t := by
  unfold copy
  rw [Multiset.map_map]
  congr 1
  funext e
  cases e <;> simp [Extra.pull,sig_comp]

open scoped Classical in
lemma copy_mono (f : β → α) (h : t ≤ u) : copy f t ≤ copy f u := Multiset.map_le_map h

open scoped Classical in
lemma copy_zero (f : β → α) : copy f (0 : Tape S L α) = 0 := by simp [copy]

open scoped Classical in
lemma copy_add (f : β → α) (t u : Tape S L α) :
    copy f (t+u) = copy f t + copy f u := by simp [copy]

open scoped Classical in
lemma copy_single (f : β → α) (e : Extra S (Row S L) L α) :
    copy f {e} = {e.pull f} := by simp [copy]

open scoped Classical in
lemma used_copy (hf : Function.Surjective f) (t : Tape S L α) : used (copy f t) = used t := by
  have eq (e : Extra S (Row S L) L α) : (e.pull f).vars = e.vars := by
    cases e <;> simp [Extra.pull,Extra.vars,sig_vars hf]
  ext r; simp [used,copy,eq]

open scoped Classical in
lemma physical_zero : Physical (0 : Tape S L α) := by simp [Physical,used_zero]

open scoped Classical in
lemma Physical.copy (p : Physical t) (hf : Function.Surjective f) : Physical (copy f t) := by
  rwa [Physical,used_copy hf]

open scoped Classical in
lemma Physical.add (p : Physical t) (q : Physical u) : Physical (t+u) := by
  rw [Physical,used_add]
  exact union_subset p q

open scoped Classical in
/-- The world obtained by appending a physical tape `t` to the tape of `W`. -/
def World.after (W : World S v α) (p : Physical t) : World S v α :=
  ⟨⟨W.c,W.good,W.tape+t,W.physical.add p⟩,W.eng⟩

open scoped Classical in
/-- All variables of the signal `z` are used by the tape `t`. -/
def Own (t : Tape S L α) (z : Sig S L α) := vars z ⊆ used t

open scoped Classical in
lemma Own.mono (o : Own t z) (h : t ≤ u) : Own u z := Subset.trans o (used_mono h)

open scoped Classical in
lemma Own.copy (o : Own t z) (hf : Function.Surjective f) : Own (copy f t) (signalPull f z) := by
  rwa [Own,sig_vars hf,used_copy hf]

open scoped Classical in
lemma Own.sub (o : Own t z) (p : Own t w) : Own t (z-w) := vars_sub o p
open scoped Classical in
lemma Own.mul (o : Own t z) (p : Own t w) : Own t (z*w) := vars_mul o p
open scoped Classical in
lemma Own.add (o : Own t z) (p : Own t w) : Own t (z+w) :=
  fun _ hr => union_subset o p (Finset.mem_union.mp (MvPolynomial.vars_add_subset z w hr))

open scoped Classical in
/-- The two tapes use disjoint variables. -/
def Apart (t : Tape S L α) (u : Tape S L β) := Disjoint (used t) (used u)

open scoped Classical in
lemma Apart.symm {w : Tape S L β} (h : Apart t w) : Apart w t := Disjoint.symm h

open scoped Classical in
lemma apart_add {w : Tape S L β} : Apart w (t+u) ↔ Apart w t ∧ Apart w u := by
  simp [Apart,used_add]

open scoped Classical in
lemma apart_zero (t : Tape S L α) : Apart t (0 : Tape S L β) := by simp [Apart,used_zero]

end OAI.NumberTheory.RankCircuits.Virtual
