/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Chorus.Slots

/-! # Lit voices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

namespace Theater
variable {T : Theater S v α} {c : Cage D} {f : F.Slot → Row S L}

open World

open scoped Classical in
/-- Literal guarded voices (using common west guard). -/
def LitVoice (T : Theater S v α) (c : Cage D) (f : F.Slot → Row S L)
    (z : Sig S L α) (x : T.Voice) :=
  Own (c.ignite f) z ∧
  ∀ u, c.ignite f ≤ u.val →
    (T.showAt u).Eval 0 z ∧ (T.showAt u).val 0 z = x u ∧
    (T.showAt u).Steep z 0 (west C c.r)

open scoped Classical in
lemma lit_slot (s) : T.LitVoice c f (Cage.spawn f s) (T.sw f s) :=
  ⟨c.own_spawn f s,fun _ h =>
    ⟨(Cage.pass h s).eval,rfl,Cage.keeps h s _ (c.warm s)⟩⟩

open scoped Classical in
lemma LitVoice.mul {z w} {x y : T.Voice}
    (a : T.LitVoice c f z x) (b : T.LitVoice c f w y) :
    T.LitVoice c f (z*w) (fun u => x u * y u) :=
  ⟨a.1.mul b.1,fun u h =>
    let ⟨e,v,k⟩ := a.2 u h
    let ⟨g,t,l⟩ := b.2 u h
    ⟨e.mul g,by rw [e.val_mul g,v,t],
      steep_mul (a := -c.r) (b := -c.r) k l (by change _ ≤ -c.r; cash [c.pos])⟩⟩

open scoped Classical in
lemma LitVoice.sum {z : I → Sig S L α} {x : I → T.Voice} (s : Finset I)
    (g : ∀ i, T.LitVoice c f (z i) (x i)) :
    T.LitVoice c f (∑ i ∈ s, z i) (fun u => ∑ i ∈ s, x i u) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨by simp [Own,vars],fun u _ =>
      ⟨eval_zero _ _,val_zero _ _,0,tap_zero _ _⟩⟩
  | cons i _ _ ih =>
    simp only [Finset.sum_cons]
    refine ⟨(g i).1.add ih.1,fun u h => ?_⟩
    obtain ⟨e,v,k⟩ := (g i).2 u h
    obtain ⟨e',v',k'⟩ := ih.2 u h
    exact ⟨e.add e',by rw [e.val_add e',v,v'],k.add k'⟩

open scoped Classical in
/-- Literal product output has same guard (keeps away from zero). -/
lemma lit_quad (j : F.Entry) :
    T.LitVoice c f (F.emit (Cage.spawn f) j)
      (fun u => F.emit (fun s => T.sw f s u) j) :=
  LitVoice.sum _ (fun _ => (lit_slot _).mul (lit_slot _))

open scoped Classical in
lemma LitVoice.cmd {z} {x : T.Voice} (a : T.LitVoice c f z x)
    {b} (le : c.ignite f ≤ (b : Log S L α).val) (d : ℝ) :
    T.Cmd b (fun u => High d (x u)) (rodTap z d) :=
  T.cmd_guarded b (a.1.mono le) (fun u h =>
    let ⟨e,v,k⟩ := a.2 u (le.trans h)
    ⟨e,v,(keeps_singleton.mpr k).guard,_,Finset.mem_singleton_self _,neg_neg_of_pos c.pos⟩) _

open scoped Classical in
variable (T) in
/-- Semantic flash target. -/
def Shines (f : F.Slot → Row S L) (a : ℝ) (h : F.I → ℝ) (u : Log S L α) :=
  (∀ s, High a (T.sw f s u)) ∧
  ∀ j, High (2*a+h j.1) (F.emit (fun s => T.sw f s u) j)

open scoped Classical in
/-- Literal and semantic flashes match for budgeting
(in particular can use `exit`). -/
lemma cmd_flash {b : Log S L α} (le : c.ignite f ≤ b.val) (a : ℝ) (h : F.I → ℝ) :
    T.Cmd b (T.Shines f a h) (Cage.flash f a h) := by
  simpa only [Finset.mem_univ,forall_const] using!
    ((Cmd.sum (fun s => (lit_slot (T := T) s).cmd le a) Finset.univ).add
      (Cmd.sum (fun j => (lit_quad j).cmd le (2*a+h j.1)) Finset.univ))

end Theater
end OAI.NumberTheory.EllipticRank.Apex
