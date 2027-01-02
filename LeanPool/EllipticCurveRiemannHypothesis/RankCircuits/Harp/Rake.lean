/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Bid

/-! # Queues and rakes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Arc ScaleSeq
variable (z : Archive) [z.Ukulele]
variable {A : NSA.Obj.{0}}
  {X Y : z.Z.Pt}

open IPred

open scoped Classical in
/-- The book of listeners: the constant `1` and, at each `i` in `s`, the fraction of `a i` by `t i`,
else `1`. -/
@[internal] def queue {E : EC.Env} (a : Book E A) (t : A ⟶ᵢ ℕˢ) (s : IPred A) :
    Book E (Listeners A) :=
  UnionObj.elim (oneBook 1) (opack fun i => if i ∈ s then frac (a i) (t i) else 1)

open scoped Classical in
omit [z.Ukulele] in
lemma queue_right (a : Book z.E A) (t) (s) (i) :
    queue a t s (UnionObj.right i) = if i ∈ s then frac (a i) (t i) else 1 := by
  rw [queue,UnionObj.elim_right]; standardize; rfl

open scoped Classical in
omit [z.Ukulele] in
lemma queue_left (a : Book z.E A) (t) (s) (i) :
    queue a t s (UnionObj.left i) = 1 := by
  rw [queue,UnionObj.elim_left,oneBook_apply]

variable [topS.Small A] {a : Book z.E A} {t : A ⟶ᵢ ℕˢ}

open scoped Classical in
/-- The rake of `X`: its burst against the queue book of `a`, `t` and `s`. -/
def rake (X : z.Z.Pt) (a : Book z.E A) (t : A ⟶ᵢ ℕˢ) (s : IPred A) :=
  z.burst X (queue a t s)

open scoped Classical in
@[legal] lemma legal_rake : Legal (z.rake (A:=A)) := by unfold rake; legal

open scoped Classical in
lemma le_rake (s) : X ≤ z.rake X a t s := z.le_burst

open scoped Classical in
lemma rake_full :
    z.rake X a t fullP = z.burst X (rolled a t) := by
  unfold rake; congr 1; apply arr_ext; intro j
  rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [z.queue_left,Arc.first]
  · simp [z.queue_right]

open scoped Classical in
lemma rake_le (s) :
    z.rake X a t s ≤ Y ↔ X ≤ Y ∧ ∀ i ∈ s, z.spit X (frac (a i) (t i)) ≤ Y := by
  rw [rake,burst_le]
  have one : z.spit X 1 = X := by rw [z.spit_vivid .one]; simp
  refine ⟨fun h => ⟨z.le_spit.trans (h (Classical.ofNonempty)), fun i hi => ?_⟩, ?_⟩
  · simpa [z.queue_right,hi] using h (UnionObj.right i)
  · rintro ⟨l,r⟩ j
    rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rwa [z.queue_left, one]
    rw [z.queue_right]; split
    · exact r i ‹_›
    · rwa [one]

open scoped Classical in
lemma rake_empty : z.rake X a t emptyP = X := by
  apply eq_of_forall_ge_iff; intro Y; rw [rake_le]; simp

open scoped Classical in
lemma rake_plus (s i) :
    z.rake X a t (plus i s) = z.rake X a t s ⊔ z.spit X (frac (a i) (t i)) := by
  apply eq_of_forall_ge_iff; intro Y; rw [rake_le,sup_le_iff,rake_le]
  simp only [mem_plus, or_imp, forall_and, forall_eq]; tauto

open scoped Classical in
lemma rake_congr {t' : A ⟶ᵢ ℕˢ} {s} (h : ∀ i ∈ s, t i = t' i) :
    z.rake X a t s = z.rake X a t' s := by
  apply eq_of_forall_ge_iff; intro Y; rw [rake_le,rake_le]
  apply and_congr_right; intro
  exact forall_congr' (fun i => imp_congr_right (fun hi => by rw [h i hi]))

open scoped Classical in
lemma rake_mono (s) : z.rake X a t s ≤ z.rake X a t fullP :=
  (z.rake_le s).mpr ⟨z.le_rake _,fun i _ =>
    ((z.rake_le fullP).mp le_rfl).2 i (mem_fullP i)⟩

open scoped Classical in
lemma rake_expand (mild : z.Gentle X) (v : ∀ i, Vivid (frac (a i) (t i))) (s) :
    Loss.Expand z.sounds X (z.rake X a t s) := by
  apply z.expand_burst mild
  intro j
  rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [z.queue_left]; exact soft_one
  rw [z.queue_right]; split
  · exact (v i).soft
  · exact soft_one

end OAI.NumberTheory.RankCircuits.Archive
