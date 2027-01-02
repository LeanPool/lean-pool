/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Lesson.Pair

/-! # Entropy and liveness for wings of a trace -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
variable {E : Env}

variable {τ : E.Trace} {A B : Exact E.Ω} {F G : Type} {f : E.Ω → F} {g : E.Ω → G}

open scoped Classical in
lemma H_congr (h : τ.Good A) (i : τ.Good B) (l : τ.Live A f)
    (u : τ.Knows A B) (v : τ.Knows B A) :
    τ.H A f = τ.H B f :=
  (i.H_frame h l u).antisymm (h.H_frame i (l.trans u) v)

open scoped Classical in
/-- Foot with taps at zero on a set of extra roots. -/
abbrev wings (A : Exact E.Ω) (s) := A + rootsTest s 0
open scoped Classical in
/-- Frame entropy after adjoining spectators. -/
abbrev Hw (τ : E.Trace) (A : Exact E.Ω) (s) (f : E.Ω → F) :=
  (τ.enlarge s).H (wings A s) f
open scoped Classical in
/-- Liveness of `f` for the trace `τ` enlarged by `s`, relative to `wings A s`. -/
abbrev Lw (τ : E.Trace) (A : Exact E.Ω) (s) (f : E.Ω → F) :=
  (τ.enlarge s).Live (wings A s) f

variable {s t : Finset E.Root}

open scoped Classical in
lemma good_wings (h : τ.Good A) (d : Disjoint τ.roots s) :
    (τ.enlarge s).Good (wings A s) :=
  h.enlarge (good_roots ..) d

open scoped Classical in
lemma left_Lw (l : τ.Live A f) : Lw τ A s f :=
  l.enlarge_left _ _

open scoped Classical in
lemma Hw_subset (h : τ.Good A) (d : Disjoint τ.roots t)
    (e : s ⊆ t) (l : Lw τ A s f) :
    Hw τ A t f = Hw τ A s f := by
  let u := t \ s
  have su : s ∪ u = t := Finset.union_sdiff_of_subset e
  have sd : Disjoint s u := Finset.disjoint_sdiff
  unfold Hw wings
  rw [← su,enlarge_union,rootsTest_union sd,← add_assoc]
  refine (good_wings h (d.mono_right e)).H_left (good_roots ..) ?_ l
  rw [roots_enlarge,Finset.disjoint_union_left]
  exact ⟨d.mono_right Finset.sdiff_subset,sd⟩

open scoped Classical in
/-- A clean start. -/
abbrev H₀ (s) (f : E.Ω → F) := (start s).H (rootsTest s 0) f
open scoped Classical in
/-- Liveness at clean start. -/
abbrev L₀ (s) (f : E.Ω → F) := (start s).Live (rootsTest s 0) f

open scoped Classical in
lemma right_Lw (l : L₀ s f) : Lw τ A s f :=
  l.enlarge_right _ _

open scoped Classical in
lemma H₀_right (h : τ.Good A) (d : Disjoint τ.roots s) (l : L₀ s f) :
    Hw τ A s f = H₀ s f :=
  h.H_right (good_roots ..) d l

open scoped Classical in
lemma H₀_splice (h : τ.Good A) (d : Disjoint τ.roots s)
    (l : τ.Live A f) (m : L₀ s g) :
    Hw τ A s (fun u => (f u,g u)) = τ.H A f + H₀ s g :=
  H_pair_eq h (good_roots ..) d l m

open scoped Classical in
lemma H₀_subset (e : s ⊆ t) (l : L₀ s f) :
    H₀ t f = H₀ s f := by
  let u := t \ s
  have su : s ∪ u = t := Finset.union_sdiff_of_subset e
  have sd : Disjoint s u := Finset.disjoint_sdiff
  unfold H₀
  rw [← su,rootsTest_union sd,← start_enlarge]
  exact (good_roots ..).H_left (good_roots ..) sd l

open scoped Classical in
lemma H₀_pair (d : Disjoint s t) (l : L₀ s f) (m : L₀ t g) :
    H₀ (s ∪ t) (fun u => (f u,g u)) = H₀ s f + H₀ t g := by
  unfold H₀
  rw [rootsTest_union d,← start_enlarge]
  exact H₀_splice (good_roots ..) d l m

open scoped Classical in
lemma L₀_iff : L₀ s f ↔ On s f :=
  ⟨fun h => h.on (good_roots ..).based,fun h => (start s).live_on h _⟩

open scoped Classical in
lemma L₀_sub (e : s ⊆ t) (l : L₀ s f) : L₀ t f :=
  L₀_iff.mpr ((L₀_iff.mp l).mono e)

open scoped Classical in
lemma H₀_right_sub (h : τ.Good A) (d : Disjoint τ.roots t)
    (e : s ⊆ t) (l : L₀ s f) :
    Hw τ A t f = H₀ s f :=
  (H₀_right h d (L₀_sub e l)).trans (H₀_subset e l)

variable {I : Type} {X : I → Type} {x : ∀ i, Station E.C (X i)} (w : E.Batch x)

open scoped Classical in
lemma H₀_batch [Finite I] (l : L₀ w.roots f) :
    H₀ w.roots f = (start w.roots).H (tap w.sym) f :=
  H_congr (good_roots ..) (w.good _) l (.le (w.to_roots _)) (.le (w.from_roots _))

open scoped Classical in
lemma Hw_batch [Finite I] (h : τ.Good A) (d : Disjoint τ.roots w.roots)
    (l : Lw τ A w.roots f) :
    Hw τ A w.roots f = (τ.enlarge w.roots).H (A + tap w.sym) f :=
  H_congr (good_wings h d) (h.enlarge (w.good _) d) l
    (.le (add_le_add le_rfl (w.to_roots _))) (.le (add_le_add le_rfl (w.from_roots _)))

open scoped Classical in
lemma L₀_batch [Finite I] : L₀ w.roots w.sym :=
  L₀_iff.mpr w.on_roots

open scoped Classical in
lemma H₀_batch_rate [Fintype I] :
    H₀ w.roots w.sym = ∑ i, E.rate (x i) := by
  refine ((good_roots ..).read (L₀_batch w) 1).p_congr
    (Test.both ?_ (w.from_roots _)) ((w.to_roots _).trans Test.snd_le) |>.trans ?_
  · rw [rootsTest_stamp]
    exact (w.to_roots _).trans ((Test.exact_mono zero_le_one).trans (w.from_roots _))
  · rw [← w.sum_rate]
    simpa using price_roots w.roots 1 none

variable {y : Station E.C G} (z : E.Seat y)

open scoped Classical in
lemma L₀_mem (m : z.root ∈ s) : L₀ s z.sym :=
  L₀_iff.mpr (z.support m)

open scoped Classical in
lemma L₀_one : L₀ {z.root} z.sym := L₀_mem z (by simp)

open scoped Classical in
lemma H₀_seat (l : L₀ {z.root} f) :
    H₀ {z.root} f = (start {z.root}).H (tap z.sym) f :=
  H_congr (good_roots ..) (z.good _) l
    (.le (by rw [rootsTest_singleton]; exact z.to_root _))
    (.le (by rw [rootsTest_singleton]; exact z.from_root _))

open scoped Classical in
lemma H₀_one : H₀ {z.root} z.sym = E.rate y :=
  (H₀_seat z (L₀_one z)).trans (H_self z)

open scoped Classical in
lemma H₀_mem (m : z.root ∈ s) : H₀ s z.sym = E.rate y :=
  (H₀_subset (Finset.singleton_subset_iff.mpr m) (L₀_one z)).trans (H₀_one z)

open scoped Classical in
lemma Hw_mem (h : τ.Good A) (d : Disjoint τ.roots s) (m : z.root ∈ s) :
    Hw τ A s z.sym = E.rate y :=
  (H₀_right h d (L₀_mem z m)).trans (H₀_mem z m)

open scoped Classical in
lemma H_symm (h : τ.Good A) (l : τ.Live A f) (m : τ.Live A g) :
    τ.H A (fun u => (f u,g u)) = τ.H A (fun u => (g u,f u)) :=
  (h.H_mono (m.pair l) fun _ _ e => congrArg Prod.swap e).antisymm
    (h.H_mono (l.pair m) fun _ _ e => congrArg Prod.swap e)

open scoped Classical in
/-- A past-depth rebate certifies entropy still available. -/
lemma rebate (h : τ.Good (tap f + A)) (eq : A.stamp 0 = A) :
    0 ≤ τ.p (tap f (-1) + A) + τ.H (tap f + A) f := by
  have i : τ.Knows (tap f (-1) + A) (tap f + A) :=
    .blind (by simp [tap])
  have j := h.transfer i (.blind (by simp [tap]))
  have b := j.bid.extend (by rwa [Test.solid_plain]) h (.le Test.fst_le) Test.fst_le 0 (by norm_num)
  have e := (b.down (Test.both Test.snd_le (Test.snd_le.trans Test.fst_le))).cold h
  have z : τ.p (tap f + A) = 0 := by simpa [tap,eq] using h.zero
  rw [z] at e
  simpa using e

end OAI.NumberTheory.EllipticRank.Gate
