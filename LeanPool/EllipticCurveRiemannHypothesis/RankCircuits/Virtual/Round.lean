/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Virtual.Fence

/-!
# Rounding to strict books
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

section Basic
variable {X : Type}

open scoped Classical in
/-- The pair with the same site and score increased by `d`. -/
def bump (d : ℝ) (p : Pair X) : Pair X := ⟨p.site,p.score+d⟩

open scoped Classical in
lemma bump_zero (p : Pair X) : bump 0 p = p := by simp [bump]

variable {A : Book X} {t : Finset (Pair X)} {p q : Pair X} {a b : ℝ}

open scoped Classical in
lemma Under.weaken (h : Under p t) (g : q.Fits p) : Under q t :=
  let ⟨r,hr,f⟩ := h
  ⟨r,hr,fits_trans g f⟩

open scoped Classical in
lemma Under.site (h : Under p A.pairs) : p.site ∈ A.sites :=
  let ⟨r,hr,f⟩ := h
  ⟨r,hr,f.1.symm⟩

open scoped Classical in
lemma score_le (h : p ∈ A.pairs) : p.score ≤ A.row.score := by
  rw [Book.pairs] at h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact le_rfl
  · exact (A.strict p h).le

open scoped Classical in
lemma Under.score_le (h : Under p A.pairs) : p.score ≤ A.row.score :=
  let ⟨_,hr,f⟩ := h
  f.2.trans (Virtual.score_le hr)

open scoped Classical in
/-- Sandwich property. -/
structure Round (t : Finset (Pair X)) (a b : ℝ) (A : Book X) : Prop where
  low {p : Pair X} : p ∈ t → Under (bump a p) A.pairs
  high {p : Pair X} : p ∈ A.pairs → ∃ q ∈ t, p.Fits (bump b q)

open scoped Classical in
lemma round_book (hne : t.Nonempty) (hab : a < b) : ∃ A, Round t a b A := by
  obtain ⟨p,hp,h⟩ := t.exists_max_image Pair.score hne
  let A : Book X := {
    row := bump b p
    other := t.image (bump a)
    strict := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      exact add_lt_add_of_le_of_lt (h r hr) hab
  }
  refine ⟨A,?_,?_⟩
  · exact fun hq => ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq),fits_refl _⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hm
    · exact ⟨p,hp,fits_refl _⟩
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hm
      exact ⟨r,hr,rfl,add_le_add le_rfl hab.le⟩

open scoped Classical in
/-- The set of sites of the pairs in `t`. -/
def spots (t : Finset (Pair X)) := Pair.site '' (↑t : Set (Pair X))

open scoped Classical in
lemma Round.sites (h : Round t a b A) : A.sites = spots t := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,f⟩ := h.high hp
    exact ⟨q,hq,f.1.symm⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (h.low hp).site

open scoped Classical in
lemma Round.under (h : Round t a 0 A) (hp : p ∈ A.pairs) : Under p t := by
  simpa only [Under,bump_zero] using h.high hp

open scoped Classical in
lemma Round.over (h : Round t a b A) (ha : 0 ≤ a) (hp : p ∈ t) : Under p A.pairs :=
  (h.low hp).weaken ⟨rfl,le_add_of_nonneg_right ha⟩

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]

open scoped Classical in
lemma bump_profile (a) (p : Pair X) (k) : (bump a p).profile k = p.profile k + a := by
  simp only [bump,Pair.profile]; ring

open scoped Classical in
lemma fits_profile (f : p.Fits q) (k) : p.profile k ≤ q.profile k := by
  rw [Pair.profile,Pair.profile,f.1]; exact add_le_add f.2 le_rfl

open scoped Classical in
lemma Under.profile_le (h : Under p A.pairs) (k) : p.profile k ≤ A.profile k :=
  let ⟨_,hq,f⟩ := h
  (fits_profile f k).trans (Finset.le_sup' (fun r => r.profile k) hq)

open scoped Classical in
lemma Round.below (h : Round t a b A) (hp : p ∈ t) (k) :
    p.profile k + a ≤ A.profile k := by
  rw [← bump_profile]
  exact (h.low hp).profile_le k

open scoped Classical in
lemma Round.above (h : Round t a b A) (k) :
    ∃ p ∈ t, A.profile k ≤ p.profile k + b := by
  rw [Book.profile]
  obtain ⟨q,hq,eq⟩ := A.pairs.exists_mem_eq_sup' A.pairs_nonempty (fun r => r.profile k)
  obtain ⟨p,hp,f⟩ := h.high hq
  exact ⟨p,hp,by rw [eq,← bump_profile]; exact fits_profile f k⟩

open scoped Classical in
lemma pair_cont (p : Pair X) : Continuous p.profile := by
  unfold Pair.profile; fun_prop

open scoped Classical in
lemma book_cont (A : Book X) : Continuous A.profile := by
  unfold Book.profile Pair.profile; fun_prop

end Basic

open scoped Classical in
lemma axis_profile (F : Frame S) (x a n k) :
    (axis F x a n).profile k = a+x*k.fst := by
  simp only [axis,rod,Pair.profile,real_inner_smul_left,Frame.inner_H]

open scoped Classical in
lemma to_level {X : Type} {T : Finset (Line X)} {p} (hp : p ∈ T) (n) : p n ∈ level T n :=
  Finset.mem_image_of_mem _ hp

end OAI.NumberTheory.RankCircuits.Virtual
