/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Entropy
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Core

/-! # Agreement and typing of forms -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable {I : Type} [Finite I]
variable {A : Type}

open scoped Classical in
lemma agree_pi {A : I → Type} [∀ i, AddCommGroup (A i)] {f g : E.Ω → ∀ i, A i}
    (h : ∀ i, Agree (fun t => f t i) (fun t => g t i)) :
    Agree f g := fun R d => .pi fun i => h i R d

open scoped Classical in
lemma agreed_at [AddCommGroup A] {f g : E.Ω → A} (h : Agree f g) (d) (τ : E.lex.Trace) :
    τ.May (tap g d) (tap f d) :=
  may fun _ j => (Realm.has_tap d).mpr (h.holds ((Realm.has_tap d).mp j))

section Finsum
variable {x : I → E.Ω → A}

open scoped Classical in
lemma typed_fin [AddCommMonoid A] {k : Sector ι} (h : ∀ i, Typed k (x i)) :
    Typed k (∑ᶠ i, x i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

open scoped Classical in
lemma color_fin [AddCommMonoid A] (h : ∀ i, Colorful (x i)) :
    Colorful (∑ᶠ i, x i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

open scoped Classical in
lemma agree_fin [AddCommGroup A] {y : I → E.Ω → A} (h : ∀ i, Agree (x i) (y i)) :
    Agree (∑ᶠ i, x i) (∑ᶠ i, y i) := by
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

open scoped Classical in
lemma holds_fin [AddCommMonoid A] {R : Realm E} {p : Temp ι} (h : ∀ i, R.Holds (x i) p) :
    R.Holds (∑ᶠ i, x i) p := by
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

end Finsum

variable {τ : E.lex.Trace} {X : Exact E.Ω}

open scoped Classical in
lemma proj_live {m : ℕ} [NeZero m] {f : E.Ω → ZMod m} (k : Sector ι)
    (h : Colorful f) (l : τ.Live X f) :
    τ.Live X (proj k f) := by
  refine Knows.trans ?_ l
  refine Knows.mk' (fun _ b => Based.exact_iff.mpr (proj_on k h (Based.exact_iff.mp b))) fun d => ?_
  exact may fun _ j => (Realm.has_tap d).mpr (proj_holds k h ((Realm.has_tap d).mp j))

variable {F : Env} {σ : F.Trace} {Y : Exact F.Ω}

open scoped Classical in
lemma live_zero [Zero A] : σ.Live Y (0 : F.Ω → A) :=
  .le (Test.exact_le.mpr fun _ _ _ => rfl)

open scoped Classical in
lemma live_fin [AddCommMonoid A] {x : I → F.Ω → A} (l : ∀ i, σ.Live Y (x i)) :
    σ.Live Y (∑ᶠ i, x i) := by
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_induction _ _ (fun _ _ h j => h.map₂ j (· + ·)) live_zero (fun i _ => l i)

end OAI.NumberTheory.EllipticRank.Gate
