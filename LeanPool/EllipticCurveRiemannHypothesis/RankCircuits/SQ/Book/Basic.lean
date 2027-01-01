/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Deck
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Banks of slots, masks and incomes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
open scoped Classical in
/-- The slots against which the game is played. -/
structure Bank (k : Setup z) (I : Deck) where
  /-- The slot assigned to each index of the deck `I`, each good for `k.f`. -/
  s : I → Slot
  good (i : I) : (s i).Good k.f

namespace Bank

variable (b : Bank k I)

open scoped Classical in
/-- The two sorts of slot controls: masks and targets. -/
abbrev Masks := ∀ i, (k.screen (b.s i)).Sub

open scoped Classical in
/-- A choice of subobject of `z.X (b.s i)` for every index `i`. -/
abbrev Targets := ∀ i, (z.X (b.s i)).Sub

open scoped Classical in
@[legal] theorem legal_s : Legal b.s := legal_all _

open scoped Classical in
/-- The slots indexed by `S` are pairwise apart. -/
def Apart (S : Finset I) := (S : Set I).Pairwise fun i j => (b.s i).Apart (b.s j)

open scoped Classical in
/-- The slots in `S` are pairwise apart and the masks are trivial (`⊤`) outside `S`. -/
structure Support (S : Finset I) (M : b.Masks) : Prop where
  apart : b.Apart S
  off ⦃i : I⦄ : i ∉ S → M i = ⊤

open scoped Classical in
/-- The masks equal to `⊥` on `S` and `⊤` elsewhere. -/
def shut (S : Finset I) : b.Masks := fun i => if i ∈ S then ⊥ else ⊤

open scoped Classical in
/-- The leak of the scan of `P` at slot `i` into the mask `M i`. -/
def charge (M : b.Masks) (P : k.space.Sub) (i : I) : z.G.R :=
  (k.scan (b.s i) P).leak (M i)

open scoped Classical in
/-- Utility including tilt. -/
def pay (M : b.Masks) (c : z.G.R) (P : k.space.Sub) : z.G.R :=
  k.sky.d P + c * P.dim - ∑ i, b.charge M P i

open scoped Classical in
/-- The corresponding section charge and utility. -/
def toll {x} (M : b.Masks) (U : (z.V x).Sub) (i : I) : z.G.R :=
  (k.project (b.s i) x U).leak (M i)

open scoped Classical in
/-- The value `d U + c * dim U` minus the total toll of the masks on `U`. -/
def income {x} (M : b.Masks) (c : z.G.R) (U : (z.V x).Sub) : z.G.R :=
  (z.sec x).d U + c * U.dim - ∑ i, b.toll M U i

open scoped Classical in
@[legal] theorem legal_charge : Legal b.charge := by unfold charge; legal
open scoped Classical in
@[legal] theorem legal_pay : Legal b.pay := by unfold pay; legal
open scoped Classical in
@[legal] theorem legal_toll : Legal (fun x => b.toll (x := x)) := by unfold toll; legal
open scoped Classical in
@[legal] theorem legal_income : Legal (fun x => b.income (x := x)) := by unfold income; legal

open scoped Classical in
/-- The residue of the `nu` value of slot `i`. -/
def ν (i : I) := z.G.res (b.s i).nu

open scoped Classical in
/-- The residue of the `mu` value of slot `i`. -/
def μ (i : I) := z.G.res (b.s i).mu

section
open scoped Classical in
@[legal] theorem legal_ν : Legal b.ν := legal_all _
open scoped Classical in
@[legal] theorem legal_μ : Legal b.μ := legal_all _

open scoped Classical in
theorem ν_bounds (i) : 0 < (b.ν i).val ∧ k.f.Mod (b.ν i) ∧
    (b.ν i).val =ₐ[z.G.v] (b.s i).nu := by
  unfold ν; xrtrop only [b.good i]

open scoped Classical in
theorem μ_bounds (i) : 0 < (b.μ i).val ∧ k.f.Mod (b.μ i) ∧
    (b.μ i).val =ₐ[z.G.v] (b.s i).mu := by
  unfold μ; xrtrop only [b.good i]

open scoped Classical in
theorem apart_empty : b.Apart ∅ := by simp [Apart]

end

variable {M N : b.Masks} {S : Finset I}

open scoped Classical in
theorem support_top : b.Support ∅ ⊤ :=
  ⟨b.apart_empty,fun _ _ => rfl⟩

open scoped Classical in
theorem Apart.support {b : Bank k I} (h : b.Apart S) : b.Support S (b.shut S) :=
  ⟨h,fun _ hi => ite_eq_right hi⟩

open scoped Classical in
variable {b} in
theorem Support.mono (h : b.Support S M) (le : M ≤ N) : b.Support S N :=
  ⟨h.apart,fun i hi => top_unique ((h.off hi).ge.trans (le i))⟩

open scoped Classical in
variable {b} in
theorem Support.shut_le (h : b.Support S M) : b.shut S ≤ M := by
  intro i; unfold shut
  split
  · exact bot_le
  · exact (h.off ‹_›).ge

variable (M) (c d : z.G.R) (P : k.space.Sub) {x : ℝˢ} (U : (z.V x).Sub)

open scoped Classical in
@[simp] theorem pay_top : b.pay ⊤ c P = k.sky.d P + c * P.dim := by
  simp [pay, charge, Sub.leak_top]

open scoped Classical in
@[simp] theorem income_top : b.income ⊤ c U = (z.sec x).d U + c * U.dim := by
  simp [income, toll, Sub.leak_top]

open scoped Classical in
theorem pay_bot : b.pay M c ⊥ = 0 := by
  have h (i) : b.charge M ⊥ i = 0 := by rw [charge,k.scan_bot]; simp
  simp only [pay, Swatch.const_at, Sub.dim_bot, mul_zero, add_zero, h, Finset.sum_const_zero,
    sub_zero]
  exact k.sky.d_bot

open scoped Classical in
theorem pay_tilt : b.pay M d P = b.pay M c P + (d-c) * P.dim := by
  unfold pay; cash

open scoped Classical in
theorem income_tilt : b.income M d U = b.income M c U + (d-c) * U.dim := by
  unfold income; cash

open scoped Classical in
theorem charge_nonneg (i) : 0 ≤ b.charge M P i := Sub.leak_nonneg ..

open scoped Classical in
theorem pay_le : b.pay M c P ≤ k.sky.d P + c * P.dim :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => b.charge_nonneg ..)

open scoped Classical in
theorem mod_charge (i) : k.T.Mod (b.charge M P i) := by
  unfold charge; xrtrop only [k.mod_screen (b.good i)]

open scoped Classical in
theorem mod_toll (i) : k.T.Mod (b.toll M U i) := by
  unfold toll; xrtrop only [k.mod_screen (b.good i)]

variable {P}

open scoped Classical in
theorem charge_le {Q} (p : k.Fixed P) (q : k.Fixed Q) (i) :
    b.charge M P i ≤ₐ[k.T.v] (b.charge M Q i + b.ν i * P.leak Q).val := by
  unfold charge
  xrtrop only [b.ν_bounds i, k.scan_leak (b.good i) p q,
    (k.scan (b.s i) P).leak_triangle (k.scan (b.s i) Q) (M i)]

end Bank

end OAI.NumberTheory.RankCircuits.SQ.Setup
