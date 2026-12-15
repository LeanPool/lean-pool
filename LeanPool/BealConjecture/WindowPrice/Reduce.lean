/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.WindowPrice.Frame
public import LeanPool.BealConjecture.Profile.Existence
public import LeanPool.BealConjecture.WindowPrice.Standard
import LeanPool.BealConjecture.WindowPrice.Unmask

/-!
# Reducing the tests needed to construct a system

In order to construct a pricing system (`WindowPrice.System`), given a
candidate (`WindowPrice.Frame`), we only have to check the properties on
tests with **literal** taps: ordinary (finite residue) taps, without
sector masking.

We grow the mask of a residue tap with `WindowPrice.Unmask` and pay an exact
surcharge, and approximate exact taps by residue ones via the shadow
results.
-/


noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}

open scoped Classical in
/-- The literal condition, expressed by `a.m ≠ 0 ∧ a.cut.J = a.cut.I`. -/
@[expose] public def Tap.Literal (a : Tap K A) : Prop :=
  a.m ≠ 0 ∧ a.cut.J = a.cut.I

open scoped Classical in
/-- The literal condition, expressed by `∀ a h, (.tap a, h) ∈ t → a.Literal`. -/
@[expose] public def Test.Literal (t : Test K A) : Prop :=
  ∀ a h, (.tap a, h) ∈ t → a.Literal

section Grow

variable {J' T : Sector} (a : Tap K A) (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)

open scoped Classical in
/-- Add a new noise atom to the value. -/
private def grow : Tap K (A.prod (Env.atom T (ModO K a.m))) :=
  ⟨⟨a.cut.I, J', hi⟩, fun z => (modO_surjective (modO a.m (a.x z.1) + z.2)).choose,
    by
      intro x y e
      dsimp only
      rw [a.typed e.1, e.2 (s.right_le.trans hi)],
    a.m⟩

variable [Finite X] [Nonempty X]

open scoped Classical in
private theorem grow_cost [NeZero a.m]
    {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ) (t : Test K A) (h : ℝ) :
    b.cost (t.pull Env.local_fst + Test.tap (grow a s hi) h) =
      b.cost (t + Test.tap a h) +
        T.mass * max h 0 * Real.log (Nat.card (ModO K a.m)) := by
  refine hb.eq (.cost _) (.add (.cost _) (.const _)) fun L => ?_
  rw [← Asymptotic.const_inj (u := L.U), map_add, L.const_testPrice, L.const_testPrice]
  simp only [Test.read_add, Test.read_tap, Test.read_pull]
  rcases le_total h 0 with hh|hh
  · rw [Tap.read_bot _ _ hh, Tap.read_bot _ _ hh, sup_bot_eq, sup_bot_eq]
    simpa [hh] using Read.cost_left (fun _ => Env.atom T (ModO K a.m)) (t.read L)
  rw [max_eq_left hh]
  simp only [Tap.read, grow]
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simp only [(modO_surjective _).choose_spec]
  exact grow_mask _ (a.typed.post (modO a.m)) s hi hh

end Grow

section Pull
variable {Y : Type} {E : Env Y} (t : Test K A)

omit [NumberField K] in
private lemma all_pull {f} (hf : E.Local A f) (p : Win K E → Prop) :
    (t.pull hf).All p ↔ t.All (fun w => p (w.pull hf)) := by
  induction t using Test.induct2 <;> simp_all

omit [NumberField K] in
private lemma discount_pull {f} (hf : E.Local A f) (d : ℝ) :
    (t.pull hf).discount d = (t.discount d).pull hf := by
  induction t using Test.induct2 <;> simp_all

variable [Finite X] [Finite Y] [Nonempty Y]

open scoped Classical in
private lemma rms_left (w : Win K A) :
    (w.pull (Env.local_fst (B := E))).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hu : @Finset.univ (X × Y) (Fintype.ofFinite _) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y) := by ext; simp
  simp only [Win.rms, hu, Finset.expect_product]
  simp

open scoped Classical in
private lemma fee_left :
    (t.pull (Env.local_fst (B := E))).fee = t.fee := by
  induction t using Test.induct2 <;> simp_all [rms_left]

end Pull

section Steps

variable [Finite X] [Nonempty X] (F : Frame K)

open scoped Classical in
private lemma ok_grow (t : Test K A) (a : Tap K A) (h : ℝ) [NeZero a.m]
    {J' T : Sector} (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)
    (ih : F.OK (t.pull Env.local_fst + Test.tap (grow a s hi) h)) :
    F.OK (t + Test.tap a h) := by
  refine F.ok_limit _ _ (fun _ => ih)
    (T.mass * max h 0 * Real.log (Nat.card (ModO K a.m))) ?_ ?_ ?_ ?_ ?_
  · simp [Test.Taps, all_pull]
  · simp [Test.Pure, all_pull]
  · simp [Test.Covered, all_pull]
  · simp [fee_left]
  · intro b _ _ hb d g hg
    apply tendsto_const_nhds.congr'
    refine .of_forall fun _ => ?_
    simp only [map_add, Test.tap, Test.discount_run, Cmd.discount,
      mul_zero, sub_zero, Test.scale_run, discount_pull, ← Test.pull_scale]
    rw [grow_cost a s hi hb]
    have e : g * max h 0 = max (g*h) 0 := by
      rw [mul_max_of_nonneg _ _ hg.le, mul_zero]
    rw [← e]
    ring

open scoped Classical in
/-- Approximate an exact tap by residue taps with fixed moduli.
Here we need the uniform approximation to work beyond individual labs. -/
private lemma tap_limit {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0) :
    Tendsto (fun n => b.cost (t + Test.tap {a with m := n+1} h)) atTop
      (𝓝 (b.cost (t + Test.tap a h))) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hxy, hy⟩ := exists_between hx
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (Read.tapMod_ub a.typed h _ (sub_pos.mpr hy))] with n hn
    refine hxy.trans_le (sub_le_sub_iff_left (b.cost (t + Test.tap a h)) |>.mp ?_)
    refine sub_le_iff_le_add'.mpr (hb.le (.cost _) (.add (.cost _) (.const _))
      (fun L => L.testPrice_le_of_ub ?_))
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact (hn L.series).sup_left _
  · refine .of_forall fun n =>
      lt_of_le_of_lt (hb.le (.cost _) (.cost _) (fun L => L.testPrice_le ?_)) hx
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact sup_le_sup_left (Read.tapMod_dvd a.typed (dvd_zero _)) _

open scoped Classical in
private lemma ok_exact (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0)
    (ih : ∀ n : ℕ, F.OK (t + Test.tap {a with m := n+1} h)) :
    F.OK (t + Test.tap a h) := by
  refine F.ok_limit _ _ ih 0 (by simp) (by simp) (by simp) (by simp) ?_
  intro b _ _ hb d g _
  simp only [map_add, Test.tap, Test.discount_run, Cmd.discount,
    mul_zero, sub_zero, Test.scale_run, add_zero]
  exact tap_limit hb _ a _ ha

end Steps

open scoped Classical in
private def gaps (I J : Sector) : ℕ :=
  (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1

open scoped Classical in
private lemma grow_sector {I J : Sector} (h : J ≤ I) (hne : J ≠ I) :
    ∃ J' T : Sector, J'.Bisect J T ∧ J' ≤ I ∧ gaps I J' < gaps I J := by
  obtain ⟨hl, hu⟩ := Sector.le_iff.mp h
  rcases hl.eq_or_lt with he | hlt
  · have hlt : J.hi < I.hi := hu.lt_of_ne (fun e => hne (Sector.ext he.symm e))
    obtain ⟨T, ht⟩ := Sector.split_of_left he hlt
    exact ⟨I, T, .inl ht, le_rfl, by simp [gaps, he, hlt.ne]⟩
  · let J' : Sector := ⟨I.lo, J.hi, hlt.trans J.lt⟩
    obtain ⟨T, ht⟩ := Sector.split_of_right (I := J') hlt rfl
    exact ⟨J', T, .inr ht, Sector.le_iff.mpr ⟨le_rfl, hu⟩,
      by simp [J', gaps, hlt.ne']⟩

open scoped Classical in
private def weight : Cmd K A → ℕ
  | .win _ _ => 0
  | .tap a => gaps a.cut.I a.cut.J + (if a.m = 0 then 1 else 0)

open scoped Classical in
private def fuel : Test K A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => weight ch.1)

omit [NumberField K] in
private lemma fuel_run (c : Cmd K A) (h : ℝ) : fuel (Test.run c h) = weight c := by
  simp [fuel, Test.run]

omit [NumberField K] in
private lemma fuel_pull (t : Test K A)
    {Y : Type} {E : Env Y} {f} (hf : E.Local A f) :
    fuel (t.pull hf) = fuel t := by
  induction t using Test.induct2 <;> simp_all [fuel_run, weight]

open scoped Classical in
/-- It suffices to check literal tests. -/
public lemma Frame.reduce (F : Frame K)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
      (t : Test K A), t.Literal → F.OK t) :
    Nonempty (System K) := by
  apply F.assemble
  intro X _ _ A t
  induction he : (fuel t) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · exact h t hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Test.tap a d at ht'
    subst t
    by_cases ha : a.m = 0
    · refine ok_exact F t' a d ha (fun m => ih _ ?_ _ rfl)
      simp [← he, fuel_run, weight, ha]
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J', T, s, hi, hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
      refine ok_grow F t' a d s hi (ih _ ?_ _ rfl)
      simpa [← he, fuel_run, weight, fuel_pull, grow] using hg

end OAI.NumberTheory.Beal.WindowPrice
