/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Dyadic

/-! # Halving in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths.Regular
open Finset
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable (h : L.Covered K A) (R : Regular L A K)

open Classical in
/-- The full preimage of a chart ball of radius a in the quotient window. -/
def ballFin (a : ℝ) := (R.inner_finite h (a / 10)).toFinset

open Classical in
theorem mem_ballFin {a : ℝ} {x : G} : x ∈ R.ballFin h a ↔ x ∈ R.inner (a / 10) :=
  Set.Finite.mem_toFinset _

open Classical in
theorem ball_window {a : ℝ} (le : a ≤ 1) {x : G} (hx : x ∈ R.ballFin h a) :
    x ∈ R.inner 1 :=
  R.mono (by linarith : a / 10 ≤ 1) ((R.mem_ballFin h).mp hx)

open Classical in
theorem ball_size_le {a : ℝ} (le : a ≤ 1) {x : G} (hx : x ∈ R.ballFin h a) :
    (R.chart h).d (R.pi h x) ≤ a := by
  change R.size _ ≤ a
  rw [R.size_pi h (R.ball_window h le hx)]
  linarith only [((R.mem_ballFin h).mp hx).2]

open Classical in
/-- Lift the left difference of nearby classes using the actual representatives.
The lift keeps track of all the points of a fiber. -/
theorem difference_mem_at {a b : ℝ} (le : a ≤ 1 / 10) {x y : G}
    (hx : x ∈ R.ballFin h a) (hy : y ∈ R.ballFin h a)
    (near : (R.chart h).dist (R.pi h x) (R.pi h y) < b) :
    L.total (L.inv x) y ∈ R.ballFin h b := by
  have sm : a ≤ 1 := le.trans (by norm_num)
  have p := R.ball_window h sm hx
  have q := R.ball_window h sm hy
  have b := (R.chart h).binary (x := (R.quotient h).inv (R.pi h x)) (y := R.pi h y)
    (by rw [(R.chart h).inv]; linarith [R.ball_size_le h sm hx, R.ball_size_le h sm hy])
  have eq : (R.quotient h).inv (R.pi h x) = R.pi h (L.inv x) := R.flip_pi h p
  unfold Chart.dist at near
  rw [eq] at near b
  obtain ⟨z, hz, ez, m⟩ := R.lift h (R.inverse h p) q b
  rw [← ez] at near
  change R.size (R.pi h z) < _ at near
  rw [R.size_pi h hz] at near
  rw [L.total_eq m, R.mem_ballFin]
  exact ⟨hz.1, by linarith⟩

open Classical in
theorem difference_mem {a : ℝ} (le : a ≤ 1 / 10) {x y : G}
    (hx : x ∈ R.ballFin h a) (hy : y ∈ R.ballFin h a)
    (near : (R.chart h).dist (R.pi h x) (R.pi h y) < a / 2) :
    L.total (L.inv x) y ∈ R.ballFin h (a / 2) := by
  exact R.difference_mem_at h le hx hy near

open Classical in
theorem halve {a : ℝ} (pos : 0 < a) (le : a ≤ 1 / 10) {P : ℕ}
    (pack : (R.chart h).HalfPacking P) :
    (R.ballFin h a).card ≤ P * (R.ballFin h (a / 2)).card := by
  let S := R.ballFin h a
  let T := R.ballFin h (a / 2)
  let f := fun x : ↥S => R.pi h x.val
  obtain ⟨B, pk, cover⟩ := (R.chart h).cover pos le f
    (fun x => R.ball_size_le h (le.trans (by norm_num)) x.property)
  have card : B.card ≤ P := by simpa using pack a pos le _ pk
  choose c hc close using cover
  let diff := fun x : ↥S => L.total (L.inv (c x).val) x.val
  have mem (x : ↥S) : diff x ∈ T :=
    R.difference_mem h le (c x).property x.property (close x)
  let F : ↥S → ↥B × ↥T := fun x => (⟨c x, hc x⟩, ⟨diff x, mem x⟩)
  have inj : Function.Injective F := by
    intro x y he
    have e : c x = c y := congrArg (fun z : ↥B × ↥T => z.1.val) he
    have d : diff x = diff y := congrArg (fun z : ↥B × ↥T => z.2.val) he
    have sw (v : ↥S) := R.ball_window h (le.trans (by norm_num)) v.property
    have tw := R.ball_window h (by linarith : a / 2 ≤ 1) (mem y)
    have m (v : ↥S) : L.mul (L.inv (c v).val) v.val (diff v) :=
      total_mul h (R.inverse h (sw (c v))).1.1 (sw v).1.1 (by decide)
    have mx := m x
    rw [e, d] at mx
    exact Subtype.ext ((cancellative_four h (V := R.inner 1) (fun _ z => z.1.1)).1
      _ (R.inverse h (sw (c y))) _ (sw x) _ (sw y) _ tw mx (m y))
  have b := Fintype.card_le_of_injective F inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at b
  exact b.trans (Nat.mul_le_mul_right _ card)

open Classical in
theorem iterate_halves {P : ℕ} (pack : (R.chart h).HalfPacking P) (j : ℕ)
    {a : ℝ} (pos : 0 < a) (le : a ≤ 1 / 10) :
    (R.ballFin h a).card ≤ P ^ j * (R.ballFin h (a / 2 ^ j)).card := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    apply (R.halve h pos le pack).trans
    rw [pow_succ', pow_succ', ← div_div, mul_assoc]
    exact Nat.mul_le_mul_left P (ih (by positivity) (by linarith))

open Classical in
theorem covered_density {P : ℕ} (pack : (R.chart h).HalfPacking P) (j : ℕ)
    {a : ℝ} (scale : (1 / 1000 : ℝ) / 2 ^ j ≤ a) {F : Finset G}
    (sub : R.inner (a / 10) ⊆ F) :
    A.card ≤ densityCount K (1 / 1000) * P ^ j * F.card := by
  have big := R.small_density h (a := 1 / 1000) (by norm_num) (B := R.ballFin h (1 / 1000))
    (fun _ hx => (R.mem_ballFin h).mpr hx)
  have small := R.iterate_halves h pack j (a := 1 / 1000) (by norm_num) (by norm_num)
  rw [mul_assoc]
  apply big.trans
  apply Nat.mul_le_mul_left
  apply small.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro x hx
  exact sub (R.mono (by linarith : (1 / 1000 : ℝ) / 2 ^ j / 10 ≤ a / 10) ((R.mem_ballFin h).mp hx))

end BGT.Local.Paths.Regular
