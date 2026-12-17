/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.ProjectionBounds
public import LeanPool.OrdinaryChowla.LocalLift.Mean
public import LeanPool.OrdinaryChowla.LocalLift.Split
public import LeanPool.OrdinaryChowla.LocalLift.Growth
import Mathlib.Tactic.NormNum

/-! # One simultaneous choice of the budgets at a positive node

All the logarithmic sizes on a node are fixed before the row, the
subgroup and the test are selected. The auxiliary exponent for the
terminal estimate is included so that an injective projection can
stop immediately, even at a node of nominally positive rank.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3
namespace Chowla.LocalLift

/-- The four external exponents govern the subgroup criterion, the
transport theorem, affine extension, and the lattice children. -/
structure Limits (s C c a b : ℕ) (p q : ℝ) where
  /-- Initial budget covering the basis and line estimates. -/
  u : ℝ
  /-- Budget after the vertical size estimate. -/
  w : ℝ
  /-- Bound on the complexity of the resulting model. -/
  y : ℝ
  /-- Budget for the restricted model and the prime bound. -/
  z : ℝ
  /-- Height bound for the image under the induced map. -/
  j : ℝ
  /-- Budget for moving the image into the required position. -/
  f : ℝ
  /-- Height bound covering the adjustment and the lift. -/
  l : ℝ
  /-- Intermediate allowance for extending the affine data. -/
  x : ℝ
  start : p ≤ u
  basis : (p + 3) ^ 14 ≤ u
  line : (((p + 3) ^ 14 + 1) ^ 2 + 2) ^ 7 ≤ u
  small : power C (verticalSize u) = w
  uw : u ≤ w
  wy : w + 1 ≤ y
  model : (w + 3) ^ 11 ≤ y
  yz : y ≤ z
  restriction : (y + 2) ^ 4 ≤ z
  prime : u + 2 + (w + 4) ^ 4 ≤ z
  zj : z ≤ j
  image : mapHeight s z ≤ j
  jf : j ≤ f
  move : power c j + 1 ≤ f
  fl : f ≤ l
  correction : adjustHeight s f ≤ l
  lift : liftHeight s f ≤ l
  lx : l ≤ x
  extend : power a l ≤ x
  xq : x < q
  lattice : power b x ≤ q
  mean : meanHeight s u ≤ q
  count : u + 3 + (w + 4) ^ 4 + (power c j + 1) + (x + 1) ≤ q

namespace Cost
variable {f : ℝ → ℝ}

lemma power_cost (hf : Cost f) (a : ℕ) : Cost (fun p => power a (f p)) :=
  (hf.add (nat a)).pow a

lemma mean_cost (hf : Cost f) (s : ℕ) : Cost (fun p => meanHeight s (f p)) := by
  have h : Cost (fun p => quotientHeight (f p)) :=
    (((hf.add three).pow 51).add two).pow 9
  have h' : Cost (fun p => changeHeight (quotientHeight (f p))) :=
    (((h.add three).pow 5).add two).pow 4
  exact h'.add ((((h.add one).add (nat (Vertical.quotientExponent s))).pow
    (Vertical.quotientExponent s)).add one)

lemma map_cost (hf : Cost f) (s : ℕ) : Cost (fun p => mapHeight s (f p)) :=
  (hf.power_cost (mapExponent s)).add one

lemma correction_cost (hf : Cost f) (s : ℕ) : Cost (fun p => adjustHeight s (f p)) := by
  have h : Cost (fun p => sectionHeight (f p)) :=
    (((((hf.add two).pow 4).add three).pow 7).add two).pow 4
  exact (((h.map_cost s).map_cost s).power_cost (productExponent s)).add one

end Cost

lemma adjust_lift {p : ℝ} (s : ℕ) (hp : 0 ≤ p) : liftHeight s p ≤ adjustHeight s p := by
  have hm := mapHeight_ge s (hp.trans (liftHeight_ge s hp))
  exact (hm.trans (power_ge (productExponent_two s)
    (hp.trans (pushedHeight_ge s hp)))).trans (le_add_of_nonneg_right zero_le_one)

lemma growth_three {p : ℝ} {c : ℕ} (h : 0 ≤ p) (hc : 1 ≤ c) :
    p + 1 ≤ (p + 3) ^ c := by
  rw [show p + 3=p + 1 + 2 by ring]
  exact le_power_budget (by positivity) hc

lemma vertical_weaken {p : ℝ} (h : 0 ≤ p) : p ≤ verticalSize p := by
  unfold verticalSize
  linarith only [h, sq_nonneg p]

lemma mean_pos {p : ℝ} (s : ℕ) (h : 0 ≤ p) : 0 ≤ meanHeight s p := by
  have hq := h.trans (quotientHeight_ge h)
  have hc := hq.trans (changeHeight_ge hq)
  exact add_nonneg hc (add_nonneg (pow_nonneg
    (add_nonneg (add_nonneg hq zero_le_one) (Nat.cast_nonneg _)) _) zero_le_one)

lemma u_ge {p : ℝ} (hp : 0 ≤ p) : p ≤ ((p + 1) ^ 2 + 2) ^ 7 := by
  have h : 1 ≤ p + 1 := le_add_of_nonneg_left hp
  have h' := (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ h (by decide : 2 ≠ 0))
  exact h'.trans (le_power_budget (hp.trans h') (by decide : 1 ≤ 7))

theorem limits (s t C c a b : ℕ) (ht : 2 ≤ t) (hC : 2 ≤ C)
    (hc : 2 ≤ c) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ p : ℝ, 2 ≤ p →
      power t p ≤ power m p ∧ Nonempty (Limits s C c a b p (power m p)) := by
  let U (p : ℝ) := (((p + 3) ^ 14 + 1) ^ 2 + 2) ^ 7
  let W p := power C (verticalSize (U p))
  let Y p := (W p + 3) ^ 11
  let Z p := (Y p + 2) ^ 4 + (U p + 2 + (W p + 4) ^ 4)
  let J p := mapHeight s (Z p)
  let F p := power c (J p) + 1
  let L' p := adjustHeight s (F p)
  let X p := power a (L' p)
  let M p := U p + 3 + (W p + 4) ^ 4 + F p + (X p + 1)
  have hU : Cost U :=
    (((((Cost.var.add Cost.three).pow 14).add Cost.one).pow 2).add Cost.two).pow 7
  have hW : Cost W :=
    (Cost.fortyThree.mul ((hU.pow 2).add (Cost.three.mul hU))).power_cost C
  have hY : Cost Y := (hW.add Cost.three).pow 11
  have hZ : Cost Z :=
    ((hY.add Cost.two).pow 4).add ((hU.add Cost.two).add ((hW.add Cost.four).pow 4))
  have hJ : Cost J := hZ.map_cost s
  have hF : Cost F := (hJ.power_cost c).add Cost.one
  have hL : Cost L' := hF.correction_cost s
  have hX : Cost X := hL.power_cost a
  have hM : Cost M :=
    (((hU.add Cost.three).add ((hW.add Cost.four).pow 4)).add hF).add (hX.add Cost.one)
  obtain ⟨m, hm, hbudget⟩ := ((((Cost.var.power_cost t).add (hU.mean_cost s)).add
    (hX.power_cost b)).add hM).bound
  refine ⟨m, hm, fun p hp => ?_⟩
  have hp₀ : 0 ≤ p := by linarith
  have h₀ : (p + 3) ^ 14 ≤ U p := u_ge (by positivity)
  have h₁ := ((le_add_of_nonneg_right zero_le_one).trans
    (growth_three hp₀ (by decide : 1 ≤ 14))).trans h₀
  have hu := hp₀.trans h₁
  have hv : U p ≤ verticalSize (U p) := vertical_weaken hu
  have h₂ : U p ≤ W p := hv.trans (power_ge hC (hu.trans hv))
  have hw := hu.trans h₂
  have h₃ : W p + 1 ≤ Y p := growth_three hw (by decide : 1 ≤ 11)
  have hy := (add_nonneg hw zero_le_one).trans h₃
  have hz₁ : (Y p + 2) ^ 4 ≤ Z p := le_add_of_nonneg_right
    (add_nonneg (add_nonneg hu (by norm_num)) (pow_nonneg (add_nonneg hw (by norm_num)) _))
  have hz₂ : U p + 2 + (W p + 4) ^ 4 ≤ Z p := le_add_of_nonneg_left
    (pow_nonneg (add_nonneg hy (by norm_num)) _)
  have h₄ := (le_power_budget hy (by decide : 1 ≤ 4)).trans hz₁
  have hz := hy.trans h₄
  have h₅ : Z p ≤ J p := mapHeight_ge s hz
  have hj := hz.trans h₅
  have h₆ : J p ≤ F p := (power_ge hc hj).trans (le_add_of_nonneg_right zero_le_one)
  have hf := hj.trans h₆
  have h₇ : F p ≤ L' p := adjustHeight_ge s hf
  have hl := hf.trans h₇
  have h₈ : L' p ≤ X p := power_ge ha hl
  have hx := hl.trans h₈
  have h₉ := mean_pos s hu
  have ht' := hp₀.trans (power_ge ht hp₀)
  have hb' := hx.trans (power_ge hb hx)
  have hm' : X p + 1 ≤ M p := le_add_of_nonneg_left
    (add_nonneg (add_nonneg (add_nonneg hu (by norm_num))
      (pow_nonneg (add_nonneg hw (by norm_num)) _)) hf)
  have hm₀ := (add_nonneg hx zero_le_one).trans hm'
  have h := hbudget p hp₀
  change power t p + meanHeight s (U p) + power b (X p) + M p ≤ power m p at h
  have htotal : M p ≤ power m p :=
    (le_add_of_nonneg_left (add_nonneg (add_nonneg ht' h₉) hb')).trans h
  refine ⟨?_, ⟨⟨U p, W p, Y p, Z p, J p, F p, L' p, X p, h₁, h₀, le_rfl, rfl, h₂, h₃, le_rfl,
    h₄, hz₁,
    hz₂, h₅, le_rfl, h₆, le_rfl, h₇, le_rfl, adjust_lift _ hf, h₈, le_rfl, ?_, ?_, ?_, htotal⟩⟩⟩
  · exact (((le_add_of_nonneg_right h₉).trans (le_add_of_nonneg_right hb')).trans
      (le_add_of_nonneg_right hm₀)).trans h
  · exact (lt_add_of_pos_right _ zero_lt_one).trans_le (hm'.trans htotal)
  · exact ((le_add_of_nonneg_left (add_nonneg ht' h₉)).trans
      (le_add_of_nonneg_right hm₀)).trans h
  · exact (((le_add_of_nonneg_left ht').trans (le_add_of_nonneg_right hb')).trans
      (le_add_of_nonneg_right hm₀)).trans h

end Chowla.LocalLift
