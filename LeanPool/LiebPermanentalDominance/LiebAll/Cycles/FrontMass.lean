/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.MeshTail
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cell
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Estimates
import Mathlib.Tactic.FieldSimp

/-! # Support estimates through 220 for orders above 960

Only the lower order enters the moment propagation. A zero upper order
denotes an unbounded range, where even the short supports can be treated
by the same moment estimate.
-/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Bands Tableau

/-- The initial support cutoff, with zero for an unbounded order cell. -/
@[expose] def initialSize (z : Cell) : ℕ := if z.hi = 0 then 0 else 20

/-- The encoded target at support size l after the initial-support prefix. -/
@[expose] def target (z : Cell) (u : Targets) (l : ℕ) : ℕ × ℕ :=
  u.energy[l-initialSize z-1]?.getD (0,0)

/-- The real support-energy bound obtained by decoding the target's decimal scale. -/
@[expose] noncomputable def energyCap (z : Cell) (u : Targets) (l : ℕ) : ℝ :=
  (target z u l).1 / (10:ℝ)^(target z u l).2

/-- The rational support bound obtained from the moment data and the selected pivot. -/
@[expose] def extracted (t : Tier) (z : Cell) (l : ℕ) : ℕ × ℕ :=
  let k := seekPivot z.lo z.lo 1000000 t.A t.U 0 l l (z.lo-l)
  (momentNat z.lo z.lo (initialSize z) 1000000 t.A t.U 0 z.initial k - 1000000,
    1000000 * k.descFactorial l)

/-- Checks the extracted support bound against the energy target beyond the initial range. -/
@[expose] def massTest (t : Tier) (z : Cell) (u : Targets) (l : ℕ) : Bool :=
  if initialSize z < l then
    let b := extracted t z l
    let e := target z u l
    decide (b.1 * 10^e.2 ≤ e.1 * b.2)
  else true

variable {n k l : ℕ} {μ : Nat.Partition n} {t : Tier} {z : Cell} {u : Targets}

/-- The diagram, tier and support estimates used to bound the front of the cycle expansion. -/
structure FrontData (μ : Nat.Partition n) (t : Tier) (z : Cell) (u : Targets) : Prop where
  ht : t.Bounds μ
  hmin : 220 ≤ z.lo
  hlo : z.lo ≤ n
  hhi : z.hi ≠ 0 → n ≤ z.hi
  early : z.hi ≠ 0 → Machine.Estimates μ z u

theorem FrontData.initial (h : FrontData μ t z u) :
    ∀ j ≤ initialSize z, Tableau.mass μ j ≤ ratio (z.initial j) := by
  intro j hj
  unfold initialSize at hj
  split at hj
  · have : j = 0 := by omega
    simp [this, Cell.initial, ratio]
  exact (h.early (by assumption)).1 j hj

theorem FrontData.moment (h : FrontData μ t z u) (hk : k ≤ z.lo) :
    ((1000000:ℕ):ℝ) * Tableau.moment μ (hk.trans h.hlo) ≤
      momentNat z.lo z.lo (initialSize z) 1000000 t.A t.U 0 z.initial k := by
  induction k with
  | zero => simp [momentNat]
  | succ k ih =>
    rw [momentNat]
    refine stepNat_sound μ (hk.trans h.hlo) 1000000 (initialSize z) z.initial
      (fun j _ => z.initial_pos j) h.initial _ (rateNat_pos le_rfl hk (by decide) t.A t.U 0)
      _ (ih (Nat.le_of_succ_le hk)) ?_
    have hz : 0 * (n:ℝ)^3 ≤ (contentSum μ : ℝ)^2 := by rw [zero_mul]; exact sq_nonneg _
    apply (moment_succ_le_interval μ h.hlo le_rfl hk (by unfold coeff; positivity)
      h.ht.cap h.ht.square hz).trans
    apply mul_le_mul_of_nonneg_right (add_le_add le_rfl _) (moment_nonneg ..)
    have he := intervalRate_le_rateNat le_rfl hk (by decide : 0 < 1000000) t.A t.U 0
    simp only [coeff, intervalRate, Nat.cast_zero, Nat.cast_ofNat, zero_div, mul_zero] at he ⊢
    exact he

theorem FrontData.extracted (h : FrontData μ t z u) (hl : l ≤ n)
    (hl' : 0 < l) (hmax : l ≤ 220) :
    0 < (extracted t z l).2 ∧ supportMass μ hl ≤ ratio (extracted t z l) := by
  let k := seekPivot z.lo z.lo 1000000 t.A t.U 0 l l (z.lo-l)
  have hl₁ := hmax.trans h.hmin
  obtain ⟨hkl,hk⟩ := seekPivot_bounds z.lo z.lo 1000000 t.A t.U 0 l l (z.lo-l)
  rw [Nat.add_sub_of_le hl₁] at hk
  have hf : 0 < k.descFactorial l := Nat.descFactorial_pos.mpr hkl
  have hm := h.moment hk
  change 0 < 1000000*k.descFactorial l ∧ _
  refine ⟨by positivity, (supportMass_le μ (hk.trans h.hlo) hkl hl').trans ?_⟩
  let v := momentNat z.lo z.lo (initialSize z) 1000000 t.A t.U 0 z.initial k
  have hv : (v:ℝ) - 1000000 ≤ ((v-1000000:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show v ≤ v-1000000+1000000 by omega)
  change (Tableau.moment μ (hk.trans h.hlo) - 1) / (k.descFactorial l:ℝ) ≤
    ((v-1000000:ℕ):ℝ) / ((1000000*k.descFactorial l:ℕ):ℝ)
  rw [Nat.cast_mul, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  change ((1000000:ℕ):ℝ) * Tableau.moment μ (hk.trans h.hlo) ≤ v at hm
  rw [Nat.cast_ofNat] at hm ⊢
  linarith only [hv,hm]

theorem FrontData.support (h : FrontData μ t z u) (hl : l ≤ n)
    (hl' : initialSize z < l) (hmax : l ≤ 220)
    (hm : massTest t z u l = true) :
    supportMass μ hl ≤ energyCap z u l := by
  rw [massTest, ite_eq_left hl'] at hm
  obtain ⟨hd,he⟩ := h.extracted hl (by omega) hmax
  apply he.trans
  rw [ratio, energyCap, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast of_decide_eq_true hm

end LiebAll.Cycles.Mesh
