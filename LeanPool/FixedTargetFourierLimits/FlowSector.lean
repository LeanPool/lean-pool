/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.FlowCycles
public import LeanPool.FixedTargetFourierLimits.CycleEnergy

/-! Flow Sector for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace C153.FlowSector
open C153.FlowCycles
open Fin.NatCast
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cycle_sum (c : SimpleCycle α) (g : α → α → ℂ) :
    (∑ i, ∑ j, (c.flow i j : ℂ) * g i j) =
      ∑ k : Fin c.length, g (c.vertex (finRotate c.length k)) (c.vertex k) := by
  simp_rw [c.flow_eq_sum,Complex.ofReal_sum,Finset.sum_mul]
  simp only [apply_ite,Complex.ofReal_one,Complex.ofReal_zero]
  calc
    _ = ∑ i, ∑ k : Fin c.length, ∑ j,
        (if c.vertex (finRotate c.length k) = i ∧ c.vertex k = j
          then (1 : ℂ) else 0) * g i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k : Fin c.length, ∑ i, ∑ j,
        (if c.vertex (finRotate c.length k) = i ∧ c.vertex k = j
          then (1 : ℂ) else 0) * g i j := by rw [Finset.sum_comm]
    _ = _ := by simp [ite_and,eq_comm]

/-- The quadratic form of the directed-flow generator evaluated at the complex vector `f`. -/
def quadratic (F : α → α → ℝ) (f : α → ℂ) : ℂ :=
  ∑ i, ∑ j, (F i j : ℂ) * (conj (f j) * (f i - f j))

/-- The cycle vertex at index `n`, read modulo the cycle length. -/
def cycleAt (c : SimpleCycle α) (n : ℕ) : α :=
  c.vertex ⟨n % c.length,Nat.mod_lt _ c.length_pos⟩

omit [Fintype α] [DecidableEq α] in
theorem cycleAt_fin (c : SimpleCycle α) (k : Fin c.length) :
    cycleAt c k.val = c.vertex k := by
  simp only [cycleAt,Nat.mod_eq_of_lt k.isLt]

omit [Fintype α] [DecidableEq α] in
theorem cycleAt_next (c : SimpleCycle α) (k : Fin c.length) :
    cycleAt c (k.val+1) = c.vertex (finRotate c.length k) := by
  have : NeZero c.length := ⟨Nat.ne_of_gt c.length_pos⟩
  unfold cycleAt
  apply congrArg c.vertex
  change ((k.val + 1 : ℕ) : Fin c.length) = finRotate c.length k
  simp only [finRotate_apply,Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]

omit [Fintype α] [DecidableEq α] in
theorem cycleAt_closed (c : SimpleCycle α) : cycleAt c c.length = cycleAt c 0 := by
  simp only [cycleAt,Nat.mod_self,Nat.zero_mod]

theorem quadratic_cycle (c : SimpleCycle α) (f : α → ℂ) :
    quadratic c.flow f = C153.CycleEnergy.form c.length (fun n => f (cycleAt c n)) := by
  rw [quadratic,cycle_sum]
  unfold C153.CycleEnergy.form
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [cycleAt_fin,cycleAt_next]

theorem cycle_sector (c : SimpleCycle α) (f : α → ℂ) :
    |(quadratic c.flow f).im| ≤ (Fintype.card α : ℝ) * (-(quadratic c.flow f).re) := by
  rw [quadratic_cycle]
  exact C153.CycleEnergy.abs_im_le_states_neg_re _ _ _
    (congrArg f (cycleAt_closed c)) c.length_le_card

omit [DecidableEq α] in
theorem quadratic_add (F G : α → α → ℝ) (f : α → ℂ) :
    quadratic (fun i j => F i j + G i j) f = quadratic F f + quadratic G f := by
  simp only [quadratic,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]

omit [DecidableEq α] in
theorem quadratic_smul (w : ℝ) (F : α → α → ℝ) (f : α → ℂ) :
    quadratic (fun i j => w * F i j) f = (w : ℂ) * quadratic F f := by
  simp only [quadratic,Complex.ofReal_mul,mul_assoc,Finset.mul_sum]

/-- The sector inequality bounding the absolute imaginary part by `N` times the negated real
part. -/
def Sector (N : ℝ) (z : ℂ) : Prop := |z.im| ≤ N * (-z.re)

theorem sector_add {N : ℝ} {a b : ℂ} (ha : Sector N a) (hb : Sector N b) :
    Sector N (a+b) := by
  unfold Sector at *
  simp only [Complex.add_im,Complex.add_re]
  calc
    |a.im+b.im| ≤ |a.im|+|b.im| := abs_add_le _ _
    _ ≤ N * (-a.re)+N * (-b.re) := add_le_add ha hb
    _ = N * (-(a.re+b.re)) := by ring

theorem sector_smul {N w : ℝ} {a : ℂ} (hw : 0 ≤ w) (ha : Sector N a) :
    Sector N ((w : ℂ)*a) := by
  unfold Sector at *
  have h := mul_le_mul_of_nonneg_left ha hw
  simpa only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,add_zero,sub_zero,abs_mul,abs_of_nonneg hw,mul_neg,mul_assoc,
    mul_left_comm w N] using h

theorem positive_cycle_sum_sector (cs : List (ℝ × SimpleCycle α))
    (hpos : ∀ p ∈ cs, 0 ≤ p.1) (f : α → ℂ) :
    Sector (Fintype.card α : ℝ)
      (quadratic (fun i j => (cs.map fun p => p.1*p.2.flow i j).sum) f) := by
  induction cs with
  | nil => simp [quadratic,Sector]
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [quadratic_add,quadratic_smul]
    apply sector_add
    · exact sector_smul (hpos p (List.mem_cons_self)) (cycle_sector p.2 f)
    · exact ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))

omit [DecidableEq α] in
/-- The finite balanced-flow sector inequality, with the loop-erasing premise
explicit. It depends only on the state count, not on any edge magnitudes. -/
theorem balanced_flow_sector (F : α → α → ℝ)
    (hF : ∀ i j, 0 ≤ F i j) (hbal : Balanced F) (hdiag : ∀ i, F i i = 0)
    (f : α → ℂ) :
    |(quadratic F f).im| ≤ (Fintype.card α : ℝ) * (-(quadratic F f).re) := by
  classical
  obtain ⟨cs,hpos,heq,_⟩ := balanced_decomposition_no_loops F hF hbal hdiag
  have h := positive_cycle_sum_sector cs (fun p hp => (hpos p hp).le) f
  have hmat : (fun i j => (cs.map fun p => p.1*p.2.flow i j).sum) = F := by
    funext i j
    exact (heq i j).symm
  rw [hmat] at h
  exact h

end C153.FlowSector
