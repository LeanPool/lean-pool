/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Good
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Effective construction and charged work

Álvarez, Becher and Carton (2019), Theorem 2 and Proposition 23.
The charged-work estimate is independent of the probabilistic and
recursion-theoretic obligations. Theorem 2 uses the exact streams
specified by the executable recursion.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators

/-- The recursion-theoretic obligation concerns the exact digit
functions, not a different computable construction. -/
def ComputedDigitsStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 0 < a, 2 ≤ a →
    Computable (fun i : ℕ => (constructedLeft a ha i).val) ∧
    Computable (fun i : ℕ => (constructedRight a ha i).val)

/-- The rational schedule has increasing horizons, bounded successive
ratio, increasing test complexity and vanishing error. -/
theorem rationalScheduleNormal_of_lemmas
    (hhorizon : goodHorizonNormalStatement) (hgreedy : greedyConstructionStatement)
    (a : ℕ) (ha : 0 < a) (h : 2 ≤ a) :
    IsNormal (constructedLeft a ha) ∧ IsNormal (constructedRight a ha) ∧
      FSIndependent (constructedLeft a ha) (constructedRight a ha) := by
  let H : ℕ → ℕ := fun j => a^(96+j+1)
  let l : ℕ → ℕ := fun j => (96+j+1)/4
  let ε : ℕ → ℝ := fun j => (((a : ℝ)^(l j))⁻¹)
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hH : StrictMono H := by
    intro i j hij
    change a^(96+i+1) < a^(96+j+1)
    exact Nat.pow_lt_pow_of_lt (by omega : 1 < a)
      (show 96+i+1 < 96+j+1 by omega)
  have hdiv : ∃ C : ℝ, 0 < C ∧ ∀ j, (H (j+1) : ℝ) ≤ C*(H j : ℝ) := by
    refine ⟨(a : ℝ),by linarith,?_⟩
    intro j
    change ((a^(96+(j+1)+1) : ℕ) : ℝ) ≤ (a : ℝ)*((a^(96+j+1) : ℕ) : ℝ)
    have he : 96+(j+1)+1 = (96+j+1)+1 := by omega
    rw [he,Nat.pow_succ,Nat.cast_mul]
    exact le_of_eq (mul_comm _ _)
  have ht : Tendsto H atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    change N ≤ a^(96+j+1)
    have hp : j < a^j := Nat.lt_pow_self (by omega : 1 < a)
    exact hj.trans (hp.le.trans (Nat.pow_le_pow_of_le (by omega) (by omega)))
  have hl : Tendsto l atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop (4*N)] with j hj
    change N ≤ (96+j+1)/4
    omega
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt haR).comp hl)
  have hall := (hgreedy a ha h).2.2.2
  have hgood (j : ℕ) : (constructedLeft a ha,constructedRight a ha) ∈
      goodSet a (ε j) (H j) (l j) (H j) := by
    have hg := hall (j+1)
    have hg' : rationalGood a ha (96+j+1)
        (constructedLeft a ha) (constructedRight a ha) = true := by
      unfold allRationalGood at hg
      exact List.all_eq_true.mp hg j (List.mem_range.mpr (Nat.lt_succ_self j))
    exact (rationalGoodSpecStatement_holds a ha h (96+j+1) _ _).mp hg'
  exact (hhorizon a h H H l ε hH hdiv ht hl hε
    (constructedLeft a ha) (constructedRight a ha) hgood).2

/-- Theorem 2 with the remaining effective, analytic and greedy
obligations explicitly named. -/
theorem theoremTwo_of_lemmas
    (hcomp : ComputedDigitsStatement) (hhorizon : goodHorizonNormalStatement)
    (hgreedy : greedyConstructionStatement) : theoremTwoStatement := by
  intro a ha h
  obtain ⟨hl,hr⟩ := hcomp a ha h
  exact ⟨hl,hr,rationalScheduleNormal_of_lemmas hhorizon hgreedy a ha h⟩

private theorem stage_upper (a k j H : ℕ) (ha : 2 ≤ a)
    (hH : horizon a (j + 1) ≤ H) :
    (stagePairVisits a j+1)*(horizon a (j+1)+1)^k ≤
      a^((k+2)*H+2) := by
  let G := horizon a (j+1)
  have ha' : 1 < a := by omega
  have haadd : a+2 ≤ a^2 := by
    have hm := Nat.mul_le_mul_right a ha
    rw [pow_two]
    omega
  have hp : 1 ≤ a^(2*G) := Nat.one_le_pow _ _ (by omega)
  have hvisit : stagePairVisits a j+1 ≤ a^(2*G+2) := by
    change (a+1)*a^(2*G)+1 ≤ _
    calc
      _ ≤ (a+2)*a^(2*G) := by
        nlinarith [hp]
      _ ≤ a^2*a^(2*G) := Nat.mul_le_mul_right _ haadd
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hvisitH : stagePairVisits a j+1 ≤ a^(2*H+2) :=
    hvisit.trans (Nat.pow_le_pow_of_le ha' (by
      change G ≤ H at hH
      omega))
  have hcharge : (G+1)^k ≤ a^(H*k) := by
    have hg : G+1 ≤ a^H := by
      have hn : H < a^H := Nat.lt_pow_self ha'
      change G ≤ H at hH
      omega
    rw [pow_mul]
    exact Nat.pow_le_pow_left hg _
  change (stagePairVisits a j+1)*(G+1)^k ≤ _
  calc
    _ ≤ a^(2*H+2)*a^(H*k) := Nat.mul_le_mul hvisitH hcharge
    _ = _ := by rw [← pow_add]; congr 1; ring

private theorem stage_lower (a k n : ℕ) (ha : 2 ≤ a) (hn : 1 ≤ n) :
    a^(a^n) ≤ (stagePairVisits a (n-1)+1)*(horizon a ((n-1)+1)+1)^k := by
  have ha' : 1 < a := by omega
  have he : n-1+1 = n := by omega
  let H := horizon a n
  have hle : a^n ≤ H :=
    Nat.pow_le_pow_of_le ha' (by omega : n ≤ 96+n)
  have hp : 1 ≤ (H+1)^k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hvis : stagePairVisits a (n-1) = (a+1)*a^(2*H) := by
    unfold stagePairVisits
    rw [he]
  rw [hvis,he]
  change a^(a^n) ≤ ((a+1)*a^(2*H)+1)*(H+1)^k
  calc
    a^(a^n) ≤ a^(2*H) := Nat.pow_le_pow_of_le ha' (by omega)
    _ ≤ (a+1)*a^(2*H) := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right (a^(2*H)) (show 1 ≤ a+1 by omega)
    _ ≤ (a+1)*a^(2*H)+1 := Nat.le_add_right _ _
    _ ≤ ((a+1)*a^(2*H)+1)*(H+1)^k := by
      simpa only [mul_one] using Nat.mul_le_mul_left ((a+1)*a^(2*H)+1) hp

/-- Proposition 23 in the frozen charged-work model. The constant
depends on the alphabet and charge degree, not on the emitted length. -/
theorem propositionTwentyThreeStatement_holds : propositionTwentyThreeStatement := by
  intro a ha k
  let C := (k+5)*a^96
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn
  let H := horizon a n
  have ha' : 1 < a := by omega
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have heH : H = a^96*a^n := by simp only [H,horizon,pow_add]
  constructor
  · have hm : n-1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    exact (stage_lower a k n ha hn).trans
      (Finset.single_le_sum (f := fun j =>
        (stagePairVisits a j+1)*(horizon a (j+1)+1)^k)
        (fun j _ => Nat.zero_le _) hm)
  · have hstage (j : ℕ) (hj : j ∈ Finset.range n) :
        (stagePairVisits a j+1)*(horizon a (j+1)+1)^k ≤
          a^((k+2)*H+2) := by
      apply stage_upper a k j H ha
      change a^(96+(j+1)) ≤ a^(96+n)
      exact Nat.pow_le_pow_of_le ha' (by have hh := Finset.mem_range.mp hj; omega)
    have hnH : n ≤ H :=
      (Nat.lt_pow_self (n := n) ha').le.trans
        (Nat.pow_le_pow_of_le ha' (by omega : n ≤ 96+n))
    have hnexp : n ≤ a^H := hnH.trans (Nat.lt_pow_self (n := H) ha').le
    have hexp : H+((k+2)*H+2) ≤ C*a^n := by
      have hc : C*a^n = (k+5)*H := by
        dsimp [C]
        rw [heH]
        ring
      rw [hc]
      have hmul : (k+5)*H = (k+3)*H+2*H := by ring
      have hsum : H+((k+2)*H+2) = (k+3)*H+2 := by ring
      rw [hmul,hsum]
      omega
    calc
      exhaustiveChargedWork a k n ≤
          ∑ _j ∈ Finset.range n, a^((k+2)*H+2) := Finset.sum_le_sum hstage
      _ = n*a^((k+2)*H+2) := by simp
      _ ≤ a^H*a^((k+2)*H+2) := Nat.mul_le_mul_right _ hnexp
      _ = a^(H+((k+2)*H+2)) := (pow_add _ _ _).symm
      _ ≤ a^(C*a^n) := Nat.pow_le_pow_of_le ha' hexp

end Agafonov.Becher.A3
