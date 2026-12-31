/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Arithmetic

/-!
# The first order threshold

The sharp bound restricts the order to 43, 44 or 45. The proof below
checks 45 pairs of integers, with no enumeration over c, s or graphs.
For a fixed pair the cut is just a proposed endpoint. We check the
upper constraint one step above it and the lower constraint one step
below it. Monotonicity then forces c to be the endpoint itself.
-/

namespace MaxInd

private theorem smallForm (m b c : Nat) (hmb : m ≤ b) (hc : c ≤ b) :
    b*c + m*(b-c) = m*b + (b-m)*c := by
  have h₁ := Nat.mul_le_mul_left m hc
  have h₂ := Nat.mul_le_mul_right c hmb
  rw [Nat.mul_sub, Nat.sub_mul]
  omega

private theorem smallBounds (m b c : Nat) (hm : 1 ≤ m) (hb : 2 ≤ b) (hc : c ≤ b)
    (hM : 2*(b*c + m*(b-c)) ≤ b*b) :
    2*m ≤ b ∧ 0 < b*c + m*(b-c) := by
  have hbp : 0 < b := by omega
  have hmb : m ≤ b := by
    by_cases h : b ≤ m
    · have hmul := Nat.mul_le_mul_right (b-c) h
      have hsum : b*c + b*(b-c) = b*b := by
        rw [← Nat.mul_add, show c + (b-c) = b by omega]
      have hpos := Nat.mul_pos hbp hbp
      omega
    · omega
  have hform := smallForm m b c hmb hc
  have hpos := Nat.mul_pos (show 0 < m by omega) hbp
  have hscaled : 2*m*b ≤ b*b := by
    rw [Nat.mul_assoc]
    omega
  exact ⟨Nat.le_of_mul_le_mul_right hscaled hbp, by omega⟩

/-- Increasing the positive argument preserves the coverage condition.
The comparison is made after multiplying through by both arguments. -/
private theorem coverUp (A R m c u : Nat) (hc : 0 < c) (hu : c ≤ u)
    (h : 2*(A + R*c) ≤ m*(c*c)) : 2*(A + R*u) ≤ m*(u*u) := by
  have hs : 2*(A + R*u)*c ≤ m*(u*u)*c := by
    calc
      2*(A + R*u)*c = 2*A*c + (2*R*u)*c := by grind
      _ ≤ 2*A*u + (2*R*u)*c :=
        Nat.add_le_add (Nat.mul_le_mul_left (2*A) hu) (Nat.le_refl _)
      _ = 2*(A + R*c)*u := by grind
      _ ≤ m*(c*c)*u := Nat.mul_le_mul_right u h
      _ = m*(c*u)*c := by grind
      _ ≤ m*(c*u)*u := Nat.mul_le_mul_left (m*(c*u)) hu
      _ = m*(u*u)*c := by grind
  exact Nat.le_of_mul_le_mul_right hs hc

private def endpoint (m b : Nat) : Nat := (b*b - 2*m*b) / (2*(b-m))

private abbrev rowFacts (m b u : Nat) : Prop :=
  b*b < 2*(m*b + (b-m)*(u+1)) ∧
  m*((u-1)*(u-1)) < 2*(m*b + (b-m)*(u-1)) ∧
  (m*(u*u) < 2*(m*b + (b-m)*u) ∨
    (m = 7 ∧ b = 37 ∧ u = 14) ∨
    (m = 8 ∧ b = 37 ∧ u = 13) ∨
    (m = 9 ∧ b = 36 ∧ u = 12))

private def checkRow (m b : Nat) : Bool := decide (rowFacts m b (endpoint m b))

private theorem table45 :
    (List.range 3).all (fun i =>
      (List.range 15).all (fun j => checkRow (j+1) (43+i-(j+1)))) = true := by
  decide

private theorem atEndpoint (m b : Nat) (hm : 1 ≤ m) (hmax : m ≤ 15)
    (hlo : 43 ≤ m+b) (hhi : m+b ≤ 45) : rowFacts m b (endpoint m b) := by
  have hi : m+b-43 ∈ List.range 3 := List.mem_range.mpr (by omega)
  have hj : m-1 ∈ List.range 15 := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp table45 (m+b-43) hi
  have h := List.all_eq_true.mp hrow (m-1) hj
  change checkRow (m-1+1) (43+(m+b-43)-(m-1+1)) = true at h
  rw [show m-1+1 = m by omega, show 43+(m+b-43)-m = b by omega] at h
  unfold checkRow at h
  exact of_decide_eq_true h

private theorem threeCases (m b c : Nat)
    (hm : 1 ≤ m) (hb : 2 ≤ b) (hc : c ≤ b) (hn : m+b ≤ 45)
    (hM : 2*(b*c + m*(b-c)) ≤ b*b) (hC : 2*(b*c + m*(b-c)) ≤ m*(c*c)) :
    (m = 7 ∧ b = 37 ∧ c = 14) ∨
    (m = 8 ∧ b = 37 ∧ c = 13) ∨
    (m = 9 ∧ b = 36 ∧ c = 12) := by
  obtain ⟨hmb, hpos⟩ := smallBounds m b c hm hb hc hM
  have hsharp := sharpNat b m c (b*c + m*(b-c)) 1 hb hm hc hpos
    (Nat.le_refl _) hM (by simpa only [Nat.mul_one] using hC)
  have hcp : 0 < c := by
    by_cases h : c = 0
    · have hzero : m*(c*c) = 0 := by simp [h]
      rw [hzero] at hC
      omega
    · omega
  have hform := smallForm m b c (by omega) hc
  rw [hform] at hM hC
  obtain ⟨hup, hdown, hcases⟩ := atEndpoint m b hm (by omega) (by omega) hn
  have heq : c = endpoint m b := by
    by_cases h : c ≤ endpoint m b
    · by_cases h' : c ≤ endpoint m b - 1
      · have hfalse := coverUp (m*b) (b-m) m c (endpoint m b - 1) hcp h' hC
        omega
      · omega
    · have hmul := Nat.mul_le_mul_left (b-m) (show endpoint m b + 1 ≤ c by omega)
      omega
  rw [← heq] at hcases
  exact hcases.resolve_left (by omega)

/-- At order at most 45 all four integer parameters are forced.
Here s is the maximum degree of the complement on the b vertices. -/
public theorem smallParameters (m b c s : Nat)
    (hm : 1 ≤ m) (hb : 2 ≤ b) (hc : c ≤ b) (hn : m+b ≤ 45)
    (hM : 2*(b*c + m*(b-c)) ≤ b*b) (hS : b*c + m*(b-c) ≤ b*s)
    (hL : 4*s*(c+m) ≤ m*((c+1)*(c+1))) (hC : 2*(b*c + m*(b-c)) ≤ m*(c*c)) :
    m = 9 ∧ b = 36 ∧ c = 12 ∧ s = 18 := by
  rcases threeCases m b c hm hb hc hn hM hC with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hlo : 679 ≤ 37*s := hS
    have hhi : 4*s*21 ≤ 1575 := hL
    omega
  · have hlo : 673 ≤ 37*s := hS
    have hhi : 4*s*21 ≤ 1568 := hL
    omega
  · have hlo : 648 ≤ 36*s := hS
    have hhi : 4*s*21 ≤ 1521 := hL
    exact ⟨rfl, rfl, rfl, by omega⟩

/-- The integer constraints alone imply the lower bound without a size cap. -/
public theorem smallLower (m b c s : Nat)
    (hm : 1 ≤ m) (hb : 2 ≤ b) (hc : c ≤ b)
    (hM : 2*(b*c + m*(b-c)) ≤ b*b) (hS : b*c + m*(b-c) ≤ b*s)
    (hL : 4*s*(c+m) ≤ m*((c+1)*(c+1))) (hC : 2*(b*c + m*(b-c)) ≤ m*(c*c)) :
    45 ≤ m+b := by
  by_cases hn : m+b ≤ 45
  · obtain ⟨h₁, h₂, _, _⟩ := smallParameters m b c s hm hb hc hn hM hS hL hC
    omega
  · omega

end MaxInd
