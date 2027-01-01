/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnMain

public section

/-!
# Uniform zero density of visits near every fixed rational grid

For any integer k ≥ 0 the occurrences of k in A096535 have upper Banach
density zero, whether the set of occurrences is finite or infinite.
-/
namespace ReturnWindow
open CarryBridge

theorem powerAbove (M : Int) : ∃ g : Nat, M < (2:Int)^g := by
  have grow : ∀ n : Nat, (n:Int) < (2:Int)^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Int.pow_succ]
      omega
  exact ⟨M.toNat, by have h := grow M.toNat; omega⟩

private theorem sparseStep {a c X r x : Nat}
    (large : 2*r*(a) + 2*r*c < X)
    (h : x ≤ a+c*((X+2*r*c)/(2*r*c+1))) : r*x < X := by
  let w := 2*r*c
  let N := (X+w)/(w+1)
  have lower : w*N ≤ X+w := by
    have aux := Nat.div_mul_le_self (X+w) (w+1)
    change N*(w+1) ≤ X+w at aux
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N w] at aux
    exact Nat.le_trans (Nat.le_add_right _ _) aux
  have up := Nat.mul_le_mul_left (2*r) h
  rw [Nat.mul_add, ← Nat.mul_assoc (2*r) c, Nat.mul_assoc 2 r x] at up
  change 2*(r*x) ≤ 2*r*(a) + w*N at up
  change 2*r*(a)+w < X at large
  omega

/-- A single threshold for all translated intervals. -/
theorem gridUniformZeroDensity (q K : Int) (qp : 0 < q) (kn : 0 ≤ K)
    (r : Nat) :
    ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → ∀ s : Int, 0 ≤ s →
      ∀ xs : List Int, HitList s (s+(X:Int)-1) q K xs → r * xs.length < X := by
  obtain ⟨g,big⟩ := powerAbove (2*q*(2*K+9))
  let c := cap q g
  let w := 2*r*c
  let a := cutoff w q K
  refine ⟨2*r*(a) + w + 1, ?_⟩
  intro X large s start xs hits
  exact sparseStep (a:=a) (c:=c) large (uniformCount qp kn big start hits w)

theorem fixedUniformZeroDensity (k : Nat) (r : Nat) :
    ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → ∀ s : Int, 0 ≤ s →
      ∀ xs : List Int, xs.Pairwise (· < ·) →
        (∀ i ∈ xs, s ≤ i ∧ i < s+(X:Int) ∧ seq i = (k:Int)) →
        r * xs.length < X := by
  obtain ⟨X₀,bd⟩ := gridUniformZeroDensity 1 k (by decide) (by omega) r
  refine ⟨X₀, ?_⟩
  intro X large s start xs sorted hits
  apply bd X large s start xs
  refine ⟨sorted, ?_⟩
  intro i hi
  obtain ⟨l,u,e⟩ := hits i hi
  refine ⟨l,by omega,0,by decide,by decide,?_⟩
  rw [Int.mul_zero,e]
  omega

end ReturnWindow
