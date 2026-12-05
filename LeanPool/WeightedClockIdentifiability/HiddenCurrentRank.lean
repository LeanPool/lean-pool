/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CycleAffinity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! An injection-rank proof simplification: on a connected hidden graph with
a driven cycle, the hidden detailed-current equations alone are injective.
No Perron-kernel theorem or extra (I-G) equations are needed for this step.
This is a linear-algebra extension, not an observation-count/novelty claim. -/

@[expose] public section

namespace CXS6106n.HiddenCurrentRank
noncomputable section
variable {V ι : Type*} [Fintype ι]

/-- An occupation vector balances the rates in both directions on every graph edge. -/
def Balanced (G : SimpleGraph V) (k : V → V → ℝ) (x : V → ℝ) : Prop :=
  ∀ i j, G.Adj i j → k i j * x i = k j i * x j

theorem nonzero_along_walk (G : SimpleGraph V) (k : V → V → ℝ)
    (hk : ∀ i j, G.Adj i j → 0 < k i j) (x : V → ℝ) (hb : Balanced G k x)
    {i j : V} (w : G.Walk i j) (hi : x i ≠ 0) : x j ≠ 0 := by
  induction w with
  | nil => exact hi
  | @cons a b c hab w ih =>
    apply ih
    intro hz
    have hh := hb a b hab
    rw [hz,mul_zero] at hh
    exact hi ((mul_eq_zero.mp hh).resolve_left (ne_of_gt (hk a b hab)))

theorem balanced_kernel_zero (G : SimpleGraph V) (k : V → V → ℝ)
    (hconn : ∀ i j, G.Reachable i j)
    (hk : ∀ i j, G.Adj i j → 0 < k i j)
    (v : ι → V) (σ : Equiv.Perm ι)
    (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (hdrive : (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) ≠ 1)
    (x : V → ℝ) (hb : Balanced G k x) : x = 0 := by
  ext j
  by_contra hj
  have hn : ∀ w, x w ≠ 0 := by
    intro w
    obtain ⟨p⟩ := hconn j w
    exact nonzero_along_walk G k hk x hb p hj
  have hratio : ∀ i, k (v i) (v (σ i)) / k (v (σ i)) (v i) = x (v (σ i)) / x (v i) := by
    intro i
    apply (div_eq_div_iff (ne_of_gt (hk _ _ (hcycle i).symm)) (hn _)).mpr
    simpa [mul_comm] using hb _ _ (hcycle i)
  apply hdrive
  simp_rw [hratio]
  exact CycleAffinity.clock_product v σ x (fun i => hn (v i))

/-- The signed edge current induced by an occupation vector, zero off the graph. -/
def currentMap (G : SimpleGraph V) (k : V → V → ℝ) (x : V → ℝ) : V → V → ℝ :=
  by
    classical
    exact fun i j => if G.Adj i j then k i j * x i - k j i * x j else 0

theorem hidden_current_injective (G : SimpleGraph V) (k : V → V → ℝ)
    (hconn : ∀ i j, G.Reachable i j)
    (hk : ∀ i j, G.Adj i j → 0 < k i j)
    (v : ι → V) (σ : Equiv.Perm ι) (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (hdrive : (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) ≠ 1) :
    Function.Injective (currentMap G k) := by
  intro x y hxy
  have hb : Balanced G k (x-y) := by
    intro i j hij
    have h := congrFun (congrFun hxy i) j
    simp only [currentMap, ite_eq_left hij] at h
    change k i j * (x i-y i) = k j i * (x j-y j)
    nlinarith [h]
  have hz := balanced_kernel_zero G k hconn hk v σ hcycle hdrive (x-y) hb
  exact sub_eq_zero.mp hz

/-- Composition with the actual killed inverse preserves injection uniqueness. -/
theorem hidden_current_inverse_injective [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : V → V → ℝ)
    (hconn : ∀ i j, G.Reachable i j)
    (hk : ∀ i j, G.Adj i j → 0 < k i j)
    (v : ι → V) (σ : Equiv.Perm ι) (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (hdrive : (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) ≠ 1)
    (S : Matrix V V ℝ) (hS : IsUnit S) :
    Function.Injective (fun u => currentMap G k (S⁻¹.mulVec u)) := by
  intro u u' huu'
  have hx := hidden_current_injective G k hconn hk v σ hcycle hdrive huu'
  have h := congrArg (Matrix.mulVec S) hx
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (S.isUnit_iff_isUnit_det.mp hS), Matrix.one_mulVec,
    Matrix.one_mulVec] at h
  exact h

end
end CXS6106n.HiddenCurrentRank
