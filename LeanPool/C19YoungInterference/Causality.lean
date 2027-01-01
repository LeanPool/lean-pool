/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Amplitude

/-! # Exact finite propagation for the full centered C19 history -/

@[expose] public section

namespace YoungInterference.Causality

noncomputable section
open Native Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics

/-- Coordinatewise distance at most the given number of cube hops. -/
def within (x y : CubicSite) (r : ℕ) : Prop :=
  ∀ j, |y j - x j| ≤ (r : ℤ)

/-- Equality of both native fields at a specified site. -/
def sameSite (x : CubicSite) (u v : Field) : Prop :=
  u.psi x = v.psi x ∧ u.chi x = v.chi x

/-- Equality of both native fields throughout a cube of the given radius. -/
def sameBox (x : CubicSite) (r : ℕ) (u v : Field) : Prop :=
  ∀ y, within x y r → sameSite y u v

theorem center_within (x : CubicSite) (r : ℕ) : within x x r := by
  intro j
  simp

theorem within_mono {x y : CubicSite} {p q : ℕ} (hpq : p ≤ q) (h : within x y p) :
    within x y q := fun j => (h j).trans (by exact_mod_cast hpq)

theorem within_neighbor (x y : CubicSite) (n : ℕ) (v : C19Neighbor)
    (hy : within (infiniteGeometry.neighbor x v) y n) : within x y (n + 1) := by
  intro j
  have hb : |c19Coord j v| ≤ 1 := by fin_cases j <;> fin_cases v <;> decide
  have he : y j - x j = (y j - (infiniteGeometry.neighbor x v) j) + c19Coord j v := by
    change _ = (y j - (x j + c19Coord j v)) + c19Coord j v
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by exact_mod_cast add_le_add (hy j) hb)

private theorem matching_laplacian (x : CubicSite) (f g : CubicSite → C3)
    (h₀ : f x = g x) (hn : ∀ v, f (infiniteGeometry.neighbor x v) =
      g (infiniteGeometry.neighbor x v)) :
    lap f x = lap g x := by
  funext j
  simp [lap, scalarC19Laplacian, h₀, hn]

theorem next_local (h : ℝ) (x : CubicSite) (p p' q q' : Field)
    (hp : sameSite x p p') (hq : sameSite x q q')
    (hn : ∀ v, sameSite (infiniteGeometry.neighbor x v) q q') :
    sameSite x (next h p q) (next h p' q') := by
  have hW (y : CubicSite) (he : sameSite y q q') : W q y = W q' y := by
    rw [show W q y = wedge (q.chi y) (q.psi y) from rfl, he.1, he.2]
  have harea : areaLap q x = areaLap q' x :=
    matching_laplacian x (W q) (W q') (hW x hq) (fun v => hW _ (hn v))
  have hchi : lap q.chi x = lap q'.chi x :=
    matching_laplacian x q.chi q'.chi hq.2 (fun v => (hn v).2)
  constructor
  · simp only [next, gradP, hp.1, hq.1, hq.2, harea]
  · simp only [next, gradC, hp.2, hq.1, hq.2, harea, hchi]

/-- The full action history at one site depends only on its finite past box.
Any periodic extensions agreeing inside that box yield the same local event. -/
theorem causal_box (h : ℝ) (p p' q q' : Field) (n : ℕ) (x : CubicSite)
    (hp : sameBox x n p p') (hq : sameBox x n q q') :
    sameSite x (evolve h p q n) (evolve h p' q' n) := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact hp x (center_within x 0)
  | one => exact hq x (center_within x 1)
  | more n ih₀ ih₁ =>
    rw [evolve, evolve]
    apply next_local
    · exact ih₀ x (fun y hy => hp y (within_mono (by omega) hy))
        (fun y hy => hq y (within_mono (by omega) hy))
    · exact ih₁ x (fun y hy => hp y (within_mono (by omega) hy))
        (fun y hy => hq y (within_mono (by omega) hy))
    · intro v
      exact ih₁ _ (fun y hy => hp y (within_neighbor x y (n + 1) v hy))
        (fun y hy => hq y (within_neighbor x y (n + 1) v hy))

theorem periodic_history_agrees {N M : ℕ} (h : ℝ) (p q : Layer N) (p' q' : Layer M)
    (n : ℕ) (x : CubicSite)
    (hp : ∀ y, within x y n → p (wrap y) = p' (wrap y))
    (hq : ∀ y, within x y n → q (wrap y) = q' (wrap y)) :
    layers h p q n (wrap x) = layers h p' q' n (wrap x) := by
  have hbox {a : Layer N} {b : Layer M}
      (hh : ∀ y, within x y n → a (wrap y) = b (wrap y)) :
      sameBox x n (lift a) (lift b) := by
    intro y hy
    exact ⟨rfl, by simp only [lift, hh y hy]⟩
  obtain ⟨_, he⟩ := causal_box h (lift p) (lift p') (lift q) (lift q') n x (hbox hp) (hbox hq)
  rw [history_lift, history_lift] at he
  funext j
  have hj : (layers h p q n (wrap x) j : ℂ) = (layers h p' q' n (wrap x) j : ℂ) := congrFun he j
  exact_mod_cast hj

end
end YoungInterference.Causality
