/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Adapted.Metric
public import LeanPool.OrdinaryChowla.LocalLift.Native
public import LeanPool.OrdinaryChowla.Law.Band
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Starting a lift step in a basis adapted to the filtration

Changing the basis leaves the lattice and polynomial trajectories
unchanged. We estimate the new matrix of the projection in the source
coordinates and enlarge the allowed Lipschitz constant and test budget
once. The target model and the child list stay exactly the same.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3
open Real (exp exp_pos exp_le_exp exp_add one_le_exp_iff add_one_le_exp)
open scoped TensorProduct

namespace Chowla.Minimax
open LocalLift Law
variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {d e s k Q : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

private theorem adapted_height (A : Data D B π k p) (hp : 2 ≤ p)
    (R : Adapted.Control D p d) (i : Fin e) (j : Fin d) :
    rationalLogHeight (B.basis.repr (π (R.model.basis j)) i) ≤ (p + 3) ^ 14 := by
  have h : p ≤ p + 1 := by linarith
  have hb := linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap
    (by linarith : 0 ≤ p + 1) (by rw [Fintype.card_fin]; exact A.source.1.trans h)
    (fun j i => (A.height i j).trans h) (R.model.basis j) (R.forward_height j) i
  rw [show p + 1 + 2 = p + 3 by ring] at hb
  exact hb.trans (pow_le_pow_right₀ (by linarith) (by decide))

private theorem budget_cost (hp : 2 ≤ p) (hq : (Q : ℝ) ≤ exp p) :
    ((Q * (⌈exp ((p + 3) ^ 11)⌉₊ + 1) : ℕ) : ℝ) ≤ exp ((p + 3) ^ 14) := by
  have h : 1 ≤ p + 3 := by linarith
  have h₀ : 0 ≤ (p + 3) ^ 11 := by positivity
  have h₁ : 1 ≤ exp ((p + 3) ^ 11 + 1) := one_le_exp_iff.mpr (by linarith)
  have h₂ : (⌈exp ((p + 3) ^ 11)⌉₊:ℝ) + 1 ≤ exp ((p + 3) ^ 11 + 2) := by
    rw [show (p + 3) ^ 11 + 2 = (p + 3) ^ 11 + 1 + 1 by ring, exp_add _ 1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (2 : ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) (exp_pos _).le)
    linarith only [h₁, ceil_exp_le_exp_add_one h₀]
  push_cast
  refine (mul_le_mul hq h₂ (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add]
  have hz : p + 3 ≤ (p + 3) ^ 11 := le_self_pow₀ h (by decide)
  apply exp_le_exp.mpr
  calc
    _ ≤ 2 * (p + 3) ^ 11 := by linarith
    _ ≤ (p + 3) * (p + 3) ^ 11 := mul_le_mul_of_nonneg_right (by linarith) h₀
    _ = (p + 3) ^ 12 := by ring
    _ ≤ _ := pow_le_pow_right₀ h (by decide)

private theorem step_dist {G : Type*} {J : Type*} {X : Type*} [Group G] [Group J] (Z : Orbit G J X)
    (d' : X → X → ℝ) (nn : ∀ x y, 0 ≤ d' x y)
    (K : ℕ) (hd : ∀ x y, Z.d x y ≤ K * d' x y)
    (l : Transport.Action G) (g : G) (P N Q : ℕ) :
    let Z' : Orbit G J X := {Z with d := d', nonneg := nn}
    ∀ gap loss m A₁,
      (Z'.problem l g N (Q * (K + 1))).Step (primes P) N gap loss m A₁ →
      (Z.problem l g N Q).Step (primes P) N gap loss m A₁ := by
  intro Z'
  rintro gap loss m A₁ ⟨E, hE, S, hS, hA, htr⟩
  refine ⟨E, hE, S, hS, hA, ?_⟩
  intro q b hb F hF u hu
  have hd' : Distortion N 1 K Z.d d' (fun _ x => x) := by
    intro n _ j _ _ x y
    exact (hd x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg _)) (Nat.cast_nonneg _))
  have hK : Q ≤ Q * (K + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  have hF' : LocalSieve.Allowed N (Q * (K + 1)) d' F :=
    pullback (d:=Z.d) hF (fun _ x => x) Nat.one_pos nn hd'
      ((Nat.mul_one _).trans_le hK) le_rfl
  exact htr q b hb F hF' u hu

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem rebase (A : Data D B π k p) (hp : 2 ≤ p) {g} (hg : g ∈ A.orbit.π.range)
    (hQ : 1 ≤ Q) (hq : (Q : ℝ) ≤ exp p) (P H : ℕ) :
    ∃ D' : RationalFilteredNilmanifold L s d, ∃ w : Fin d → ℕ,
      (∀ j, D'.filtration.layer j = Submodule.span ℚ (D'.basis '' {i | j ≤ w i})) ∧
      ∃ A' : Data D' B π k ((p + 3) ^ 14), ∃ Q' : ℕ, 1 ≤ Q' ∧
        (Q' : ℝ) ≤ exp ((p + 3) ^ 14) ∧ g ∈ A'.orbit.π.range ∧
        ∀ gap loss m A₁,
          (A'.orbit.problem (Transport.progression B.filtration.realification)
            g (P * H) Q').Step (primes P) (P * H) gap loss m A₁ →
          (A.orbit.problem (Transport.progression B.filtration.realification)
            g (P * H) Q).Step (primes P) (P * H) gap loss m A₁ := by
  obtain ⟨R⟩ := Adapted.exists_control D (by linarith) A.source
  have h : 1 ≤ p + 3 := by linarith
  have h₀ : p ≤ (p + 3) ^ 14 := (by linarith : p ≤ p + 3).trans (le_self_pow₀ h (by decide))
  let A' : Data R.model B π k ((p + 3) ^ 14) :=
    ⟨R.geometry.mono _ (pow_le_pow_right₀ h (by decide)), A.target.mono _ h₀,
      adapted_height A hp R, A.layers, A.kernel⟩
  let K := ⌈exp ((p + 3) ^ 11)⌉₊
  have hK : Q ≤ Q * (K + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  refine ⟨R.model, R.weight, R.model_layers, A', Q * (K + 1), hQ.trans hK,
    budget_cost hp hq, hg, ?_⟩
  have hd (x y : D.Space) : A.orbit.d x y ≤ K * A'.orbit.d x y :=
    (R.original_dist_le x y).trans (mul_le_mul_of_nonneg_right
      (Nat.le_ceil _) (A'.orbit.nonneg x y))
  exact step_dist A.orbit A'.orbit.d A'.orbit.nonneg K hd
    (Transport.progression B.filtration.realification) g P (P * H) Q

end Chowla.Minimax
