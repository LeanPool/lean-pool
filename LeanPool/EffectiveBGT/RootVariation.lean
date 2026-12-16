/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootScore

/-! Pair each active step with a change of the testing vector in the
opposite direction. The two first variations of the vector cancel. -/

@[expose] public noncomputable section
namespace BGT.Root.System
open Matrix Walks Spectral Equiv Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℝ} {a b τ : ℝ}
  (M : System v a b τ) (g : Perm ι) (z : ι → ℝ)

/-- A real test function of a permutation and a vector. -/
abbrev Test (ι : Type) := Perm ι → (ι → ℝ) → ℝ

/-- The displacement of a step transported by the current permutation. -/
def step (s : Perm ι) := shift g *ᵥ jump M.f s

theorem step_len (s : Perm ι) : len (M.step g s) = len (jump M.f s) := moved_len _ _

theorem shift_step (s : Perm ι) :
    shift (g * s) *ᵥ M.f = shift g *ᵥ M.f + M.step g s := by
  rw [shift_comp, step, jump, mulVec_sub]
  abel

theorem force_step (w : ι → ℝ) :
    a ^ 2 * M.R.avg (fun s => w ⬝ᵥ M.step g s) + b ^ 2 * M.S.avg (fun s => w ⬝ᵥ M.step g s) =
      (w ⬝ᵥ shift g *ᵥ (M.f - v)) / 2 := by
  rw [M.force_vec, mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_smul,
    dotProduct_add, dotProduct_smul, dotProduct_smul, ← Law.mean_mulVec, ← Law.mean_mulVec,
    Law.dot_mean, Law.dot_mean]
  simp only [step, smul_eq_mul]
  ring

/-- The finite variation operator for both the active and base moves. -/
def lap (F : Test ι) :=
  a ^ 2 * M.R.avg (fun s => (F (g * s) (z + M.step g s) - F g z) +
    (F g (z - M.step g s) - F g z)) +
  b ^ 2 * M.S.avg (fun t => F (g * t) z - F g z)

theorem lap_le {F G : Test ι}
    (act : ∀ s ∈ M.R.dom, (F (g * s) (z + M.step g s) - F g z) + (F g (z - M.step g s) - F g z) ≤
      (G (g * s) (z + M.step g s) - G g z) + (G g (z - M.step g s) - G g z))
    (base : ∀ t ∈ M.S.dom, F (g * t) z - F g z ≤ G (g * t) z - G g z) :
    M.lap g z F ≤ M.lap g z G :=
  add_le_add (mul_le_mul_of_nonneg_left (M.R.mono act) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (M.S.mono base) (sq_nonneg _))

theorem lap_sub (F G : Test ι) :
    M.lap g z (fun h x => F h x - G h x) = M.lap g z F - M.lap g z G := by
  simp only [lap, Law.add, Law.sub, Law.const]
  ring

theorem lap_mul (c : ℝ) (F : Test ι) :
    M.lap g z (fun h x => c * F h x) = c * M.lap g z F := by
  simp only [lap, Law.add, Law.sub, Law.mul, Law.const]
  ring

theorem lap_sum {J : Type} (I : Finset J) (F : J → Test ι) :
    M.lap g z (fun h x => ∑ i ∈ I, F i h x) = ∑ i ∈ I, M.lap g z (F i) := by
  simp only [lap, Law.add, Law.sub, Law.const, Law.sum, mul_sum, ← sum_add_distrib, ←
      sum_sub_distrib]

theorem lap_dot :
    M.lap g z (fun h x => x ⬝ᵥ shift h *ᵥ M.f) =
      M.E + (z ⬝ᵥ shift g *ᵥ (M.f - v)) / 2 := by
  have act (s : Perm ι) :
      ((z + M.step g s) ⬝ᵥ shift (g * s) *ᵥ M.f - z ⬝ᵥ shift g *ᵥ M.f) +
        ((z - M.step g s) ⬝ᵥ shift g *ᵥ M.f - z ⬝ᵥ shift g *ᵥ M.f) =
        z ⬝ᵥ M.step g s + len (jump M.f s) ^ 2 := by
    rw [M.shift_step, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_add,
      dot_self, M.step_len]
    ring
  have base (s : Perm ι) :
      z ⬝ᵥ shift (g * s) *ᵥ M.f - z ⬝ᵥ shift g *ᵥ M.f = z ⬝ᵥ M.step g s := by
    rw [M.shift_step, dotProduct_add, add_sub_cancel_left]
  simp only [lap, act, base, Law.add, E, energy, ← M.force_step g z]
  ring

theorem lap_sq :
    M.lap g z (fun _ x => len x ^ 2) = 2 * M.E := by
  have e (s) : (len (z + M.step g s) ^ 2 - len z ^ 2) + (len (z - M.step g s) ^ 2 - len z ^ 2) =
      2 * len (jump M.f s) ^ 2 := by
    rw [len_add_sq, len_sub_sq, M.step_len]
    ring
  simp only [lap, e, Law.mul, Law.const, E, energy]
  ring

theorem lap_motion :
    M.lap g z (fun h _ => len (jump M.f h) ^ 2) =
      M.E + M.F + (jump M.f g ⬝ᵥ shift g *ᵥ (M.f - v)) := by
  have e (s) : len (jump M.f (g * s)) ^ 2 - len (jump M.f g) ^ 2 =
      len (jump M.f s) ^ 2 + 2 * (jump M.f g ⬝ᵥ M.step g s) := by
    rw [jump_mul, len_add_sq, moved_len, step]
    ring
  simp only [lap, e, sub_self, add_zero, Law.add, Law.mul, E, F, energy]
  linarith only [M.force_step g (jump M.f g)]

/-- The linear displacement test with quadratic penalties on vector length and motion. -/
def primal (l : ℝ) : Test ι := fun h x =>
  x ⬝ᵥ shift h *ᵥ M.f - 1 / 8 * len x ^ 2 - l * len (jump M.f h) ^ 2

theorem lap_primal (l : ℝ) :
    M.lap g z (M.primal l) =
      3 / 4 * M.E + (z ⬝ᵥ shift g *ᵥ (M.f - v)) / 2 -
        l * (M.E + M.F + (jump M.f g ⬝ᵥ shift g *ᵥ (M.f - v))) := by
  unfold primal
  rw [M.lap_sub, M.lap_sub, M.lap_mul, M.lap_mul, M.lap_dot, M.lap_sq, M.lap_motion]
  ring

end BGT.Root.System
