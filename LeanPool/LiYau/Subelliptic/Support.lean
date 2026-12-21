/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Profile

/-! # Kernels supported near the diagonal, with uniform differentiated bounds -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer

/-- A regular kernel whose support stays near the diagonal of the compact set. -/
def Admissible (K : TopologicalSpace.Compacts E) (a : A) :=
  Regular K a ∧ ∀ r, Function.support (a r) ⊆ {z | Near K r z}

omit [NormedSpace ℝ E] in
theorem near_closed (K : TopologicalSpace.Compacts E) (r : ℝ) :
    IsClosed {z | Near K r z} := by
  have continuousScale : Continuous (fun z : E × E => r * ‖z.1 - z.2‖) := by fun_prop
  exact (K.isCompact.isClosed.preimage continuous_fst).inter
    ((K.isCompact.isClosed.preimage continuous_snd).inter
      (isClosed_le continuousScale (continuous_const (y := (1 : ℝ)))))

theorem Admissible.smooth (h : Admissible K a) (r) : ContDiff ℝ ∞ (a r) :=
  (h.1 0).uniform.1 r

theorem Admissible.support (h : Admissible K a) (r) :
    tsupport (a r) ⊆ {z | Near K r z} :=
  closure_minimal (h.2 r) (near_closed K r)

theorem Admissible.zero : Admissible K 0 :=
  ⟨fun _ => Jet.scalar (q := fun _ => 0) (by simp),by simp⟩

theorem Admissible.add (h : Admissible K a) (j : Admissible K b) : Admissible K (a+b) := by
  refine ⟨fun n => (h.1 n).add (j.1 n),fun r => ?_⟩
  exact (Function.support_add _ _).trans (union_subset (h.2 r) (j.2 r))

theorem Admissible.mul (h : Admissible K a) (j : Regular K b) : Admissible K (b*a) :=
  ⟨fun n => (j n).mul (h.1 n),fun r _ i => h.2 r (right_ne_zero_of_mul i)⟩

theorem Admissible.neg (h : Admissible K a) : Admissible K (-a) := by
  have t := h.mul (b := fun _ _ => -1) (fun _ => Jet.scalar (by simp))
  simpa [show (fun (_ : ℝ) (_ : E × E) => (-1:ℝ)) = -1 from rfl] using t

theorem Admissible.sub (h : Admissible K a) (j : Admissible K b) :
    Admissible K (a-b) := h.add j.neg

theorem Admissible.diagonal (h : Admissible K a) (V : VF E) : Admissible K (diag V a) :=
  ⟨fun n => ((h.1 (n+1)).2 V).1,fun r z i =>
    h.support r (support_fderiv_subset ℝ (show z ∈ Function.support (fderiv ℝ (a r)) from
      fun t => i (by simp [diag,derivK,t])))⟩

theorem Admissible.scale (h : Admissible K a) (V : VF E) : Admissible K (scaled V a) :=
  ⟨fun n => ((h.1 (n+1)).2 V).2,fun r z i =>
    h.support r (support_fderiv_subset ℝ (show z ∈ Function.support (fderiv ℝ (a r)) from
      fun t => i (by simp [scaled,derivK,t])))⟩

theorem Admissible.bound (h : Admissible K a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∀ z, |a r z| ≤ C := by
  obtain ⟨C,p,b⟩ := (h.1 0).uniform.2
  refine ⟨C,p,fun r j z => ?_⟩
  by_cases i : a r z = 0
  · simpa [i] using p
  exact b r j z (h.2 r i)


theorem Admissible.sum [Fintype ι] {g : ι → ℝ → (E × E) → ℝ} (h : ∀ i, Admissible K (g i)) :
    Admissible K (∑ i, g i) := by
  classical
  suffices ∀ S : Finset ι, Admissible K (∑ i ∈ S, g i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S j k => rw [Finset.sum_insert j]; exact (h i).add k

/-- The profile multiplied by independent cutoffs in the two coordinates. -/
def seed (ψ φ χ : E → ℝ) (r : ℝ) (z : B) :=
  χ z.1 * (φ z.2 * profile ψ r z)

theorem start [FiniteDimensional ℝ E] {ψ φ χ : E → ℝ}
    (c : ContDiff ℝ ∞ ψ) (d : ContDiff ℝ ∞ φ) (e : ContDiff ℝ ∞ χ)
    (l : Function.support ψ ⊆ closedBall 0 1)
    (h : Function.support φ ⊆ K) (j : Function.support χ ⊆ K) :
    Admissible K (seed ψ φ χ) := by
  refine ⟨fun _ => (Jet.smooth (e.comp contDiff_fst)).mul
    ((Jet.smooth (d.comp contDiff_snd)).mul (Jet.profile_test c)),?_⟩
  intro r z i
  have a := right_ne_zero_of_mul (show χ z.1 * (φ z.2 * profile ψ r z) ≠ 0 from i)
  refine ⟨j (left_ne_zero_of_mul i),h (left_ne_zero_of_mul a),?_⟩
  have t := l (show delta id r z ∈ Function.support ψ from right_ne_zero_of_mul a)
  rw [mem_closedBall,dist_zero_right,delta,norm_smul,Real.norm_eq_abs] at t
  exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) t

end Localizer
end
end LiYau.Subelliptic
