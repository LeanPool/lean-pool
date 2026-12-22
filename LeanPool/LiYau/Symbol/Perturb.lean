/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Basic

/-! # Uniform energy margin for a perturbed test -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {φ L M : X → ℝ} {K : Set X}

/-- Perturb a smooth test downward by the designated scalar multiple. -/
def lowerTest (g φ : X → ℝ) (δ : ℝ) := g - (fun _ => δ)*φ

omit [IsManifold I ∞ X] in
theorem lower_smooth (c : CMDiff ∞ g) (d : CMDiff ∞ φ) (δ : ℝ) :
    CMDiff ∞ (lowerTest g φ δ) := c.sub (contMDiff_const.mul d)

theorem lower_pair (c : CMDiff ∞ g) (d : CMDiff ∞ φ) (δ : ℝ) (x : X) :
    A.pair (lowerTest g φ δ) (lowerTest g φ δ) x =
      (A.pair g g x - δ * A.pair g φ x) - δ * (A.pair φ g x - δ * A.pair φ φ x) := by
  have e {w : X → ℝ} (s : CMDiff ∞ w) : A.pair w (lowerTest g φ δ) x =
      A.pair w g x - δ * A.pair w φ x := perturb_diff (A.grad s) c d δ x
  rw [e (lower_smooth c d δ),A.pair_comm _ g,A.pair_comm (lowerTest g φ δ) φ,e c,e d]

theorem margin (c : CMDiff ∞ g) (d : CMDiff ∞ φ)
    (l : Continuous L) (m : Continuous M) (k : IsCompact K)
    (b : ∀ y ∈ K, 1 < A.pair g g y) :
    ∃ δ > 0, ∀ y ∈ K, ∀ r : ℝ, 0 ≤ r → r ≤ δ →
      1 + r ≤ A.pair (lowerTest g φ δ) (lowerTest g φ δ) y + 2 * ((L y - δ*M y)*r) := by
  let G := fun p : ℝ × X => A.pair (lowerTest g φ p.1) (lowerTest g φ p.1) p.2
  have t : Continuous G := by
    simp only [G,A.lower_pair c d]
    exact ((A.pair_continuous c c).comp continuous_snd |>.sub
      (continuous_fst.mul ((A.pair_continuous c d).comp continuous_snd))).sub
      (continuous_fst.mul (((A.pair_continuous d c).comp continuous_snd).sub
        (continuous_fst.mul ((A.pair_continuous d d).comp continuous_snd))))
  let H := fun p : ℝ × X => 1 + p.1 + 2 * |L p.2 - p.1*M p.2| * p.1
  have o : IsOpen {p | H p < G p} := isOpen_lt (by unfold H; fun_prop) t
  have a : {(0:ℝ)} ×ˢ K ⊆ {p | H p < G p} := by
    rintro ⟨z,y⟩ ⟨rfl : z = 0,j⟩
    simpa [H,G,A.lower_pair c d] using b y j
  obtain ⟨U,W,v,_,j,s,e⟩ := generalized_tube_lemma isCompact_singleton k o a
  obtain ⟨δ,p,i⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin).and
    ((v.eventually_mem (j (mem_singleton _))).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,p,fun y h r n q => ?_⟩
  have B : H (δ,y) < G (δ,y) := e ⟨i,s h⟩
  simp only [H,G] at B
  have C := mul_le_mul_of_nonneg_right (neg_le_abs (L y - δ*M y)) n
  have D := mul_le_mul_of_nonneg_left q (abs_nonneg (L y - δ*M y))
  linarith

end DiffusionSymbol
end
end LiYau
