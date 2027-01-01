/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Contact

/-! # Strict energy bounds on the maximizing branches -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}
open LiYau.Envelope

theorem strict_unit (b : ∀ a : ι → ℝ, (∑ i, a i^2) ≤ 1 →
    (∑ i, a i * horizontal (V i) f x) < 1) : horizontalPair V f f x < 1 := by
  let g := fun i => horizontal (V i) f x
  let M := ∑ i, g i ^ 2
  unfold horizontalPair
  simp only [← sq]
  change M < 1
  by_contra! p
  have u : 0 < M := zero_lt_one.trans_le p
  have k : (∑ i, (g i / √M)^2) ≤ 1 := by
    simp only [div_pow,← Finset.sum_div,Real.sq_sqrt u.le]
    exact (div_self u.ne').le
  have y : (∑ i, g i / √M * g i) < 1 := b _ k
  simp only [div_mul_eq_mul_div,← sq,← Finset.sum_div] at y
  have z : M < √M := by simpa only [one_mul] using! (div_lt_iff₀ (sqrt_pos.mpr u)).mp y
  nlinarith [sq_sqrt u.le]


theorem div_diff (v : Field I X) (c : CMDiff ∞ f) (r : ℝ) (x : X) :
    horizontal v (fun z => f z / r) x = horizontal v f x / r := by
  simp only [div_eq_mul_inv]
  change horizontal v (f * (fun _ => r⁻¹)) x = _
  rw [horizontal_mul v c contMDiff_const]
  simp [horizontal,mvfderiv_const,mul_comm]

omit [IsManifold I ∞ X] in
theorem branch_smooth (c : CMDiff ∞ φ) (f : X → ℝ) (n : ℕ) (y : X) :
    CMDiff ∞ (fun z => branch f (cost φ) n z y) :=
  contMDiff_const.sub (contMDiff_const.mul (cost_smooth c y))

omit [IsManifold I ∞ X] in
theorem scaled_smooth (c : CMDiff ∞ φ) (f : X → ℝ) (n : ℕ) (y : X) (r : ℝ) :
    CMDiff ∞ (fun z => branch f (cost φ) n z y / r) := by
  simp only [div_eq_mul_inv]
  exact (branch_smooth c _ _ _).mul contMDiff_const

/-- The branch of the penalized envelope divided by the scale parameter. -/
def scaled (φ : X → F) (f : X → ℝ) (n : ℕ) (r : ℝ) (y z : X) :=
  branch f (cost φ) n z y / r

theorem scaled_diff (c : CMDiff ∞ φ) (v : Field I X) (f : X → ℝ) (n : ℕ) (r : ℝ) (x y : X) :
    horizontal v (scaled φ f n r y) x =
      horizontal v (fun z => branch f (cost φ) n z y) x / r :=
  div_diff v (branch_smooth c f n y) r x

theorem scaled_cont (c : CMDiff ∞ φ) (V : ι → Field I X) (f : X → ℝ) (n : ℕ) (r : ℝ) :
    Continuous (fun p : X × X =>
      horizontalPair V (scaled φ f n r p.2) (scaled φ f n r p.2) p.1) := by
  have t (v : Field I X) :
      Continuous (fun p : X × X => horizontal v (scaled φ f n r p.2) p.1) := by
    simp only [scaled_diff c,branch_diff c,cost_diff c]
    exact (continuous_const.mul (continuous_const.mul
      (((c.continuous.comp continuous_fst).sub (c.continuous.comp continuous_snd)).inner (𝕜:=ℝ)
        ((push_smooth c v).continuous.comp continuous_fst)))).div_const _
  exact continuous_finsetSum _ fun i _ => (t (V i)).mul (t (V i))

theorem scaled_bound {K : Set X} {L : ι → ℝ} (c : CMDiff ∞ φ)
    (l : ∀ i, ‖push φ (V i) x - push φ (V i) y‖ ≤ L i * ‖φ x - φ y‖)
    (p : Contact V f) {n : ℕ} (m : IsMaxOn (branch f (cost φ) n x) K y)
    (hy : y ∈ interior K) (pr : 0 < r) (s : (∑ i, 2 * L i) * (n * cost φ x y) < r) :
    horizontalPair V (scaled φ f n (1+r) y) (scaled φ f n (1+r) y) x < 1 := by
  apply strict_unit
  intro a j
  simp only [scaled_diff c,← mul_div_assoc,← Finset.sum_div]
  rw [div_lt_iff₀ (by linarith : 0 < 1 + r),one_mul]
  exact (active_bound c l p m hy j).trans_lt (by linarith)

end VectorForm
end
end LiYau
