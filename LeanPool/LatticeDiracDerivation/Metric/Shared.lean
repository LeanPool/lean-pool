/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Branches
public import LeanPool.LatticeDiracDerivation.Metric.Readout

/-! # Diagonal terms of the coupled response -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section


/-- First-field diagonal recurrence coefficient at spatial eigenvalue `L`. -/
def diagonalA (h r p L : ℝ) : ℂ :=
  2 - (h : ℂ) ^ 2 * (massA r p + L * m11 p : ℝ)

/-- Second-field diagonal recurrence coefficient at spatial eigenvalue `L`. -/
def diagonalB (h r p L : ℝ) : ℂ :=
  2 - (h : ℂ) ^ 2 * (massB r p + L * m22 r : ℝ)

/-- Off-diagonal coefficient of the coupled recurrence at spatial eigenvalue `L`. -/
def coupling (h r p L : ℝ) : ℂ := ↑(h ^ 2 * L * mix r p)

/-- Detectability at a specified root. For both pure launches the same
functional advances by the same factor on every solution of the recurrence. -/
def Seen (a b : ℂ) (h r p L x : ℝ) : Prop :=
  det a b r p (h ^ 2 * L) x = 0 ∧
  ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧
    (∀ oldU oldV u v nextU nextV : ℂ,
      a * nextU = diagonalA h r p L * u + coupling h r p L * v - star a * oldU →
      b * nextV = diagonalB h r p L * v + coupling h r p L * u - star b * oldV →
      score a b (circle x) U V u v nextU nextV =
        circle x * score a b (circle x) U V oldU oldV u v) ∧
    (∀ q u : ℂ, a.re ≤ q.re → u ≠ 0 →
      score a b (circle x) U V (a * (q * u)) 0 u 0 ≠ 0) ∧
    (∀ (w : ℝ) (v : ℂ), w ≠ 0 → v ≠ 0 →
      score a b (circle x) U V 0 (b * ((1 + Complex.I * w) * v)) 0 v ≠ 0)

theorem shared_root (a b : ℂ) (h r p L x : ℝ)
    (ua : unit a) (ub : unit b) (hs : 0 < shift a x)
    (ha : a + star a = 2 - (h : ℂ) ^ 2 * massA r p)
    (hb : b + star b = 2 - (h : ℂ) ^ 2 * massB r p)
    (nz : h ^ 2 * L * mix r p ≠ 0)
    (e : det a b r p (h ^ 2 * L) x = 0) : Seen a b h r p L x := by
  obtain ⟨U,V,u,v,rows⟩ := amplitudes a b r p x h L ha hb nz e
  rcases rows with ⟨ea, eb⟩
  unfold RotatingRow at ea eb
  refine ⟨e,U,V,u,v,?_,?_,
    fun w f hw hf => matter_detect a b _ U V f w ua ub (unit_circle x) hw v hf⟩
  · intro ou ov s t m n hu ht
    apply score_step a b _ U V _ _ _ ou ov s t m n (unit_circle x) _ _ hu ht
    · unfold diagonalA coupling
      push_cast
      linear_combination ea
    · unfold diagonalB coupling
      push_cast
      linear_combination eb
  · intro q f hq hf
    rw [(pure_scores a b (circle x) U V q 0 f 0 ua ub).1]
    refine mul_ne_zero (mul_ne_zero u hf) (sub_ne_zero.mpr ?_)
    intro he
    have he' := congrArg Complex.re he
    simp only [circle, Complex.mul_re] at he'
    unfold shift at hs
    linarith

/-- Sufficient band bounds to bracket two distinct visible phases. -/
theorem shared_pair (a b : ℂ) (h r p L : ℝ)
    (ua : unit a) (ub : unit b) (ar : 1 / 2 < a.re) (ai : 0 < a.im)
    (br : 1 / 2 < b.re) (bi : 0 < b.im)
    (ha : a + star a = 2 - (h : ℂ) ^ 2 * massA r p)
    (hb : b + star b = 2 - (h : ℂ) ^ 2 * massB r p)
    (hr : 0 < r) (hp : 0 < p) (ht : 0 < h ^ 2 * L)
    (d : h ^ 2 * L * m11 p < 1 / 2) (e : h ^ 2 * L * m22 r < 1 / 2)
    (c : h ^ 2 * L * mix r p < 1 / 2) :
    ∃ x z, 0 < x ∧ x < z ∧ z < Real.pi / 2 ∧ Seen a b h r p L x ∧ Seen a b h r p L z := by
  have hc : 0 < h^2*L*mix r p := mul_pos ht (by unfold mix; positivity)
  have A : 1/2 < shift a (Real.pi/2) - h^2*L*m11 p := by
    rw [shift, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linarith
  have B : 1/2 < shift b (Real.pi/2) - h^2*L*m22 r := by
    rw [shift, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linarith
  have D : 0 < det a b r p (h^2*L) (Real.pi/2) := by
    unfold det
    nlinarith [mul_lt_mul_of_pos_right A (by linarith :
      0 < shift b (Real.pi/2) - h^2*L*m22 r)]
  obtain ⟨x,z,hx,xz,hz,ex,ez⟩ := roots a b r p _ (Real.pi/2) hr.ne' hp.ne' ht
    (by positivity) (by linarith) D
  have pos (w : ℝ) (low : 0 < w) (high : w < Real.pi/2) : 0 < shift a w := by
    unfold shift
    nlinarith [mul_pos ai (Real.sin_pos_of_pos_of_lt_pi low (by linarith)),
      mul_le_mul_of_nonneg_left (Real.cos_le_one w) (show 0 ≤ a.re by linarith)]
  have vis := shared_root a b h r p L
  exact ⟨x,z,hx,xz,hz,vis x ua ub (pos x hx (xz.trans hz)) ha hb hc.ne' ex,
    vis z ua ub (pos z (hx.trans xz) hz) ha hb hc.ne' ez⟩
end
end LeanMetric
