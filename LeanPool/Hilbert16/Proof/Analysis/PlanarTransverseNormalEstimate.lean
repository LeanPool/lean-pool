/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Quantitative transfer from planar transversality to normal progress

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 179–250, and the regular section transitions at lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4.
DAG node: `G08_PlanarTransverseNormalEstimate`.

This elementary analytic estimate expands a detail omitted from the source's section
argument. It uses the standard sup norm on `Fin 2 → ℝ`, which is the underlying space
of the frozen target plane. No second definition of that plane or of a host field is
introduced. The determinant is a local abbreviation with the order of its two inputs
fixed explicitly in the statement.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

/-- A determinant bound against an independent continuous field controls the signed
normal component uniformly on a closed ball, with the specified positive constant.

Source: source TeX §§2.1–2.3, lines 179–250, and lines 269–274;
DAG `G08_PlanarTransverseNormalEstimate`. This is an agent-written elementary
expansion for the source route, rather than a theorem stated in the manuscript.
Only continuity at p is assumed for X, Y and g. The vector g is arbitrary; a later
source-specific argument identifies it with the actual polynomial gradient.

Proof:
1. For any three two-coordinate vectors v, X and Y, coordinate expansion gives
   det(X,Y)*v = det(v,Y)*X - det(v,X)*Y. Multiply by delta > 0 and take norms.
   Homogeneity and the triangle inequality, followed by the assumed bound
   delta*abs(det(v,Y)) <= abs(det(v,X)), give
   delta*abs(det(X,Y))*norm(v) <= (norm(X)+delta*norm(Y))*abs(det(v,X)).
   This calculation never divides by norm(v) or by det(v,X).
2. The nonzero determinant at p gives D > 0. The definition of M, together with
   delta > 0 and nonnegativity of norms, gives M > 0, so c0 > 0. Continuity at p
   supplies a neighborhood U in which abs(det(X(z),Y(z))) > D/2,
   norm(X(z)) < norm(X(p))+1 and norm(Y(z)) < norm(Y(p))+1. Substitute these
   three bounds into step 1 and divide by M > 0. For every z in U and every v
   satisfying the perturbation determinant bound, this gives
   c0*norm(v) <= abs(det(v,X(z))).
3. If abs(epsilon) = 1 and epsilon*det(v,X(z)) >= 0, then
   abs(det(v,X(z))) = abs(epsilon*det(v,X(z))) = epsilon*det(v,X(z)).
   Thus step 2 holds with the caller's signed determinant on the right. There
   is no new choice of orientation, and this step also permits v = 0.
4. For any v,w, each coordinate absolute value is bounded by its vector's sup
   norm. The triangle inequality on the determinant's two products gives
   abs(det(v,w)) <= 2*norm(v)*norm(w). Put W(z) = kappa*(-g(z)(1),g(z)(0)).
   This field is continuous at p and W(p) = X(p) by the rotation hypothesis.
   Hence a neighborhood V satisfies norm(X(z)-W(z)) < c0/4. For z in U
   intersect V, multilinearity of the determinant and abs(epsilon) = 1 bound
   the signed determinant error by (c0/2)*norm(v). Subtracting this error from
   step 3 yields (c0/2)*norm(v) <= epsilon*det(v,W(z)). The factor 2 in this
   calculation is for the sup norm, with no inner-product norm assumption.
5. Coordinate expansion gives
   det(v,W(z)) = kappa*(g(z)(0)*v(0)+g(z)(1)*v(1)). Divide the bound from
   step 4 by kappa > 0 to get the conclusion with k = c0/(2*kappa) > 0.
   The intersection U intersect V is a neighborhood of p, so it contains an
   open ball of some radius a > 0. Choose R = a/2. Its closed ball lies in that
   open ball, so the estimate holds also on its sphere. U,V and R were chosen
   using only the fields, p, delta and kappa, before v and epsilon. This proves
   the required uniformity for all z,v,epsilon simultaneously.

Edge cases: the zero vector v is allowed, and the signed determinant premise is
non-strict. Either unit sign epsilon is allowed. The determinant of X(p),Y(p)
must be nonzero and delta,kappa strictly positive. No continuity away from p,
section parametrization, nonzero tangent, or endpoint extension is assumed.
-/
theorem planar_transverse_normal_estimate
    {X Y g : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p : Fin 2 → ℝ} {δ κ : ℝ}
    (hX : ContinuousAt X p) (hY : ContinuousAt Y p) (hg : ContinuousAt g p)
    (hδ : 0 < δ) (hκ : 0 < κ)
    (hXY : X p 0 * Y p 1 - X p 1 * Y p 0 ≠ 0)
    (hrot : X p = κ • ![-(g p 1), g p 0]) :
    let det : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun v w ↦ v 0 * w 1 - v 1 * w 0
    let D := |det (X p) (Y p)|
    let M := ‖X p‖ + 1 + δ * (‖Y p‖ + 1)
    let c0 := δ * D / (2 * M)
    let k := c0 / (2 * κ)
    0 < k ∧ ∃ R : ℝ, 0 < R ∧
      ∀ z ∈ Metric.closedBall p R, ∀ (v : Fin 2 → ℝ) (ε : ℝ),
        |ε| = 1 → δ * |det v (Y z)| ≤ |det v (X z)| →
        0 ≤ ε * det v (X z) → k * ‖v‖ ≤ ε * (g z 0 * v 0 + g z 1 * v 1) := by
  let det : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun v w ↦ v 0 * w 1 - v 1 * w 0
  let D := |det (X p) (Y p)|
  let M := ‖X p‖ + 1 + δ * (‖Y p‖ + 1)
  let c0 := δ * D / (2 * M)
  let k := c0 / (2 * κ)
  change 0 < k ∧ ∃ R : ℝ, 0 < R ∧
    ∀ z ∈ Metric.closedBall p R, ∀ (v : Fin 2 → ℝ) (ε : ℝ),
      |ε| = 1 → δ * |det v (Y z)| ≤ |det v (X z)| →
      0 ≤ ε * det v (X z) → k * ‖v‖ ≤ ε * (g z 0 * v 0 + g z 1 * v 1)
  have hD : 0 < D := abs_pos.mpr hXY
  have hM : 0 < M := by dsimp [M]; positivity
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  let W : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ κ • ![-(g z 1), g z 0]
  have hW : ContinuousAt W p := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · change ContinuousAt (fun z ↦ κ * (-(g z 1))) p
      exact continuousAt_const.mul ((continuous_apply 1).continuousAt.comp hg).neg
    · change ContinuousAt (fun z ↦ κ * g z 0) p
      exact continuousAt_const.mul ((continuous_apply 0).continuousAt.comp hg)
  have hWp : X p = W p := hrot
  have hdet : ContinuousAt (fun z ↦ |det (X z) (Y z)|) p :=
    ((((continuous_apply 0).continuousAt.comp hX).mul
      ((continuous_apply 1).continuousAt.comp hY)).sub
      (((continuous_apply 1).continuousAt.comp hX).mul
        ((continuous_apply 0).continuousAt.comp hY))).abs
  have heD : ∀ᶠ z in nhds p, D / 2 < |det (X z) (Y z)| :=
    hdet.eventually_const_lt (by change D / 2 < D; linarith)
  have heX : ∀ᶠ z in nhds p, ‖X z‖ < ‖X p‖ + 1 :=
    hX.norm.eventually_lt_const (by linarith)
  have heY : ∀ᶠ z in nhds p, ‖Y z‖ < ‖Y p‖ + 1 :=
    hY.norm.eventually_lt_const (by linarith)
  have heW : ∀ᶠ z in nhds p, ‖X z - W z‖ < c0 / 4 :=
    (hX.sub hW).norm.eventually_lt_const (by
      change ‖X p - W p‖ < c0 / 4
      rw [hWp, sub_self, norm_zero]
      positivity)
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (heD.and (heX.and (heY.and heW)))
  refine ⟨hk, a / 2, half_pos ha, ?_⟩
  intro z hz v ε hε hv heps
  obtain ⟨hzD, hzX, hzY, hzW⟩ :=
    hball (Metric.closedBall_subset_ball (half_lt_self ha) hz)
  -- Cramer's identity gives the reference determinant a uniform lower bound.
  have hid : det (X z) (Y z) • v = det v (Y z) • X z - det v (X z) • Y z := by
    ext i
    fin_cases i <;> simp [det] <;> ring
  have hscaled : δ • (det (X z) (Y z) • v) =
      δ • (det v (Y z) • X z) - δ • (det v (X z) • Y z) := by
    rw [hid, smul_sub]
  have hn := norm_sub_le (δ • (det v (Y z) • X z)) (δ • (det v (X z) • Y z))
  rw [← hscaled] at hn
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.le] at hn
  have hm := mul_le_mul_of_nonneg_right hv (norm_nonneg (X z))
  have hb : δ * |det (X z) (Y z)| * ‖v‖ ≤
      (‖X z‖ + δ * ‖Y z‖) * |det v (X z)| := by nlinarith
  have hlow : δ * (D / 2) * ‖v‖ ≤ δ * |det (X z) (Y z)| * ‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzD.le hδ.le) (norm_nonneg v)
  have hu : ‖X z‖ + δ * ‖Y z‖ ≤ M := by dsimp [M]; nlinarith
  have hup := mul_le_mul_of_nonneg_right hu (abs_nonneg (det v (X z)))
  have hbound := hlow.trans (hb.trans hup)
  have hquot := (div_le_iff₀ hM).mpr (by simpa only [mul_comm M] using hbound)
  have hcone : c0 * ‖v‖ ≤ |det v (X z)| := by
    convert hquot using 1
    dsimp [c0]
    field_simp
  have habs : |det v (X z)| = ε * det v (X z) := by
    calc
      _ = |ε * det v (X z)| := by rw [abs_mul, hε, one_mul]
      _ = _ := abs_of_nonneg heps
  rw [habs] at hcone
  -- The determinant error uses the sup-norm constant two.
  have hcoord (u : Fin 2 → ℝ) (i : Fin 2) : |u i| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
  have herr : |det v (X z - W z)| ≤ 2 * ‖v‖ * ‖X z - W z‖ := by
    calc
      _ ≤ |v 0 * (X z - W z) 1| + |v 1 * (X z - W z) 0| := abs_sub _ _
      _ ≤ ‖v‖ * ‖X z - W z‖ + ‖v‖ * ‖X z - W z‖ := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul (hcoord v 0) (hcoord (X z - W z) 1) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul (hcoord v 1) (hcoord (X z - W z) 0) (abs_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hdiff : det v (X z - W z) = det v (X z) - det v (W z) := by
    simp [det]
    ring
  have herr' : |ε * (det v (X z) - det v (W z))| ≤ c0 / 2 * ‖v‖ := by
    rw [abs_mul, hε, one_mul, ← hdiff]
    exact herr.trans (by
      nlinarith [mul_le_mul_of_nonneg_left hzW.le
        (show 0 ≤ 2 * ‖v‖ by positivity)])
  have hnormal : c0 / 2 * ‖v‖ ≤ ε * det v (W z) := by
    have := (abs_le.mp herr').2
    nlinarith
  have hrotate : det v (W z) = κ * (g z 0 * v 0 + g z 1 * v 1) := by
    simp [det, W]
    ring
  rw [hrotate] at hnormal
  apply (mul_le_mul_iff_of_pos_left hκ).mp
  calc
    κ * (k * ‖v‖) = c0 / 2 * ‖v‖ := by
      dsimp [k]
      field_simp
    _ ≤ ε * (κ * (g z 0 * v 0 + g z 1 * v 1)) := hnormal
    _ = κ * (ε * (g z 0 * v 0 + g z 1 * v 1)) := by ring

end Hilbert16
