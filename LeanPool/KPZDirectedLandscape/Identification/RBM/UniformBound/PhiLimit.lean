/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.Defs
import LeanPool.KPZDirectedLandscape.Identification.RBM.UniformBound.BoundaryCoeff
import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Centers2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rescaled dual modes: uniform bound and limit

`ubPhi` is the host's dual mode `phiMode` without its site gauge and divided by `r^{n−j}`. For
configurations with `y_i/r → X₀(i + 1)`, it is bounded by `C (1 + |z|)^{n−j}`, `z = (x − r²t)/r`,
uniformly in the density and in the site `x ∈ ℤ`, and it converges to NQR's `Φ^{n+1}_{n−j}`.
-/

public section

open Filter Polynomial
open scoped BigOperators Topology

namespace KPZIdentification.RBM.UniformBound

open KPZDirectedLandscape KPZIdentification.RBM.Formula

/-- The rescaled dual mode. -/
@[expose] noncomputable def ubPhi {N : ℕ} (t r : ℝ) (y : TASEP.Config N) (n j : Fin N) (hj : j ≤ n)
    (x : ℤ) : ℝ :=
  (2 : ℝ) ^ (y.val j) * (r ^ (n.val - j.val))⁻¹ * (2 : ℝ) ^ (-x) *
    TASEP.phiMode (r ^ 2 * t) y n j hj x

private theorem ub_newton_sum (d : ℕ) (T C : ℝ) (N : ℕ) (c : ℕ → ℝ) (g : ℤ → ℝ) (b : ℕ → ℤ → ℝ)
    (hg : ∀ z, C * g z = ∑ j ∈ Finset.range N, c j * b j z) (x : ℤ) :
    C * TASEP.newtonPoisson d T g x =
      ∑ j ∈ Finset.range N, c j * TASEP.newtonPoisson d T (b j) x := by
  unfold TASEP.newtonPoisson
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := hg (x + l)
  calc _ = (T ^ i / (i.factorial : ℝ) * ((-1 : ℝ) ^ (i - l) * (i.choose l : ℝ))) *
        (C * g (x + l)) := by ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

private theorem ub_heatPoly_taylor (t : ℝ) (N : ℕ) (φ : ℕ → ℝ) :
    rbmHeatPoly (-t) (ubTaylor N φ) = ∑ j ∈ Finset.range N, C (φ j) * ubHeatMonomial t j := by
  unfold ubTaylor
  induction N with
  | zero => simpa using rbmHeatPoly_C (-t) 0
  | succ N ih =>
    rw [Finset.sum_range_succ, rbmHeatPoly_add, ih, Finset.sum_range_succ, rbmHeatPoly_C_mul]
    rfl

/-- Expansion of the rescaled dual mode in rescaled Charlier polynomials. -/
private theorem exists_ubPhi_expansion {N : ℕ} (X0 : ℕ → ℝ) (t : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hr0 : ∀ κ, 0 < r κ) (y : ℕ → TASEP.Config N)
    (hy : ∀ i : Fin N, Tendsto (fun κ => ((y κ).val i : ℝ) / r κ) atTop (𝓝 (X0 (i + 1))))
    (n j : Fin N) (hj : j ≤ n) :
    ∃ (f : ℕ → ℕ → ℝ) (φ : ℕ → ℝ),
      (∀ κ x, ubPhi t (r κ) (y κ) n j hj x =
        ∑ i ∈ Finset.range (n.val - j.val + 1), f κ i * ubCharlierScaled t (r κ) i x) ∧
      (∀ i, Tendsto (fun κ => f κ i) atTop (𝓝 (φ i))) ∧
      rbmPhi X0 t (n + 1) (n - j) =
        ∑ i ∈ Finset.range (n.val - j.val + 1), C (φ i) * ubHeatMonomial t i := by
  let L : List ((ℕ → ℤ) × ℝ) := List.ofFn fun l : Fin (n.val - j.val) =>
    ((fun κ => (y κ).val ⟨n.val - l.val, by omega⟩), X0 (n + 1 - l))
  have hlen : L.length = n.val - j.val := List.length_ofFn
  obtain ⟨f, φ, h1, -, h3, h4⟩ := exists_boundary_coeff hr hr0 (fun κ => (y κ).val j) L
    (fun p hp => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hp
      have h := hy ⟨n.val - l.val, by omega⟩
      have he : n.val - l.val + 1 = n.val + 1 - l.val := by omega
      simpa only [he] using h)
  rw [hlen] at h1 h4
  refine ⟨f, φ, fun κ x => ?_, h3, ?_⟩
  · have hcent : ((Finset.Ioc j n).sort (· ≥ ·) |>.map (y κ).val) = L.map fun p => p.1 κ := by
      rw [TASEP.boundary_particle_centers_eq_ofFn, List.map_ofFn]
      rfl
    have hsum := ub_newton_sum (n.val - j.val) (-(r κ ^ 2 * t))
      ((2 : ℝ) ^ (y κ).val j * (r κ ^ (n.val - j.val))⁻¹) (n.val - j.val + 1)
      (fun i => f κ i * (r κ ^ i)⁻¹) _ (fun i z => TASEP.polyChoose z i)
      (fun z => (h1 κ z).trans (Finset.sum_congr rfl fun i _ => by rw [ubBasis, mul_assoc])) x
    unfold ubPhi TASEP.phiMode
    rw [hcent]
    have h2 : (2 : ℝ) ^ (-x) * (2 : ℝ) ^ x = 1 := by
      rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
    calc _ = ((2 : ℝ) ^ (-x) * (2 : ℝ) ^ x) * ((2 : ℝ) ^ (y κ).val j *
          (r κ ^ (n.val - j.val))⁻¹ * TASEP.newtonPoisson (n.val - j.val) (-(r κ ^ 2 * t))
            (TASEP.boundaryPolynomial (L.map fun p => p.1 κ) ((y κ).val j)) x) := by ring
      _ = _ := by
          rw [h2, one_mul, hsum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [newtonPoisson_polyChoose _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
            ubCharlierScaled, mul_assoc]
  · have hmap : L.map Prod.snd = (List.range' 0 (n.val - j.val)).map fun i => X0 (n + 1 - i) := by
      rw [List.map_ofFn]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    rw [rbmPhi, ubIterated_eq_rbmH X0 (n + 1) (n - j) (n - j) 0 (by omega), ← hmap, ← h4,
      ub_heatPoly_taylor]

/-- **Uniform bound for the dual modes.** -/
theorem ubPhi_bound {N : ℕ} (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hr1 : ∀ κ, 1 ≤ r κ) (y : ℕ → TASEP.Config N)
    (hy : ∀ i : Fin N, Tendsto (fun κ => ((y κ).val i : ℝ) / r κ) atTop (𝓝 (X0 (i + 1))))
    (n j : Fin N) (hj : j ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ κ in atTop, ∀ x : ℤ, |ubPhi t (r κ) (y κ) n j hj x| ≤
      C * (1 + |((x : ℝ) - r κ ^ 2 * t) / r κ|) ^ (n.val - j.val) := by
  obtain ⟨f, φ, h1, h2, -⟩ := exists_ubPhi_expansion X0 t hr (fun κ => by linarith [hr1 κ]) y hy
    n j hj
  choose B hB hbd using fun i => ubCharlierScaled_bound ht i
  refine ⟨∑ i ∈ Finset.range (n.val - j.val + 1), (|φ i| + 1) * B i,
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hB i), ?_⟩
  have hev : ∀ᶠ κ in atTop, ∀ i ∈ Finset.range (n.val - j.val + 1), |f κ i| ≤ |φ i| + 1 :=
    (Finset.eventually_all _).mpr fun i _ =>
      (h2 i).abs.eventually_le_const (lt_add_one _)
  filter_upwards [hev] with κ hκ x
  rw [h1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hz := abs_nonneg (((x : ℝ) - r κ ^ 2 * t) / r κ)
  have hi' : i ≤ n.val - j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul (hκ i hi) ((hbd i _ (hr1 κ) x).trans ?_) (abs_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hi') (hB i)

/-- **Limit of the dual modes.** -/
theorem tendsto_ubPhi {N : ℕ} (X0 : ℕ → ℝ) (t : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hr1 : ∀ κ, 1 ≤ r κ) (y : ℕ → TASEP.Config N)
    (hy : ∀ i : Fin N, Tendsto (fun κ => ((y κ).val i : ℝ) / r κ) atTop (𝓝 (X0 (i + 1))))
    (n j : Fin N) (hj : j ≤ n) {x : ℕ → ℤ} {z : ℝ}
    (hx : Tendsto (fun κ => ((x κ : ℝ) - r κ ^ 2 * t) / r κ) atTop (𝓝 z)) :
    Tendsto (fun κ => ubPhi t (r κ) (y κ) n j hj (x κ)) atTop
      (𝓝 ((rbmPhi X0 t (n + 1) (n - j)).eval z)) := by
  obtain ⟨f, φ, h1, h2, h3⟩ := exists_ubPhi_expansion X0 t hr (fun κ => by linarith [hr1 κ]) y hy
    n j hj
  simp only [h1, h3, eval_finsetSum, eval_mul, eval_C]
  exact tendsto_finsetSum _ fun i _ => (h2 i).mul (tendsto_ubCharlierScaled t hr hx i)

end KPZIdentification.RBM.UniformBound

end
