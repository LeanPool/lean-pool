/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
public import LeanPool.SolaUnique.Library.Capacity.Outer.Compact
public import LeanPool.SolaUnique.Library.Capacity.Outer.ZeroTrace
public import LeanPool.SolaUnique.Library.Capacity.Outer.Null
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.TestDensity
public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousRep
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.AtTopBot.Basic
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests

/-!
# The quasi-everywhere obstacle bounds the condenser capacity

`condenser_le_of_qe_one`: on a bounded open `D ⊆ ℝⁿ`, `n ≥ 1`, `1 < p`, if a quasi continuous
representative `f` of the zero extension of `w ∈ W^{1,p}_0(D)` is `≥ 1` quasi everywhere on
`E ⊆ D`, then `condenser D p E ≤ ∫_D |Dw|^p`, with coefficient one.

Route. The bound is proved from the definition of `condenser` with smooth tests only.

* Approximants. Smooth tests `φ_m` with compact support in `D` converge to `w` in `W^{1,p}_0(D)`
  (`exists_tendsto_smoothTest`); their zero extensions converge to that of `w`
  (`exists_zeroExtension`), so a subsequence converges to `f` quasi everywhere
  (`exists_subseq_qe_tendsto`); a further subsequence has `‖φ_m - w‖ < 4^{-m}`.
* Exceptional sets. The failure set of `f ≥ 1` on `E` and the non-convergence set in `D` are polar,
  so their condenser capacity vanishes (`condenser_eq_zero_iff`), and they have open
  neighbourhoods in `D` on whose compact subsets the smooth cost is small (`PR5_exists_open`).
* Softening. `PR5_soft c δ φ = c (√(φ² + δ²) - δ)` is smooth, nonnegative, `≥ c (|φ| - δ)`, with
  gradient energy at most `c` times that of `φ` (`PR5_soft_spec`); sums of such tests are tests,
  with subadditive energy (`PR5_energy_add`, `PR5_sum`).
* Fixed scale `j ≥ 3` (`PR5_key`). Off the open sets `U_m = {softened 2^{m+1} |φ_{m+1} - φ_m| > 1}`,
  `m ≥ j`, consecutive differences are `≤ 2^{-m}`, so `|f - φ_j| ≤ 2^{1-j}` there (`PR5_tail`) and
  the softened `φ_j / (1 - 2^{2-j})` exceeds one on `E` off the `U_m` and the exceptional sets. A
  compact subset of the union of these open sets meets finitely many `U_m` and splits into compact
  pieces; the sum of the softened tests is admissible, with energy at most
  `(1 - 2^{2-j})⁻¹ (‖Dw‖ + 4^{-j}) + 12 · 2^{-j}`.
* Let `j → ∞`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Capacity

section PR5Helpers

open scoped ContDiff ENNReal

/-- The Euclidean gradient field `x ↦ ∇φ(x)` of a function `φ` on `ℝⁿ`. -/
noncomputable def PR5_grad {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) := smoothGradient φ x

/-- The `Lᵖ(D)` norm of the gradient of `φ`, `(∫_D |∇φ|^p)^{1/p}`. -/
noncomputable def PR5_energy {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (φ : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  eLpNorm (PR5_grad φ) (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ)))

/-- The smooth nonnegative softening `c (√(φ² + δ²) - δ)` of `c |φ|`. -/
noncomputable def PR5_soft {n : ℕ} (c δ : ℝ) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  c * (Real.sqrt (φ x ^ 2 + δ ^ 2) - δ)

/-- The gradient integral in `smoothCost` is the `p`-th power of `PR5_energy`. -/
theorem PR5_lintegral_eq {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫⁻ x in (D : Set (Fin n → ℝ)),
      ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) =
      PR5_energy D p φ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos Fact.out
  have hm : AEStronglyMeasurable (PR5_grad φ) (volume.restrict (D : Set (Fin n → ℝ))) :=
    (continuous_smoothGradient hφ).aestronglyMeasurable
  rw [PR5_energy, ← lintegral_ofReal_norm_rpow_eq hp0 hm]
  refine lintegral_congr fun x => ?_
  rw [norm_ofLp_eq_len, PR5_grad, ofLp_smoothGradient]

/-- An admissible smooth test bounds the smooth cost. -/
theorem PR5_smoothCost_le {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {K : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (D : Set (Fin n → ℝ)))
    (hG : ∃ G : Set (Fin n → ℝ), IsOpen G ∧ K ⊆ G ∧ G ⊆ (D : Set (Fin n → ℝ)) ∧
      ∀ x ∈ G, 1 ≤ φ x) :
    smoothCost D p K ≤ PR5_energy D p φ ^ p := by
  rw [← PR5_lintegral_eq hφ]
  unfold smoothCost
  exact iInf_le_of_le φ (iInf_le_of_le hφ (iInf_le_of_le hc (iInf_le_of_le hs
    (iInf_le_of_le hG le_rfl))))

/-- Below the smooth cost there is an admissible smooth test. -/
theorem PR5_exists_test {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {K : Set (Fin n → ℝ)} {c : ℝ≥0∞} (h : smoothCost D p K < c) :
    ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
      (∃ G : Set (Fin n → ℝ), IsOpen G ∧ K ⊆ G ∧ G ⊆ (D : Set (Fin n → ℝ)) ∧
        ∀ x ∈ G, 1 ≤ φ x) ∧
      PR5_energy D p φ ^ p < c := by
  unfold smoothCost at h
  simp only [iInf_lt_iff] at h
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨φ, h1, h2, h3, h4, by rwa [← PR5_lintegral_eq h1]⟩

/-- A set of vanishing condenser capacity has open neighbourhoods in `D` on whose compact subsets
the smooth cost is uniformly small. -/
theorem PR5_exists_open {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {S : Set (Fin n → ℝ)} (h0 : condenser D p S = 0) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ G : Set (Fin n → ℝ), IsOpen G ∧ S ⊆ G ∧ G ⊆ (D : Set (Fin n → ℝ)) ∧
      ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ G → smoothCost D p K < c := by
  have h : condenser D p S < c := h0 ▸ hc
  unfold condenser at h
  simp only [iInf_lt_iff] at h
  obtain ⟨G, hG, hSG, hGD, hlt⟩ := h
  refine ⟨G, hG, hSG, hGD, fun K hK hKG => lt_of_le_of_lt ?_ hlt⟩
  exact le_iSup_of_le K (le_iSup_of_le hK (le_iSup_of_le hKG le_rfl))

/-- The derivative of `t ↦ √(t² + δ²)`. -/
theorem PR5_hasDerivAt_sqrt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + δ ^ 2))
      (2 * t / (2 * Real.sqrt (t ^ 2 + δ ^ 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + δ ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (δ ^ 2)
  exact h1.sqrt (ne_of_gt (by nlinarith [sq_nonneg t, pow_pos hδ 2]))

/-- The derivative of `t ↦ √(t² + δ²)` has modulus at most one. -/
theorem PR5_abs_deriv_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |2 * t / (2 * Real.sqrt (t ^ 2 + δ ^ 2))| ≤ 1 := by
  have hs : |t| ≤ Real.sqrt (t ^ 2 + δ ^ 2) := Real.abs_le_sqrt (by nlinarith [pow_pos hδ 2])
  have hpos : 0 < Real.sqrt (t ^ 2 + δ ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg t, pow_pos hδ 2])
  rw [abs_div, abs_mul, abs_two, abs_of_pos (mul_pos two_pos hpos), div_le_one (mul_pos two_pos
      hpos)]
  linarith

/-- The gradient of the softening. -/
theorem PR5_grad_soft {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (x : Fin n → ℝ) :
    PR5_grad (PR5_soft c δ φ) x =
      (c * (2 * φ x / (2 * Real.sqrt (φ x ^ 2 + δ ^ 2)))) • PR5_grad φ x := by
  have hd : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (PR5_soft c δ φ)
      (c • (2 * φ x / (2 * Real.sqrt (φ x ^ 2 + δ ^ 2))) • fderiv ℝ φ x) x :=
    (((PR5_hasDerivAt_sqrt hδ (φ x)).comp_hasFDerivAt x hd).sub_const δ).const_mul c
  ext i
  simp [PR5_grad, smoothGradient, h.fderiv, mul_assoc]

/-- The softening of an admissible test: smooth, nonnegative, with compact support in `D`, at
least `c (|φ| - δ)`, and with gradient energy at most `c` times that of `φ`. -/
theorem PR5_soft_spec {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (D : Set (Fin n → ℝ))) {c δ : ℝ} (hc0 : 0 ≤ c) (hδ : 0 < δ) :
    (ContDiff ℝ ∞ (PR5_soft c δ φ) ∧ HasCompactSupport (PR5_soft c δ φ) ∧
      tsupport (PR5_soft c δ φ) ⊆ (D : Set (Fin n → ℝ)) ∧ ∀ x, 0 ≤ PR5_soft c δ φ x) ∧
      (∀ x, c * (|φ x| - δ) ≤ PR5_soft c δ φ x) ∧
      PR5_energy D p (PR5_soft c δ φ) ≤ ENNReal.ofReal c * PR5_energy D p φ := by
  have hsq : ∀ t : ℝ, 0 < t ^ 2 + δ ^ 2 := fun t => by nlinarith [sq_nonneg t, pow_pos hδ 2]
  have hcd : ContDiff ℝ ∞ (PR5_soft c δ φ) :=
    contDiff_const.mul ((((hφ.pow 2).add contDiff_const).sqrt fun x => (hsq (φ x)).ne').sub
      contDiff_const)
  have hsupp : Function.support (PR5_soft c δ φ) ⊆ Function.support φ := by
    intro x hx h0
    apply hx
    simp only [PR5_soft]
    rw [show φ x = 0 from h0]
    simp [Real.sqrt_sq hδ.le]
  have hlow : ∀ x, c * (|φ x| - δ) ≤ PR5_soft c δ φ x := fun x =>
    mul_le_mul_of_nonneg_left (by linarith [Real.abs_le_sqrt (by nlinarith [pow_pos hδ 2] :
      φ x ^ 2 ≤ φ x ^ 2 + δ ^ 2)]) hc0
  refine ⟨⟨hcd, hc.mono hsupp, (closure_mono hsupp).trans hs, fun x => ?_⟩, hlow, ?_⟩
  · have h1 : |δ| ≤ Real.sqrt (φ x ^ 2 + δ ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (φ x)])
    rw [abs_of_pos hδ] at h1
    exact mul_nonneg hc0 (by linarith)
  · rw [PR5_energy, PR5_energy, ← Real.eNorm_of_nonneg hc0, ← eLpNorm_const_smul]
    refine eLpNorm_mono (continuous_smoothGradient hcd).aestronglyMeasurable fun x => ?_
    rw [PR5_grad_soft hφ c hδ x, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (PR5_abs_deriv_le hδ (φ x))) hc0

/-- The gradient energy is subadditive. -/
theorem PR5_energy_add {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {g h : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    PR5_energy D p (fun x => g x + h x) ≤ PR5_energy D p g + PR5_energy D p h := by
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have e : PR5_grad (fun x => g x + h x) = PR5_grad g + PR5_grad h := by
    funext x
    ext i
    rw [show (fun x => g x + h x) = g + h from rfl]
    simp [PR5_grad, smoothGradient, fderiv_add (hg.differentiable (by simp) x)
        (hh.differentiable (by simp) x)]
  rw [PR5_energy, e]
  exact eLpNorm_add_le hP1

/-- Sums of nonnegative admissible tests are nonnegative admissible tests. -/
theorem PR5_adm_add {n : ℕ} {D : Set (Fin n → ℝ)} {g h : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧ ∀ x, 0 ≤ g x)
    (hh : ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ D ∧ ∀ x, 0 ≤ h x) :
    ContDiff ℝ ∞ (fun x => g x + h x) ∧ HasCompactSupport (fun x => g x + h x) ∧
      tsupport (fun x => g x + h x) ⊆ D ∧ ∀ x, 0 ≤ g x + h x :=
  ⟨hg.1.add hh.1, hg.2.1.add hh.2.1, (tsupport_add g h).trans (Set.union_subset hg.2.2.1 hh.2.2.1),
    fun x => add_nonneg (hg.2.2.2 x) (hh.2.2.2 x)⟩

/-- Finite sums of nonnegative admissible tests, with subadditive gradient energy. -/
theorem PR5_sum {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (g : ℕ → (Fin n → ℝ) → ℝ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧
      tsupport (g i) ⊆ (D : Set (Fin n → ℝ)) ∧ ∀ x, 0 ≤ g i x) (N : ℕ) :
    (ContDiff ℝ ∞ (fun x => ∑ i ∈ Finset.range N, g i x) ∧
      HasCompactSupport (fun x => ∑ i ∈ Finset.range N, g i x) ∧
      tsupport (fun x => ∑ i ∈ Finset.range N, g i x) ⊆ (D : Set (Fin n → ℝ)) ∧
      ∀ x, 0 ≤ ∑ i ∈ Finset.range N, g i x) ∧
      PR5_energy D p (fun x => ∑ i ∈ Finset.range N, g i x) ≤
        ∑ i ∈ Finset.range N, PR5_energy D p (g i) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨⟨contDiff_const, HasCompactSupport.zero, ?_, fun _ => le_rfl⟩, ?_⟩
    · rw [show (fun _ : Fin n → ℝ => (0 : ℝ)) = 0 from rfl, tsupport_zero]
      exact Set.empty_subset _
    · have e : PR5_grad (fun _ : Fin n → ℝ => (0 : ℝ)) = 0 := by
        funext x
        ext i
        simp [PR5_grad, smoothGradient]
      rw [PR5_energy, e, eLpNorm_zero]
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ⟨PR5_adm_add ih.1 (hg N), (PR5_energy_add ih.1.1 (hg N).1).trans (by gcongr; exact ih.2)⟩

/-- The gradient energy of a smooth test equals the gradient norm of its graph element. -/
theorem PR5_energy_eq {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (y : SobolevSpace D p) {φ : (Fin n → ℝ) → ℝ}
    (hg : (fun x => WithLp.ofLp (y.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)) :
    PR5_energy D p φ = ENNReal.ofReal ‖y.grad‖ := by
  rw [ofReal_norm, Lp.eNorm_def, PR5_energy]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hg] with x hx
  exact WithLp.ofLp_injective _ ((ofLp_smoothGradient φ x).trans hx.symm)

/-- The gradient energy of a difference of smooth tests. -/
theorem PR5_energy_sub {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (a b : SobolevSpace D p) {φ ψ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (ha : (fun x => WithLp.ofLp (a.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1))
    (hb : (fun x => WithLp.ofLp (b.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ ψ x (Pi.single i 1)) :
    PR5_energy D p (fun x => φ x - ψ x) = ENNReal.ofReal ‖(a - b).grad‖ := by
  refine PR5_energy_eq (a - b) ?_
  have e : (a - b).grad = a.grad - b.grad := rfl
  filter_upwards [Lp.coeFn_sub a.grad b.grad, ha, hb] with x h0 h1 h2
  rw [e, h0, Pi.sub_apply, WithLp.ofLp_sub, h1, h2]
  funext i
  rw [show (fun x => φ x - ψ x) = φ - ψ from rfl,
    fderiv_sub (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  simp

/-- The gradient part of the graph norm. -/
theorem PR5_norm_grad_le {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (a : SobolevSpace D p) : ‖a.grad‖ ≤ ‖a‖ :=
  WithLp.norm_snd_le (x := a.1)

/-- The tail estimate for a sequence with summable consecutive differences. -/
theorem PR5_tail {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) {j : ℕ}
    (hd : ∀ m, j ≤ m → |a (m + 1) - a m| ≤ (1 / 2 : ℝ) ^ m) :
    |L - a j| ≤ 2 * (1 / 2 : ℝ) ^ j := by
  have hb : ∀ m, j ≤ m → |a m - a j| ≤ 2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h1 := hd m hm
      have h2 := abs_sub_le (a (m + 1)) (a m) (a j)
      rw [pow_succ]
      linarith
  have hlim : Tendsto (fun m => |a m - a j|) atTop (𝓝 |L - a j|) := (ha.sub_const (a j)).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop j] with m hm
  have h0 : 0 ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
  linarith [hb m hm]

/-- Polarity is inherited by subsets. -/
theorem PR5_isPolar_mono {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {S T : Set (Fin n → ℝ)}
    (hS : IsPolar p S) (hTS : T ⊆ S) : IsPolar p T := by
  unfold IsPolar at hS ⊢
  refine le_antisymm ?_ zero_le
  rw [← hS]
  unfold capacity
  exact iInf_mono fun w => iInf_mono' fun h =>
    ⟨⟨h.choose, h.choose_spec.1, hTS.trans h.choose_spec.2.1, h.choose_spec.2.2⟩, le_rfl⟩

/-- A continuous function equal a.e. to `u` is a quasi continuous representative of `u`. -/
theorem PR5_rep_of_continuous {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {u : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p} {φ : (Fin n → ℝ) → ℝ}
    (hφ : Continuous φ) (h : φ =ᵐ[volume] u.value) : IsQuasiContinuousRep p u φ := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos Fact.out
  refine ⟨fun ε hε => ⟨∅, isOpen_empty, ?_, hφ.continuousOn⟩, h⟩
  calc capacity p (∅ : Set (Fin n → ℝ))
      ≤ ENNReal.ofReal (‖(0 : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)‖ ^ p) := by
        unfold capacity
        exact iInf_le_of_le 0 (iInf_le_of_le ⟨∅, isOpen_empty, subset_rfl, by simp⟩ le_rfl)
    _ = 0 := by simp [Real.zero_rpow hp0.ne']
    _ < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε

/-- Indicators of functions equal a.e. on `s` are equal a.e. -/
theorem PR5_indicator_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) {f g : α → ℝ} (h : f =ᵐ[μ.restrict s] g) :
    s.indicator f =ᵐ[μ] s.indicator g := by
  have h' := (ae_restrict_iff' hs).1 h
  filter_upwards [h'] with x hx
  by_cases hxs : x ∈ s
  · simp [Set.indicator_of_mem hxs, hx hxs]
  · simp [Set.indicator_of_notMem hxs]

/-- The grad part of `y` is within `‖y - w‖` of that of `w`. -/
theorem PR5_norm_grad_le_add {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (y w : zeroTraceSubspace D p) :
    ‖(y : SobolevSpace D p).grad‖ ≤ ‖(w : SobolevSpace D p).grad‖ + ‖y - w‖ := by
  have e : ((y : SobolevSpace D p) - w).grad =
      (y : SobolevSpace D p).grad - (w : SobolevSpace D p).grad := rfl
  have h1 : ‖((y : SobolevSpace D p) - w).grad‖ ≤ ‖y - w‖ := PR5_norm_grad_le _
  have h2 := norm_le_norm_add_norm_sub' (y : SobolevSpace D p).grad (w : SobolevSpace D p).grad
  rw [← e] at h2
  linarith

private theorem PR5_softened_energy_bound {n : ℕ} {p : ℝ}
    {D : TopologicalSpace.Opens (Fin n → ℝ)} {g φ : ℕ → (Fin n → ℝ) → ℝ}
    (hgs : ∀ m, PR5_energy D p (g m) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1))⁻¹ *
        PR5_energy D p (fun x => φ (m + 1) x - φ m x))
    (he1 : ∀ m, PR5_energy D p (fun x => φ (m + 1) x - φ m x) ≤
      ENNReal.ofReal (2 * (1 / 4 : ℝ) ^ m)) :
    ∀ m, PR5_energy D p (g m) ≤ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ m) := fun m => by
  calc PR5_energy D p (g m)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1))⁻¹ *
          PR5_energy D p (fun x => φ (m + 1) x - φ m x) := hgs m
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1))⁻¹ * ENNReal.ofReal (2 * (1 / 4 : ℝ) ^ m) := by
        gcongr
        exact he1 m
    _ = ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ m) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity))]
        congr 1
        rw [show (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m by
          rw [← mul_pow]; norm_num, pow_succ]
        field_simp
        ring

/-- The estimate at a fixed scale `j ≥ 3`. The approximants `φ m` have gradient energies close to
`a` and fast decaying differences; off two sets of vanishing condenser capacity they converge to
`f ≥ 1` on `E`. Off the open set where some late softened difference exceeds one they converge
uniformly, so on `E` the softened late approximant, rescaled, is `≥ 1` on an open set; the sum
of the softened tests is admissible for every compact subset of the union of all these open
sets. -/
theorem PR5_key {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {D : TopologicalSpace.Opens (Fin n → ℝ)} {E S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : condenser D p S₁ = 0) (h₂ : condenser D p S₂ = 0)
    {φ : ℕ → (Fin n → ℝ) → ℝ}
    (hφ : ∀ m, ContDiff ℝ ∞ (φ m) ∧ HasCompactSupport (φ m) ∧
      tsupport (φ m) ⊆ (D : Set (Fin n → ℝ)))
    {a : ℝ} (ha : 0 ≤ a)
    (he0 : ∀ m, PR5_energy D p (φ m) ≤ ENNReal.ofReal (a + (1 / 4 : ℝ) ^ m))
    (he1 : ∀ m, PR5_energy D p (fun x => φ (m + 1) x - φ m x) ≤
      ENNReal.ofReal (2 * (1 / 4 : ℝ) ^ m))
    {f : (Fin n → ℝ) → ℝ}
    (hE : ∀ x ∈ E, x ∈ S₁ ∨ x ∈ S₂ ∨ (1 ≤ f x ∧ Tendsto (fun m => φ m x) atTop (𝓝 (f x))))
    {j : ℕ} (hj : 3 ≤ j) :
    condenser D p E ≤ ENNReal.ofReal ((1 - 4 * (1 / 2 : ℝ) ^ j)⁻¹ * (a + (1 / 4 : ℝ) ^ j) +
      12 * (1 / 2 : ℝ) ^ j) ^ p := by
  have hp0 : 0 < p := by linarith
  have hr0 : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hr8 : (1 / 2 : ℝ) ^ j ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = 1 / 8 := by norm_num
  have hq : 0 < 1 - 4 * (1 / 2 : ℝ) ^ j := by linarith
  set c₀ : ℝ := (1 - 4 * (1 / 2 : ℝ) ^ j)⁻¹ with hc₀def
  have hc₀ : 0 < c₀ := inv_pos.2 hq
  -- the softened differences
  have hψ : ∀ m, ContDiff ℝ ∞ (fun x => φ (m + 1) x - φ m x) ∧
      HasCompactSupport (fun x => φ (m + 1) x - φ m x) ∧
      tsupport (fun x => φ (m + 1) x - φ m x) ⊆ (D : Set (Fin n → ℝ)) := fun m =>
    ⟨(hφ (m + 1)).1.sub (hφ m).1, (hφ (m + 1)).2.1.sub (hφ m).2.1,
      (tsupport_sub _ _).trans (Set.union_subset (hφ (m + 1)).2.2 (hφ m).2.2)⟩
  set g : ℕ → (Fin n → ℝ) → ℝ := fun m =>
    PR5_soft ((1 / 2 : ℝ) ^ (m + 1))⁻¹ ((1 / 2 : ℝ) ^ (m + 1)) (fun x => φ (m + 1) x - φ m x)
    with hgdef
  have hgs := fun m => PR5_soft_spec (D := D) (p := p) (hψ m).1 (hψ m).2.1 (hψ m).2.2
    (inv_nonneg.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 1)))
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 1))
  have hge := PR5_softened_energy_bound (fun m => (hgs m).2.2) he1
  have hgle : ∀ m x, g m x ≤ 1 → |φ (m + 1) x - φ m x| ≤ (1 / 2 : ℝ) ^ m := fun m x hx => by
    have hδ : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have h3 := ((hgs m).2.1 x).trans hx
    rw [inv_mul_le_iff₀ hδ, mul_one] at h3
    rw [pow_succ] at h3
    linarith
  have hUo : ∀ m, IsOpen {x | 1 < g m x} := fun m =>
    isOpen_lt continuous_const (hgs m).1.1.continuous
  have hUD : ∀ m, {x | 1 < g m x} ⊆ (D : Set (Fin n → ℝ)) := fun m x hx =>
    (hgs m).1.2.2.1 (subset_tsupport _ (lt_trans one_pos hx).ne')
  -- the softened late approximant
  set g₀ := PR5_soft c₀ ((1 / 2 : ℝ) ^ j) (φ j) with hg₀def
  have hg₀s := PR5_soft_spec (D := D) (p := p) (hφ j).1 (hφ j).2.1 (hφ j).2.2 hc₀.le hr0
  have hG₁o : IsOpen {x | 1 < g₀ x} := isOpen_lt continuous_const hg₀s.1.1.continuous
  have hG₁D : {x | 1 < g₀ x} ⊆ (D : Set (Fin n → ℝ)) := fun x hx =>
    hg₀s.1.2.2.1 (subset_tsupport _ (lt_trans one_pos hx).ne')
  -- the exceptional open sets
  have hcpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ^ p :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr0) ENNReal.ofReal_ne_top
  obtain ⟨G₃, hG₃o, hSG₃, hG₃D, hG₃⟩ := PR5_exists_open h₁ hcpos
  obtain ⟨G₄, hG₄o, hSG₄, hG₄D, hG₄⟩ := PR5_exists_open h₂ hcpos
  -- `E` is covered
  have hEG : E ⊆ ({x | 1 < g₀ x} ∪ ⋃ i, {x | 1 < g (j + i) x}) ∪ (G₃ ∪ G₄) := by
    intro x hx
    rcases hE x hx with hx1 | hx2 | ⟨hfx, htx⟩
    · exact Or.inr (Or.inl (hSG₃ hx1))
    · exact Or.inr (Or.inr (hSG₄ hx2))
    · by_cases hU : ∃ i, 1 < g (j + i) x
      · obtain ⟨i, hi⟩ := hU
        exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩))
      · simp only [not_exists, not_lt] at hU
        refine Or.inl (Or.inl ?_)
        have hd : ∀ m, j ≤ m → |φ (m + 1) x - φ m x| ≤ (1 / 2 : ℝ) ^ m := fun m hm => by
          refine hgle m x ?_
          have := hU (m - j)
          rwa [Nat.add_sub_cancel' hm] at this
        have ht := PR5_tail htx hd
        have hφx : 1 - 2 * (1 / 2 : ℝ) ^ j ≤ |φ j x| := by
          have h3 := (abs_le.1 ht).2
          linarith [le_abs_self (φ j x)]
        have hc1 : c₀ * (1 - 4 * (1 / 2 : ℝ) ^ j) = 1 := inv_mul_cancel₀ hq.ne'
        have h4 : c₀ * (1 - 3 * (1 / 2 : ℝ) ^ j) = 1 + c₀ * (1 / 2 : ℝ) ^ j := by
          linear_combination hc1
        have h5 : c₀ * (1 - 3 * (1 / 2 : ℝ) ^ j) ≤ c₀ * (|φ j x| - (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (by linarith) hc₀.le
        have h6 : 0 < c₀ * (1 / 2 : ℝ) ^ j := mul_pos hc₀ hr0
        change 1 < g₀ x
        linarith [hg₀s.2.1 x]
  have hAo : ∀ N : ℕ, IsOpen ({x | 1 < g₀ x} ∪ ⋃ (i : ℕ) (_ : i < N), {x | 1 < g (j + i) x}) :=
    fun N => hG₁o.union (isOpen_iUnion fun i => isOpen_iUnion fun _ => hUo (j + i))
  unfold condenser
  refine iInf_le_of_le _ (iInf_le_of_le ((hG₁o.union (isOpen_iUnion fun i => hUo (j + i))).union
    (hG₃o.union hG₄o)) (iInf_le_of_le hEG (iInf_le_of_le (Set.union_subset (Set.union_subset hG₁D
      (Set.iUnion_subset fun i => hUD (j + i))) (Set.union_subset hG₃D hG₄D)) ?_)))
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hKG => ?_
  -- a finite part of the cover
  set V : ℕ → Set (Fin n → ℝ) := fun N =>
    ({x | 1 < g₀ x} ∪ ⋃ (i : ℕ) (_ : i < N), {x | 1 < g (j + i) x}) ∪ (G₃ ∪ G₄) with hVdef
  have hVm : Monotone V := by
    intro N M hNM x hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hx
      exact Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨i, lt_of_lt_of_le hi hNM, hxi⟩))
    · exact Or.inr hx
  have hKV : K ⊆ ⋃ N, V N := by
    intro x hx
    rcases hKG hx with (hx | hx) | hx
    · exact Set.mem_iUnion.2 ⟨0, Or.inl (Or.inl hx)⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨i + 1, Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨i, Nat.lt_succ_self i,
          hi⟩))⟩
    · exact Set.mem_iUnion.2 ⟨0, Or.inr hx⟩
  obtain ⟨N, hN⟩ := hK.elim_directed_cover V (fun N => (hAo N).union (hG₃o.union hG₄o)) hKV
    hVm.directed_le
  obtain ⟨Ka, Kb, hKa, hKb, hKaA, hKbB, rfl⟩ :=
    hK.binary_compact_cover (hAo N) (hG₃o.union hG₄o) hN
  obtain ⟨K₃, K₄, hK₃, hK₄, hK₃G, hK₄G, rfl⟩ := hKb.binary_compact_cover hG₃o hG₄o hKbB
  obtain ⟨χ₃, hχ₃, hχ₃c, hχ₃s, ⟨O₃, hO₃o, hKO₃, hO₃D, hχ₃1⟩, hχ₃e⟩ :=
    PR5_exists_test (hG₃ K₃ hK₃ hK₃G)
  obtain ⟨χ₄, hχ₄, hχ₄c, hχ₄s, ⟨O₄, hO₄o, hKO₄, hO₄D, hχ₄1⟩, hχ₄e⟩ :=
    PR5_exists_test (hG₄ K₄ hK₄ hK₄G)
  have hχ₃e' : PR5_energy D p χ₃ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
    ((ENNReal.rpow_lt_rpow_iff hp0).1 hχ₃e).le
  have hχ₄e' : PR5_energy D p χ₄ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
    ((ENNReal.rpow_lt_rpow_iff hp0).1 hχ₄e).le
  -- the combined test
  have hg₃s := PR5_soft_spec (D := D) (p := p) hχ₃ hχ₃c hχ₃s (c := 2) (δ := 1 / 2)
    (by norm_num) (by norm_num)
  have hg₄s := PR5_soft_spec (D := D) (p := p) hχ₄ hχ₄c hχ₄s (c := 2) (δ := 1 / 2)
    (by norm_num) (by norm_num)
  have hWs := PR5_sum (D := D) (p := p) (fun i => g (j + i)) (fun i => (hgs (j + i)).1) N
  set W : (Fin n → ℝ) → ℝ := fun x => ∑ i ∈ Finset.range N, g (j + i) x with hWdef
  set g₃ := PR5_soft 2 (1 / 2) χ₃ with hg₃def
  set g₄ := PR5_soft 2 (1 / 2) χ₄ with hg₄def
  have hA2 := PR5_adm_add hg₀s.1 hWs.1
  have hA3 := PR5_adm_add hA2 hg₃s.1
  have hA4 := PR5_adm_add hA3 hg₄s.1
  have hO : ∃ O : Set (Fin n → ℝ), IsOpen O ∧ Ka ∪ (K₃ ∪ K₄) ⊆ O ∧
      O ⊆ (D : Set (Fin n → ℝ)) ∧ ∀ x ∈ O, 1 ≤ g₀ x + W x + g₃ x + g₄ x := by
    refine ⟨({x | 1 < g₀ x} ∪ ⋃ (i : ℕ) (_ : i < N), {x | 1 < g (j + i) x}) ∪ (O₃ ∪ O₄),
      (hAo N).union (hO₃o.union hO₄o), Set.union_subset_union hKaA
        (Set.union_subset_union hKO₃ hKO₄), Set.union_subset (Set.union_subset hG₁D
          (Set.iUnion₂_subset fun i _ => hUD (j + i))) (Set.union_subset hO₃D hO₄D), ?_⟩
    have h0 : ∀ x, 0 ≤ g₀ x := hg₀s.1.2.2.2
    have hW0 : ∀ x, 0 ≤ W x := hWs.1.2.2.2
    have h30 : ∀ x, 0 ≤ g₃ x := hg₃s.1.2.2.2
    have h40 : ∀ x, 0 ≤ g₄ x := hg₄s.1.2.2.2
    intro x hx
    rcases hx with (hx | hx) | hx | hx
    · have : 1 < g₀ x := hx
      linarith [hW0 x, h30 x, h40 x]
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hx
      have h1 : g (j + i) x ≤ W x :=
        Finset.single_le_sum (f := fun i => g (j + i) x) (fun i _ => (hgs (j + i)).1.2.2.2 x)
          (Finset.mem_range.2 hi)
      have : 1 < g (j + i) x := hxi
      linarith [h0 x, h30 x, h40 x]
    · have h1 := hg₃s.2.1 x
      have h2 := hχ₃1 x hx
      have h3 := le_abs_self (χ₃ x)
      linarith [h0 x, hW0 x, h40 x]
    · have h1 := hg₄s.2.1 x
      have h2 := hχ₄1 x hx
      have h3 := le_abs_self (χ₄ x)
      linarith [h0 x, hW0 x, h30 x]
  have hg₀e : PR5_energy D p g₀ ≤ ENNReal.ofReal (c₀ * (a + (1 / 4 : ℝ) ^ j)) := by
    calc PR5_energy D p g₀ ≤ ENNReal.ofReal c₀ * PR5_energy D p (φ j) := hg₀s.2.2
      _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal (a + (1 / 4 : ℝ) ^ j) := by gcongr; exact he0 j
      _ = _ := (ENNReal.ofReal_mul hc₀.le).symm
  have hWe : PR5_energy D p W ≤ ENNReal.ofReal (8 * (1 / 2 : ℝ) ^ j) := by
    calc PR5_energy D p W ≤ ∑ i ∈ Finset.range N, PR5_energy D p (g (j + i)) := hWs.2
      _ ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ (j + i)) :=
          Finset.sum_le_sum fun i _ => hge (j + i)
      _ = ENNReal.ofReal (∑ i ∈ Finset.range N, 4 * (1 / 2 : ℝ) ^ (j + i)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
      _ ≤ ENNReal.ofReal (8 * (1 / 2 : ℝ) ^ j) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hs := sum_geometric_two_le N
          calc ∑ i ∈ Finset.range N, 4 * (1 / 2 : ℝ) ^ (j + i)
              = 4 * (1 / 2 : ℝ) ^ j * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [pow_add]
                ring
            _ ≤ 4 * (1 / 2 : ℝ) ^ j * 2 := by gcongr
            _ = 8 * (1 / 2 : ℝ) ^ j := by ring
  have hg₃e : PR5_energy D p g₃ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) := by
    calc PR5_energy D p g₃ ≤ ENNReal.ofReal 2 * PR5_energy D p χ₃ := hg₃s.2.2
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by gcongr
      _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm
  have hg₄e : PR5_energy D p g₄ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) := by
    calc PR5_energy D p g₄ ≤ ENNReal.ofReal 2 * PR5_energy D p χ₄ := hg₄s.2.2
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by gcongr
      _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm
  have hΦe : PR5_energy D p (fun x => g₀ x + W x + g₃ x + g₄ x) ≤
      ENNReal.ofReal (c₀ * (a + (1 / 4 : ℝ) ^ j) + 12 * (1 / 2 : ℝ) ^ j) := by
    have ha0 : 0 ≤ c₀ * (a + (1 / 4 : ℝ) ^ j) := mul_nonneg hc₀.le (add_nonneg ha (by positivity))
    calc PR5_energy D p (fun x => g₀ x + W x + g₃ x + g₄ x)
        ≤ PR5_energy D p (fun x => g₀ x + W x + g₃ x) + PR5_energy D p g₄ :=
          PR5_energy_add hA3.1 hg₄s.1.1
      _ ≤ PR5_energy D p (fun x => g₀ x + W x) + PR5_energy D p g₃ + PR5_energy D p g₄ := by
          gcongr
          exact PR5_energy_add hA2.1 hg₃s.1.1
      _ ≤ PR5_energy D p g₀ + PR5_energy D p W + PR5_energy D p g₃ + PR5_energy D p g₄ := by
          gcongr
          exact PR5_energy_add hg₀s.1.1 hWs.1.1
      _ ≤ ENNReal.ofReal (c₀ * (a + (1 / 4 : ℝ) ^ j)) + ENNReal.ofReal (8 * (1 / 2 : ℝ) ^ j) +
            ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) + ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) := by
          gcongr
      _ = ENNReal.ofReal (c₀ * (a + (1 / 4 : ℝ) ^ j) + 12 * (1 / 2 : ℝ) ^ j) := by
          rw [← ENNReal.ofReal_add ha0 (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  exact (PR5_smoothCost_le hA4.1 hA4.2.1 hA4.2.2.1 hO).trans
    (ENNReal.rpow_le_rpow hΦe hp0.le)

end PR5Helpers

/-- On a bounded open `D`, if a quasi continuous representative `f` of the zero extension of
`w ∈ W^{1,p}_0(D)` is `≥ 1` quasi everywhere on `E ⊆ D`, then the condenser capacity of `E` in
`D` is at most `∫_D |Dw|^p`. -/
theorem condenser_le_of_qe_one {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ)))
    {E : Set (Fin n → ℝ)} (hED : E ⊆ (D : Set (Fin n → ℝ))) (w : zeroTraceSubspace D p)
    (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (hwExt : wExt.value =ᵐ[volume]
      (D : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace D p).value)
    {f : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousRep p wExt f)
    (h1 : QuasiEverywhereOn p E (fun x => 1 ≤ f x)) :
    condenser D p E ≤ ENNReal.ofReal (‖(w : SobolevSpace D p).grad‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  -- smooth zero-trace approximants and their zero extensions
  obtain ⟨φ₀, z₀, hφz₀, hz₀⟩ := exists_tendsto_smoothTest D p w
  obtain ⟨Z, hZ⟩ := exists_zeroExtension D p
  have hrep : ∀ j, IsQuasiContinuousRep p (Z (z₀ j)) (φ₀ j) := fun j => by
    refine PR5_rep_of_continuous (hφz₀ j).1.continuous ?_
    have h2 := PR5_indicator_ae D.isOpen.measurableSet (hφz₀ j).2.2.2.1
    rw [Set.indicator_eq_self.2 ((subset_tsupport _).trans (hφz₀ j).2.2.1)] at h2
    exact ((hZ (z₀ j)).1.trans h2).symm
  have hfrep : IsQuasiContinuousRep p (Z w) f :=
    ⟨hf.1, hf.2.trans (hwExt.trans (hZ w).1.symm)⟩
  have hZt : Tendsto (fun j => Z (z₀ j)) atTop (𝓝 (Z w)) := (Z.continuous.tendsto w).comp hz₀
  -- a subsequence converging to `f` quasi everywhere, then a fast one
  obtain ⟨k, hk, hqe⟩ := exists_subseq_qe_tendsto hn hp hZt hfrep hrep
  have hev : ∀ j : ℕ, ∀ᶠ m in atTop, ‖z₀ (k m) - w‖ < (1 / 4 : ℝ) ^ j := fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (hz₀.comp hk.tendsto_atTop)).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨σ, hσ, hσj⟩ := Filter.extraction_forall_of_eventually hev
  -- the energy bounds
  have he0 : ∀ m, PR5_energy D p (φ₀ (k (σ m))) ≤
      ENNReal.ofReal (‖(w : SobolevSpace D p).grad‖ + (1 / 4 : ℝ) ^ m) := fun m => by
    rw [PR5_energy_eq _ (hφz₀ (k (σ m))).2.2.2.2]
    refine ENNReal.ofReal_le_ofReal ((PR5_norm_grad_le_add _ w).trans ?_)
    linarith [hσj m]
  have he1 : ∀ m, PR5_energy D p (fun x => φ₀ (k (σ (m + 1))) x - φ₀ (k (σ m)) x) ≤
      ENNReal.ofReal (2 * (1 / 4 : ℝ) ^ m) := fun m => by
    rw [PR5_energy_sub _ _ (hφz₀ _).1 (hφz₀ _).1 (hφz₀ (k (σ (m + 1)))).2.2.2.2
      (hφz₀ (k (σ m))).2.2.2.2]
    refine ENNReal.ofReal_le_ofReal ((PR5_norm_grad_le _).trans ?_)
    have h1 : ‖((z₀ (k (σ (m + 1))) : SobolevSpace D p) - z₀ (k (σ m)))‖ ≤
        ‖z₀ (k (σ (m + 1))) - w‖ + ‖z₀ (k (σ m)) - w‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (z₀ (k (σ (m + 1)))) w (z₀ (k (σ m)))
      rw [norm_sub_rev w] at this
      exact this
    have h2 : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
    linarith [hσj (m + 1), hσj m]
  -- the two exceptional sets have vanishing condenser capacity
  have hS₁ : condenser D p {x | x ∈ E ∧ ¬ 1 ≤ f x} = 0 :=
    (condenser_eq_zero_iff hn hp D hD (E := {x | x ∈ E ∧ ¬ 1 ≤ f x}) fun x hx =>
      hED hx.1).2 h1
  have hS₂ : condenser D p {x | x ∈ (D : Set (Fin n → ℝ)) ∧
      ¬ Tendsto (fun j => φ₀ (k j) x) atTop (𝓝 (f x))} = 0 :=
    (condenser_eq_zero_iff hn hp D hD (E := {x | x ∈ (D : Set (Fin n → ℝ)) ∧
      ¬ Tendsto (fun j => φ₀ (k j) x) atTop (𝓝 (f x))}) fun x hx => hx.1).2
      (PR5_isPolar_mono hqe fun x hx => ⟨Set.mem_univ x, hx.2⟩)
  have hE : ∀ x ∈ E, x ∈ {x | x ∈ E ∧ ¬ 1 ≤ f x} ∨
      x ∈ {x | x ∈ (D : Set (Fin n → ℝ)) ∧ ¬ Tendsto (fun j => φ₀ (k j) x) atTop (𝓝 (f x))} ∨
      (1 ≤ f x ∧ Tendsto (fun m => φ₀ (k (σ m)) x) atTop (𝓝 (f x))) := by
    intro x hx
    by_cases h1x : 1 ≤ f x
    · by_cases htx : Tendsto (fun j => φ₀ (k j) x) atTop (𝓝 (f x))
      · exact Or.inr (Or.inr ⟨h1x, htx.comp hσ.tendsto_atTop⟩)
      · exact Or.inr (Or.inl ⟨hED hx, htx⟩)
    · exact Or.inl ⟨hx, h1x⟩
  have hkey : ∀ j, 3 ≤ j → condenser D p E ≤ ENNReal.ofReal ((1 - 4 * (1 / 2 : ℝ) ^ j)⁻¹ *
      (‖(w : SobolevSpace D p).grad‖ + (1 / 4 : ℝ) ^ j) + 12 * (1 / 2 : ℝ) ^ j) ^ p :=
    fun j hj => PR5_key hp hS₁ hS₂ (φ := fun m => φ₀ (k (σ m)))
      (fun m => ⟨(hφz₀ _).1, (hφz₀ _).2.1, (hφz₀ _).2.2.1⟩) (norm_nonneg _) he0 he1 hE hj
  -- let `j → ∞`
  have t2 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t4 : Tendsto (fun j : ℕ => (1 / 4 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t : Tendsto (fun j : ℕ => (1 - 4 * (1 / 2 : ℝ) ^ j)⁻¹ *
      (‖(w : SobolevSpace D p).grad‖ + (1 / 4 : ℝ) ^ j) + 12 * (1 / 2 : ℝ) ^ j) atTop
      (𝓝 ‖(w : SobolevSpace D p).grad‖) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub (t2.const_mul 4)).inv₀
      (by norm_num)).mul ((tendsto_const_nhds (x := ‖(w : SobolevSpace D p).grad‖)).add t4)
      |>.add (t2.const_mul 12)
    simpa using this
  have hlim := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
    ((ENNReal.continuous_ofReal.tendsto _).comp t)
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨3, fun j hj => hkey j hj⟩)

end PLaplace.Capacity

end
