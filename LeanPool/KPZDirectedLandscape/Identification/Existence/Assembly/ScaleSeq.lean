/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Existence.Assembly.Blocks
public import LeanPool.KPZDirectedLandscape.Identification.Existence.Assembly.RowReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumFiniteMetricReconstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The scale `ε = N^{−2/3}` and the rounding of rows

Along `ε_N = N^{−2/3}` NQR's time `ε^{−3/2} r` is `N r`, the time scale of DOV's readout at scale
`N`. This file proves that for a one-sided wedge NQR's blocks are eventually ordered, that the
observation rows lie above every block start and decrease in the observation point, and that the
grid points between the first rows of the blocks and the observation rows converge to the points
`(s, 0; ξ_i, r)` of the landscape domain.
-/

public section

open Filter Set PathLaws.DL PathLaws.DL.Draft
open scoped Topology

namespace KPZIdentification.Existence.Assembly

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel

/-- The unit `N^{1/3}` of heights at scale `N`. -/
@[expose] noncomputable def nqrCube (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)

/-- The scale `ε_N = N^{−2/3}` (with `N` replaced by `1` if `N = 0`). -/
@[expose] noncomputable def nqrEps (N : ℕ) : TASEP.Positive :=
  ⟨((max N 1 : ℕ) : ℝ) ^ (-(2 / 3) : ℝ), Real.rpow_pos_of_pos (by positivity) _⟩

theorem nqrCube_pos {N : ℕ} (hN : 1 ≤ N) : 0 < nqrCube N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem nqrCube_pow_three (N : ℕ) : nqrCube N ^ 3 = N := by
  unfold nqrCube
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

theorem tendsto_nqrCube : Tendsto nqrCube atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop

private theorem nqrEps_rpow {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    (nqrEps N).val ^ a = (N : ℝ) ^ (-(2 / 3) * a) := by
  change (((max N 1 : ℕ) : ℝ) ^ (-(2 / 3) : ℝ)) ^ a = _
  rw [max_eq_left hN, ← Real.rpow_mul (Nat.cast_nonneg N)]

theorem nqrEps_time {N : ℕ} (hN : 1 ≤ N) : (nqrEps N).val ^ (-(3 / 2) : ℝ) = N := by
  rw [nqrEps_rpow hN]
  norm_num

theorem nqrEps_height {N : ℕ} (hN : 1 ≤ N) : (nqrEps N).val ^ (-(1 / 2) : ℝ) = nqrCube N := by
  rw [nqrEps_rpow hN]
  unfold nqrCube
  norm_num

theorem nqrEps_inv {N : ℕ} (hN : 1 ≤ N) : (nqrEps N).val⁻¹ = nqrCube N ^ 2 := by
  rw [← Real.rpow_neg_one, nqrEps_rpow hN]
  unfold nqrCube
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

theorem tendsto_nqrEps : Tendsto nqrEps atTop KPZFixedPoint.positiveAtZero := by
  unfold KPZFixedPoint.positiveAtZero
  rw [tendsto_comap_iff, tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun N => (nqrEps N).property⟩
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
  simp only [Function.comp_apply, nqrEps, max_eq_left hN]

/-- NQR's observation row `⌈ε^{−3/2} r − 2ε^{−1} x⌉`, before the relabelling. -/
@[expose] noncomputable def nqrObsRow (ε : TASEP.Positive) (r x : ℝ) : ℕ :=
  (⌈ε.val ^ (-(3 / 2) : ℝ) * r - 2 * ε.val⁻¹ * x⌉).toNat

/-- A finite family of lower bounds on `N^{1/3}` holds eventually. -/
private theorem eventually_le_nqrCube {ι : Type*} [Finite ι] (K : ι → ℝ) :
    ∀ᶠ N in atTop, ∀ i, K i ≤ nqrCube N :=
  eventually_all.mpr fun i => tendsto_nqrCube.eventually_ge_atTop (K i)

/-- For a one-sided wedge NQR's blocks are eventually nonempty and ordered. -/
theorem eventually_wedgeBlocksOrdered (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0) :
    ∀ᶠ N in atTop, WedgeBlocksOrdered h (nqrEps N) := by
  filter_upwards [eventually_ge_atTop 1, tendsto_nqrCube.eventually_ge_atTop 1,
    eventually_le_nqrCube fun p : h.sites × h.sites => 1 / (2 * (p.1.val - p.2.val)),
    eventually_le_nqrCube fun p : h.sites × h.sites =>
      (nqrWedgeHeight h p.1 - nqrWedgeHeight h p.2) / (2 * (p.1.val - p.2.val))]
    with N hN hB h1 h2
  have hB0 := nqrCube_pos hN
  refine ⟨fun s hs s' hs' hlt => ?_, fun s hs s' hs' hlt => ?_⟩
  · have hd : 0 < 2 * (s - s') := by linarith
    have hK := (div_le_iff₀ hd).mp (h1 (⟨s, hs⟩, ⟨s', hs'⟩))
    have hs0 := hh ⟨s, hs⟩
    have hgap : 1 ≤ nqrCube N ^ 2 * (2 * (s - s')) := by nlinarith
    have h0 : (0 : ℝ) ≤ -2 * nqrCube N ^ 2 * s := by
      have : 0 ≤ nqrCube N ^ 2 * (-s) := mul_nonneg (sq_nonneg _) (by simpa using hs0)
      linarith
    rw [nqrWedgeRow_eq, nqrWedgeRow_eq, nqrEps_inv hN]
    have hc : ⌈-2 * nqrCube N ^ 2 * s⌉ + 1 ≤ ⌈-2 * nqrCube N ^ 2 * s'⌉ := by
      rw [← Int.ceil_add_one]
      exact Int.ceil_mono (by linarith)
    have hc0 : 0 ≤ ⌈-2 * nqrCube N ^ 2 * s⌉ := Int.ceil_nonneg h0
    omega
  · have hd : 0 < 2 * (s - s') := by linarith
    have hK := (div_le_iff₀ hd).mp (h2 (⟨s, hs⟩, ⟨s', hs'⟩))
    unfold wedgeBlockValue
    rw [nqrEps_inv hN, nqrEps_height hN]
    nlinarith [mul_le_mul_of_nonneg_left hK hB0.le]

/-- The rounding error of a block start row is in `[0, 1]`. -/
theorem nqrWedgeRow_error {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≤ 0) :
    |(nqrWedgeRow (nqrEps N) s : ℝ) + 2 * nqrCube N ^ 2 * s| ≤ 1 := by
  rw [nqrWedgeRow_eq, nqrEps_inv hN]
  have h0 : (0 : ℝ) ≤ -2 * nqrCube N ^ 2 * s := by
    have : 0 ≤ nqrCube N ^ 2 * (-s) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hc : (((⌈-2 * nqrCube N ^ 2 * s⌉).toNat : ℕ) : ℝ) = (⌈-2 * nqrCube N ^ 2 * s⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg h0)
  rw [hc, abs_le]
  constructor <;> linarith [Int.le_ceil (-2 * nqrCube N ^ 2 * s),
    Int.ceil_lt_add_one (-2 * nqrCube N ^ 2 * s)]

/-- The observation rows lie above all block starts, decrease in the observation point, and have
rounding error in `[0, 1]`. -/
theorem eventually_nqrObsRow {m : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0) {r : ℝ}
    (hr : 0 < r) (x : Fin m → ℝ) (hx : StrictMono x) :
    ∀ᶠ N in atTop,
      (∀ i, ∀ s ∈ h.sites, nqrWedgeRow (nqrEps N) s < nqrObsRow (nqrEps N) r (x i)) ∧
      (∀ i j, i < j → nqrObsRow (nqrEps N) r (x j) < nqrObsRow (nqrEps N) r (x i)) ∧
      ∀ i, |(nqrObsRow (nqrEps N) r (x i) : ℝ) - (N * r - 2 * nqrCube N ^ 2 * x i)| ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1, tendsto_nqrCube.eventually_ge_atTop 1,
    eventually_le_nqrCube fun p : Fin m × h.sites => (1 + 2 * (x p.1 - p.2.val)) / r,
    eventually_le_nqrCube fun p : Fin m × Fin m => 1 / (2 * (x p.2 - x p.1))]
    with N hN hB h1 h2
  have hN3 := nqrCube_pow_three N
  set B := nqrCube N with hBdef
  let Q : Fin m → ℤ := fun i => ⌈(N : ℝ) * r - 2 * B ^ 2 * x i⌉
  have hQ (i : Fin m) : nqrObsRow (nqrEps N) r (x i) = (Q i).toNat := by
    unfold nqrObsRow
    rw [nqrEps_time hN, nqrEps_inv hN]
  have hrow (i : Fin m) (s : ℝ) (hs : s ∈ h.sites) :
      ((nqrWedgeRow (nqrEps N) s : ℕ) : ℤ) + 1 ≤ Q i := by
    have hK := (div_le_iff₀ hr).mp (h1 (i, ⟨s, hs⟩))
    simp only at hK
    have hgap : 1 ≤ B ^ 2 * (B * r - 2 * (x i - s)) := by nlinarith
    have hs0 : (0 : ℝ) ≤ -2 * B ^ 2 * s := by
      have : 0 ≤ B ^ 2 * (-s) := mul_nonneg (sq_nonneg _) (by simpa using hh ⟨s, hs⟩)
      linarith
    rw [nqrWedgeRow_eq, nqrEps_inv hN, ← hBdef, Int.toNat_of_nonneg (Int.ceil_nonneg hs0),
      ← Int.ceil_add_one]
    refine Int.ceil_mono ?_
    rw [← hN3]
    linarith
  have hpos (i : Fin m) : 0 < Q i := by
    have := hrow i _ (nqrRightmostSite_mem h)
    omega
  refine ⟨fun i s hs => ?_, fun i j hij => ?_, fun i => ?_⟩
  · have := hrow i s hs
    rw [hQ]
    omega
  · have hd : 0 < 2 * (x j - x i) := by linarith [hx hij]
    have hK := (div_le_iff₀ hd).mp (h2 (i, j))
    have hgap : 1 ≤ B ^ 2 * (2 * (x j - x i)) := by nlinarith
    have hc : Q j + 1 ≤ Q i := by
      simp only [Q]
      rw [← Int.ceil_add_one]
      exact Int.ceil_mono (by linarith)
    have := hpos j
    rw [hQ, hQ]
    omega
  · have hc : (((Q i).toNat : ℕ) : ℝ) = (Q i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hpos i).le
    rw [hQ, hc, abs_le]
    constructor <;> linarith [Int.le_ceil ((N : ℝ) * r - 2 * B ^ 2 * x i),
      Int.ceil_lt_add_one ((N : ℝ) * r - 2 * B ^ 2 * x i)]

/-- A sequence within `C / N^{1/3}` of `L` converges to `L`. -/
theorem tendsto_of_abs_sub_le_div_nqrCube {f : ℕ → ℝ} {L C : ℝ}
    (h : ∀ᶠ N in atTop, |f N - L| ≤ C / nqrCube N) : Tendsto f atTop (𝓝 L) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (h.mono fun N hN => by rwa [Real.dist_eq]) (tendsto_nqrCube.const_div_atTop C)

/-- Grid points whose rows are `p = −2N^{2/3} s + O(1)` and `q = N r − 2N^{2/3} x + O(1)` converge
to `(s, 0; x, r)`. -/
theorem tendsto_nqrGridPoint {r s x : ℝ} (hr : 0 < r) {p q : ℕ → ℕ}
    {z : ℕ → DirectedLandscapeDomain}
    (hz : ∀ᶠ N in atTop, ∃ h : (p N : ℝ) / N < (q N : ℝ) / N, z N = nqrGridPoint N r (p N) (q N) h)
    (hp : ∀ᶠ N in atTop, |(p N : ℝ) + 2 * nqrCube N ^ 2 * s| ≤ 1)
    (hq : ∀ᶠ N in atTop, |(q N : ℝ) - (N * r - 2 * nqrCube N ^ 2 * x)| ≤ 1) :
    Tendsto z atTop (𝓝 (continuumMetricPoint s x 0 r hr)) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  have key : ∀ᶠ N in atTop, 1 ≤ nqrCube N ∧ ∃ θ η : ℝ, |θ| ≤ 1 ∧ |η| ≤ 1 ∧
      (z N).val 0 = s - θ / (2 * nqrCube N ^ 2) ∧ (z N).val 1 = x - η / (2 * nqrCube N ^ 2) ∧
      (z N).val 2 = (-2 * s) / nqrCube N + θ / nqrCube N ^ 3 ∧
      (z N).val 3 = r + ((-2 * x) / nqrCube N + η / nqrCube N ^ 3) := by
    filter_upwards [eventually_ge_atTop 1, tendsto_nqrCube.eventually_ge_atTop 1, hz, hp, hq]
      with N hN hB ⟨hlt, he⟩ hp hq
    have hB0 := (nqrCube_pos hN).ne'
    refine ⟨hB, _, _, hp, hq, ?_⟩
    rw [he]
    have h3 := nqrCube_pow_three N
    refine ⟨?_, ?_, ?_, ?_⟩
    · change -((p N : ℝ) / N) * nqrCube N / 2 = _
      rw [← h3]
      field_simp
      ring
    · change (r - (q N : ℝ) / N) * nqrCube N / 2 = _
      rw [← h3]
      field_simp
      ring
    · change (p N : ℝ) / N = _
      rw [← h3]
      field_simp
      ring
    · change (q N : ℝ) / N = _
      rw [← h3]
      field_simp
      ring
  have hsq (B θ : ℝ) (hB : 1 ≤ B) (hθ : |θ| ≤ 1) : |θ / (2 * B ^ 2)| ≤ 1 / B := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * B ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hcu (B θ u : ℝ) (hB : 1 ≤ B) (hθ : |θ| ≤ 1) :
      |(-2 * u) / B + θ / B ^ 3| ≤ (2 * |u| + 1) / B := by
    have h1 : |(-2 * u) / B| = 2 * |u| / B := by
      rw [abs_div, abs_of_pos (by positivity : 0 < B), abs_mul]
      norm_num
    have h2 : |θ / B ^ 3| ≤ 1 / B := by
      rw [abs_div, abs_of_pos (by positivity : 0 < B ^ 3),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_right₀ hB (by norm_num : 1 ≤ 3)]
    rw [add_div, ← h1]
    exact (abs_add_le _ _).trans (by linarith)
  intro k
  fin_cases k
  · refine tendsto_of_abs_sub_le_div_nqrCube (C := 1) (key.mono ?_)
    rintro N ⟨hB, θ, η, hθ, hη, h0, -, -, -⟩
    change |(z N).val 0 - s| ≤ _
    rw [h0, sub_sub_cancel_left, abs_neg]
    exact hsq _ _ hB hθ
  · refine tendsto_of_abs_sub_le_div_nqrCube (C := 1) (key.mono ?_)
    rintro N ⟨hB, θ, η, hθ, hη, -, h1, -, -⟩
    change |(z N).val 1 - x| ≤ _
    rw [h1, sub_sub_cancel_left, abs_neg]
    exact hsq _ _ hB hη
  · refine tendsto_of_abs_sub_le_div_nqrCube (C := 2 * |s| + 1) (key.mono ?_)
    rintro N ⟨hB, θ, η, hθ, hη, -, -, h2, -⟩
    change |(z N).val 2 - 0| ≤ _
    rw [h2, sub_zero]
    exact hcu _ _ _ hB hθ
  · refine tendsto_of_abs_sub_le_div_nqrCube (C := 2 * |x| + 1) (key.mono ?_)
    rintro N ⟨hB, θ, η, hθ, hη, -, -, -, h3⟩
    change |(z N).val 3 - r| ≤ _
    rw [h3, add_sub_cancel_left]
    exact hcu _ _ _ hB hη

end KPZIdentification.Existence.Assembly

end
