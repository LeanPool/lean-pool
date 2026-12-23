/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Infinite `(n-1)`-density on polar sets, from Hausdorff nullity and a density estimate

The conditional version `lem_good_radii.polar_density_of_inputs` of
`lem:good-radii#polar-density`: for a finite measure `Ξ` on `ℝⁿ`, `2 < p < n`, and a polar Borel set
`N`, `limsup_{r → 0+} r^{1-n} Ξ(B̄_r(x)) = ∞` for `Ξ`-a.e. `x ∈ N`, with the closed ball
`{y | len (y - x) ≤ r}`.

Premises, statements of the library (not imported here):
* `h_hausdorff_null`: `PLaplace.Capacity.hausdorff_zero_of_polar`; it gives `ℋ^{n-1}(N) = 0` at
the start of the
  proof.
* `h_fine_cover`: `PLaplace.Capacity.exists_fine_cover_of_hausdorff_zero`; applied with `s = n -
1` to that
  null set, it gives the fine covers used to show that each low-density set
  `{x ∈ N | Ξ(B̄_r(x)) ≤ K r^{n-1} for 0 < r < δ}` is `Ξ`-null
  (`A5_measure_lowDensity_eq_zero`).

The exceptional set lies in the countable union of these low-density sets, so no measurability
of them is needed. The hypotheses `hΞ` and `hNm` are not used.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PLaplace.Paper

/-- A set `B` of written-out diameter `d < δ` meets a set `S`, all of whose points `x` satisfy
`Ξ(B̄_r(x)) ≤ K r^s` for `0 < r < δ`, in a set of `Ξ`-measure at most `K d^s`. -/
theorem A5_measure_inter_le_of_diam {n : ℕ} (Ξ : Measure (Fin n → ℝ)) {s : ℝ} (hs : 0 < s)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) {δ : ℝ} (B S : Set (Fin n → ℝ))
    (hS : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < δ →
      Ξ {y | len (y - x) ≤ r} ≤ K * ENNReal.ofReal (r ^ s))
    (hB : (⨆ x ∈ B, ⨆ y ∈ B, ENNReal.ofReal (len (x - y))) < ENNReal.ofReal δ) :
    Ξ (B ∩ S) ≤ K * (⨆ x ∈ B, ⨆ y ∈ B, ENNReal.ofReal (len (x - y))) ^ s := by
  set d := ⨆ x ∈ B, ⨆ y ∈ B, ENNReal.ofReal (len (x - y)) with hd_def
  rcases (B ∩ S).eq_empty_or_nonempty with h | ⟨x₀, hx₀B, hx₀S⟩
  · simp [h]
  have hd_top : d ≠ ⊤ := ne_top_of_lt hB
  have hδ : d.toReal < δ := ENNReal.toReal_lt_of_lt_ofReal hB
  have hsub : ∀ r : ℝ, d.toReal ≤ r → B ∩ S ⊆ {y | len (y - x₀) ≤ r} := by
    intro r hr y hy
    have h1 : ENNReal.ofReal (len (y - x₀)) ≤ d :=
      le_iSup₂_of_le y hy.1 (le_iSup₂_of_le x₀ hx₀B le_rfl)
    exact ((ENNReal.ofReal_le_iff_le_toReal hd_top).1 h1).trans hr
  have hlim : Tendsto (fun r : ℝ => K * ENNReal.ofReal (r ^ s)) (𝓝[>] d.toReal)
      (𝓝 (K * ENNReal.ofReal (d.toReal ^ s))) := by
    refine (ENNReal.Tendsto.const_mul ?_ (Or.inr hK)).mono_left nhdsWithin_le_nhds
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (Real.continuousAt_rpow_const _ _ (Or.inr hs.le))
  have hev : ∀ᶠ r in 𝓝[>] d.toReal, Ξ (B ∩ S) ≤ K * ENNReal.ofReal (r ^ s) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact (measure_mono (hsub r hr.1.le)).trans
      (hS x₀ hx₀S r (lt_of_le_of_lt ENNReal.toReal_nonneg hr.1) hr.2)
  have h := ge_of_tendsto hlim hev
  rwa [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs.le,
    ENNReal.ofReal_toReal hd_top] at h

/-- Given fine covers of `N` with arbitrarily small `s`-dimensional sums, the set of points of
`N` at which `Ξ(B̄_r(x)) ≤ K r^s` for all `0 < r < δ` is `Ξ`-null. -/
theorem A5_measure_lowDensity_eq_zero {n : ℕ} (Ξ : Measure (Fin n → ℝ)) {s : ℝ} (hs : 0 < s)
    {N : Set (Fin n → ℝ)}
    (hcover : ∀ ε δ : ℝ≥0, 0 < ε → 0 < δ → ∃ A : ℕ → Set (Fin n → ℝ), N ⊆ ⋃ j, A j ∧
      (∀ j, (⨆ x ∈ A j, ⨆ y ∈ A j, ENNReal.ofReal (len (x - y))) < (δ : ℝ≥0∞)) ∧
      (∑' j, (⨆ x ∈ A j, ⨆ y ∈ A j, ENNReal.ofReal (len (x - y))) ^ s) < (ε : ℝ≥0∞))
    (K : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) :
    Ξ {x | x ∈ N ∧ ∀ r : ℝ, 0 < r → r < δ →
      Ξ {y | len (y - x) ≤ r} ≤ (K : ℝ≥0∞) * ENNReal.ofReal (r ^ s)} = 0 := by
  set S := {x | x ∈ N ∧ ∀ r : ℝ, 0 < r → r < δ →
    Ξ {y | len (y - x) ≤ r} ≤ (K : ℝ≥0∞) * ENNReal.ofReal (r ^ s)} with hS_def
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) bot_le
  rw [zero_add]
  have hK1 : (0 : ℝ≥0) < K + 1 := add_pos_of_nonneg_of_pos K.2 one_pos
  obtain ⟨A, hNA, hdiam, hsum⟩ := hcover (η / (K + 1)) δ (div_pos hη hK1) hδ
  have hSA : S ⊆ ⋃ j, A j ∩ S := fun x hx => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hNA hx.1)
    exact Set.mem_iUnion.2 ⟨j, hj, hx⟩
  have hKη : K * (η / (K + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hK1, mul_comm η]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) η.2
  calc Ξ S ≤ ∑' j, Ξ (A j ∩ S) := (measure_mono hSA).trans (measure_iUnion_le _)
    _ ≤ ∑' j, (K : ℝ≥0∞) * (⨆ x ∈ A j, ⨆ y ∈ A j, ENNReal.ofReal (len (x - y))) ^ s :=
        tsum_le_tsum fun j => A5_measure_inter_le_of_diam Ξ hs ENNReal.coe_ne_top
          (A j) S (fun _ hx => hx.2) (by rw [ENNReal.ofReal_coe_nnreal]; exact hdiam j)
    _ = (K : ℝ≥0∞) * ∑' j, (⨆ x ∈ A j, ⨆ y ∈ A j, ENNReal.ofReal (len (x - y))) ^ s :=
        ENNReal.tsum_mul_left
    _ ≤ (K : ℝ≥0∞) * ((η / (K + 1) : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ ≤ η := by
        rw [← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.2 hKη

/-- Conditional version of `lem:good-radii#polar-density`: the
statement, from the premises `Capacity.hausdorff_zero_of_polar` and
`Capacity.exists_fine_cover_of_hausdorff_zero` taken as premises. -/
theorem lem_good_radii.polar_density_of_inputs
    (h_hausdorff_null : ∀ {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (_hp : 1 < p)
      (_hpn : p < (n : ℝ)) {E : Set (Fin n → ℝ)} (_hE : IsPolar p E),
      (Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 '' E) = 0)
    (h_fine_cover : ∀ {n : ℕ} {s : ℝ} (_hs : 0 < s)
      {E : Set (Fin n → ℝ)}
      (_hE : (Measure.hausdorffMeasure s : Measure (EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 '' E) = 0)
      (ε δ : ℝ≥0) (_he : 0 < ε) (_hd : 0 < δ),
      ∃ A : ℕ → Set (Fin n → ℝ), E ⊆ ⋃ j, A j ∧
        (∀ j, (⨆ x ∈ A j, ⨆ y ∈ A j, ENNReal.ofReal (len (x - y))) < (δ : ℝ≥0∞)) ∧
        (∑' j, (⨆ x ∈ A j, ⨆ y ∈ A j, ENNReal.ofReal (len (x - y))) ^ s) < (ε : ℝ≥0∞))
    {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (Ξ : Measure (Fin n → ℝ)) [IsFiniteMeasure Ξ]
    (hΞ : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ Ξ Kᶜ = 0)
    (N : Set (Fin n → ℝ)) (hNm : MeasurableSet N) (hNp : IsPolar p N) :
    ∀ᵐ x ∂Ξ, x ∈ N → limsup (fun r : ℝ =>
      ENNReal.ofReal (r ^ (1 - (n : ℝ))) * Ξ {y | len (y - x) ≤ r}) (𝓝[>] 0) = ⊤ := by
  have _ := hΞ
  have _ := hNm
  have hs : 0 < (n : ℝ) - 1 := by linarith
  -- Step 1 (Hausdorff nullity of polar sets): `ℋ^{n-1}(N) = 0`.
  have hH := h_hausdorff_null (by linarith : 1 < p) hpn hNp
  -- Step 2 (nullity of low-density sets): every low-density set is `Ξ`-null.
  have hnull : ∀ K m : ℕ, Ξ {x | x ∈ N ∧ ∀ r : ℝ, 0 < r → r < ((1 / (m + 1) : ℝ≥0) : ℝ) →
      Ξ {y | len (y - x) ≤ r} ≤ ((K : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ ((n : ℝ) - 1))} = 0 :=
    fun K m => A5_measure_lowDensity_eq_zero Ξ hs
      (fun ε δ hε hδ => h_fine_cover hs hH ε δ hε hδ) (K : ℝ≥0) (by positivity)
  -- Step 3: the exceptional set lies in the union of the low-density sets.
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null fun K => measure_iUnion_null fun m => hnull K m)
  intro x hx
  simp only [Set.mem_ofPred_eq, not_imp] at hx
  obtain ⟨hxN, hlim⟩ := hx
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hlim
  obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_lt_of_limsup_lt hK)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < u from hu)
  refine Set.mem_iUnion.2 ⟨K, Set.mem_iUnion.2 ⟨m, hxN, fun r hr hrm => ?_⟩⟩
  have hrm' : r < u := by
    refine lt_trans ?_ hm
    simpa using hrm
  have h1 := hIoo ⟨hr, hrm'⟩
  simp only [Set.mem_ofPred_eq] at h1
  -- Step 4: units, `r^{n-1} r^{1-n} = 1`.
  have hone : ENNReal.ofReal (r ^ ((n : ℝ) - 1)) * ENNReal.ofReal (r ^ (1 - (n : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
    simp
  calc Ξ {y | len (y - x) ≤ r}
      = ENNReal.ofReal (r ^ ((n : ℝ) - 1)) * ENNReal.ofReal (r ^ (1 - (n : ℝ))) *
          Ξ {y | len (y - x) ≤ r} := by rw [hone, one_mul]
    _ = ENNReal.ofReal (r ^ ((n : ℝ) - 1)) *
          (ENNReal.ofReal (r ^ (1 - (n : ℝ))) * Ξ {y | len (y - x) ≤ r}) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (r ^ ((n : ℝ) - 1)) * K := by gcongr
    _ = ((K : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ ((n : ℝ) - 1)) := by
        rw [mul_comm, ENNReal.coe_natCast]

end PLaplace.Paper

end
