/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.DensityOfSums.Chains
public import LeanPool.SumOfSquares.DensityOfSums.Quantile
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Densities of sums of independent variables with bounded densities

* `ProbabilityTheory.measure_sum_mem_Icc_le`: if independent real variables `Y_i` have laws
  `ρ_i` with `κ_i ρ_i ≤ volume` (densities at most `1 / κ_i`, `κ_i ≥ 0`) and `∑ κ_i² > 0`, then
  `P(∑ Y_i ∈ [a, b]) ≤ 16 (b - a) / √(∑ κ_i²)`.
* **Unit sums of bounded densities** (`ProbabilityTheory.measure_sum_mul_mem_Icc_le`): if
  independent real variables `X_i` have densities at most `L` and `∑ θ_i² = 1`, then
  `P(∑ θ_i X_i ∈ [a, b]) ≤ 16 L (b - a)`.
* **Densities as measure inequalities**: a density at most `L` against `μ` gives a measure at most
  `L • μ` (`MeasureTheory.withDensity_ofReal_le_smul`); the Gaussian `N(m, v)`, `v ≠ 0`, is at
  most `(2π v)^{-1/2} • volume` (`ProbabilityTheory.gaussianReal_le_smul_volume`); conversely, a
  probability measure `ν` on `ℝ` with `ν [a, b] ≤ B (b - a)` for all `a ≤ b` is at most
  `B • volume` (`ProbabilityTheory.le_smul_volume_of_measure_Icc_le`). If `ν ≤ B • μ`, then
  `∫ f dν ≤ B ∫ f dμ` for `μ`-integrable `f ≥ 0`
  (`MeasureTheory.integral_le_mul_integral_of_le_smul`), and if moreover `ν ≠ 0`, then `B > 0`
  (`MeasureTheory.pos_of_le_ofReal_smul`).

## Proof sketch

The second statement is the first for `Y_i = θ_i X_i` and `κ_i = |θ_i| / L`. For the first, let
`K = √(∑ κ_i²)`; it suffices to show `P(∑ Y_i ∈ [z, z + t)) ≤ 16 t / K` for small `t > 0` and
to cover `[a, b]` by such intervals.

Let `Q_i` be the quantile function of `ρ_i`, so `Q_i(v) - Q_i(u) ≥ κ_i (v - u)`, and
`M_i = max 1 ⌊κ_i / t⌋`. With `J_i` uniform on `{0, …, M_i - 1}` and `V_i` uniform on `(0, 1)`,
all independent, `(J_i + V_i) / M_i` is uniform on `(0, 1)`, so `Y_i = Q_i((J_i + V_i) / M_i)`
in law. For fixed `V = v`, raising one `J_i` raises `∑ Q_i((J_i + v_i) / M_i)` by at least
`κ_i / M_i ≥ t`, so the `J` with the sum in `[z, z + t)` form an antichain of the box
`∏ i, {0, …, M_i - 1}`. By `DensityOfSums.card_sq_mul_le_of_isAntichain` its proportion of the
box is at most `2 / √V` with `V = ∑ (M_i² - 1) / 12 ≥ K² / (64 t²)`.

For the converse density bound, the interval bounds make `x ↦ B x - F(x)` a Stieltjes function
for the distribution function `F` of `ν`, whose measure is `B • volume - ν`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

namespace DensityOfSums

variable {ι : Type*} [Fintype ι]

/-- The product measure of the uniform distributions on `{0, …, M i - 1}` is at most `∏ M i⁻¹`
on each point. -/
private lemma pi_unifNat_singleton_le {M : ι → ℕ} (J : ι → ℕ) :
    Measure.pi (fun i ↦ unifNat (M i)) {J} ≤ ∏ i, (M i : ENNReal)⁻¹ := by
  rw [← univ_pi_singleton, Measure.pi_pi]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  rw [unifNat_singleton]
  split_ifs <;> simp

/-- The uniform distributions on `{0, …, M i - 1}` give full measure to the box. -/
private lemma pi_unifNat_compl_box [DecidableEq ι] {M : ι → ℕ} (hM : ∀ i, 0 < M i) :
    Measure.pi (fun i ↦ unifNat (M i)) (↑(box M Finset.univ))ᶜ = 0 := by
  have := fun i ↦ isProbabilityMeasure_unifNat (hM i)
  have hbox : (↑(box M Finset.univ) : Set (ι → ℕ)) = univ.pi fun i ↦ Iio (M i) := by
    ext x
    simp [mem_box_univ]
  have h1 : ∀ i, unifNat (M i) (Iio (M i)) = 1 := by
    intro i
    rw [← Finset.coe_range, ← sum_measure_singleton]
    simp only [unifNat_singleton]
    rw [Finset.sum_ite_of_true fun j hj ↦ Finset.mem_range.1 hj, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by exact_mod_cast (hM i).ne') (by simp)]
  rw [prob_compl_eq_zero_iff (Finset.measurableSet _), hbox, Measure.pi_pi]
  simp [h1]

/-- The counting bound: a set of `J`s inside the box, of size at most `c ∏ M i`, has measure at
most `c` under the uniform distributions. -/
private lemma pi_unifNat_le [DecidableEq ι] {M : ι → ℕ} (hM : ∀ i, 0 < M i) {E : Set (ι → ℕ)}
    {A : Finset (ι → ℕ)} (hEA : E ∩ ↑(box M Finset.univ) ⊆ ↑A) {c : ℝ}
    (hc : (A.card : ℝ) ≤ c * ∏ i, (M i : ℝ)) :
    Measure.pi (fun i ↦ unifNat (M i)) E ≤ ENNReal.ofReal c := by
  set μ := Measure.pi fun i ↦ unifNat (M i)
  have hM' : ∀ i, (0 : ℝ) < M i := fun i ↦ by exact_mod_cast hM i
  have hprod : (0 : ℝ) < ∏ i, (M i : ℝ) := Finset.prod_pos fun i _ ↦ hM' i
  calc μ E ≤ μ (↑A ∪ (↑(box M Finset.univ))ᶜ) := by
        refine measure_mono fun x hx ↦ ?_
        by_cases hb : x ∈ (↑(box M Finset.univ) : Set (ι → ℕ))
        · exact Or.inl (hEA ⟨hx, hb⟩)
        · exact Or.inr hb
    _ ≤ μ ↑A + μ (↑(box M Finset.univ))ᶜ := measure_union_le _ _
    _ = ∑ J ∈ A, μ {J} := by rw [pi_unifNat_compl_box hM, add_zero, sum_measure_singleton]
    _ ≤ ∑ _J ∈ A, ∏ i, (M i : ENNReal)⁻¹ := Finset.sum_le_sum fun J _ ↦ pi_unifNat_singleton_le J
    _ = ENNReal.ofReal (A.card * (∏ i, (M i : ℝ))⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ← Finset.prod_inv_distrib,
          ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (inv_pos.2 (hM' i)).le]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_inv_of_pos (hM' i), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal c := by
        refine ENNReal.ofReal_le_ofReal ?_
        rwa [← div_eq_mul_inv, div_le_iff₀ hprod]

/-- For fixed fractional parts `v`, the cells `J` of the box with
`∑ G_i((J_i + v_i) / M_i) ∈ [z, z + t)` form an antichain. -/
private lemma isAntichain_cells [DecidableEq ι] {G : ι → ℝ → ℝ} {κ : ι → ℝ}
    (hκ : ∀ i, 0 ≤ κ i)
    (hslope : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u ≤ v →
      κ i * (v - u) ≤ G i v - G i u)
    {M : ι → ℕ} {t : ℝ} (hMt : ∀ i, 2 ≤ M i → (M i : ℝ) * t ≤ κ i) {v : ι → ℝ}
    (hv : ∀ i, v i ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    IsAntichain (· ≤ ·) (((box M Finset.univ).filter fun J ↦
      ∑ i, G i ((J i + v i) / M i) ∈ Ico z (z + t) : Finset (ι → ℕ)) : Set (ι → ℕ)) := by
  intro J hJ J' hJ' hne hle
  simp only [Finset.coe_filter, mem_box_univ, Set.mem_ofPred] at hJ hJ'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hlt : J i < J' i := lt_of_le_of_ne (hle i) hi
  have hmem : ∀ K : ι → ℕ, (∀ k, K k < M k) → ∀ k, ((K k : ℝ) + v k) / M k ∈ Ioo (0 : ℝ) 1 := by
    intro K hK k
    have hMk : (0 : ℝ) < M k := by exact_mod_cast (Nat.zero_le _).trans_lt (hK k)
    have hKk : (K k : ℝ) + 1 ≤ M k := by exact_mod_cast hK k
    refine ⟨div_pos (by linarith [(hv k).1, (K k).cast_nonneg (α := ℝ)]) hMk, ?_⟩
    rw [div_lt_one hMk]
    linarith [(hv k).2]
  have hd : ∀ k, κ k * ((J' k - J k : ℝ) / M k) ≤
      G k ((J' k + v k) / M k) - G k ((J k + v k) / M k) := by
    intro k
    have hjk : (J k : ℝ) ≤ J' k := by exact_mod_cast hle k
    have := hslope k _ (hmem J hJ.1 k) _ (hmem J' hJ'.1 k)
      (div_le_div_of_nonneg_right (by linarith) (M k).cast_nonneg)
    rwa [← sub_div, add_sub_add_right_eq_sub] at this
  have hnn : ∀ k, 0 ≤ G k ((J' k + v k) / M k) - G k ((J k + v k) / M k) := fun k ↦
    (mul_nonneg (hκ k) (div_nonneg (sub_nonneg.2 (by exact_mod_cast hle k))
      (M k).cast_nonneg)).trans (hd k)
  have hMi : 2 ≤ M i := by have := hJ'.1 i; omega
  have hMi' : (0 : ℝ) < M i := by exact_mod_cast (show 0 < M i by omega)
  have hti : t ≤ G i ((J' i + v i) / M i) - G i ((J i + v i) / M i) := by
    refine le_trans ?_ (hd i)
    have h1 : (1 : ℝ) ≤ J' i - J i := by
      have : (J i : ℝ) + 1 ≤ J' i := by exact_mod_cast hlt
      linarith
    calc t ≤ κ i * (1 / M i) := by
          rw [mul_one_div, le_div_iff₀ hMi']
          linarith [hMt i hMi]
      _ ≤ κ i * ((J' i - J i : ℝ) / M i) := by gcongr; exact hκ i
  have hsum : t ≤ ∑ k, G k ((J' k + v k) / M k) - ∑ k, G k ((J k + v k) / M k) := by
    rw [← Finset.sum_sub_distrib]
    exact hti.trans (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ i))
  linarith [hJ.2.1, hJ.2.2, hJ'.2.1, hJ'.2.2]

/-- **Discretized slab bound.** Let `Y_i = G_i(U_i)` in law for `U_i` uniform on `(0, 1)` and
`G_i` growing at rate `κ_i`, and let `M_i ≥ 1` with `M_i t ≤ κ_i` whenever `M_i ≥ 2`. If every
antichain of the box `∏ i, {0, …, M_i - 1}` has at most `c ∏ M_i` elements, then
`P(∑ Y_i ∈ [z, z + t)) ≤ c`. -/
private lemma measure_pi_le_of_antichain [DecidableEq ι] {ρ : ι → Measure ℝ}
    {G : ι → ℝ → ℝ} (hGm : ∀ i, Measurable (G i))
    (hG : ∀ i, unif.map (G i) = ρ i) {κ : ι → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    (hslope : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u ≤ v →
      κ i * (v - u) ≤ G i v - G i u)
    {M : ι → ℕ} (hM : ∀ i, 0 < M i) {t : ℝ} (hMt : ∀ i, 2 ≤ M i → (M i : ℝ) * t ≤ κ i)
    {c : ℝ} (hc : ∀ A ⊆ box M Finset.univ, IsAntichain (· ≤ ·) (A : Set (ι → ℕ)) →
      (A.card : ℝ) ≤ c * ∏ i, (M i : ℝ)) (z : ℝ) :
    Measure.pi ρ {y | ∑ i, y i ∈ Ico z (z + t)} ≤ ENNReal.ofReal c := by
  have hS : MeasurableSet {y : ι → ℝ | ∑ i, y i ∈ Ico z (z + t)} :=
    measurableSet_Ico.preimage (by fun_prop : Measurable fun y : ι → ℝ ↦ ∑ i, y i)
  let ψ : ι → ℕ × ℝ → ℝ := fun i p ↦ G i ((p.1 + p.2) / M i)
  have hψm : ∀ i, Measurable (ψ i) := fun i ↦ (hGm i).comp (by fun_prop)
  have hψ : ∀ i, ((unifNat (M i)).prod unif).map (ψ i) = ρ i := by
    intro i
    rw [show ψ i = G i ∘ fun p : ℕ × ℝ ↦ ((p.1 : ℝ) + p.2) / M i from rfl,
      ← Measure.map_map (hGm i) (by fun_prop), map_unifNat_prod_unif (hM i), hG i]
  let Ψ : (ι → ℕ) × (ι → ℝ) → ι → ℝ := fun p i ↦ ψ i (p.1 i, p.2 i)
  have hΨm : Measurable Ψ := Measurable.of_eval fun i ↦ (hψm i).comp (by fun_prop)
  have hpi : Measure.pi ρ =
      ((Measure.pi fun i ↦ unifNat (M i)).prod (Measure.pi fun _ : ι ↦ unif)).map Ψ := by
    have h1 : Measure.pi ρ = (Measure.pi fun i ↦ (unifNat (M i)).prod unif).map
        (fun w i ↦ ψ i (w i)) := by
      rw [Measure.pi_map_pi fun i ↦ (hψm i).aemeasurable]
      simp only [hψ]
    have hm : Measurable fun w : ι → ℕ × ℝ ↦ fun i ↦ ψ i (w i) :=
      Measurable.of_eval fun i ↦ (hψm i).comp (measurable_pi_apply i)
    rw [h1, ← (measurePreserving_arrowProdEquivProdArrow ℕ ℝ ι (fun i ↦ unifNat (M i))
      fun _ ↦ unif).symm.map_eq, Measure.map_map hm (MeasurableEquiv.measurable _)]
    rfl
  have hae : ∀ᵐ v ∂(Measure.pi fun _ : ι ↦ unif), ∀ i, v i ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ unif) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo)
  rw [hpi, Measure.map_apply hΨm hS, Measure.prod_apply_symm (hΨm hS)]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal c ∂(Measure.pi fun _ : ι ↦ unif) := by
        refine lintegral_mono_ae (hae.mono fun v hv ↦ ?_)
        refine pi_unifNat_le hM ?_ (hc _ (Finset.filter_subset _ _)
          (isAntichain_cells hκ hslope hMt hv z))
        rintro J ⟨hJ, hJbox⟩
        exact Finset.mem_filter.2 ⟨hJbox, hJ⟩
    _ = ENNReal.ofReal c := by simp

/-- The sizes `M_i = max 1 ⌊κ_i / t⌋` satisfy `M_i² - 1 ≥ (3/16) (κ_i / t)²`. -/
private lemma three_div_sixteen_mul_le {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t)
    (htκ : 0 < κ → 2 * t ≤ κ) :
    3 / 16 * (κ / t) ^ 2 ≤ ((max 1 ⌊κ / t⌋₊ : ℕ) : ℝ) ^ 2 - 1 := by
  rcases hκ.eq_or_lt with rfl | hκ'
  · simp
  have h2 : (2 : ℝ) ≤ κ / t := by rw [le_div_iff₀ ht]; linarith [htκ hκ']
  have hn : 2 ≤ ⌊κ / t⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  rw [max_eq_right (by omega)]
  have hlt := Nat.lt_floor_add_one (κ / t)
  have hn' : (2 : ℝ) ≤ ⌊κ / t⌋₊ := by exact_mod_cast hn
  have : (κ / t) ^ 2 ≤ ((⌊κ / t⌋₊ : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hlt.le 2
  nlinarith

/-- The sizes `M_i = max 1 ⌊κ_i / t⌋` satisfy `M_i t ≤ κ_i` whenever `M_i ≥ 2`. -/
private lemma mul_le_of_two_le {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t)
    (h : 2 ≤ max 1 ⌊κ / t⌋₊) : ((max 1 ⌊κ / t⌋₊ : ℕ) : ℝ) * t ≤ κ := by
  rw [max_eq_right (by omega), ← le_div_iff₀ ht]
  exact Nat.floor_le (div_nonneg hκ ht.le)

/-- **Short slabs.** If `κ_i ρ_i ≤ volume` and `∑ κ_i² = K²`, then
`P(∑ Y_i ∈ [z, z + t)) ≤ 16 t / K` for `0 < t ≤ κ_i / 2` (for every `κ_i > 0`). -/
private lemma measure_pi_sum_mem_Ico_le {ρ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ρ i)]
    {κ : ι → ℝ} (hκ : ∀ i, 0 ≤ κ i) (hρ : ∀ i, ENNReal.ofReal (κ i) • ρ i ≤ volume) {K : ℝ}
    (hK : 0 < K) (hKκ : ∑ i, κ i ^ 2 = K ^ 2) {t : ℝ} (ht : 0 < t)
    (htκ : ∀ i, 0 < κ i → 2 * t ≤ κ i) (z : ℝ) :
    Measure.pi ρ {y | ∑ i, y i ∈ Ico z (z + t)} ≤ ENNReal.ofReal (16 * t / K) := by
  classical
  set M : ι → ℕ := fun i ↦ max 1 ⌊κ i / t⌋₊
  refine measure_pi_le_of_antichain (fun i ↦ measurable_quantile (ρ i))
    (fun i ↦ map_quantile (ρ i)) hκ (fun i u hu v hv huv ↦ mul_sub_le_quantile_sub (hρ i) hu hv huv)
    (M := M) (fun i ↦ lt_of_lt_of_le one_pos (le_max_left _ _))
    (fun i hi ↦ mul_le_of_two_le (hκ i) ht hi) (fun A hA hanti ↦ ?_) z
  have h := card_sq_mul_le_of_isAntichain (fun i ↦ lt_of_lt_of_le one_pos (le_max_left _ _)) hA
    hanti
  rw [card_box_univ, Nat.cast_prod] at h
  have hV : K ^ 2 / (64 * t ^ 2) ≤ ∑ i, ((M i : ℝ) ^ 2 - 1) / 12 := by
    calc K ^ 2 / (64 * t ^ 2) = ∑ i, 3 / 16 * (κ i / t) ^ 2 / 12 := by
          rw [← hKκ, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp
          ring
      _ ≤ ∑ i, ((M i : ℝ) ^ 2 - 1) / 12 := Finset.sum_le_sum fun i _ ↦
          div_le_div_of_nonneg_right (three_div_sixteen_mul_le (hκ i) ht (htκ i)) (by norm_num)
  have h2 : (A.card : ℝ) ^ 2 * (K ^ 2 / (64 * t ^ 2)) ≤ 4 * (∏ i, (M i : ℝ)) ^ 2 :=
    (mul_le_mul_of_nonneg_left hV (sq_nonneg _)).trans h
  have h3 : (A.card : ℝ) ^ 2 ≤ (16 * t / K * ∏ i, (M i : ℝ)) ^ 2 := by
    have hpos : 0 < K ^ 2 / (64 * t ^ 2) := by positivity
    rw [show (16 * t / K * ∏ i, (M i : ℝ)) ^ 2 = 4 * (∏ i, (M i : ℝ)) ^ 2 / (K ^ 2 / (64 * t ^ 2))
      by field_simp; ring, le_div_iff₀ hpos]
    exact h2
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).1 h3

/-- A positive `t₀` with `2 t₀ ≤ κ_i` for every `κ_i > 0`. -/
private lemma exists_pos_forall_two_mul_le {α : Type*} [Finite α] (κ : α → ℝ) :
    ∃ t₀ > 0, ∀ i, 0 < κ i → 2 * t₀ ≤ κ i := by
  classical
  have := Fintype.ofFinite α
  by_cases h : (Finset.univ.filter fun i ↦ 0 < κ i).Nonempty
  · obtain ⟨i₀, hi₀, hmin⟩ := (Finset.univ.filter fun i ↦ 0 < κ i).exists_min_image κ h
    have hi₀' : 0 < κ i₀ := (Finset.mem_filter.1 hi₀).2
    refine ⟨κ i₀ / 2, by positivity, fun i hi ↦ ?_⟩
    have := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    linarith
  · exact ⟨1, one_pos, fun i hi ↦ absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩ h⟩

end DensityOfSums

open DensityOfSums

/-- **Sums of bounded densities**: if independent real variables `Y_i` have laws `ρ_i` with
`κ_i ρ_i ≤ volume` (densities at most `1 / κ_i`) and `∑ κ_i² > 0`, then
`P(∑ Y_i ∈ [a, b]) ≤ 16 (b - a) / √(∑ κ_i²)`. -/
theorem measure_sum_mem_Icc_le {ι : Type*} [Fintype ι] {ρ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ρ i)] {κ : ι → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    (hρ : ∀ i, ENNReal.ofReal (κ i) • ρ i ≤ volume) (hκ0 : 0 < ∑ i, κ i ^ 2) (a b : ℝ) :
    Measure.pi ρ {y | ∑ i, y i ∈ Icc a b} ≤
      ENNReal.ofReal (16 * (b - a) / √(∑ i, κ i ^ 2)) := by
  set K := √(∑ i, κ i ^ 2)
  have hK : 0 < K := Real.sqrt_pos.2 hκ0
  have hKκ : ∑ i, κ i ^ 2 = K ^ 2 := (Real.sq_sqrt hκ0.le).symm
  obtain ⟨t₀, ht₀, ht₀κ⟩ := exists_pos_forall_two_mul_le κ
  rcases lt_or_ge b a with hba | hab
  · have : {y : ι → ℝ | ∑ i, y i ∈ Icc a b} = ∅ := by
      ext y
      simp only [Icc_eq_empty_of_lt hba, mem_empty_iff_false, Set.mem_ofPred]
    rw [this, measure_empty]
    exact zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ := ε * K / 16
  have hδ : 0 < δ := by positivity
  set n : ℕ := ⌈(b - a + δ) / t₀⌉₊
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.ceil_pos.2 (by positivity))
  set t := (b - a + δ) / n
  have ht : 0 < t := by positivity
  have htt₀ : t ≤ t₀ := by
    rw [div_le_iff₀ hn, mul_comm, ← div_le_iff₀ ht₀]
    exact Nat.le_ceil _
  have hcover : {y : ι → ℝ | ∑ i, y i ∈ Icc a b} ⊆
      ⋃ k ∈ Finset.range n, {y | ∑ i, y i ∈ Ico (a + k * t) (a + k * t + t)} := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    have hnonneg : 0 ≤ (∑ i, y i - a) / t := div_nonneg (by linarith) ht.le
    refine mem_iUnion₂.2 ⟨⌊(∑ i, y i - a) / t⌋₊, Finset.mem_range.2 ?_, ?_⟩
    · refine (Nat.floor_lt hnonneg).2 ?_
      rw [div_lt_iff₀ ht, show (n : ℝ) * t = b - a + δ by simp only [t]; field_simp]
      linarith
    · have hle := Nat.floor_le hnonneg
      have hlt := Nat.lt_floor_add_one ((∑ i, y i - a) / t)
      rw [le_div_iff₀ ht] at hle
      rw [div_lt_iff₀ ht] at hlt
      exact ⟨by linarith, by linarith⟩
  calc Measure.pi ρ {y | ∑ i, y i ∈ Icc a b}
      ≤ ∑ k ∈ Finset.range n, Measure.pi ρ {y | ∑ i, y i ∈ Ico (a + k * t) (a + k * t + t)} :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _k ∈ Finset.range n, ENNReal.ofReal (16 * t / K) := Finset.sum_le_sum fun k _ ↦
        measure_pi_sum_mem_Ico_le hκ hρ hK hKκ ht (fun i hi ↦ by linarith [ht₀κ i hi]) _
    _ = ENNReal.ofReal (16 * (b - a) / K) + ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add (by have := sub_nonneg.2 hab; positivity) ε.coe_nonneg]
        congr 1
        simp only [t, δ]
        field_simp

/-- **Unit sums of bounded densities**: if independent real variables have densities at most `L`,
every unit linear combination has density at most `16 L`. -/
theorem measure_sum_mul_mem_Icc_le {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {L : ℝ} (hL : ∀ i, ν i ≤ ENNReal.ofReal L • volume)
    {θ : ι → ℝ} (hθ : ∑ i, θ i ^ 2 = 1) (a b : ℝ) :
    Measure.pi ν {x | ∑ i, θ i * x i ∈ Set.Icc a b} ≤ ENNReal.ofReal (16 * L * (b - a)) := by
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hθ
  have hLpos : 0 < L := by
    by_contra h
    have h1 := Measure.le_iff'.1 (hL i₀) univ
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h), zero_smul, measure_univ] at h1
    simp at h1
  set ρ : ι → Measure ℝ := fun i ↦ (ν i).map (θ i * ·)
  have hρ : ∀ i, ENNReal.ofReal (|θ i| / L) • ρ i ≤ volume := by
    intro i
    rcases eq_or_ne (θ i) 0 with h0 | h0
    · simp [h0, Measure.zero_le]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [smul_apply, Measure.map_apply (by fun_prop) hs, smul_eq_mul]
    calc ENNReal.ofReal (|θ i| / L) * ν i ((θ i * ·) ⁻¹' s)
        ≤ ENNReal.ofReal (|θ i| / L) * (ENNReal.ofReal L * volume ((θ i * ·) ⁻¹' s)) := by
          gcongr
          exact Measure.le_iff'.1 (hL i) _
      _ = volume s := by
          rw [Real.volume_preimage_mul_left h0, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            abs_inv, show |θ i| / L * L * |θ i|⁻¹ = 1 by field_simp, ENNReal.ofReal_one,
            one_mul]
  have hpi : Measure.pi ν {x | ∑ i, θ i * x i ∈ Icc a b} =
      Measure.pi ρ {y | ∑ i, y i ∈ Icc a b} := by
    have hS : MeasurableSet {y : ι → ℝ | ∑ i, y i ∈ Icc a b} :=
      measurableSet_Icc.preimage (by fun_prop : Measurable fun y : ι → ℝ ↦ ∑ i, y i)
    rw [← Measure.pi_map_pi fun i ↦ (measurable_const_mul (θ i)).aemeasurable,
      Measure.map_apply (by fun_prop : Measurable fun (x : ι → ℝ) i ↦ θ i * x i) hS]
    rfl
  have hsum : ∑ i, (|θ i| / L) ^ 2 = (L ^ 2)⁻¹ := by
    simp_rw [div_pow, sq_abs]
    rw [← Finset.sum_div, hθ, one_div]
  rw [hpi]
  refine (measure_sum_mem_Icc_le (fun i ↦ by positivity) hρ (by rw [hsum]; positivity) a
    b).trans_eq ?_
  rw [hsum, Real.sqrt_inv, Real.sqrt_sq hLpos.le, div_inv_eq_mul]
  ring_nf

end ProbabilityTheory

namespace MeasureTheory

/-- A density at most `L` against `μ` gives a measure at most `L • μ`. -/
theorem withDensity_ofReal_le_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {L : ℝ} (hf : ∀ᵐ x ∂μ, f x ≤ L) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≤ ENNReal.ofReal L • μ := by
  rw [← withDensity_const]
  exact withDensity_mono (hf.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)

/-- If `ν ≤ B μ`, then `∫ f dν ≤ B ∫ f dμ` for a nonnegative `μ`-integrable `f`. -/
theorem integral_le_mul_integral_of_le_smul {α : Type*} [MeasurableSpace α] {ν μ : Measure α}
    {B : ℝ} (hB : 0 ≤ B) (hνμ : ν ≤ ENNReal.ofReal B • μ) {f : α → ℝ} (hf : 0 ≤ f)
    (hfi : Integrable f μ) : ∫ x, f x ∂ν ≤ B * ∫ x, f x ∂μ := by
  have hi : Integrable f (ENNReal.ofReal B • μ) := hfi.smul_measure ENNReal.ofReal_ne_top
  calc ∫ x, f x ∂ν ≤ ∫ x, f x ∂(ENNReal.ofReal B • μ) :=
        integral_mono_measure hνμ (ae_of_all _ hf) hi
    _ = B * ∫ x, f x ∂μ := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hB, smul_eq_mul]

/-- A nonzero measure `ν ≤ B μ` forces `B > 0`. -/
theorem pos_of_le_ofReal_smul {α : Type*} [MeasurableSpace α] {ν μ : Measure α} [NeZero ν]
    {B : ℝ} (h : ν ≤ ENNReal.ofReal B • μ) : 0 < B := by
  by_contra hB
  rw [ENNReal.ofReal_eq_zero.2 (not_lt.1 hB), zero_smul] at h
  exact NeZero.ne ν (le_antisymm h (Measure.zero_le ν))

end MeasureTheory

namespace ProbabilityTheory

/-- A probability measure on the line with `ν [a, b] ≤ B (b - a)` for all `a ≤ b` is at most
`B` times the Lebesgue measure. -/
theorem le_smul_volume_of_measure_Icc_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a b, a ≤ b → ν (Set.Icc a b) ≤ ENNReal.ofReal (B * (b - a))) :
    ν ≤ ENNReal.ofReal B • volume := by
  have hI (a b : ℝ) : ν (Set.Ioc a b) = ENNReal.ofReal (cdf ν b - cdf ν a) := by
    conv_lhs => rw [← measure_cdf ν]
    exact StieltjesFunction.measure_Ioc _ a b
  have hmono : Monotone fun x ↦ B * x - cdf ν x := fun x y hxy ↦ by
    have h1 := (hI x y).symm.trans_le ((measure_mono Set.Ioc_subset_Icc_self).trans (h x y hxy))
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (sub_nonneg.2 hxy))] at h1
    simp only
    nlinarith
  let G : StieltjesFunction ℝ :=
    ⟨fun x ↦ B * x - cdf ν x, hmono, fun x ↦
      (continuous_const.mul continuous_id).continuousWithinAt.sub ((cdf ν).right_continuous x)⟩
  have hG : ν + G.measure = ENNReal.ofReal B • volume := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ ↦ ?_) fun a b hab ↦ ?_
    · rw [add_apply, StieltjesFunction.measure_Ioc, hI]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    · have hGab : 0 ≤ G b - G a := sub_nonneg.2 (hmono hab.le)
      rw [add_apply, StieltjesFunction.measure_Ioc, hI, smul_apply,
        Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_add (sub_nonneg.2 (monotone_cdf ν hab.le)) hGab]
      congr 1
      change cdf ν b - cdf ν a + (B * b - cdf ν b - (B * a - cdf ν a)) = B * (b - a)
      ring
  rw [← hG]
  exact Measure.le_add_right le_rfl

/-- The Gaussian `N(m, v)`, `v ≠ 0`, has density at most `1/√(2π v)`. -/
theorem gaussianReal_le_smul_volume (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    gaussianReal m v ≤ ENNReal.ofReal (√(2 * Real.pi * v))⁻¹ • volume := by
  rw [gaussianReal_of_var_ne_zero m hv, gaussianPDF_def]
  refine withDensity_ofReal_le_smul (ae_of_all _ fun x ↦ ?_)
  rw [gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div]
  exact neg_nonpos.2 (div_nonneg (sq_nonneg _) (by positivity))

end ProbabilityTheory
