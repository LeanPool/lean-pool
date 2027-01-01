/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.PoleCutoffs
public import LeanPool.SolaUnique.Library.Potential.Wolff.Measurable
public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness

/-!
# The local estimate with a fixed pole cutoff

Assemble the comparison estimates at a fixed pole cutoff, then obtain the
key estimate for the cap measures.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

open Metric Set

/-! ### The estimate at a fixed pole cutoff `ε` -/

/-- Height comparison from above: `w ≤ L + C₃ W^ε`, `W^ε ≤ W ≤ C₁ (u - m₀)` and `u ≤ M` give
`w ≤ L + C₃ C₁ (M - m₀)`. -/
theorem KT3_height_A1 {W We : ENNReal} {u w : EReal} {C₁ C₃ L M m₀ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₃ : 0 ≤ C₃) (hL : 0 ≤ L) (hmM : m₀ ≤ M) (hum : (m₀ : EReal) < u)
    (huM : u ≤ (M : EReal)) (hWL : (W : EReal) ≤ (C₁ : EReal) * (u - m₀)) (hWe : We ≤ W)
    (hw : w ≤ ((ENNReal.ofReal L + ENNReal.ofReal C₃ * We : ENNReal) : EReal)) :
    w ≤ ((L + C₃ * (C₁ * (M - m₀)) : ℝ) : EReal) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, u = t := ⟨u.toReal,
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) huM) (ne_bot_of_gt hum)).symm⟩
  have htM : t ≤ M := EReal.coe_le_coe_iff.1 huM
  have hc : 0 ≤ C₁ * (M - m₀) := mul_nonneg hC₁ (by linarith)
  have h1 : (W : EReal) ≤ ((C₁ * (M - m₀) : ℝ) : EReal) := hWL.trans (by
    rw [← EReal.coe_sub, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left (by linarith) hC₁))
  have h2 : W ≤ ENNReal.ofReal (C₁ * (M - m₀)) := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hc]
    exact h1
  have h3 : ENNReal.ofReal L + ENNReal.ofReal C₃ * We ≤
      ENNReal.ofReal (L + C₃ * (C₁ * (M - m₀))) := by
    rw [ENNReal.ofReal_add hL (mul_nonneg hC₃ hc), ENNReal.ofReal_mul hC₃]
    gcongr
    exact hWe.trans h2
  have e : (((L + C₃ * (C₁ * (M - m₀))) : ℝ) : EReal) =
      ((ENNReal.ofReal (L + C₃ * (C₁ * (M - m₀))) : ENNReal) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  rw [e]
  exact hw.trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 h3)

/-- Height comparison from below: `W^ε / C₃ ≤ w < 2λ`, `u - m₀ ≤ C₂ (I' + W^ε)` and `I' ≤ I` give
`u ≤ m₀ + C₂ (I + 2 C₃ λ)`. -/
theorem KT3_height_A2 {We : ENNReal} {u w Inf : EReal} {C₂ C₃ I m₀ lam : ℝ} (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 < C₃) (hlam : 0 < lam)
    (hlow : ((We / ENNReal.ofReal C₃ : ENNReal) : EReal) ≤ w) (hw : w < ((2 * lam : ℝ) : EReal))
    (hup : u - m₀ ≤ (C₂ : EReal) * (Inf + (We : EReal))) (hInf : Inf ≤ (I : EReal)) :
    u ≤ ((m₀ + C₂ * (I + 2 * C₃ * lam) : ℝ) : EReal) := by
  have h1 : We / ENNReal.ofReal C₃ < ENNReal.ofReal (2 * lam) := by
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity)]
    exact lt_of_le_of_lt hlow hw
  have h2 : We < ENNReal.ofReal (2 * C₃ * lam) := by
    rw [ENNReal.div_lt_iff (Or.inl (by simpa using hC₃)) (Or.inl ENNReal.ofReal_ne_top)] at h1
    rwa [← ENNReal.ofReal_mul (by positivity), show 2 * lam * C₃ = 2 * C₃ * lam by ring] at h1
  have h3 : (We : EReal) ≤ ((2 * C₃ * lam : ℝ) : EReal) := by
    rw [show ((2 * C₃ * lam : ℝ) : EReal) =
        ((ENNReal.ofReal (2 * C₃ * lam) : ENNReal) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h2.le
  have h4 : Inf + (We : EReal) ≤ ((I + 2 * C₃ * lam : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add hInf h3
  have h5 : (C₂ : EReal) * (Inf + We) ≤ ((C₂ * (I + 2 * C₃ * lam) : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h4 (EReal.coe_nonneg.2 hC₂)
  have h6 := hup.trans h5
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))] at h6
  rw [EReal.coe_add, add_comm]
  exact h6

/-- The Euclidean length is at most `n` times the sup norm. -/
theorem KT3_len_le_norm {n : ℕ} (z : Fin n → ℝ) : len z ≤ n * ‖z‖ := by
  unfold len
  rw [show (n : ℝ) * ‖z‖ = Real.sqrt (((n : ℝ) * ‖z‖) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  unfold dot
  have h1 : ∀ i, z i * z i ≤ ‖z‖ ^ 2 := fun i => by
    have h := norm_le_pi_norm z i
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg (z i), abs_mul_abs_self (z i)]
  calc ∑ i, z i * z i ≤ ∑ _i : Fin n, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = (n : ℝ) * ‖z‖ ^ 2 := by simp
    _ ≤ ((n : ℝ) * ‖z‖) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        nlinarith [sq_nonneg ‖z‖]

/-- The closure of a Euclidean ball lies in the sup-norm closed ball of the same radius. -/
theorem KT3_closure_ball_subset {n : ℕ} (x : Fin n → ℝ) (R : ℝ) :
    closure (euclidBall x R : Set (Fin n → ℝ)) ⊆ closedBall x R :=
  closure_minimal (fun y hy => by
    rw [mem_closedBall, dist_eq_norm]
    exact ((PLaplace.norm_le_len _).trans (le_of_lt hy))) isClosed_closedBall

private theorem KT3_compact_infimum_bound {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDc : IsCompact (closure (D : Set (Fin n → ℝ)))) {u : (Fin n → ℝ) → EReal} {r m₀ : ℝ}
    (hr : 0 < r)
    (hpt : ∀ z : closure (D : Set (Fin n → ℝ)), ∃ y ∈ (euclidBall (z : Fin n → ℝ) (r / 4) :
      Set (Fin n → ℝ)), u y ≠ ⊥ ∧ u y ≠ ⊤) :
    ∃ Bi : ℝ, ∀ x ∈ (D : Set (Fin n → ℝ)),
      (⨅ y : (euclidBall x (r / 2) : Set (Fin n → ℝ)), u y - m₀) ≤ (Bi : EReal) := by
  classical
  have hcov : closure (D : Set (Fin n → ℝ)) ⊆
      ⋃ z : closure (D : Set (Fin n → ℝ)), (euclidBall (z : Fin n → ℝ) (r / 4) : Set _) :=
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, show len (x - x) < r / 4 by
      rw [show len (x - x) = 0 by simp [len, dot]]; positivity⟩
  obtain ⟨t, ht⟩ := hDc.elim_finite_subcover _ (fun z => (euclidBall _ _).isOpen) hcov
  choose y hyB hyfin using hpt
  refine ⟨∑ z ∈ t, |(u (y z)).toReal| + |m₀|, fun x hx => ?_⟩
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.1 (ht (subset_closure hx))
  have hyx : len (y z - x) < r / 2 := by
    have h1 : len (y z - (z : Fin n → ℝ)) < r / 4 := hyB z
    have h2 : len (x - (z : Fin n → ℝ)) < r / 4 := hxz
    have h3 : len ((z : Fin n → ℝ) - x) = len (x - (z : Fin n → ℝ)) := by
      rw [show (z : Fin n → ℝ) - x = (-1 : ℝ) • (x - (z : Fin n → ℝ)) by
        rw [neg_one_smul, neg_sub], PLaplace.len_smul]
      simp
    calc len (y z - x) = len ((y z - (z : Fin n → ℝ)) + ((z : Fin n → ℝ) - x)) := by
          rw [sub_add_sub_cancel]
      _ ≤ len (y z - (z : Fin n → ℝ)) + len ((z : Fin n → ℝ) - x) := PLaplace.len_add_le _ _
      _ < r / 2 := by linarith
  have hle : (⨅ y' : (euclidBall x (r / 2) : Set (Fin n → ℝ)), u y' - m₀) ≤ u (y z) - m₀ :=
    iInf_le (fun y' : (euclidBall x (r / 2) : Set (Fin n → ℝ)) => u y' - m₀) ⟨y z, hyx⟩
  refine hle.trans ?_
  rw [← EReal.coe_toReal (hyfin z).2 (hyfin z).1, ← EReal.coe_sub]
  refine EReal.coe_le_coe_iff.2 ?_
  have h1 : |(u (y z)).toReal| ≤ ∑ z ∈ t, |(u (y z)).toReal| :=
    Finset.single_le_sum (f := fun z => |(u (y z)).toReal|) (fun _ _ => abs_nonneg _) hzt
  have h2 := le_abs_self (u (y z)).toReal
  have h3 := neg_abs_le m₀
  linarith

private theorem KT3_ennreal_tail_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {F : X → ENNReal} (hF : Measurable F)
    {Lw ε : ℝ} (hLw : 0 < Lw) (htop : μ (F ⁻¹' {⊤}) < ENNReal.ofReal ε) :
    ∀ᶠ lam : ℝ in atTop, μ {y | ENNReal.ofReal (lam / Lw) < F y} < ENNReal.ofReal ε := by
  set s : ℝ → Set X := fun lam => {y | ENNReal.ofReal (lam / Lw) < F y} with hs_def
  have hs : ∀ lam, MeasurableSet (s lam) := fun lam =>
    measurableSet_lt measurable_const (hF)
  have hanti : Antitone s := fun l₁ l₂ hl y hy =>
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hl hLw.le)) hy
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun lam => (hs lam).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have hsub : (⋂ lam, s lam) ⊆ F ⁻¹' {⊤} := by
    intro y hy
    rw [Set.mem_iInter] at hy
    change F y = ⊤
    by_contra hne
    set t := (F y).toReal
    have h1 := hy (Lw * (t + 1))
    have e : Lw * (t + 1) / Lw = t + 1 := by field_simp
    simp only [hs_def, Set.mem_ofPred_eq, e] at h1
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hne] at h1
    linarith
  exact ht.eventually (gt_mem_nhds ((measure_mono hsub).trans_lt htop))

private theorem KT3_weighted_tail_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {wB : X → EReal} (hwBm : Measurable wB)
    (hwFin : ∀ᵐ x ∂μ, wB x ≠ ⊥ ∧ wB x ≠ ⊤)
    {f₂ : X → ℝ} (hf₂I : Integrable f₂ μ) (hf₂0 : ∀ x, 0 ≤ f₂ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam : ℝ in atTop, (∫ x, (if ((5 * lam / 4 : ℝ) : EReal) < wB x then (1 : ℝ) else 0) *
      f₂ x ∂μ) < ε := by
  have hlim : Tendsto (fun lam => ∫ x, (if ((5 * lam / 4 : ℝ) : EReal) < wB x then
      (1 : ℝ) else 0) * f₂ x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun lam x => (if ((5 * lam / 4 : ℝ) : EReal) < wB x then (1 : ℝ) else 0) * f₂ x)
      (f := fun _ => 0) f₂ (Eventually.of_forall fun lam =>
        ((Measurable.ite (measurableSet_lt measurable_const hwBm) measurable_const
          measurable_const).aestronglyMeasurable.mul hf₂I.aestronglyMeasurable))
      (Eventually.of_forall fun lam => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₂0 x)]
        refine mul_le_of_le_one_left (hf₂0 x) ?_
        split_ifs <;> simp) hf₂I ?_
    · rw [integral_zero] at h
      exact h
    · filter_upwards [hwFin] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (4 / 5 * (|(wB x).toReal| + 1))] with lam hl
      have hle : wB x ≤ ((5 * lam / 4 : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hx.2 hx.1]
        exact EReal.coe_le_coe_iff.2 (by linarith [le_abs_self (wB x).toReal])
      have hn : ¬ ((5 * lam / 4 : ℝ) : EReal) < wB x := not_lt.2 hle
      simp only [hn, ↓reduceIte, zero_mul]
  exact hlim.eventually (gt_mem_nhds hε)

private theorem KT3_scalar_bound {a lam m₀ ν E₀ mass p Λ ε : ℝ}
    (hp : 2 < p) (hν : 0 < ν) (hΛ : 0 < Λ) (hε : 0 < ε)
    (hl0 : 0 < lam) (ha1 : 1 ≤ a) (hE0 : 0 ≤ E₀) (hMass : 0 ≤ mass)
    (hMle : mass ≤ ε) (hl5 : |m₀| < lam) (hc6 : m₀ < a * lam) :
    Λ * ((a * lam - m₀) / ν * E₀) ^ ((p - 1) / p) *
      ((2 / lam) ^ p * (lam * mass / ν)) ^ (1 / p) ≤
      2 * Λ * (2 * a * E₀ / ν) ^ ((p - 1) / p) * (1 / ν) ^ (1 / p) * ε ^ (1 / p) := by
  have hm₀abs' := neg_abs_le m₀
  have hla : lam ≤ a * lam := le_mul_of_one_le_left hl0.le ha1
  have hX : (a * lam - m₀) / ν * E₀ ≤ 2 * a * E₀ / ν * lam := by
    have h1 : a * lam - m₀ ≤ 2 * a * lam := by linarith only [hm₀abs', hl5, hla]
    calc (a * lam - m₀) / ν * E₀ = (a * lam - m₀) * E₀ / ν := by ring
      _ ≤ (2 * a * lam) * E₀ / ν := by gcongr
      _ = 2 * a * E₀ / ν * lam := by ring
  have hX0 : 0 ≤ (a * lam - m₀) / ν * E₀ := mul_nonneg (div_nonneg (by linarith) hν.le) hE0
  have hY : (2 / lam) ^ p * (lam * mass / ν) ≤ (2 / lam) ^ p * lam * (1 / ν) * ε := by
    calc (2 / lam) ^ p * (lam * mass / ν) ≤ (2 / lam) ^ p * (lam * ε / ν) := by
          gcongr
      _ = (2 / lam) ^ p * lam * (1 / ν) * ε := by ring
  have hY0 : 0 ≤ (2 / lam) ^ p * (lam * mass / ν) := by positivity
  have hq' : 0 ≤ (p - 1) / p := div_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ 1 / p := div_nonneg zero_le_one (by linarith)
  have hA0 : 0 ≤ 2 * a * E₀ / ν := by positivity
  have h1 := Real.rpow_le_rpow hX0 hX hq'
  have h2 := Real.rpow_le_rpow hY0 hY hq
  have hl : lam ^ ((p - 1) / p) * lam ^ (1 / p) = lam := by
    rw [← Real.rpow_add hl0, show (p - 1) / p + 1 / p = 1 by field_simp; ring, Real.rpow_one]
  have h2l : ((2 / lam) ^ p) ^ (1 / p) = 2 / lam := by
    rw [one_div p, Real.rpow_rpow_inv (by positivity) (by linarith)]
  calc Λ * ((a * lam - m₀) / ν * E₀) ^ ((p - 1) / p) *
        ((2 / lam) ^ p * (lam * mass / ν)) ^ (1 / p)
      ≤ Λ * (2 * a * E₀ / ν * lam) ^ ((p - 1) / p) *
          ((2 / lam) ^ p * lam * (1 / ν) * ε) ^ (1 / p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hΛ.le) h2 (Real.rpow_nonneg hY0 _)
          (mul_nonneg hΛ.le (Real.rpow_nonneg (by positivity) _))
    _ = Λ * ((2 * a * E₀ / ν) ^ ((p - 1) / p) * lam ^ ((p - 1) / p)) *
          ((2 / lam) * lam ^ (1 / p) * (1 / ν) ^ (1 / p) * ε ^ (1 / p)) := by
        rw [Real.mul_rpow (x := 2 * a * E₀ / ν) (y := lam) hA0 hl0.le,
          Real.mul_rpow (x := (2 / lam) ^ p * lam * (1 / ν)) (y := ε) (by positivity) hε.le,
          Real.mul_rpow (x := (2 / lam) ^ p * lam) (y := 1 / ν) (by positivity) (by positivity),
          Real.mul_rpow (x := (2 / lam) ^ p) (y := lam) (by positivity) hl0.le, h2l]
    _ = Λ * (2 * a * E₀ / ν) ^ ((p - 1) / p) * (1 / ν) ^ (1 / p) * ε ^ (1 / p) *
          (2 / lam * (lam ^ ((p - 1) / p) * lam ^ (1 / p))) := by ring
    _ = 2 * Λ * (2 * a * E₀ / ν) ^ ((p - 1) / p) * (1 / ν) ^ (1 / p) * ε ^ (1 / p) := by
        rw [hl, div_mul_cancel₀ 2 hl0.ne']
        ring

private theorem KT3_profile_data {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal} (hum : Measurable (fun y : Q => u y))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) {Cφ : ℝ} (hCφ : ∀ x, |φ x| ≤ Cφ)
    {g : ℝ → ℝ} {Kg : ℝ≥0} (hg : LipschitzWith Kg g) {Bg : ℝ}
    (hgB : ∀ t, |g t| ≤ Bg) {M : ℝ} (hgM : ∀ t, M ≤ t → g t = 0) :
    let F : (Fin n → ℝ) → ℝ := fun x => g ((min (u x) ((M + 1 : ℝ) : EReal)).toReal) * φ x
    Measurable F ∧ (∀ x, |F x| ≤ Bg * Cφ) ∧
      ∀ x, F x ≠ 0 → x ∈ tsupport φ ∧ u x < (M : EReal) := by
  dsimp only
  set k : ℝ := M + 1 with hk
  set F : (Fin n → ℝ) → ℝ := fun x => g ((min (u x) (k : EReal)).toReal) * φ x with hF_def
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hFm : Measurable F := by
    refine measurable_of_restrict_of_restrict_compl Q.isOpen.measurableSet ?_ ?_
    · have h1 : Measurable fun y : Q => g ((min (u y) (k : EReal)).toReal) * φ y :=
        (hg.continuous.measurable.comp (measurable_ereal_toReal.comp
          (hum.min measurable_const))).mul (hφ.continuous.measurable.comp measurable_subtypeVal)
      exact h1
    · have e : Set.domRestrict (Q : Set (Fin n → ℝ))ᶜ F = fun _ => 0 := by
        funext y
        change g ((min (u y) (k : EReal)).toReal) * φ y = 0
        rw [hφ0 y fun h => y.property (hφQ h), mul_zero]
      rw [e]
      exact measurable_const
  have hFB : ∀ x, |F x| ≤ Bg * Cφ := fun x => by
    rw [abs_mul]
    exact mul_le_mul (hgB _) (hCφ x) (abs_nonneg _) ((abs_nonneg _).trans (hgB 0))
  -- where `F ≠ 0`, the point lies in `D₀` and `u < M`
  have hFne : ∀ x, F x ≠ 0 → x ∈ tsupport φ ∧ u x < (M : EReal) := by
    intro x hx
    have hφx : φ x ≠ 0 := fun h => hx (by simp only [hF_def, h, mul_zero])
    refine ⟨subset_tsupport _ hφx, ?_⟩
    by_contra hge
    rw [not_lt] at hge
    refine hx ?_
    have hmin : (M : EReal) ≤ min (u x) (k : EReal) :=
      le_min hge (EReal.coe_le_coe_iff.2 (by linarith))
    have hfin' : min (u x) (k : EReal) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top k)
        (min_le_right _ _)
    have hM' : M ≤ (min (u x) (k : EReal)).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin' (ne_bot_of_le_ne_bot
        (EReal.coe_ne_bot M) hmin)]
      exact hmin
    simp only [hF_def, hgM _ hM', zero_mul]
  exact ⟨hFm, hFB, hFne⟩

private theorem KT3_cutoff_tail_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {wB : X → EReal} (hwBm : Measurable wB) {f₂ Ψ : X → ℝ}
    (hf₂I : Integrable f₂ μ) (hf₂0 : ∀ x, 0 ≤ f₂ x)
    (hΨ0 : ∀ x, 0 ≤ Ψ x) (hΨ1 : ∀ x, Ψ x ≤ 1)
    {lam : ℝ} (hΨz : ∀ᵐ x ∂μ, wB x ≤ ((5 * lam / 4 : ℝ) : EReal) → Ψ x = 0) :
    (∫ x, Ψ x * f₂ x ∂μ) ≤
      ∫ x, (if ((5 * lam / 4 : ℝ) : EReal) < wB x then 1 else 0) * f₂ x ∂μ := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (hΨ0 x) (hf₂0 x)) ?_ ?_
  · refine hf₂I.mono' ((Measurable.ite (measurableSet_lt measurable_const hwBm)
      measurable_const measurable_const).aestronglyMeasurable.mul hf₂I.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₂0 x)]
    refine mul_le_of_le_one_left (hf₂0 x) ?_
    split_ifs <;> simp
  · filter_upwards [hΨz] with x hx
    split_ifs with h
    · rw [one_mul]
      exact mul_le_of_le_one_left (hf₂0 x) (hΨ1 x)
    · rw [hx (not_lt.1 h)]

private theorem KT3_profile_at_height {g : ℝ → ℝ} {M k k' : ℝ}
    (hgM : ∀ t, M ≤ t → g t = 0) (hk : M ≤ k) (hk' : M ≤ k') (e : EReal) :
    g ((min e (k : EReal)).toReal) = g ((min e (k' : EReal)).toReal) := by
  by_cases he : e < (M : EReal)
  · rw [min_eq_left (he.le.trans (EReal.coe_le_coe_iff.2 hk)),
      min_eq_left (he.le.trans (EReal.coe_le_coe_iff.2 hk'))]
  · rw [not_lt] at he
    have h0 (c : ℝ) (hc : M ≤ c) : g ((min e (c : EReal)).toReal) = 0 := by
      have hmin : (M : EReal) ≤ min e (c : EReal) := le_min he (EReal.coe_le_coe_iff.2 hc)
      have hfin' : min e (c : EReal) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top c) (min_le_right _ _)
      refine hgM _ ?_
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin' (ne_bot_of_le_ne_bot
        (EReal.coe_ne_bot M) hmin)]
      exact hmin
    rw [h0 _ hk, h0 _ hk']

private theorem KT3_measurable_zero_extension {X : Type*} [MeasurableSpace X]
    {B : Set X} (hB : MeasurableSet B) {w : X → EReal}
    (hwm : Measurable fun y : B => w y) :
    let _ : DecidablePred (· ∈ B) := Classical.decPred _
    Measurable (fun x => if x ∈ B then w x else 0) := by
  classical
  refine measurable_of_restrict_of_restrict_compl hB ?_ ?_
  · have e : Set.domRestrict B (fun x => if x ∈ B then w x else 0) =
        fun y : B => w y := funext fun y => by simp only [Set.domRestrict_apply, y.property,
                                                 ↓reduceIte]
    rw [e]
    exact hwm
  · have e : Set.domRestrict Bᶜ (fun x => if x ∈ B then w x else 0) = fun _ => 0 := by
      funext y
      have hy : (y : X) ∉ B := y.property
      simp only [Set.domRestrict_apply, hy, ↓reduceIte]
    rw [e]
    exact measurable_const

private theorem KT3_eq_top_of_top_le {u : EReal} {C m₀ : ℝ} (hm₀ : (m₀ : EReal) < u)
    (h : ⊤ ≤ (C : EReal) * (u - m₀)) : u = ⊤ := by
  by_contra hu
  rw [← EReal.coe_toReal hu (ne_bot_of_gt hm₀), ← EReal.coe_sub, ← EReal.coe_mul] at h
  exact absurd (h.trans_lt (EReal.coe_lt_top _)) (lt_irrefl _)

section ComparisonEstimate

variable {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) {Cφ : ℝ} (hCφ : ∀ x, |φ x| ≤ Cφ)
    {g : ℝ → ℝ} {Kg : ℝ≥0} (hg : LipschitzWith Kg g) {Bg : ℝ} (hgB : ∀ t, |g t| ≤ Bg)
    {M : ℝ} (hgM : ∀ t, M ≤ t → g t = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδQ : cthickening (8 * δ) (tsupport φ) ⊆ (Q : Set (Fin n → ℝ)))
    {m₀ : ℝ} (hm₀ : ∀ x ∈ cthickening (7 * δ) (tsupport φ), (m₀ : EReal) < u x)
    {η₀ : (Fin n → ℝ) → ℝ} (hη₀ : ContDiff ℝ ∞ η₀) (hη₀c : HasCompactSupport η₀)
    (hη₀Q : tsupport η₀ ⊆ cthickening (7 * δ) (tsupport φ)) (hη₀0 : ∀ x, 0 ≤ η₀ x)
    {η₁ : (Fin n → ℝ) → ℝ} (hη₁ : ContDiff ℝ ∞ η₁) (hη₁c : HasCompactSupport η₁)
    (hη₁0 : ∀ x, 0 ≤ η₁ x) (hη₁1 : ∀ x, η₁ x ≤ 1)
    {D₀ D D' B₄ : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDc : IsCompact (closure (D : Set (Fin n → ℝ))))
    (hDQ : closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
    (hD₀D : (D₀ : Set (Fin n → ℝ)) ⊆ D) (hDD' : (D : Set (Fin n → ℝ)) ⊆ D')
    (hKφD₀ : tsupport φ ⊆ D₀)
    (hD'B : closure (D' : Set (Fin n → ℝ)) ⊆ B₄)
    (hD'lower : ∀ x ∈ (D' : Set (Fin n → ℝ)), (m₀ : EReal) < u x)
    (hη₀D' : ∀ x ∈ (D : Set (Fin n → ℝ)), η₀ x = 1)
    (hη₁D' : tsupport η₁ ⊆ D) (hη₁D₀' : ∀ x ∈ (D₀ : Set (Fin n → ℝ)), η₁ x = 1)
    {K : Set Q} {θ : (Fin n → ℝ) → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθU : ∀ x ∈ tsupport θ, (M : EReal) < u x)
    (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x, θ x ≤ 1)
    {r₁ r : ℝ} (hθ1' : ∀ x ∈ cthickening r₁ (Subtype.val '' K : Set (Fin n → ℝ)), θ x = 1)
    {C₁ C₂ C₃ Bi : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hC₃ : 1 ≤ C₃)
    (hWLx : ∀ x ∈ (D' : Set (Fin n → ℝ)),
      (PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r : EReal) ≤
        (C₁ : EReal) * (u x - m₀))
    (hWUx : ∀ x ∈ (D' : Set (Fin n → ℝ)),
      u x - m₀ ≤ (C₂ : EReal) * ((⨅ y : (euclidBall x (r / 2) : Set (Fin n → ℝ)), u y - m₀) +
        (PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r : EReal)))
    (hBi : ∀ x ∈ (D : Set (Fin n → ℝ)),
      (⨅ y : (euclidBall x (r / 2) : Set (Fin n → ℝ)), u y - m₀) ≤ (Bi : EReal))
    (mε : Measure B₄) [IsFiniteMeasure mε]
    (hmεS : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      mε.map Subtype.val S = μ.restrict (Subtype.val ⁻¹'
          ((D' : Set (Fin n → ℝ)) \ (Subtype.val '' K)))
          (Subtype.val ⁻¹' (S ∩ (B₄ : Set (Fin n → ℝ)))))
    (hWe_le : ∀ x, PLaplace.wolff p (by linarith) (mε.map Subtype.val) x r ≤
      PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r)
    (hWe_eq : ∀ x ∈ (D : Set (Fin n → ℝ)), x ∉ cthickening r₁ (Subtype.val '' K) →
      PLaplace.wolff p (by linarith) (mε.map Subtype.val) x r =
        PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r)
    {w : (Fin n → ℝ) → EReal} {Gw : (Fin n → ℝ) → Fin n → ℝ}
    (hw : Positive.IsSuperharmonic B₄ p (kt3ExtField Q b ν p) w)
    (hw0 : ∀ x ∈ (B₄ : Set (Fin n → ℝ)), 0 ≤ w x)
    (hwR : Positive.IsRieszMeasure B₄ (kt3ExtField Q b ν p) w mε)
    (hGw : MemSobolevLoc B₄ 1 le_rfl (fun x => (w x).toReal) Gw)
    {Lw : ℝ} (hLw : 0 < Lw)
    (hwbd : ∀ x ∈ (B₄ : Set (Fin n → ℝ)),
      ((PLaplace.wolff p (by linarith) (mε.map Subtype.val) x r / ENNReal.ofReal C₃ : ENNReal) :
        EReal) ≤ w x ∧
      w x ≤ ((ENNReal.ofReal Lw +
        ENNReal.ofReal C₃ * PLaplace.wolff p (by linarith) (mε.map Subtype.val) x r : ENNReal) :
        EReal))
    (hband : ∀ lam : ℝ, Lw < lam →
      ENNReal.ofReal ν *
        ∫⁻ x in {x | (lam : EReal) < w x ∧ w x < ((2 * lam : ℝ) : EReal)},
          ENNReal.ofReal (len (Gw x)) ^ p ∂(volume.restrict (B₄ : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal lam * mε {y | ENNReal.ofReal (lam / Lw) <
          PLaplace.wolff p (by linarith) (mε.map Subtype.val) (y : Fin n → ℝ) r})

include Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu hμ hφ hφc hφQ hCφ hg hgB hgM hδ hδQ hm₀ hη₀ hη₀c
  hη₀Q hη₀0 hη₁ hη₁c hη₁0 hη₁1 hDc hDQ hD₀D hDD' hKφD₀ hD'B hD'lower hη₀D' hη₁D' hη₁D₀' hθ hθU hθ0
  hθ1 hθ1' hC₁ hC₂ hC₃ hWLx hWUx hBi mε hmεS hWe_le hWe_eq hw hw0 hwR hGw hLw hwbd hband

private theorem KT3_comparison_estimate
    {ε : ℝ} (hε : 0 < ε)
    (hKμ : μ ({y : Q | (y : Fin n → ℝ) ∈ D' ∧ u y = ⊤} \ K) < ENNReal.ofReal ε) :
    |((∫ x in (Q : Set (Fin n → ℝ)), deriv g ((u x).toReal) * φ x * dot (b x (G x)) (G x)) +
        ∫ x in (Q : Set (Fin n → ℝ)), g ((u x).toReal) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) -
      ∫ y : Q, g ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) * φ y ∂μ| ≤
      Bg * Cφ * (2 * Λ * (2 * (2 + 2 * C₂ * C₃) * (∫ x in (Q : Set (Fin n → ℝ)),
          len (b x (G x)) * len (fun i => fderiv ℝ η₀ x (Pi.single i 1))) / ν) ^ ((p - 1) / p) *
          (1 / ν) ^ (1 / p) * ε ^ (1 / p) + ε) := by
  classical
  have hp1 : 1 < p := by linarith
  have : IsLocallyFiniteMeasure μ := hμ.1.2.2.1
  have hum : Measurable (fun y : Q => u y) :=
    (truncationRep_of_superharmonic Q p ν Λ b u hp hpn hν hΛ hb hm hu).1.2.2.1
  obtain ⟨hstr, hmon⟩ := KT3_structureOn_extField hp hν hb hm B₄
  let Kφ := tsupport φ
  let Ka : Set (Fin n → ℝ) := Subtype.val '' K
  -- the profile test `F = g(min(u, M + 1)) φ`
  set k : ℝ := M + 1 with hk
  set F : (Fin n → ℝ) → ℝ := fun x => g ((min (u x) (k : EReal)).toReal) * φ x with hF_def
  obtain ⟨hFm, hFB, hFne⟩ := KT3_profile_data hum hφ hφQ hCφ hg hgB hgM
  -- the open set `O = D₀ \ supp θ` carrying `F`
  let O : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨(D₀ : Set (Fin n → ℝ)) \ tsupport θ, D₀.isOpen.sdiff (isClosed_tsupport θ)⟩
  have hOD : (O : Set (Fin n → ℝ)) ⊆ D := fun x hx => hD₀D hx.1
  have hFO : ∀ x, x ∉ (O : Set (Fin n → ℝ)) → F x = 0 := by
    intro x hx
    by_contra hF0
    obtain ⟨hxK, huM⟩ := hFne x hF0
    exact hx ⟨hKφD₀ hxK, fun hθx => absurd ((hθU x hθx).trans huM) (lt_irrefl _)⟩
  -- the cutoff `ζ = η₁ (1 - θ)`
  set ζ : (Fin n → ℝ) → ℝ := fun x => η₁ x * (1 - θ x) with hζ_def
  have hζ : ContDiff ℝ ∞ ζ := hη₁.mul (contDiff_const.sub hθ)
  have hζc : HasCompactSupport ζ := hη₁c.mul_right
  have hζD : tsupport ζ ⊆ (D : Set (Fin n → ℝ)) := tsupport_mul_subset_left.trans hη₁D'
  have hζ0 : ∀ x, 0 ≤ ζ x := fun x => mul_nonneg (hη₁0 x) (by linarith [hθ1 x])
  have hζ1 : ∀ x, ζ x ≤ 1 := fun x =>
    KT3_mul_le_one (hη₁1 x) (by linarith [hθ1 x]) (by linarith [hθ0 x])
  have hζO : ∀ x ∈ (O : Set (Fin n → ℝ)), ζ x = 1 := by
    rintro x ⟨hx0, hxθ⟩
    simp only [hζ_def, hη₁D₀' x hx0, image_eq_zero_of_notMem_tsupport hxθ, sub_zero, mul_one]
  have hclDB : closure (D : Set (Fin n → ℝ)) ⊆ B₄ := (closure_mono hDD').trans hD'B
  have hDB : (D : Set (Fin n → ℝ)) ⊆ B₄ := subset_closure.trans hclDB
  have hKφ7 : Kφ ⊆ cthickening (7 * δ) Kφ := fun x hx => self_subset_cthickening _ hx
  -- the quantities of the bound
  set a : ℝ := 2 + 2 * C₂ * C₃ with ha
  set E₀ : ℝ := ∫ x in (Q : Set (Fin n → ℝ)),
    len (b x (G x)) * len (fun i => fderiv ℝ η₀ x (Pi.single i 1)) with hE₀
  set Mlam : ℝ → ENNReal := fun lam => mε {y | ENNReal.ofReal (lam / Lw) <
    PLaplace.wolff p (by linarith) (mε.map Subtype.val) (y : Fin n → ℝ) r} with hMlam
  set f₂ : (Fin n → ℝ) → ℝ := fun x =>
    len (b x (G x)) * len (fun i => fderiv ℝ ζ x (Pi.single i 1)) with hf₂
  set wB : (Fin n → ℝ) → EReal := fun x => if x ∈ (B₄ : Set (Fin n → ℝ)) then w x else 0
    with hwB
  set T₂ : ℝ → ℝ := fun lam => ∫ x in (D : Set (Fin n → ℝ)),
    (if ((5 * lam / 4 : ℝ) : EReal) < wB x then 1 else 0) * f₂ x with hT₂
  set Lft : ℝ := (∫ x in (Q : Set (Fin n → ℝ)), deriv g ((u x).toReal) * φ x *
      dot (b x (G x)) (G x)) + ∫ x in (Q : Set (Fin n → ℝ)), g ((u x).toReal) *
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) with hLft
  have hwm : Measurable fun y : (B₄ : Set (Fin n → ℝ)) => w y :=
    (truncationRep_of_superharmonic B₄ p ν (max Λ ν) (kt3ExtField Q b ν p) w hp hpn hν
      (lt_max_of_lt_left hΛ) hstr hmon hw).1.2.2.1
  have hwBm : Measurable wB := KT3_measurable_zero_extension B₄.isOpen.measurableSet hwm
  have hf₂I : Integrable f₂ (volume.restrict (D : Set (Fin n → ℝ))) :=
    (KT3_integrable_len_flux (KT3_fluxLoc hμ) hζ hζc
      (hζD.trans (subset_closure.trans hDQ))).mono_measure
      (Measure.restrict_mono (subset_closure.trans hDQ) le_rfl)
  have hf₂0 : ∀ x, 0 ≤ f₂ x := fun x => mul_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg _)
  -- the bound at one level `λ`
  have hlamb : ∀ lam : ℝ, 0 < lam → Lw < lam → Lw + C₃ * (C₁ * (M - m₀)) ≤ 5 * lam / 4 →
      m₀ + C₂ * (Bi + 2 * C₃ * lam) < a * lam → M + 1 ≤ a * lam → m₀ < a * lam →
      |Lft - ∫ y : Q, F y ∂μ| ≤ Bg * Cφ * (Λ * ((a * lam - m₀) / ν * E₀) ^ ((p - 1) / p) *
        ((2 / lam) ^ p * (lam * (Mlam lam).toReal / ν)) ^ (1 / p) + T₂ lam) := by
    intro lam hlam hLl hA hB hkM hm0
    have hal : 0 < a * lam := by positivity
    obtain ⟨Ψ, zΨ, HΨ, hΨj, hΨm, hΨ0, hΨ1, hzΨ, hzqcΨ, hzwΨ, hΨz, hΨw, hHw, hHb⟩ :=
      KT3_witness_cutoff hp hpn hν (lt_max_of_lt_left hΛ) hstr hmon hw hw0 hGw hlam
    -- `u < aλ` off the poles where `w < 2λ`
    have hA2 : ∀ x ∈ (D : Set (Fin n → ℝ)), x ∉ cthickening r₁ Ka →
        w x < ((2 * lam : ℝ) : EReal) → u x < ((a * lam : ℝ) : EReal) := by
      intro x hxD hxK hwx
      have h := KT3_height_A2 (C₂ := C₂) (C₃ := C₃) (I := Bi) (m₀ := m₀) (by linarith)
        (by linarith) hlam (hwbd x (hDB hxD)).1 hwx
        (by rw [hWe_eq x hxD hxK]; exact hWUx x (hDD' hxD)) (hBi x hxD)
      exact lt_of_le_of_lt h (EReal.coe_lt_coe_iff.2 hB)
    have hnotK : ∀ x, θ x ≠ 1 → x ∉ cthickening r₁ Ka := fun x hθx h => hθx (hθ1' x h)
    have hL1 : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ζ x ≠ 0 → HΨ x ≠ 0 →
        u x < ((a * lam : ℝ) : EReal) := by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hxD hζx hHx
      refine hA2 x hxD (hnotK x fun h => hζx ?_) (hHw x (hDB hxD) hHx)
      simp only [hζ_def, h, sub_self, mul_zero]
    have hL2 : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), x ∈ (O : Set (Fin n → ℝ)) →
        Ψ x < 1 → u x < ((a * lam : ℝ) : EReal) := by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hxD hxO hΨx
      refine hA2 x hxD (hnotK x fun h => ?_) (hΨw x (hDB hxD) hΨx)
      rw [image_eq_zero_of_notMem_tsupport hxO.2] at h
      exact zero_ne_one h
    -- the cap measure at the level `aλ`
    obtain ⟨σ, hσlf, hσ⟩ := KT3_exists_capMeasure hp hpn hν hΛ hb hm hu hμ.2 (a * lam)
    have : IsLocallyFiniteMeasure σ := hσlf
    have hzwD : QuasiEverywhereOn p (D : Set (Fin n → ℝ)) (fun x => zΨ x = Ψ x) := by
      change IsPolar p {x | x ∈ (D : Set (Fin n → ℝ)) ∧ ¬ (zΨ x = Ψ x)}
      refine KT3_isPolar_mono hp1 ?_ hzwΨ
      rintro x ⟨hxD, hx⟩
      exact ⟨hDB hxD, hx⟩
    have key := KT3_transfer_step Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu hμ hOD hDc hDQ
      (KT3_memSobolevLoc_mono hΨj hDB) hΨm hΨ0 hΨ1 (hΨj.2.1 D hDc hclDB)
      (ae_restrict_of_ae_restrict_of_subset hDB hzΨ)
      (fun D'' h1 h2 => hzqcΨ D'' h1 (h2.trans hDB)) hzwD
      hζ hζc hζD hζ0 hζ1 hζO hL1 hL2 σ hσ hFm hFB hFO
    -- `F (1 - Ψ) = F`, and the level test identifies `∫ F dσ`
    have hFΨ : ∀ x, F x * (1 - Ψ x) = F x := by
      intro x
      by_cases hF0 : F x = 0
      · rw [hF0, zero_mul]
      obtain ⟨hxK, huM⟩ := hFne x hF0
      have hxO : x ∈ (O : Set (Fin n → ℝ)) := by
        by_contra hx
        exact hF0 (hFO x hx)
      have hxD : x ∈ (D : Set (Fin n → ℝ)) := hOD hxO
      have hxB : x ∈ (B₄ : Set (Fin n → ℝ)) := hDB hxD
      have hm₀x := hm₀ x (hKφ7 hxK)
      have hmM : m₀ ≤ M := EReal.coe_le_coe_iff.1 (lt_trans hm₀x huM).le
      have hw1 := KT3_height_A1 (C₁ := C₁) (C₃ := C₃) (L := Lw) (by linarith) (by linarith)
        hLw.le hmM hm₀x huM.le (hWLx x (hDD' hxD)) (hWe_le x) (hwbd x hxB).2
      have hw2 : w x ≤ ((5 * lam / 4 : ℝ) : EReal) := hw1.trans (EReal.coe_le_coe_iff.2 hA)
      rw [hΨz x hxB hw2, sub_zero, mul_one]
    have hprof := KT3_profile_at_height hgM (show M ≤ a * lam by linarith)
      (show M ≤ k by linarith)
    have hlev := KT3_level_test Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu hμ hφ hφc hφQ hg hgB hgM
      (show M < a * lam by linarith) hal σ hσ
    have hFσ : ∫ y : Q, F y * (1 - Ψ y) ∂σ = Lft := by
      rw [hLft, ← hlev]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change F y * (1 - Ψ y) = g ((min (u y) ((a * lam : ℝ) : EReal)).toReal) * φ y
      rw [hFΨ, hprof]
    rw [hFσ] at key
    refine key.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((abs_nonneg _).trans (hgB 0))
      ((abs_nonneg _).trans (hCφ 0))))
    -- the residual bound
    have hI1 := KT3_linear_energy_patch Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu hμ hη₀ hη₀c
      (hη₀Q.trans ((cthickening_mono (by linarith) _).trans hδQ)) hη₀0 D.isOpen.measurableSet
      (subset_closure.trans hDQ) hη₀D' hal hm0 (fun x hx => hm₀ x (hη₀Q hx))
    have hI2 := KT3_band_integral (S := {x | (lam : EReal) < w x ∧ w x < ((2 * lam : ℝ) : EReal)})
      hDB (by linarith : (0 : ℝ) < p) hν hlam hHb (measure_ne_top _ _) (hband lam hLl)
      (hΨj.2.1 D hDc hclDB).aestronglyMeasurable
    have hI3 : ∫ x in (D : Set (Fin n → ℝ)), Ψ x * f₂ x ≤ T₂ lam :=
      KT3_cutoff_tail_integral hwBm hf₂I hf₂0 hΨ0 hΨ1 (by
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hxD
        simpa only [hwB, hDB hxD, ↓reduceIte] using hΨz x (hDB hxD))
    have hX0 : 0 ≤ ∫ x in (D : Set (Fin n → ℝ)), len (if u x < ((a * lam : ℝ) : EReal) then G x
        else 0) ^ p := integral_nonneg fun x => Real.rpow_nonneg (PLaplace.len_nonneg _) _
    have hY0 : 0 ≤ ∫ x in (D : Set (Fin n → ℝ)), len (HΨ x) ^ p :=
      integral_nonneg fun x => Real.rpow_nonneg (PLaplace.len_nonneg _) _
    refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0 hI1
      (div_nonneg (by linarith) (by linarith))) hΛ.le) (Real.rpow_le_rpow hY0 hI2
      (div_nonneg zero_le_one (by linarith))) (Real.rpow_nonneg hY0 _)
      (mul_nonneg hΛ.le (Real.rpow_nonneg (hX0.trans hI1) _))) hI3
  -- the mass at the top levels of the witness potential tends below `ε`
  have hWm : Measurable fun x : Fin n → ℝ =>
      PLaplace.wolff p (by linarith) (mε.map Subtype.val) x r :=
    PLaplace.measurable_wolff p _ (mε.map Subtype.val) r
  have hTopBound : mε (Subtype.val ⁻¹' ((fun x : Fin n → ℝ =>
      PLaplace.wolff p (by linarith) (mε.map Subtype.val) x r) ⁻¹' {⊤})) < ENNReal.ofReal ε := by
    have hTop := hWm (measurableSet_singleton ⊤)
    refine lt_of_le_of_lt ?_ hKμ
    rw [← Measure.map_apply measurable_subtypeVal hTop, hmεS _ hTop,
      Measure.restrict_apply (measurable_subtypeVal (hTop.inter B₄.isOpen.measurableSet))]
    refine measure_mono fun y hy => ?_
    obtain ⟨⟨hyW, -⟩, hyE⟩ := hy
    have hyD' : (y : Fin n → ℝ) ∈ (D' : Set (Fin n → ℝ)) := hyE.1
    have hWtop : PLaplace.wolff p (by linarith) (μ.map Subtype.val) (y : Fin n → ℝ) r = ⊤ :=
      top_le_iff.1 (hyW ▸ hWe_le (y : Fin n → ℝ))
    have h := hWLx y hyD'
    rw [hWtop, EReal.coe_ennreal_top] at h
    exact ⟨⟨hyD', KT3_eq_top_of_top_le (hD'lower y hyD') h⟩, fun hyK => hyE.2 ⟨y, hyK, rfl⟩⟩
  have hMev : ∀ᶠ lam in atTop, Mlam lam < ENNReal.ofReal ε :=
    KT3_ennreal_tail_bound mε (hWm.comp measurable_subtypeVal) hLw hTopBound
  -- the tail term tends to zero
  have hT₂ev : ∀ᶠ lam in atTop, T₂ lam < ε :=
    KT3_weighted_tail_bound (volume.restrict (D : Set (Fin n → ℝ))) hwBm
      (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hDB hwR.1,
        ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
          simpa only [hwB, hDB hxD, ↓reduceIte] using hx) hf₂I hf₂0 hε
  -- choose `λ`
  have ha1 : 1 ≤ a := by
    have h := mul_le_mul hC₂ hC₃ zero_le_one (by linarith only [hC₂])
    rw [ha]
    linarith only [h]
  obtain ⟨lam, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_gt_atTop Lw).and
      ((eventually_ge_atTop (4 / 5 * (Lw + C₃ * (C₁ * (M - m₀))))).and
      ((eventually_gt_atTop ((m₀ + C₂ * Bi) / 2)).and ((eventually_ge_atTop (M + 1)).and
      ((eventually_gt_atTop |m₀|).and ((eventually_ge_atTop 0).and (hMev.and hT₂ev)))))))).exists
  have hm₀abs := le_abs_self m₀
  have hla : lam ≤ a * lam := le_mul_of_one_le_left hl0.le ha1
  have hc3 : Lw + C₃ * (C₁ * (M - m₀)) ≤ 5 * lam / 4 := by linarith only [hl2]
  have hc4 : m₀ + C₂ * (Bi + 2 * C₃ * lam) < a * lam := by
    have e : a * lam - (m₀ + C₂ * (Bi + 2 * C₃ * lam)) = 2 * lam - (m₀ + C₂ * Bi) := by
      rw [ha]; ring
    linarith only [e, hl3]
  have hc5 : M + 1 ≤ a * lam := by linarith only [hla, hl4]
  have hc6 : m₀ < a * lam := by linarith only [hm₀abs, hl5, hla]
  have hb' := hlamb lam hl0 hl1 hc3 hc4 hc5 hc6
  have hMle : (Mlam lam).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hl7.le
  have hE0 : 0 ≤ E₀ := integral_nonneg fun x => mul_nonneg (PLaplace.len_nonneg _)
      (PLaplace.len_nonneg _)
  have hT1 := KT3_scalar_bound hp hν hΛ hε hl0 ha1 hE0 ENNReal.toReal_nonneg hMle hl5 hc6
  refine hb'.trans (mul_le_mul_of_nonneg_left (add_le_add hT1 hl8.le)
    (mul_nonneg ((abs_nonneg _).trans (hgB 0)) ((abs_nonneg _).trans (hCφ 0))))

end ComparisonEstimate

section EpsCore

variable {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) {Cφ : ℝ} (hCφ : ∀ x, |φ x| ≤ Cφ)
    {g : ℝ → ℝ} {Kg : ℝ≥0} (hg : LipschitzWith Kg g) {Bg : ℝ} (hgB : ∀ t, |g t| ≤ Bg)
    {M : ℝ} (hgM : ∀ t, M ≤ t → g t = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδQ : cthickening (8 * δ) (tsupport φ) ⊆ (Q : Set (Fin n → ℝ)))
    {m₀ : ℝ} (hm₀ : ∀ x ∈ cthickening (7 * δ) (tsupport φ), (m₀ : EReal) < u x)
    {η₀ : (Fin n → ℝ) → ℝ} (hη₀ : ContDiff ℝ ∞ η₀) (hη₀c : HasCompactSupport η₀)
    (hη₀Q : tsupport η₀ ⊆ cthickening (7 * δ) (tsupport φ)) (hη₀0 : ∀ x, 0 ≤ η₀ x)
    (hη₀D : ∀ x ∈ thickening (2 * δ) (tsupport φ), η₀ x = 1)
    {η₁ : (Fin n → ℝ) → ℝ} (hη₁ : ContDiff ℝ ∞ η₁) (hη₁c : HasCompactSupport η₁)
    (hη₁D : tsupport η₁ ⊆ thickening (2 * δ) (tsupport φ)) (hη₁0 : ∀ x, 0 ≤ η₁ x)
    (hη₁1 : ∀ x, η₁ x ≤ 1) (hη₁D0 : ∀ x ∈ thickening δ (tsupport φ), η₁ x = 1)
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hWL : ∀ (x : Fin n → ℝ) (r m : ℝ), 0 < r →
      closure (euclidBall x (3 * r) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      (∀ y ∈ (euclidBall x (3 * r) : Set (Fin n → ℝ)), (m : EReal) ≤ u y) →
      (PLaplace.wolff p (one_lt_two.trans hp) (μ.map Subtype.val) x r : EReal) ≤
        (C₁ : EReal) * (u x - m))
    {C₂ : ℝ} (hC₂ : 1 ≤ C₂) (hWU : ∀ (x : Fin n → ℝ) (R m : ℝ), 0 < R →
      closure (euclidBall x (3 * R) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      (∀ y ∈ (euclidBall x (3 * R) : Set (Fin n → ℝ)), (m : EReal) ≤ u y) →
      u x - m ≤ (C₂ : EReal) * ((⨅ y : (euclidBall x R : Set (Fin n → ℝ)), u y - m) +
        (PLaplace.wolff p (one_lt_two.trans hp) (μ.map Subtype.val) x (2 * R) : EReal)))
    {C₃ : ℝ} (hC₃ : 1 ≤ C₃) (hKB : ∀ (x₀ : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure (euclidBall x₀ (4 * R))),
        Positive.StructureOn (euclidBall x₀ (4 * R)) p ν (max Λ ν) b →
        (∀ᵐ x ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
          ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η)) →
        μ.Regular → IsFiniteMeasure μ →
        μ.support ⊆ {y : euclidBall x₀ (4 * R) | (y : Fin n → ℝ) ∈ euclidBall x₀ R} →
        ∃ (w : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)),
          Positive.IsSuperharmonic (euclidBall x₀ (4 * R)) p b w ∧
          (∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)), 0 ≤ w x) ∧
          Positive.IsRieszMeasure (euclidBall x₀ (4 * R)) b w μ ∧
          MemSobolevLoc (euclidBall x₀ (4 * R)) 1 le_rfl (fun x => (w x).toReal) G ∧
          (∀ k : ℝ, 0 < k → ∃ v ∈ zeroTraceSubspace (euclidBall x₀ (4 * R)) p,
            v.value =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
              (fun x => (min (w x) (k : EReal)).toReal)) ∧
          ∀ r : ℝ, 0 < r → r < R →
            ∃ L : ℝ, 0 < L ∧
              (∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)),
                ((PLaplace.wolff p (one_lt_two.trans hp) (μ.map Subtype.val) x r /
                    ENNReal.ofReal C₃ : ENNReal) : EReal) ≤ w x ∧
                w x ≤ ((ENNReal.ofReal L + ENNReal.ofReal C₃ *
                    PLaplace.wolff p (one_lt_two.trans hp) (μ.map Subtype.val) x r :
                    ENNReal) : EReal)) ∧
              ∀ lam : ℝ, L < lam →
                ENNReal.ofReal ν *
                    ∫⁻ x in {x | (lam : EReal) < w x ∧ w x < ((2 * lam : ℝ) : EReal)},
                      ENNReal.ofReal (len (G x)) ^ p
                      ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))) ≤
                  ENNReal.ofReal lam * μ {y | ENNReal.ofReal (lam / L) <
                    PLaplace.wolff p (one_lt_two.trans hp) (μ.map Subtype.val) (y : Fin n → ℝ) r})

include Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu hμ hφ hφc hφQ hCφ hg hgB hgM hδ hδQ hm₀ hη₀ hη₀c
  hη₀Q hη₀0 hη₀D hη₁ hη₁c hη₁D hη₁0 hη₁1 hη₁D0 hC₁ hWL hC₂ hWU hC₃ hKB

/-- The estimate at a fixed `ε > 0`: with the fixed patch data (`δ`, a lower bound `m₀` of `u`
near the support of `φ`, cutoffs `η₀`, `η₁`) and the structural constants of the Wolff lower
bound, the Wolff upper bound and the comparison witness theorem,
`|L - ∫ F dμ| ≤ B (C ε^{1/p} + ε)` for the left side `L` of the identity, the profile test
`F = g(min(u, M + 1)) φ`, and `C` independent of `ε`. -/
theorem KT3_eps_core
    {ε : ℝ} (hε : 0 < ε) :
    |((∫ x in (Q : Set (Fin n → ℝ)), deriv g ((u x).toReal) * φ x * dot (b x (G x)) (G x)) +
        ∫ x in (Q : Set (Fin n → ℝ)), g ((u x).toReal) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) -
      ∫ y : Q, g ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) * φ y ∂μ| ≤
      Bg * Cφ * (2 * Λ * (2 * (2 + 2 * C₂ * C₃) * (∫ x in (Q : Set (Fin n → ℝ)),
          len (b x (G x)) * len (fun i => fderiv ℝ η₀ x (Pi.single i 1))) / ν) ^ ((p - 1) / p) *
          (1 / ν) ^ (1 / p) * ε ^ (1 / p) + ε) := by
  classical
  have hp1 : 1 < p := by linarith
  have : IsLocallyFiniteMeasure μ := hμ.1.2.2.1
  have hum : Measurable (fun y : Q => u y) :=
    (truncationRep_of_superharmonic Q p ν Λ b u hp hpn hν hΛ hb hm hu).1.2.2.1
  have hfin := hμ.1.1
  -- the patches `D₀ ⊆ D ⊆ D'` around the support of `φ`
  set Kφ : Set (Fin n → ℝ) := tsupport φ with hKφ
  have hcth : ∀ s : ℝ, s ≤ 8 * δ → cthickening s Kφ ⊆ (Q : Set (Fin n → ℝ)) := fun s hs =>
    (cthickening_mono hs _).trans hδQ
  let D₀ : TopologicalSpace.Opens (Fin n → ℝ) := ⟨thickening δ Kφ, isOpen_thickening⟩
  let D : TopologicalSpace.Opens (Fin n → ℝ) := ⟨thickening (2 * δ) Kφ, isOpen_thickening⟩
  let D' : TopologicalSpace.Opens (Fin n → ℝ) := ⟨thickening (3 * δ) Kφ, isOpen_thickening⟩
  have hclD : closure (D : Set (Fin n → ℝ)) ⊆ cthickening (2 * δ) Kφ :=
    closure_thickening_subset_cthickening _ _
  have hclD' : closure (D' : Set (Fin n → ℝ)) ⊆ cthickening (3 * δ) Kφ :=
    closure_thickening_subset_cthickening _ _
  have hDc : IsCompact (closure (D : Set (Fin n → ℝ))) :=
    hφc.cthickening.of_isClosed_subset isClosed_closure hclD
  have hD'c : IsCompact (closure (D' : Set (Fin n → ℝ))) :=
    hφc.cthickening.of_isClosed_subset isClosed_closure hclD'
  have hDQ : closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := hclD.trans (hcth _ (by
      linarith))
  have hD'Q : closure (D' : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) :=
    hclD'.trans (hcth _ (by linarith))
  have hD₀D : (D₀ : Set (Fin n → ℝ)) ⊆ D := thickening_mono (by linarith) _
  have hDD' : (D : Set (Fin n → ℝ)) ⊆ D' := thickening_mono (by linarith) _
  have hKφD₀ : Kφ ⊆ D₀ := self_subset_thickening hδ _
  -- the poles in `D'` up to `ε`
  obtain ⟨K, hKc, hKsub, hKμ⟩ := KT3_exists_pole_compact μ hum (V := (D' : Set (Fin n → ℝ)))
    D'.isOpen.measurableSet hD'c hD'Q (ε := ENNReal.ofReal ε) (by simpa using hε)
  set Ka : Set (Fin n → ℝ) := Subtype.val '' K with hKa_def
  have hKa : IsCompact Ka := hKc.image continuous_subtypeVal
  -- the cutoff `θ` of the poles, supported where `u > M`
  set U : Set (Fin n → ℝ) := (D' : Set (Fin n → ℝ)) ∩
    {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ (M : EReal) < u x} with hU_def
  have hUo : IsOpen U := by
    obtain ⟨V, hVo, hV⟩ := (lowerSemicontinuousOn_iff_preimage_Ioi.1 hu.2.2.2.1) (M : EReal)
    have e : {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ (M : EReal) < u x} =
        (Q : Set (Fin n → ℝ)) ∩ V := by
      rw [← hV]; rfl
    rw [hU_def, e]
    exact D'.isOpen.inter (Q.isOpen.inter hVo)
  have hKaU : Ka ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(hKsub hy).1, y.property, ?_⟩
    rw [(hKsub hy).2]
    exact EReal.coe_lt_top M
  obtain ⟨θ, hθ, _, hθU, hθ0, hθ1, r₁, hr₁, hθ1'⟩ := KT3_exists_cutoff hKa hUo hKaU
  set r : ℝ := min r₁ δ with hr_def
  have hr : 0 < r := lt_min hr₁ hδ
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have hrδ : r ≤ δ := min_le_right _ _
  -- geometry of the balls around points of `D'`
  have hmemth : ∀ x ∈ (D' : Set (Fin n → ℝ)), ∃ z ∈ Kφ, dist x z < 3 * δ := fun x hx =>
    mem_thickening_iff.1 hx
  have hball7 : ∀ x ∈ (D' : Set (Fin n → ℝ)), ∀ ρ : ℝ, ρ ≤ 3 * δ →
      closure (euclidBall x ρ : Set (Fin n → ℝ)) ⊆ cthickening (7 * δ) Kφ := by
    intro x hx ρ hρ y hy
    obtain ⟨z, hz, hxz⟩ := hmemth x hx
    have hyx := KT3_closure_ball_subset x ρ hy
    rw [mem_closedBall] at hyx
    exact mem_cthickening_of_dist_le y z _ Kφ hz (by linarith [dist_triangle y x z])
  have hWLx : ∀ x ∈ (D' : Set (Fin n → ℝ)),
      (PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r : EReal) ≤
        (C₁ : EReal) * (u x - m₀) := fun x hx =>
    hWL x r m₀ hr ((hball7 x hx _ (by linarith)).trans (hcth _ (by linarith)))
      fun y hy => (hm₀ y (hball7 x hx _ (by linarith) (subset_closure hy))).le
  have hWUx : ∀ x ∈ (D' : Set (Fin n → ℝ)),
      u x - m₀ ≤ (C₂ : EReal) * ((⨅ y : (euclidBall x (r / 2) : Set (Fin n → ℝ)), u y - m₀) +
        (PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r : EReal)) := by
    intro x hx
    have h := hWU x (r / 2) m₀ (by positivity)
      ((hball7 x hx _ (by linarith)).trans (hcth _ (by linarith)))
      fun y hy => (hm₀ y (hball7 x hx _ (by linarith) (subset_closure hy))).le
    rwa [show 2 * (r / 2) = r by ring] at h
  -- a uniform bound for the infima over the balls `B(x, r/2)`, `x ∈ D`
  have hpt : ∀ z : closure (D : Set (Fin n → ℝ)), ∃ y ∈ (euclidBall (z : Fin n → ℝ) (r / 4) :
      Set (Fin n → ℝ)), u y ≠ ⊥ ∧ u y ≠ ⊤ := by
    intro z
    have hsub : (euclidBall (z : Fin n → ℝ) (r / 4) : Set (Fin n → ℝ)) ⊆
        (Q : Set (Fin n → ℝ)) := by
      intro y hy
      have h1 : y ∈ cthickening (r / 4) (cthickening (2 * δ) Kφ) :=
        mem_cthickening_of_dist_le y z _ _ (hclD z.property) (by
          rw [dist_eq_norm]; exact (PLaplace.norm_le_len _).trans (le_of_lt hy))
      exact hcth _ (by linarith)
        (cthickening_cthickening_subset (by positivity) (by positivity) _ h1)
    refine KT3_exists_finite_point hfin (euclidBall _ _).isOpen ⟨(z : Fin n → ℝ), ?_⟩ hsub
    change len ((z : Fin n → ℝ) - (z : Fin n → ℝ)) < r / 4
    rw [sub_self, show len (0 : Fin n → ℝ) = 0 by simp [len, dot]]
    positivity
  obtain ⟨Bi, hBi⟩ := KT3_compact_infimum_bound (m₀ := m₀) hDc hr hpt
  -- the comparison ball `B(0, 4 R₀)`
  obtain ⟨R₁, hR₁⟩ := (hφc.cthickening (r := 3 * δ)).isBounded.subset_closedBall
    (0 : Fin n → ℝ)
  set R₀ : ℝ := n * |R₁| + r + 1 with hR₀_def
  have hR₀ : 0 < R₀ := by positivity
  have hrR₀ : r < R₀ := by
    have : 0 ≤ (n : ℝ) * |R₁| := by positivity
    linarith
  have hcthB : cthickening (3 * δ) Kφ ⊆ (euclidBall (0 : Fin n → ℝ) R₀ : Set (Fin n → ℝ)) := by
    intro y hy
    have h1 : ‖y‖ ≤ R₁ := by simpa [dist_eq_norm] using hR₁ hy
    change len (y - 0) < R₀
    rw [sub_zero]
    calc len y ≤ n * ‖y‖ := KT3_len_le_norm y
      _ ≤ n * |R₁| := mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (Nat.cast_nonneg n)
      _ < R₀ := by linarith
  let B₄ : TopologicalSpace.Opens (Fin n → ℝ) := euclidBall (0 : Fin n → ℝ) (4 * R₀)
  have hR₀B : (euclidBall (0 : Fin n → ℝ) R₀ : Set (Fin n → ℝ)) ⊆ B₄ := fun y hy => by
    change len (y - 0) < 4 * R₀
    have : len (y - 0) < R₀ := hy
    linarith
  have hD'B : closure (D' : Set (Fin n → ℝ)) ⊆ B₄ := (hclD'.trans hcthB).trans hR₀B
  -- the witness measure `μ ⌊ (D' \ K)` on `B₄`
  set E : Set Q := Subtype.val ⁻¹' ((D' : Set (Fin n → ℝ)) \ Ka) with hE_def
  set mε : Measure B₄ := Measure.comap (Subtype.val : B₄ → Fin n → ℝ)
    ((μ.restrict E).map (Subtype.val : Q → Fin n → ℝ)) with hmε_def
  have hmεS : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      mε.map Subtype.val S = μ.restrict E (Subtype.val ⁻¹' (S ∩ (B₄ : Set (Fin n → ℝ)))) :=
    fun S hS => KT3_map_comap_restrict_apply μ E hS
  have hμE : μ E < ⊤ := (measure_mono (show E ⊆ Subtype.val ⁻¹' closure (D' : Set (Fin n → ℝ))
    from fun y hy => subset_closure hy.1)).trans_lt (KT3_measure_preimage_lt_top μ hD'c hD'Q)
  have : IsFiniteMeasure mε := by
    constructor
    have h := hmεS Set.univ MeasurableSet.univ
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ] at h
    rw [h]
    exact (measure_mono (Set.subset_univ _)).trans_lt (by
      rw [Measure.restrict_apply_univ]
      exact hμE)
  have : LocallyCompactSpace B₄ := B₄.isOpen.locallyCompactSpace
  have hsupp : mε.support ⊆ {y : B₄ | (y : Fin n → ℝ) ∈ euclidBall (0 : Fin n → ℝ) R₀} := by
    refine (Measure.support_subset_of_isClosed (t := Subtype.val ⁻¹' cthickening (3 * δ) Kφ)
      (isClosed_cthickening.preimage continuous_subtypeVal) ?_).trans fun y hy => hcthB hy
    rw [mem_ae_iff, ← Set.preimage_compl]
    have h := hmεS _ (isClosed_cthickening (δ := 3 * δ) (E := Kφ)).isOpen_compl.measurableSet
    rw [Measure.map_apply measurable_subtypeVal
      isClosed_cthickening.isOpen_compl.measurableSet] at h
    rw [h, Measure.restrict_apply (measurable_subtypeVal ((isClosed_cthickening.isOpen_compl.inter
      B₄.isOpen).measurableSet))]
    refine measure_mono_null (fun y hy => ?_) measure_empty
    exact absurd (thickening_subset_cthickening _ _ hy.2.1) hy.1.1
  -- the comparison witness for `μ ⌊ (D' \ K)`
  obtain ⟨hstr, hmon⟩ := KT3_structureOn_extField hp hν hb hm B₄
  obtain ⟨w, Gw, hw, hw0, hwR, hGw, -, hwr⟩ := hKB 0 R₀ hR₀ (kt3ExtField Q b ν p) mε hstr hmon
    inferInstance inferInstance hsupp
  obtain ⟨Lw, hLw, hwbd, hband⟩ := hwr r hr hrR₀
  -- the Wolff potentials of `μ ⌊ (D' \ K)` and of `μ`
  have hWe_le : ∀ x, PLaplace.wolff p (by linarith) (mε.map Subtype.val) x r ≤
      PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r := by
    intro x
    refine KT3_wolff_mono p _ x r fun t _ _ => ?_
    have hS : MeasurableSet {y : Fin n → ℝ | len (y - x) < t} :=
      (isOpen_lt (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    rw [hmεS _ hS, Measure.map_apply measurable_subtypeVal hS]
    exact (Measure.restrict_le_self _).trans (measure_mono (Set.preimage_mono
        Set.inter_subset_left))
  have hWe_eq : ∀ x ∈ (D : Set (Fin n → ℝ)), x ∉ cthickening r₁ Ka →
      PLaplace.wolff p (by linarith) (mε.map Subtype.val) x r =
        PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r := by
    intro x hxD hxK
    refine KT3_wolff_congr p _ x r fun t _ htr => ?_
    have hS : MeasurableSet {y : Fin n → ℝ | len (y - x) < t} :=
      (isOpen_lt (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    have hSD' : {y : Fin n → ℝ | len (y - x) < t} ⊆ (D' : Set (Fin n → ℝ)) \ Ka := by
      intro y hy
      have hyx : dist y x < δ := by
        rw [dist_eq_norm]
        exact lt_of_le_of_lt (PLaplace.norm_le_len _) (lt_of_lt_of_le hy (htr.le.trans hrδ))
      refine ⟨?_, fun hyK => hxK ?_⟩
      · obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hxD
        exact mem_thickening_iff.2 ⟨z, hz, by linarith [dist_triangle y x z]⟩
      · refine mem_cthickening_of_dist_le x y _ _ hyK ?_
        rw [dist_comm, dist_eq_norm]
        exact (PLaplace.norm_le_len _).trans (le_of_lt (lt_of_lt_of_le hy (htr.le.trans hrr₁)))
    have hSB : {y : Fin n → ℝ | len (y - x) < t} ⊆ (B₄ : Set (Fin n → ℝ)) :=
      fun y hy => hD'B (subset_closure (hSD' hy).1)
    rw [hmεS _ hS, Measure.map_apply measurable_subtypeVal hS, Set.inter_eq_left.2 hSB,
      Measure.restrict_apply (measurable_subtypeVal hS)]
    congr 1
    exact Set.inter_eq_left.2 fun y hy => hSD' hy
  exact KT3_comparison_estimate Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu hμ hφ hφc hφQ hCφ
    hg hgB hgM hδ hδQ hm₀ hη₀ hη₀c hη₀Q hη₀0 hη₁ hη₁c hη₁0 hη₁1
    hDc hDQ hD₀D hDD' hKφD₀ hD'B
    (fun y hy => hm₀ y (cthickening_mono (by linarith) _
      (thickening_subset_cthickening _ _ hy))) hη₀D hη₁D hη₁D0 hθ
    (fun _ hx => (hθU hx).2.2) hθ0 hθ1 hθ1' hC₁ hC₂ hC₃ hWLx hWUx hBi mε hmεS
    hWe_le hWe_eq hw hw0 hwR hGw hLw hwbd hband hε hKμ

end EpsCore

/-- The diagonal identity for a profile vanishing at the top:for a bounded Lipschitz `g` with
`g = 0` on `[M, ∞)`, `∫ g'(u) φ b(x, G) · G + ∫ g(u) b(x, G) · Dφ = ∫ g(min(u, M + 1)) φ dμ`
(the bound of `KT3_eps_core` for every `ε > 0`, then `ε → 0`). -/
theorem KT3_key {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ)))
    {g : ℝ → ℝ} {Kg : ℝ≥0} (hg : LipschitzWith Kg g) {Bg : ℝ} (hgB : ∀ t, |g t| ≤ Bg)
    {M : ℝ} (hgM : ∀ t, M ≤ t → g t = 0) :
    (∫ x in (Q : Set (Fin n → ℝ)), deriv g ((u x).toReal) * φ x * dot (b x (G x)) (G x)) +
        ∫ x in (Q : Set (Fin n → ℝ)), g ((u x).toReal) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      ∫ y : Q, g ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) * φ y ∂μ := by
  have hp1 : 1 < p := by linarith
  obtain ⟨Cφ₀, hCφ₀⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hCφ : ∀ x, |φ x| ≤ Cφ₀ := fun x => by simpa [Real.norm_eq_abs] using hCφ₀ x
  obtain ⟨δ', hδ', hδ'Q⟩ := hφc.exists_cthickening_subset_open Q.isOpen hφQ
  set δ : ℝ := δ' / 8 with hδ_def
  have hδ : 0 < δ := by positivity
  have hδQ : cthickening (8 * δ) (tsupport φ) ⊆ (Q : Set (Fin n → ℝ)) := by
    rw [show 8 * δ = δ' by rw [hδ_def]; ring]; exact hδ'Q
  have hK7 : IsCompact (cthickening (7 * δ) (tsupport φ)) := hφc.cthickening
  have hK7Q : cthickening (7 * δ) (tsupport φ) ⊆ (Q : Set (Fin n → ℝ)) :=
    (cthickening_mono (by linarith) _).trans hδQ
  obtain ⟨m₀, hm₀⟩ := KT3_exists_lower hu hK7 hK7Q
  obtain ⟨η₀, hη₀, hη₀c, hη₀U, hη₀0, -, r₀, hr₀, hη₀1⟩ := KT3_exists_cutoff
    (hφc.cthickening (r := 2 * δ)) (isOpen_thickening (δ := 3 * δ) (E := tsupport φ))
    (cthickening_subset_thickening' (by positivity) (by linarith) _)
  obtain ⟨η₁, hη₁, hη₁c, hη₁U, hη₁0, hη₁1, r₁, hr₁, hη₁1'⟩ := KT3_exists_cutoff
    (hφc.cthickening (r := δ)) (isOpen_thickening (δ := 2 * δ) (E := tsupport φ))
    (cthickening_subset_thickening' (by positivity) (by linarith) _)
  obtain ⟨C₁, hC₁, hWL⟩ := KT3_wolff_lower Q p ν Λ b u μ hp hpn hν hΛ hb hm hu hμ.1
  obtain ⟨C₂, hC₂, hWU⟩ := KT3_wolff_upper Q p ν Λ b u μ hp hpn hν hΛ hb hm hu hμ.1
  obtain ⟨C₃, hC₃, hKB⟩ := exists_comparison_on_ball p ν (max Λ ν) hp hpn hν
    (lt_max_of_lt_left hΛ)
  have hbound := fun ε (hε : 0 < ε) => KT3_eps_core Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu hμ
    hφ hφc hφQ hCφ hg hgB hgM hδ hδQ hm₀ hη₀ hη₀c
    (hη₀U.trans ((thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)))
    hη₀0 (fun x hx => hη₀1 x (self_subset_cthickening _
      (thickening_subset_cthickening _ _ hx)))
    hη₁ hη₁c hη₁U hη₁0 hη₁1
    (fun x hx => hη₁1' x (self_subset_cthickening _ (thickening_subset_cthickening _ _ hx)))
    hC₁ hWL hC₂ hWU hC₃ hKB hε
  set d := |((∫ x in (Q : Set (Fin n → ℝ)), deriv g ((u x).toReal) * φ x *
      dot (b x (G x)) (G x)) + ∫ x in (Q : Set (Fin n → ℝ)), g ((u x).toReal) *
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) -
      ∫ y : Q, g ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) * φ y ∂μ| with hd
  set Cst : ℝ := 2 * Λ * (2 * (2 + 2 * C₂ * C₃) * (∫ x in (Q : Set (Fin n → ℝ)),
      len (b x (G x)) * len (fun i => fderiv ℝ η₀ x (Pi.single i 1))) / ν) ^ ((p - 1) / p) *
      (1 / ν) ^ (1 / p) with hCst
  have hlim : Tendsto (fun ε : ℝ => Bg * Cφ₀ * (Cst * ε ^ (1 / p) + ε)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ => Bg * Cφ₀ * (Cst * ε ^ (1 / p) + ε)) 0 :=
      continuousAt_const.mul ((continuousAt_const.mul
        (Real.continuousAt_rpow_const 0 (1 / p) (Or.inr (by positivity)))).add continuousAt_id)
    have h0 : Bg * Cφ₀ * (Cst * (0 : ℝ) ^ (1 / p) + 0) = 0 := by
      rw [Real.zero_rpow (by positivity)]; ring
    have ht := hc.tendsto
    rw [h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hd0 : d ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => hbound ε hε)
  have := abs_nonpos_iff.1 hd0
  linarith

end PLaplace.Testing
