/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergySolutions
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.RellichCompactness
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.Sobolev.RellichCompactness

/-!
# Almost-everywhere compactness

Use compactness of zero extensions and a diagonal argument to extract an
almost-everywhere convergent subsequence from the truncation bounds.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff ENNReal

/-- `L¹` by `Lᵖ` for a function vanishing a.e. off a compact set `K`:
`∫ |f| ≤ ‖f‖ₚ |K|^{1 - 1/p}`. -/
theorem DE1_lintegral_le_of_ae_supp {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p) {f : (Fin n → ℝ) → E}
    (hf : AEStronglyMeasurable f volume) (hsupp : ∀ᵐ x ∂volume, x ∉ K → f x = 0) :
    ∫⁻ x, ‖f x‖ₑ ≤ eLpNorm f (ENNReal.ofReal p) volume * volume K ^ (1 - 1 / p) := by
  have hae : f =ᵐ[volume] K.indicator f := by
    filter_upwards [hsupp] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hx hxK]
  rw [← eLpNorm_one_eq_lintegral_eNorm hf, eLpNorm_congr_ae hae,
    eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
    (p := 1) (q := ENNReal.ofReal p) (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp)
    hf.restrict
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith), Measure.restrict_apply_univ,
    div_one] at h
  exact h.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

/-- The gradient norm of a Sobolev element is at most its graph norm. -/
theorem DE1_norm_grad_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace Ω p) : ‖w.grad‖ ≤ ‖w‖ :=
  WithLp.norm_snd_le (x := w.1)

/-- The `Lᵖ` seminorm of an `Lᵖ` element bounded in norm by `M`. -/
theorem DE1_eLpNorm_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ p)]
    (f : Lp E (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ‖f‖ ≤ M) : eLpNorm (⇑f) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M := by
  have key : ∀ g : (Fin n → ℝ) → E, eLpNorm g (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) =
      eLpNorm g (ENNReal.ofReal p) volume := fun g => by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  have h := Lp.eLpNorm_ne_top f
  rw [Lp.norm_def] at hM
  rw [← key, ← ENNReal.ofReal_toReal h]
  exact ENNReal.ofReal_le_ofReal hM

/-- Compactness for bounded sequences in `W^{1,p}_0(Ω)`, `Ω` bounded: some subsequence converges
a.e. on `Ω`. The zero extensions vanish off the compact set `closure Ω` and are bounded in
`W^{1,1}(ℝⁿ)`, so Rellich compactness in `L¹` gives an `L¹`-convergent subsequence, and
a further subsequence converges a.e. -/
theorem DE1_exists_subseq_ae {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (v : ℕ → zeroTraceSubspace Ω p) {M : ℝ} (hM : ∀ j, ‖v j‖ ≤ M) :
    ∃ (k : ℕ → ℕ) (g : (Fin n → ℝ) → ℝ), StrictMono k ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (v (k j) : SobolevSpace Ω p).value x) atTop (𝓝 (g x)) := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  set K := closure (Ω : Set (Fin n → ℝ)) with hK_def
  have hK : IsCompact K := hΩ.isCompact_closure
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have hΩK : (Ω : Set (Fin n → ℝ)) ⊆ K := subset_closure
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨u, hu⟩ : ∃ u : ℕ → SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
      ∀ j, u j = Z (v j) := ⟨_, fun _ => rfl⟩
  have hZu : ∀ j, ⇑(u j).value =ᵐ[volume]
        (Ω : Set (Fin n → ℝ)).indicator ⇑(v j : SobolevSpace Ω p).value ∧
      ⇑(u j).grad =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(v j : SobolevSpace Ω p).grad :=
    fun j => by rw [hu]; exact hZ (v j)
  have huM : ∀ j, ‖u j‖ ≤ M := fun j => by
    rw [hu, LinearIsometry.norm_map]
    exact hM j
  obtain ⟨V, hV_def⟩ : ∃ V : ℕ → (Fin n → ℝ) → ℝ, ∀ j, V j = K.indicator ⇑(u j).value :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ → Fin n → (Fin n → ℝ) → ℝ, ∀ j i x, G j i x = (u j).grad x i :=
    ⟨_, fun _ _ _ => rfl⟩
  have hVae : ∀ j, V j =ᵐ[volume] ⇑(u j).value := fun j => by
    filter_upwards [(hZu j).1] with x hx
    rw [hV_def]
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · have hxΩ : x ∉ (Ω : Set (Fin n → ℝ)) := fun h => hxK (hΩK h)
      rw [Set.indicator_of_notMem hxK, hx, Set.indicator_of_notMem hxΩ]
  have hgsupp : ∀ j, ∀ᵐ x ∂volume, x ∉ K → (u j).grad x = 0 := fun j => by
    filter_upwards [(hZu j).2] with x hx hxK
    have hxΩ : x ∉ (Ω : Set (Fin n → ℝ)) := fun h => hxK (hΩK h)
    rw [hx, Set.indicator_of_notMem hxΩ]
  have hVm : ∀ j, Measurable (V j) := fun j => by
    rw [hV_def]
    exact (Lp.stronglyMeasurable _).measurable.indicator hK.measurableSet
  have hGm : ∀ j i, Measurable (G j i) := fun j i => by
    rw [show G j i = fun x => (u j).grad x i from funext (hG_def j i)]
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable.comp
      (Lp.stronglyMeasurable (u j).grad).measurable
  have hVi : ∀ j, Integrable (V j) volume := fun j => by
    refine Integrable.congr ?_ (hVae j).symm
    refine Integrable.congr ?_ (hZu j).1.symm
    exact (integrable_indicator_iff hΩm).2
      ((Lp.memLp (v j : SobolevSpace Ω p).value).integrable (ENNReal.one_le_ofReal.2 hp1))
  have hgi : ∀ j, Integrable (⇑(u j).grad) volume := fun j => by
    refine Integrable.congr ?_ (hZu j).2.symm
    exact (integrable_indicator_iff hΩm).2
      ((Lp.memLp (v j : SobolevSpace Ω p).grad).integrable (ENNReal.one_le_ofReal.2 hp1))
  have hGi : ∀ j i, Integrable (G j i) volume := fun j i => by
    rw [show G j i = fun x => (u j).grad x i from funext (hG_def j i)]
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp (hgi j)
  have hW : ∀ j (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, V j x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G j i x * φ x := by
    intro j i φ hφ hc
    obtain ⟨-, -, h3⟩ := (u j).2 i φ hφ hc (by simp)
    have e1 : ∀ g : (Fin n → ℝ) → ℝ, ∫ x in
        ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)), g x = ∫ x, g x :=
      fun g => by rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    rw [e1, e1] at h3
    have hcongr : (fun x => V j x * fderiv ℝ φ x (Pi.single i 1)) =ᵐ[volume]
        fun x => (u j).value x * fderiv ℝ φ x (Pi.single i 1) :=
      (hVae j).mono fun x hx => by simp only [hx]
    rw [integral_congr_ae hcongr]
    simp_rw [hG_def]
    exact h3
  have hsupp : ∀ j x, x ∉ K → V j x = 0 := fun j x hx => by
    rw [hV_def]
    exact Set.indicator_of_notMem hx _
  set cK : ℝ≥0∞ := volume K ^ (1 - 1 / p) with hcK
  have hcK_ne : cK ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (by rw [sub_nonneg]; exact div_le_one_of_le₀ hp1 (by linarith)) hK.measure_lt_top.ne
  have hVl : ∀ j, ∫⁻ x, ‖V j x‖ₑ ≤ ENNReal.ofReal M * cK := fun j => by
    refine (DE1_lintegral_le_of_ae_supp hK hp1 (hVm j).aestronglyMeasurable
      (Eventually.of_forall (hsupp j))).trans ?_
    rw [eLpNorm_congr_ae (hVae j)]
    exact mul_le_mul_left (DE1_eLpNorm_le _ ((sobolev_norm_value_le _).trans (huM j))) _
  have hA : ∀ j, ∫ x, ‖V j x‖ ≤ (ENNReal.ofReal M * cK).toReal := fun j => by
    rw [integral_norm_eq_lintegral_eNorm (hVm j).aestronglyMeasurable]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcK_ne) (hVl j)
  have hGB : ∀ j, ∑ i, ∫⁻ x, ‖G j i x‖ₑ ≤
      (Fintype.card (Fin n) : ℝ≥0∞) * (ENNReal.ofReal M * cK) := fun j => by
    calc ∑ i, ∫⁻ x, ‖G j i x‖ₑ ≤ ∑ _i : Fin n, ∫⁻ x, ‖(u j).grad x‖ₑ := by
          refine Finset.sum_le_sum fun i _ => lintegral_mono fun x => ?_
          rw [hG_def, ← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ i)
      _ = (Fintype.card (Fin n) : ℝ≥0∞) * ∫⁻ x, ‖(u j).grad x‖ₑ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card (Fin n) : ℝ≥0∞) * (ENNReal.ofReal M * cK) := by
          gcongr
          refine (DE1_lintegral_le_of_ae_supp hK hp1 (hgi j).aestronglyMeasurable
            (hgsupp j)).trans ?_
          exact mul_le_mul_left (DE1_eLpNorm_le _ ((DE1_norm_grad_le _).trans (huM j))) _
  obtain ⟨k, g, hk, hlim⟩ := exists_subseq_tendsto_L1_of_compactSupport hK hVm hVi hGm hGi hW
      hsupp hA
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcK_ne)) hGB
  have hmeas : TendstoInMeasure volume (fun j => V (k j)) atTop ⇑g := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    refine hlim.congr fun j => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm ((hVm _).aestronglyMeasurable.sub
      (Lp.aestronglyMeasurable g))]
    simp only [Pi.sub_apply]
  obtain ⟨σ, hσ, hae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨k ∘ σ, ⇑g, hk.comp hσ, ?_⟩
  have hall : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ j, V j x = (v j : SobolevSpace Ω p).value x := by
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_restrict_of_ae ((hVae j).trans (hZu j).1),
      ae_restrict_mem hΩm] with x h1 h2
    rw [h1, Set.indicator_of_mem h2]
  filter_upwards [ae_restrict_of_ae hae, hall] with x h1 h2
  simp only [Function.comp_apply, ← h2]
  exact h1

/-- The diagonal subsequence: if each property `P m` can be reached along a further subsequence
of any subsequence, is inherited by subsequences, and only depends on tails, then one strictly
increasing `σ` has all the properties `P m` at once. -/
theorem DE1_exists_diag {P : ℕ → (ℕ → ℕ) → Prop}
    (hP : ∀ m (φ : ℕ → ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (StrictMono φ → P m (φ ∘ ψ)))
    (hsub : ∀ m (φ ψ : ℕ → ℕ), P m φ → StrictMono ψ → P m (φ ∘ ψ))
    (htail : ∀ m (φ : ℕ → ℕ) (N : ℕ), P m (fun j => φ (j + N)) → P m φ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ m, P m σ := by
  choose ψ hψ hPψ using hP
  -- the nested subsequences `Φ m = ψ 0 ∘ ψ 1 ∘ ⋯ ∘ ψ m`
  let Φ : ℕ → ℕ → ℕ := fun m => Nat.rec (ψ 0 id) (fun m Φm => Φm ∘ ψ (m + 1) Φm) m
  have hΦ0 : Φ 0 = ψ 0 id := rfl
  have hΦs : ∀ m, Φ (m + 1) = Φ m ∘ ψ (m + 1) (Φ m) := fun m => rfl
  have hΦm : ∀ m, StrictMono (Φ m) := by
    intro m
    induction m with
    | zero => rw [hΦ0]; exact hψ 0 id
    | succ m ih => rw [hΦs]; exact ih.comp (hψ _ _)
  have hΦP : ∀ m, P m (Φ m) := by
    intro m
    cases m with
    | zero =>
      rw [hΦ0]
      exact hPψ 0 id strictMono_id
    | succ m => rw [hΦs]; exact hPψ _ _ (hΦm m)
  -- `Φ (m + i) = Φ m ∘ R m i` with `R m (i + 1) = R m i ∘ ψ (m + i + 1) (Φ (m + i))`
  let R : ℕ → ℕ → ℕ → ℕ := fun m i =>
    Nat.rec id (fun i Ri => Ri ∘ ψ (m + i + 1) (Φ (m + i))) i
  have hR0 : ∀ m, R m 0 = id := fun m => rfl
  have hRs : ∀ m i, R m (i + 1) = R m i ∘ ψ (m + i + 1) (Φ (m + i)) := fun m i => rfl
  have hRm : ∀ m i, StrictMono (R m i) := by
    intro m i
    induction i with
    | zero => rw [hR0]; exact strictMono_id
    | succ i ih => rw [hRs]; exact ih.comp (hψ _ _)
  have hΦR : ∀ m i, Φ (m + i) = Φ m ∘ R m i := by
    intro m i
    induction i with
    | zero => rw [hR0]; rfl
    | succ i ih =>
      rw [hRs, ← Function.comp_assoc, ← ih, show m + (i + 1) = m + i + 1 by omega, hΦs]
  refine ⟨fun j => Φ j j, strictMono_nat_of_lt_succ fun j => ?_, fun m => ?_⟩
  · change Φ j j < Φ (j + 1) (j + 1)
    rw [hΦs, Function.comp_apply]
    exact hΦm j (lt_of_lt_of_le (Nat.lt_succ_self j) ((hψ (j + 1) (Φ j)).id_le (j + 1)))
  · refine htail m _ m ?_
    have e : (fun j => Φ (j + m) (j + m)) = Φ m ∘ fun j => R m j (j + m) := by
      funext j
      change Φ (j + m) (j + m) = Φ m (R m j (j + m))
      rw [show j + m = m + j from Nat.add_comm j m, hΦR]
      rfl
    rw [e]
    refine hsub m _ _ (hΦP m) (strictMono_nat_of_lt_succ fun j => ?_)
    change R m j (j + m) < R m (j + 1) (j + 1 + m)
    rw [hRs, Function.comp_apply]
    exact hRm m j (lt_of_lt_of_le (show j + m < j + 1 + m by omega)
      ((hψ (m + j + 1) (Φ (m + j))).id_le (j + 1 + m)))

/-- A truncation strictly inside `(-k, k)` is the identity: `|T_k t| < k → T_k t = t`. -/
theorem DE1_trunc_eq_of_abs_lt {k : ℝ} (hk : 0 < k) {t : ℝ} (h : |trunc k hk t| < k) :
    trunc k hk t = t := by
  unfold trunc at h ⊢
  have h1 := abs_lt.1 h
  have h2 : min t k = t := by
    refine min_eq_left (le_of_not_gt fun hc => ?_)
    rw [min_eq_right hc.le, max_eq_right (by linarith)] at h1
    linarith [h1.2]
  rw [h2] at h1 ⊢
  rcases le_or_gt (-k) t with h3 | h3
  · exact max_eq_right h3
  · rw [max_eq_left h3.le] at h1
    linarith [h1.1]

/-- Step 4, a.e. convergence of the approximate solutions: if the truncations `T_k w_j` lie in
`W^{1,p}_0(Ω)` with `‖D T_k w_j‖ₚ^p ≤ C k` (the truncation energy estimate), then some subsequence
`w_{σ j}` converges a.e. on `Ω` to a real-valued `u`. For each level `k_m = m + 1` the
truncations are bounded in `W^{1,p}_0(Ω)` by the Poincaré inequality, so one diagonal subsequence
makes all of
them converge a.e. (`DE1_exists_subseq_ae`, `DE1_exists_diag`); where the limit of `T_{k_m} w_j`
is inside `(-k_m, k_m)` the sequence itself converges, and the remaining set is null since
`|{|T_{k_m} w_j| > m}| ≤ K^p C (m + 1) / m^p → 0` (Chebyshev, `p > 1`). -/
theorem DE1_exists_subseq_ae_of_trunc {n : ℕ} (hn : 1 ≤ n)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (w : ℕ → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hb : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (w j x)) ∧
      ‖v.grad‖ ^ p ≤ C * k) :
    ∃ (σ : ℕ → ℕ) (u : (Fin n → ℝ) → ℝ), StrictMono σ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => w (σ j) x) atTop (𝓝 (u x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨K, hK0, hK⟩ := DE1_norm_le_grad hn Ω hΩ p
  have hp0 : 0 < p := by linarith
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ → ℝ, ∀ m, k m = (m : ℝ) + 1 := ⟨_, fun _ => rfl⟩
  have hk0 : ∀ m, 0 < k m := fun m => by rw [hk_def]; positivity
  choose v hv0 hvv hvg using fun m j => hb j (k m) (hk0 m)
  have hC : 0 ≤ C := by
    have h := (Real.rpow_nonneg (norm_nonneg (v 0 0).grad) p).trans (hvg 0 0)
    rw [hk_def, Nat.cast_zero, zero_add, mul_one] at h
    exact h
  -- the truncations at a fixed level are bounded in `W^{1,p}_0(Ω)`
  have hvn : ∀ m j, ‖v m j‖ ≤ K * (C * k m) ^ (1 / p) := by
    intro m j
    have h1 := hK ⟨v m j, hv0 m j⟩
    have h2 : ‖(v m j).grad‖ ≤ (C * k m) ^ (1 / p) := by
      calc ‖(v m j).grad‖ = (‖(v m j).grad‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ (C * k m) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hvg m j) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0.le)
  -- one diagonal subsequence along which every level converges a.e.
  obtain ⟨σ, hσ, hPσ⟩ := DE1_exists_diag
    (P := fun m φ => ∃ L : (Fin n → ℝ) → ℝ, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (v m (φ j)).value x) atTop (𝓝 (L x)))
    (fun m φ => by
      obtain ⟨ψ, L, hψ, hL⟩ := DE1_exists_subseq_ae hΩ
        (fun j => (⟨v m (φ j), hv0 m (φ j)⟩ : zeroTraceSubspace Ω p)) (fun j => hvn m (φ j))
      exact ⟨ψ, hψ, fun _ => ⟨L, hL⟩⟩)
    (fun m φ ψ ⟨L, hL⟩ hψ => ⟨L, hL.mono fun x hx => hx.comp hψ.tendsto_atTop⟩)
    (fun m φ N ⟨L, hL⟩ => ⟨L, hL.mono fun x hx => (tendsto_add_atTop_iff_nat N).1 hx⟩)
  choose L hL using hPσ
  have hLall : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ m,
      Tendsto (fun j => (v m (σ j)).value x) atTop (𝓝 (L m x)) := ae_all_iff.2 hL
  have hvall : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ m j,
      (v m j).value x = trunc (k m) (hk0 m) (w j x) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun j => hvv m j
  -- Chebyshev: `|{m < |T_{k_m} w_j|}| ≤ K^p C k_m / m^p`
  have hcheb : ∀ m j : ℕ, 1 ≤ m →
      volume.restrict (Ω : Set (Fin n → ℝ)) {x | (m : ℝ) < ‖(v m j).value x‖} ≤
        ENNReal.ofReal (K ^ p * (C * k m) * ((m : ℝ) ^ p)⁻¹) := by
    intro m j hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hmp : 0 < (m : ℝ) ^ p := Real.rpow_pos_of_pos hm0 p
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg ((v m j).value x)) p)
      (integrable_norm_rpow (v m j).value) ((m : ℝ) ^ p)
    rw [integral_Lp_norm_rpow] at h1
    have h2 : ‖(v m j).value‖ ^ p ≤ K ^ p * (C * k m) := by
      have h3 : ‖(v m j).value‖ ≤ K * (C * k m) ^ (1 / p) :=
        (sobolev_norm_value_le _).trans (hvn m j)
      calc ‖(v m j).value‖ ^ p ≤ (K * (C * k m) ^ (1 / p)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) h3 hp0.le
        _ = K ^ p * (C * k m) := by
            rw [Real.mul_rpow hK0.le (Real.rpow_nonneg (mul_nonneg hC (hk0 m).le) _),
              ← Real.rpow_mul (mul_nonneg hC (hk0 m).le), one_div_mul_cancel hp0.ne',
              Real.rpow_one]
    have hsub : {x | (m : ℝ) < ‖(v m j).value x‖} ⊆
        {x | (m : ℝ) ^ p ≤ ‖(v m j).value x‖ ^ p} := fun x hx =>
      Real.rpow_le_rpow hm0.le (le_of_lt hx) hp0.le
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hmp, mul_comm]
    exact h1.trans h2
  -- the set where no level stays strictly inside is null
  have hnull : volume.restrict (Ω : Set (Fin n → ℝ)) {x | ∀ m, k m ≤ |L m x|} = 0 := by
    have hbound : ∀ m, 1 ≤ m → volume.restrict (Ω : Set (Fin n → ℝ)) {x | ∀ m, k m ≤ |L m x|} ≤
        ENNReal.ofReal (K ^ p * (C * k m) * ((m : ℝ) ^ p)⁻¹) := by
      intro m hm
      obtain ⟨T, hT⟩ : ∃ T : ℕ → Set (Fin n → ℝ), ∀ J,
          T J = {x | ∀ j, J ≤ j → (m : ℝ) < ‖(v m (σ j)).value x‖} := ⟨_, fun _ => rfl⟩
      have hTmono : Monotone T := by
        intro J J' hJJ' x hx
        rw [hT] at hx ⊢
        exact fun j hj => hx j (hJJ'.trans hj)
      have hTle : ∀ J, volume.restrict (Ω : Set (Fin n → ℝ)) (T J) ≤
          ENNReal.ofReal (K ^ p * (C * k m) * ((m : ℝ) ^ p)⁻¹) := fun J => by
        refine le_trans (measure_mono fun x hx => ?_) (hcheb m (σ J) hm)
        rw [hT] at hx
        exact hx J le_rfl
      have hU := tendsto_measure_iUnion_atTop (μ := volume.restrict (Ω : Set (Fin n → ℝ))) hTmono
      have hUle := le_of_tendsto' hU hTle
      calc volume.restrict (Ω : Set (Fin n → ℝ)) {x | ∀ m, k m ≤ |L m x|}
          ≤ volume.restrict (Ω : Set (Fin n → ℝ)) (⋃ J, T J) := by
            refine measure_mono_ae ?_
            filter_upwards [hLall] with x hx hxN
            have hlt : (m : ℝ) < |L m x| := by
              have := hxN m
              rw [hk_def] at this
              linarith
            have hev := ((continuous_norm.tendsto _).comp (hx m)).eventually_const_lt
              (show (m : ℝ) < ‖L m x‖ by rwa [Real.norm_eq_abs])
            obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
            refine Set.mem_iUnion.2 ⟨J, ?_⟩
            rw [hT]
            exact fun j hj => hJ j hj
        _ ≤ _ := hUle
    have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (K ^ p * (C * k m) * ((m : ℝ) ^ p)⁻¹))
        atTop (𝓝 0) := by
      have e : ∀ m : ℕ, 1 ≤ m → K ^ p * (C * k m) * ((m : ℝ) ^ p)⁻¹ =
          K ^ p * C * ((m : ℝ) ^ (-(p - 1)) + (m : ℝ) ^ (-p)) := by
        intro m hm
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
        rw [hk_def, ← Real.rpow_neg hm0.le, show -(p - 1) = 1 + -p by ring,
          Real.rpow_add hm0, Real.rpow_one]
        ring
      have h1 : Tendsto (fun m : ℕ => K ^ p * C * ((m : ℝ) ^ (-(p - 1)) + (m : ℝ) ^ (-p)))
          atTop (𝓝 (K ^ p * C * (0 + 0))) :=
        (((tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).add
          ((tendsto_rpow_neg_atTop hp0).comp tendsto_natCast_atTop_atTop)).const_mul _
      rw [add_zero, mul_zero] at h1
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto _).comp (h1.congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact (e m hm).symm
    exact le_antisymm (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hbound⟩)) bot_le
  -- off that null set, the sequence converges
  have hex : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∃ m, |L m x| < k m := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    by_contra hcon
    exact hx fun m => not_lt.1 fun h => hcon ⟨m, h⟩
  refine ⟨σ, fun x => limUnder atTop (fun j => w (σ j) x), hσ, ?_⟩
  filter_upwards [hex, hLall, hvall] with x ⟨m, hm⟩ hxL hxv
  refine tendsto_nhds_limUnder ⟨L m x, ?_⟩
  have hev : ∀ᶠ j in atTop, |(v m (σ j)).value x| < k m :=
    ((continuous_abs.tendsto _).comp (hxL m)).eventually_lt_const hm
  refine (hxL m).congr' ?_
  filter_upwards [hev] with j hj
  rw [hxv m (σ j)] at hj ⊢
  exact DE1_trunc_eq_of_abs_lt (hk0 m) hj

end PLaplace.DMOP

end
