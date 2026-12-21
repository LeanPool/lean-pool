/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHPrefixPushGaussianDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHPrefixPushJacobian
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeInteriorDensityAux
public import Mathlib.Probability.ConditionalProbability

/-! # CH conditional gaussian small gap -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PathLaws.DL

/-- Integrating the accepted pointwise Gaussian comparison with the accepted
prefix-push Jacobian gives the mass estimate in Corwin–Hammond Lemma 5.12,
(41). Here the coordinates are actual positions, not centered noises. -/
theorem ch_prefix_push_gaussian_lintegral {n : ℕ} (j : Fin n)
    (δ M : ℝ) (v : ℝ≥0) (hδ : 0 < δ) (hM : 0 ≤ M) (hv : 0 < v)
    (a : Fin (n + 1) → ℝ) (ha : ∀ i, |a i| ≤ M)
    (S : Set (Fin (n + 1) → ℝ)) (hS : MeasurableSet S)
    (hbound : ∀ z ∈ S, StrictAnti z ∧ z 0 ≤ M ∧
      z j.castSucc - z j.succ < δ) :
    let F (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :=
      if i ≤ j.castSucc then z i + (1 + (z j.castSucc - z j.succ) / δ) else z i
    let p (z : Fin (n + 1) → ℝ) :=
      ENNReal.ofReal (∏ i, gaussianPDFReal (a i) v (z i))
    ENNReal.ofReal (1 + δ⁻¹) *
        (ENNReal.ofReal (Real.exp (-((j.val + 1 : ℕ) : ℝ) * (8*M + 4) /
          (2*(v : ℝ)))) * ∫⁻ z in S, p z ∂volume) ≤
      ∫⁻ z in F '' S, p z ∂volume := by
  classical
  dsimp only
  -- Integrate the density comparison over the original measurable set.
  have hpoint : ∀ z ∈ S,
      ENNReal.ofReal (Real.exp (-((j.val + 1 : ℕ) : ℝ) * (8*M + 4) /
          (2*(v : ℝ)))) * ENNReal.ofReal (∏ i, gaussianPDFReal (a i) v (z i)) ≤
        ENNReal.ofReal (∏ i, gaussianPDFReal (a i) v
          (if i ≤ j.castSucc then z i + (1 + (z j.castSucc - z j.succ) / δ) else z i)) := by
    intro z hz
    have h := hbound z hz
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (ch_gaussian_prefix_push_density j δ M v hδ hM hv a z ha h.1
      h.2.1 h.2.2)
  have hint := setLIntegral_mono' (μ := volume) hS hpoint
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hint
  -- The accepted change of variables supplies the constant Jacobian.
  have hj := ch_prefix_push_lintegral j δ hδ S hS
    (fun z => ENNReal.ofReal (∏ i, gaussianPDFReal (a i) v (z i)))
  exact le_trans (mul_le_mul_right hint _) hj.ge

/-- The author-approved translated-image Fatou repair to the printed inclusion
in Corwin–Hammond Lemma 5.12, (40). If the translated images lie in `Q`,
the untranslated image has at most the mass of `Q` for any continuous
nonnegative density. -/
theorem ch_translated_image_fatou {n : ℕ}
    (S Q : Set (Fin (n + 1) → ℝ))
    (p : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hp : Continuous p)
    (d : ℕ → Fin (n + 1) → ℝ) (hd : Filter.Tendsto d Filter.atTop (𝓝 0))
    (hcontain : ∀ m, (fun z => z + d m) '' S ⊆ Q) :
    ∫⁻ z in S, p z ∂volume ≤ ∫⁻ z in Q, p z ∂volume := by
  -- Translation preserves volume and puts each image inside Q.
  have htranslate (m : ℕ) :
      (∫⁻ z in S, p (z + d m) ∂volume) ≤ ∫⁻ z in Q, p z ∂volume := by
    have hpres := measurePreserving_add_right (volume : Measure (Fin (n + 1) → ℝ)) (d m)
    have h := hpres.setLIntegral_comp_emb (MeasurableEquiv.addRight (d m)).measurableEmbedding p S
    rw [h]
    exact lintegral_mono_set (hcontain m)
  -- Pointwise continuity identifies the Fatou liminf with the original density.
  have hlim (z : Fin (n + 1) → ℝ) :
      Filter.liminf (fun m => p (z + d m)) Filter.atTop = p z := by
    have ht : Filter.Tendsto (fun m => p (z + d m)) Filter.atTop (𝓝 (p z)) := by
      have hz := ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => z) Filter.atTop (𝓝 z)).add hd)
      exact (hp.tendsto z).comp (by simpa only [add_zero] using hz)
    exact ht.liminf_eq
  calc
    ∫⁻ z in S, p z ∂volume = ∫⁻ z in S, Filter.liminf (fun m => p (z + d m)) Filter.atTop ∂volume
      := by
      apply lintegral_congr
      intro z
      exact (hlim z).symm
    _ ≤ Filter.liminf (fun m => ∫⁻ z in S, p (z + d m) ∂volume) Filter.atTop :=
      lintegral_liminf_le (fun m => (hp.comp (continuous_id.add continuous_const)).measurable)
    _ ≤ ∫⁻ z in Q, p z ∂volume := Filter.liminf_le_of_frequently_le' (.of_forall htranslate)

/-- The Gaussian mass bound for the author-approved translated-image Fatou repair
to the printed inclusion in Corwin–Hammond Lemma 5.12, (40). The vectors are
actual positions with means `a`, and containment follows from strict positive
displacement as used in `prefix_push_mass_le`. -/
theorem ch_gaussian_translated_image_fatou {n : ℕ}
    (S Q : Set (Fin (n + 1) → ℝ))
    (a : Fin (n + 1) → ℝ) (v : ℝ≥0)
    (d : ℕ → Fin (n + 1) → ℝ) (hd : Filter.Tendsto d Filter.atTop (𝓝 0))
    (hcontain : ∀ m, (fun z => z + d m) '' S ⊆ Q) :
    (∫⁻ z in S, ENNReal.ofReal (∏ i, gaussianPDFReal (a i) v (z i)) ∂volume) ≤
      ∫⁻ z in Q, ENNReal.ofReal (∏ i, gaussianPDFReal (a i) v (z i)) ∂volume := by
  apply ch_translated_image_fatou S Q _ _ d hd hcontain
  apply ENNReal.continuous_ofReal.comp
  apply continuous_finsetProd
  intro i _
  unfold gaussianPDFReal
  fun_prop

private theorem prefix_push_mass_le {n : ℕ} (j : Fin n) (δ : ℝ) (hδ : 0 < δ)
    (a : Fin (n + 1) → ℝ) (v : ℝ≥0) (B Q : Set (Fin (n + 1) → ℝ))
    (hBQ : B ⊆ Q)
    (hOrd : ∀ z ∈ Q, StrictAnti z)
    (hPush : ∀ z ∈ Q, ∀ d : Fin (n + 1) → ℝ, StrictAnti d →
      (∀ i, 0 < d i) → z + d ∈ Q) :
    (∫⁻ z in (fun (z : Fin (n + 1) → ℝ) i =>
      if i ≤ j.castSucc then z i + (1 + (z j.castSucc - z j.succ) / δ) else z i) '' B,
      ENNReal.ofReal (∏ i, gaussianPDFReal (a i) v (z i)) ∂volume) ≤
    ∫⁻ z in Q, ENNReal.ofReal (∏ i, gaussianPDFReal (a i) v (z i)) ∂volume := by
  let F := fun (z : Fin (n + 1) → ℝ) i =>
      if i ≤ j.castSucc then z i + (1 + (z j.castSucc - z j.succ) / δ) else z i
  let d := fun (m : ℕ) (i : Fin (n + 1)) => ((n + 1 : ℕ) - (i.val : ℝ)) / ((m : ℝ) + 1)
  have hd : Filter.Tendsto d Filter.atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((n + 1 : ℕ) - (i.val :
      ℝ))
    simpa [d, div_eq_mul_inv] using h
  have hpos (m : ℕ) (i : Fin (n + 1)) : 0 < d m i := by
    dsimp [d]
    have hi : (i.val : ℝ) < (n + 1 : ℕ) := by exact_mod_cast i.isLt
    positivity
  have hanti (m : ℕ) : StrictAnti (d m) := by
    intro i k hik
    dsimp [d]
    apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (m : ℝ) + 1)).2
    have hi : (i.val : ℝ) < k.val := by exact_mod_cast hik
    linarith
  -- A positive decreasing perturbation makes the weak prefix lift strict.
  have hcontain (m : ℕ) : (fun z => z + d m) '' (F '' B) ⊆ Q := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzQ := hBQ hz
    have hgap : 0 < z j.castSucc - z j.succ := by
      have h := hOrd z hzQ (show j.castSucc < j.succ by simp [Fin.lt_def])
      linarith
    let s := 1 + (z j.castSucc - z j.succ) / δ
    have hs : 0 < s := by dsimp [s]; positivity
    let D : Fin (n + 1) → ℝ := fun i => (if i ≤ j.castSucc then s else 0) + d m i
    have hDpos : ∀ i, 0 < D i := by
      intro i
      dsimp [D]
      split_ifs <;> linarith [hpos m i]
    have hDanti : StrictAnti D := by
      intro i k hik
      have hh := hanti m hik
      dsimp [D]
      split_ifs with hi hk
      · linarith
      · exact False.elim (hk (le_trans (le_of_lt hik) hi))
      · linarith
      · linarith
    have h := hPush z hzQ D hDanti hDpos
    convert h using 1
    ext i
    dsimp [F, D, s, Pi.add_apply]
    split_ifs <;> ring
  exact ch_gaussian_translated_image_fatou (F '' B) Q a v d hd hcontain

/-- The integrated adjacent-gap estimate in Corwin–Hammond Lemma 5.12,
(40)–(41), with strict positive displacement handled by translated images. -/
theorem ch_prefix_push_gaussian_mass_bound {n : ℕ} (j : Fin n)
    (δ M : ℝ) (v : ℝ≥0) (hδ : 0 < δ) (hM : 0 ≤ M) (hv : 0 < v)
    (a : Fin (n + 1) → ℝ) (ha : ∀ i, |a i| ≤ M)
    (B Q : Set (Fin (n + 1) → ℝ)) (hB : MeasurableSet B) (hQ : MeasurableSet Q)
    (hBQ : B ⊆ Q) (hOrd : ∀ z ∈ Q, StrictAnti z)
    (hPush : ∀ z ∈ Q, ∀ d : Fin (n + 1) → ℝ, StrictAnti d →
      (∀ i, 0 < d i) → z + d ∈ Q)
    (hbound : ∀ z ∈ B, StrictAnti z ∧ z 0 ≤ M ∧
      z j.castSucc - z j.succ < δ) :
    ENNReal.ofReal (1 + δ⁻¹) *
      (ENNReal.ofReal (Real.exp (-((j.val + 1 : ℕ) : ℝ) * (8*M + 4) /
        (2*(v : ℝ)))) * (Measure.pi (fun i => gaussianReal (a i) v)) B) ≤
    (Measure.pi (fun i => gaussianReal (a i) v)) Q := by
  -- Equation (41) expands the source mass; translated images justify (40).
  have hexpand := ch_prefix_push_gaussian_lintegral j δ M v hδ hM hv a ha B hB hbound
  have htransport := prefix_push_mass_le j δ hδ a v B Q hBQ hOrd hPush
  rw [brownian_endpoint_gaussian_product_density v (by exact_mod_cast hv) a,
    withDensity_apply _ hB, withDensity_apply _ hQ]
  exact hexpand.trans htransport

/-- The actual-position auxiliary for Corwin–Hammond Lemma 5.12. Conditional
on the ordered feasible set, the capped small-gap probability is uniformly
small. To recover (39) for centered noise `N`, write `z = a + N` and apply this
bound with actual cap `2M`: the centered cap `N 0 ≤ M` and `|a 0| ≤ M` imply
`z 0 ≤ 2M`. Use the square of the lower standard-deviation bound as the lower
variance bound. -/
theorem ch_conditional_gaussian_small_gap
    (n : ℕ) (M c ε : ℝ) (hM : 0 ≤ M) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (a : Fin (n+1) → ℝ) (v : NNReal), c ≤ (v : ℝ) →
          (∀ i, |a i| ≤ M) → ∀ (Q : Set (Fin (n+1) → ℝ)),
          MeasurableSet Q → (∀ z ∈ Q, StrictAnti z) →
          (∀ z ∈ Q, ∀ d : Fin (n+1) → ℝ, StrictAnti d →
            (∀ i, 0 < d i) → z + d ∈ Q) →
          ∀ (i j : Fin (n+1)), i < j →
        (cond (Measure.pi (fun i => gaussianReal (a i) v)) Q)
          {z | z i - z j < δ ∧ z 0 ≤ M} < ENNReal.ofReal ε := by
  -- Choose the gap threshold using only the uniform reverse density constant.
  let K : ℝ := n * (8 * M + 4) / (2 * c)
  let δ : ℝ := min 1 (ε / (2 * Real.exp K))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hsmall : δ * Real.exp K < ε := by
    calc
      δ * Real.exp K ≤ (ε / (2 * Real.exp K)) * Real.exp K :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos K).le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  refine ⟨δ, hδ, ?_⟩
  intro a v hv ha Q hQ hOrd hPush i j hij
  let ν := Measure.pi (fun k => gaussianReal (a k) v)
  let B := Q ∩ {z : Fin (n + 1) → ℝ | z i - z j < δ ∧ z 0 ≤ M}
  change ν[{z | z i - z j < δ ∧ z 0 ≤ M} | Q] < ENNReal.ofReal ε
  rw [cond_apply hQ]
  change (ν Q)⁻¹ * ν B < ENNReal.ofReal ε
  by_cases hzero : ν Q = 0
  · have hBzero : ν B = 0 := le_antisymm
      ((measure_mono inter_subset_left : ν B ≤ ν Q).trans_eq hzero) bot_le
    simp [hBzero, hε]
  -- By order, the adjacent gap ending at j is bounded by the original gap.
  have hijval : i.val < j.val := hij
  let k : Fin n := ⟨j.val - 1, by omega⟩
  have hkj : k.succ = j := by
    apply Fin.ext
    change j.val - 1 + 1 = j.val
    omega
  have hik : i ≤ k.castSucc := by
    change i.val ≤ j.val - 1
    omega
  have hB : MeasurableSet B :=
    hQ.inter ((measurableSet_lt ((measurable_pi_apply i).sub (measurable_pi_apply j))
      measurable_const).inter (measurableSet_le (measurable_pi_apply 0) measurable_const))
  have hbound : ∀ z ∈ B, StrictAnti z ∧ z 0 ≤ M ∧ z k.castSucc - z k.succ < δ := by
    intro z hz
    have hanti := hOrd z hz.1
    refine ⟨hanti, hz.2.2, ?_⟩
    rw [hkj]
    exact (sub_le_sub_right (hanti.antitone hik) _).trans_lt hz.2.1
  have hvpos : 0 < (v : ℝ) := hc.trans_le hv
  have hmass := ch_prefix_push_gaussian_mass_bound k δ M v hδ hM
    (by exact_mod_cast hvpos) a ha B Q hB hQ inter_subset_left hOrd hPush hbound
  -- Bound the exponent using the maximum prefix length and minimum variance.
  have hk : ((k.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast k.isLt
  have hexponent : ((k.val + 1 : ℕ) : ℝ) * (8*M + 4) / (2*(v : ℝ)) ≤ K := by
    calc
      _ ≤ (n : ℝ) * (8*M + 4) / (2*(v : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity))
          (by positivity)
      _ ≤ K := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hdensity : ENNReal.ofReal (Real.exp (-K)) ≤
      ENNReal.ofReal (Real.exp (-((k.val + 1 : ℕ) : ℝ) * (8*M + 4) /
        (2*(v : ℝ)))) := by
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp, neg_mul, neg_div]
    exact neg_le_neg hexponent
  have hscaled : ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (Real.exp (-K)) * ν B) ≤ ν Q := by
    have hjac : ENNReal.ofReal δ⁻¹ ≤ ENNReal.ofReal (1 + δ⁻¹) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    exact (mul_le_mul' hjac (mul_le_mul' hdensity le_rfl)).trans hmass
  -- The reciprocal of the Jacobian is at most δ. Undo the resulting factors.
  have hcancel : ENNReal.ofReal (δ * Real.exp K) *
      (ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Real.exp (-K))) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le),
      ← ENNReal.ofReal_mul (mul_nonneg hδ.le (Real.exp_pos K).le)]
    have hprod : (δ * Real.exp K) * (δ⁻¹ * Real.exp (-K)) = 1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hδ.ne', ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    rw [hprod, ENNReal.ofReal_one]
  have hBmass : ν B ≤ ENNReal.ofReal (δ * Real.exp K) * ν Q := by
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (δ * Real.exp K))) hscaled
    rw [← mul_assoc (ENNReal.ofReal δ⁻¹), ← mul_assoc, hcancel, one_mul] at h
    exact h
  -- Normalize by the finite, positive acceptance mass.
  have hfinite : ν Q ≠ ∞ := measure_ne_top ν Q
  calc
    (ν Q)⁻¹ * ν B ≤ (ν Q)⁻¹ * (ENNReal.ofReal (δ * Real.exp K) * ν Q) :=
      mul_le_mul' le_rfl hBmass
    _ = ENNReal.ofReal (δ * Real.exp K) := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel hzero hfinite, mul_one]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 hsmall

end PathLaws.DL
