/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Split
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Truncation
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Potential.PolarCarrier.Concentrated

/-!
# Reduction of the local test identity to caps

Integrability estimates justify the local test formula. An identity for caps
implies the formula against the Riesz measure and its capacitary split.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

open Metric

/-! ### Lengths and dot products -/

/-- `|a · c| ≤ n |a| |c|`, through the sup norm. -/
theorem KT3_abs_dot_le {n : ℕ} (a c : Fin n → ℝ) : |dot a c| ≤ n * (len a * len c) := by
  unfold dot
  calc |∑ i, a i * c i| ≤ ∑ i, |a i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, len a * len c := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have ha : |a i| ≤ len a := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm a i).trans (PLaplace.norm_le_len a)
        have hc : |c i| ≤ len c := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm c i).trans (PLaplace.norm_le_len c)
        exact mul_le_mul ha hc (abs_nonneg _) (PLaplace.len_nonneg a)
    _ = n * (len a * len c) := by simp

theorem KT3_rpow_sub_one_mul {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) : x ^ (p - 1) * x = x ^ p := by
  conv_rhs => rw [show p = (p - 1) + 1 by ring]
  rw [Real.rpow_add' hx (by simpa using hp), Real.rpow_one]

theorem KT3_aesm_dot {α : Type*} [MeasurableSpace α] {m : Measure α} {n : ℕ}
    {F H : α → Fin n → ℝ} (hF : AEStronglyMeasurable F m) (hH : AEStronglyMeasurable H m) :
    AEStronglyMeasurable (fun x => dot (F x) (H x)) m := by
  unfold dot
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    ((continuous_apply i).comp_aestronglyMeasurable hF).mul
      ((continuous_apply i).comp_aestronglyMeasurable hH)

/-! ### The Lipschitz profile `h` -/

/-- A Lipschitz `h`, constant on `(-∞, -M]` and on `[M, ∞)`, is bounded by `|h 0| + K M`. -/
theorem KT3_abs_le {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) {M cm cp : ℝ} (hM : 0 < M)
    (hlo : ∀ t ≤ -M, h t = cm) (hhi : ∀ t, M ≤ t → h t = cp) (t : ℝ) :
    |h t| ≤ |h 0| + K * M := by
  have key : ∀ s, |s| ≤ M → |h s| ≤ |h 0| + K * M := by
    intro s hs
    have h1 : dist (h s) (h 0) ≤ K * dist s 0 := hh.dist_le_mul s 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 : |h s| - |h 0| ≤ |h s - h 0| := abs_sub_abs_le_abs_sub (h s) (h 0)
    have h3 : (K : ℝ) * |s| ≤ K * M := mul_le_mul_of_nonneg_left hs K.coe_nonneg
    linarith
  rcases le_or_gt t (-M) with ht | ht
  · rw [hlo t ht, ← hlo (-M) le_rfl]
    exact key _ (by rw [abs_neg, abs_of_pos hM])
  rcases le_or_gt M t with ht' | ht'
  · rw [hhi t ht', ← hhi M le_rfl]
    exact key _ (by rw [abs_of_pos hM])
  · exact key t (abs_le.2 ⟨ht.le, ht'.le⟩)

/-- The extension of `h` to `EReal` by `h(+∞) = cp`, `h(-∞) = cm` has the same bound. -/
theorem KT3_abs_ext_le {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) {M cm cp : ℝ}
    (hM : 0 < M) (hlo : ∀ t ≤ -M, h t = cm) (hhi : ∀ t, M ≤ t → h t = cp) (e : EReal) :
    |(if e = ⊤ then cp else if e = ⊥ then cm else h e.toReal)| ≤ |h 0| + K * M := by
  split_ifs
  · rw [← hhi M le_rfl]
    exact KT3_abs_le hh hM hlo hhi M
  · rw [← hlo (-M) le_rfl]
    exact KT3_abs_le hh hM hlo hhi (-M)
  · exact KT3_abs_le hh hM hlo hhi _

/-- The extension of `h` to `EReal` is Borel. -/
theorem KT3_measurable_ext {h : ℝ → ℝ} (hh : Continuous h) (cm cp : ℝ) :
    Measurable (fun e : EReal => if e = ⊤ then cp else if e = ⊥ then cm else h e.toReal) :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (Measurable.ite (measurableSet_singleton ⊥) measurable_const
      (hh.measurable.comp measurable_ereal_toReal))

/-- `h' = 0` off `[-M, M]`. -/
theorem KT3_deriv_eq_zero {h : ℝ → ℝ} {M cm cp : ℝ} (hlo : ∀ t ≤ -M, h t = cm)
    (hhi : ∀ t, M ≤ t → h t = cp) {t : ℝ} (ht : M < |t|) : deriv h t = 0 := by
  rcases lt_abs.1 ht with ht | ht
  · have e : h =ᶠ[𝓝 t] fun _ => cp := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hhi s (le_of_lt hs)
    rw [e.deriv_eq]
    exact deriv_const t cp
  · have ht' : t < -M := by linarith
    have e : h =ᶠ[𝓝 t] fun _ => cm := by
      filter_upwards [Iio_mem_nhds ht'] with s hs using hlo s (le_of_lt hs)
    rw [e.deriv_eq]
    exact deriv_const t cm

/-! ### Integrability -/

/-- A bounded Borel function on `↥Q` vanishing off a set of finite measure is integrable. -/
theorem KT3_integrable_of_bdd {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} (m : Measure Q)
    {L : Set Q} (hmL : m L < ⊤) {f : Q → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (h0 : ∀ y, y ∉ L → f y = 0) : Integrable f m := by
  refine (Measure.integrableOn_of_bounded hmL.ne hf.aestronglyMeasurable (M := B)
    (Eventually.of_forall fun y => ?_)).integrable_of_forall_notMem_eq_zero h0
  rw [Real.norm_eq_abs]
  exact hB y

/-- The preimage in `↥Q` of the support of a test has finite mass for a locally finite measure. -/
theorem KT3_measure_tsupport_lt_top {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (m : Measure Q) [IsLocallyFiniteMeasure m] {φ : (Fin n → ℝ) → ℝ}
    (hφc : HasCompactSupport φ) (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) :
    m (Subtype.val ⁻¹' tsupport φ : Set Q) < ⊤ := by
  have hK : IsCompact (Subtype.val ⁻¹' tsupport φ : Set Q) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hφQ hx⟩, rfl⟩]
    exact hφc
  exact hK.measure_lt_top

/-- The term `h'(u) φ b(x, G) · G` is integrable on `Q`: where `h'(u) ≠ 0`, `u` lies below the
level `k > M`, so `G` is the gradient of the cap `min(u, k) ∈ W^{1,p}_loc(Q)`, and the structure
bounds `|b(x, G) · G| ≤ n Λ |G|^p`. -/
theorem KT3_integrable_deriv_term {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 1 < p)
    (hb : Positive.StructureOn Q p ν Λ b) (hΛ : 0 ≤ Λ) {u : (Fin n → ℝ) → EReal}
    (hbot : ∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥)
    (htop : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), u x ≠ ⊤)
    {G G₃ : (Fin n → ℝ) → (Fin n → ℝ)} (hu1 : MemLpLoc Q 1 le_rfl (fun x => (u x).toReal))
    (hG1 : MemLpLoc Q 1 le_rfl G)
    (hbG : ∀ V : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
      closure (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      AEStronglyMeasurable (fun x => b x (G x)) (volume.restrict (V : Set (Fin n → ℝ))))
    (hGG : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G₃) {k : ℝ}
    (hcap : MemLpLoc Q p hp.le (fun x => if u x < (k : EReal) then G₃ x else 0))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h)
    {M cm cp : ℝ} (hMk : M < k) (hlo : ∀ t ≤ -M, h t = cm) (hhi : ∀ t, M ≤ t → h t = cp) :
    Integrable (fun x => deriv h ((u x).toReal) * φ x * dot (b x (G x)) (G x))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
  obtain ⟨V, hLV, hVc, hVQ⟩ := PLaplace.exists_open_between_compact_and_open (Q := Q) hφc hφQ
  have hVQ' : (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hVQ
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  set Gc : (Fin n → ℝ) → (Fin n → ℝ) := fun x => if u x < (k : EReal) then G₃ x else 0
    with hGc
  have hGcV : MemLp Gc (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ))) :=
    hcap V hVc hVQ
  have hlen : Integrable (fun x => len (Gc x) ^ p) (volume.restrict (V : Set (Fin n → ℝ))) := by
    have h := (PLaplace.memLp_len hGcV).integrable_norm_rpow
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at h
    refine h.congr (Eventually.of_forall fun x => ?_)
    change ‖len (Gc x)‖ ^ p = len (Gc x) ^ p
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
  have hg : Integrable (fun x => (K : ℝ) * Cφ * ((n : ℝ) * (Λ * len (Gc x) ^ p)))
      (volume.restrict (V : Set (Fin n → ℝ))) :=
    ((hlen.const_mul Λ).const_mul (n : ℝ)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun x => deriv h ((u x).toReal) * φ x * dot (b x (G x)) (G x))
      (volume.restrict (V : Set (Fin n → ℝ))) :=
    (((measurable_deriv h).comp_aemeasurable
      (hu1 V hVc hVQ).aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul
        hφ.continuous.aestronglyMeasurable).mul
      (KT3_aesm_dot (hbG V hVc hVQ) (hG1 V hVc hVQ).aestronglyMeasurable)
  have hIV : IntegrableOn (fun x => deriv h ((u x).toReal) * φ x * dot (b x (G x)) (G x))
      (V : Set (Fin n → ℝ)) := by
    refine hg.mono' hmeas ?_
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hVQ' hb.2.2,
      ae_restrict_of_ae_restrict_of_subset hVQ' hGG,
      ae_restrict_of_ae_restrict_of_subset hVQ' htop] with x hxV hsx hGx htx
    by_cases hd : deriv h ((u x).toReal) = 0
    · rw [hd, zero_mul, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg K.coe_nonneg hCφ0)
        (mul_nonneg (Nat.cast_nonneg n)
          (mul_nonneg hΛ (Real.rpow_nonneg (PLaplace.len_nonneg _) _)))
    · have hM : |(u x).toReal| ≤ M := by
        by_contra hc
        exact hd (KT3_deriv_eq_zero hlo hhi (lt_of_not_ge hc))
      have hlt : u x < (k : EReal) := by
        rw [← EReal.coe_toReal htx (hbot x (hVQ' hxV))]
        exact EReal.coe_lt_coe_iff.2 (lt_of_le_of_lt ((le_abs_self _).trans hM) hMk)
      have hGcx : Gc x = G x := by
        rw [hGc]
        simp only [hlt, ↓reduceIte, hGx]
      have h1 : |deriv h ((u x).toReal)| ≤ K := by
        simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := (u x).toReal) hh
      have h2 : |φ x| ≤ Cφ := by simpa [Real.norm_eq_abs] using hCφ x
      have h3 : |dot (b x (G x)) (G x)| ≤ (n : ℝ) * (Λ * len (Gc x) ^ p) := by
        rw [hGcx]
        calc |dot (b x (G x)) (G x)| ≤ (n : ℝ) * (len (b x (G x)) * len (G x)) :=
              KT3_abs_dot_le _ _
          _ ≤ (n : ℝ) * (Λ * len (G x) ^ (p - 1) * len (G x)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hsx (G x)).2 (PLaplace.len_nonneg _))
                (Nat.cast_nonneg n)
          _ = (n : ℝ) * (Λ * len (G x) ^ p) := by
              rw [mul_assoc Λ, KT3_rpow_sub_one_mul (PLaplace.len_nonneg _) (by linarith)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) K.coe_nonneg) h3 (abs_nonneg _)
        (mul_nonneg K.coe_nonneg hCφ0)
  refine hIV.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport (fun h' => hx.2 (hLV h'))]
  ring

/-- The term `h(u) b(x, G) · Dφ` is integrable on `Q`: `h` is bounded and the flux `b(x, G)`
agrees a.e. with an `L¹_loc` flux. -/
theorem KT3_integrable_flux_term {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    {G G' : (Fin n → ℝ) → (Fin n → ℝ)} (hu1 : MemLpLoc Q 1 le_rfl (fun x => (u x).toReal))
    (hF : MemLpLoc Q 1 le_rfl (fun x => b x (G' x)))
    (hGG : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G')
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h)
    {M cm cp : ℝ} (hM : 0 < M) (hlo : ∀ t ≤ -M, h t = cm) (hhi : ∀ t, M ≤ t → h t = cp) :
    Integrable (fun x => h ((u x).toReal) *
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
  obtain ⟨V, hLV, hVc, hVQ⟩ := PLaplace.exists_open_between_compact_and_open (Q := Q) hφc hφQ
  have hVQ' : (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hVQ
  have hI := PLaplace.integrable_flux hF hφ hφc hφQ
  have hIV : IntegrableOn (fun x => dot (b x (G' x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (V : Set (Fin n → ℝ)) := hI.mono_measure (Measure.restrict_mono hVQ' le_rfl)
  have hmeas : AEStronglyMeasurable (fun x => h ((u x).toReal))
      (volume.restrict (V : Set (Fin n → ℝ))) :=
    hh.continuous.comp_aestronglyMeasurable (hu1 V hVc hVQ).aestronglyMeasurable
  have hV : IntegrableOn (fun x => h ((u x).toReal) *
      dot (b x (G' x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) (V : Set (Fin n → ℝ)) :=
    hIV.bdd_mul hmeas (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact KT3_abs_le hh hM hlo hhi _)
  have hQ : Integrable (fun x => h ((u x).toReal) *
      dot (b x (G' x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine hV.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => ?_
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx.2 (hLV (tsupport_fderiv_subset ℝ h'))
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp [dot]
  refine hQ.congr ?_
  filter_upwards [hGG] with x hx
  rw [hx]

/-! ### From the core identity against `μ` to the target -/

/-- Assuming the core identity against the Riesz measure, the localized test identity has
right-hand side `∫ h(u) φ dμ` with `h(±∞) = c±`. Quasi-everywhere uniqueness identifies the
truncation versions on the diffuse part, and the concentrated part is carried by `{u = +∞}`.
The integrability conclusions hold independently of the core identity. -/
theorem KT3_integral_test_of_core {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u ū : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)) (μ μd μc : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    (hs : μ = μd + μc ∧
      (∀ A : Set Q, MeasurableSet A → IsPolar p (Subtype.val '' A) → μd A = 0) ∧
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ μc Nᶜ = 0)
    (hū : IsTruncationRep Q p u ū) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ)))
    (h : ℝ → ℝ) (K : ℝ≥0) (hh : LipschitzWith K h) (cMinus cPlus : ℝ)
    (ht : ∃ M : ℝ, 0 < M ∧ (∀ t ≤ -M, h t = cMinus) ∧ (∀ t, M ≤ t → h t = cPlus))
    (hcore : (∫ x in (Q : Set (Fin n → ℝ)), deriv h ((u x).toReal) * φ x *
        dot (b x (G x)) (G x)) +
      (∫ x in (Q : Set (Fin n → ℝ)), h ((u x).toReal) *
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      ∫ y : Q, (if u y = ⊤ then cPlus else if u y = ⊥ then cMinus
        else h (u y).toReal) * φ y ∂μ) :
    Integrable (fun x => deriv h ((u x).toReal) * φ x * dot (b x (G x)) (G x))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      Integrable (fun x => h ((u x).toReal) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      Integrable (fun y : Q => (if ū y = ⊤ then cPlus else if ū y = ⊥ then cMinus
          else h (ū y).toReal) * φ y) μd ∧
      Integrable (fun y : Q => φ y) μc ∧
      (∫ x in (Q : Set (Fin n → ℝ)), deriv h ((u x).toReal) * φ x * dot (b x (G x)) (G x)) +
          (∫ x in (Q : Set (Fin n → ℝ)), h ((u x).toReal) *
            dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
        (∫ y, (if ū y = ⊤ then cPlus else if ū y = ⊥ then cMinus
            else h (ū y).toReal) * φ y ∂μd) +
          cPlus * ∫ y : Q, φ y ∂μc := by
  obtain ⟨M, hM, hlo, hhi⟩ := ht
  have hp1 : 1 < p := by linarith
  have hR : Positive.IsRieszMeasure Q b u μ := hμ.1
  obtain ⟨⟨hfin, -, hlf, G', hG'S, hG'F, -⟩, hGS⟩ := hμ
  obtain ⟨hμs, hdiff, N, hNm, hNpol, hNc⟩ := hs
  -- Gradients: `G` agrees a.e. with the Riesz gradient `G'` and with the common gradient of the
  -- caps.
  have hGG' : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G' :=
      PLaplace.weakGradient_ae_eq_of_memLpLoc hGS hG'S
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1]
    nlinarith
  obtain ⟨G₃, hG₃s, hG₃cap, -, -⟩ := Positive.exists_weakGradient_upperCaps (Q := Q)
    ⟨hp, hpn⟩ ⟨hν, le_max_left ν Λ⟩ (PLaplace.structureOn_mono_growth hb (le_max_right ν Λ)) hm hu
  have hGG₃ : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G₃ :=
    PLaplace.weakGradient_ae_eq_of_memLpLoc hGS (hG₃s 1 le_rfl hs1)
  have hbG : ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V : Set (Fin n → ℝ))) →
      closure (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      AEStronglyMeasurable (fun x => b x (G x)) (volume.restrict (V : Set (Fin n → ℝ))) := by
    intro V hVc hVQ
    refine (hG'F V hVc hVQ).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) hGG']
      with x hx
    rw [hx]
  have hA := KT3_integrable_deriv_term hp1 hb hΛ.le hu.2.2.1 (hfin.mono fun x hx => hx.2)
    hGS.1 hGS.2.1 hbG hGG₃ (hG₃cap (M + 1)).2.1 hφ hφc hφQ hh (by linarith : M < M + 1)
    hlo hhi
  have hB := KT3_integrable_flux_term hGS.1 hG'F hGG' hφ hφc hφQ hh hM hlo hhi
  -- The measures.
  have : IsLocallyFiniteMeasure μ := hlf
  have hdle : μd ≤ μ := by
    rw [hμs]
    exact Measure.le_add_right le_rfl
  have hcle : μc ≤ μ := by
    rw [hμs]
    exact Measure.le_add_left le_rfl
  have : IsLocallyFiniteMeasure μd := Measure.isLocallyFiniteMeasure_of_le hdle
  have : IsLocallyFiniteMeasure μc := Measure.isLocallyFiniteMeasure_of_le hcle
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hφm : Measurable (fun y : Q => φ y) :=
    (hφ.continuous.comp continuous_subtypeVal).measurable
  have hφ0 : ∀ y : Q, y ∉ (Subtype.val ⁻¹' tsupport φ : Set Q) → φ y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hφB : ∀ y : Q, |φ y| ≤ Cφ := fun y => by
    simpa [Real.norm_eq_abs] using hCφ (y : Fin n → ℝ)
  have hHm := KT3_measurable_ext hh.continuous cMinus cPlus
  have hHB := KT3_abs_ext_le hh hM hlo hhi
  have hIntd : Integrable (fun y : Q => (if ū y = ⊤ then cPlus else if ū y = ⊥ then cMinus
      else h (ū y).toReal) * φ y) μd := by
    refine KT3_integrable_of_bdd μd (KT3_measure_tsupport_lt_top μd hφc hφQ)
      ((hHm.comp hū.2.2.1).mul hφm) (B := (|h 0| + K * M) * Cφ) (fun y => ?_) (fun y hy => ?_)
    · rw [abs_mul]
      exact mul_le_mul (hHB _) (hφB y) (abs_nonneg _) ((abs_nonneg _).trans (hHB ⊤))
    · rw [hφ0 y hy, mul_zero]
  have hIntc : Integrable (fun y : Q => φ y) μc :=
    KT3_integrable_of_bdd μc (KT3_measure_tsupport_lt_top μc hφc hφQ) hφm hφB hφ0
  refine ⟨hA, hB, hIntd, hIntc, ?_⟩
  -- The concentrated part lives on `{u = +∞}` .
  have hs' : μ = μd + μc ∧
      (∀ A : Set (Fin n → ℝ), A ⊆ (Q : Set (Fin n → ℝ)) → MeasurableSet A → IsPolar p A →
        μd.map Subtype.val A = 0) ∧
      ∃ A : Set (Fin n → ℝ), A ⊆ (Q : Set (Fin n → ℝ)) ∧ MeasurableSet A ∧ IsPolar p A ∧
        μc.map Subtype.val ((Q : Set (Fin n → ℝ)) \ A) = 0 := by
    have hNA : MeasurableSet (Subtype.val '' N : Set (Fin n → ℝ)) :=
      MeasurableSet.subtype_image Q.isOpen.measurableSet hNm
    have hQN : MeasurableSet ((Q : Set (Fin n → ℝ)) \ (Subtype.val '' N : Set (Fin n → ℝ))) :=
      Q.isOpen.measurableSet.diff hNA
    refine ⟨hμs, fun A hAQ hA hAp => ?_, Subtype.val '' N, Subtype.coe_image_subset _ _,
      hNA, hNpol, ?_⟩
    · rw [Measure.map_apply measurable_subtypeVal hA]
      refine hdiff _ (measurable_subtypeVal hA) ?_
      rwa [Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hAQ hx⟩, rfl⟩)]
    · rw [Measure.map_apply measurable_subtypeVal hQN]
      refine measure_mono_null (fun y hy => ?_) hNc
      intro hyN
      exact hy.2 ⟨y, hyN, rfl⟩
  have hmc : μc {y : Q | u (y : Fin n → ℝ) < ⊤} = 0 :=
    concentrated_measure_finite_value_eq_zero p hp hpn ν Λ hν hΛ Q b hb hm u μ μd μc hu hR hs'
  have hFc : (fun y : Q => (if u y = ⊤ then cPlus else if u y = ⊥ then cMinus
      else h (u y).toReal) * φ y) =ᵐ[μc] fun y => cPlus * φ y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hmc] with y hy
    have hyt : u y = ⊤ := not_lt_top_iff.1 hy
    simp only [hyt, ↓reduceIte]
  -- On the diffuse part `ū = u` (the quasi-continuous truncation representative theorem q.e.,
  -- then integration against diffuse measures).
  obtain ⟨-, -, huniq⟩ := truncationRep_of_superharmonic Q p ν Λ b u hp hpn hν hΛ hb hm hu
  have hq' : IsPolar p (Subtype.val '' {y : (Q : Set (Fin n → ℝ)) | ¬ ū y = u y}) := by
    have e : Subtype.val '' {y : (Q : Set (Fin n → ℝ)) | ¬ ū y = u y} =
        {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ ū x = u x} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hxQ, hx⟩
        exact ⟨⟨x, hxQ⟩, hx, rfl⟩
    rw [e]
    exact huniq ū hū
  have hae := Capacity.ae_of_qe_of_diffuse hp1 (Q : Set (Fin n → ℝ)) Q.isOpen.measurableSet
    hdiff hq'
  have hFd : (fun y : Q => (if u y = ⊤ then cPlus else if u y = ⊥ then cMinus
      else h (u y).toReal) * φ y) =ᵐ[μd] fun y : Q => (if ū y = ⊤ then cPlus
        else if ū y = ⊥ then cMinus else h (ū y).toReal) * φ y := by
    filter_upwards [hae] with y hy
    rw [hy]
  rw [hcore, hμs]
  exact integral_split_of_ae_eq μd μc _ _ (fun y : Q => φ y) cPlus hIntd hIntc hFd hFc

/-! ### From the cap identity to the core identity -/

/-- The core identity of `KT3_integral_test_of_core` follows from the same identity for the cap
`v = min(u, k)`, `k = M + 1`, its gradient `1_{u < k} G` and the profile `g = h - c₊`, which
vanishes on `[M, ∞)`: subtracting `c₊` costs `c₊ ∫ b(x, G) · Dφ = c₊ ∫ φ dμ` on both sides (the
Riesz identity), and above the level `k` both `g` and `g'` vanish. -/
theorem KT3_core_of_cap {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {μ : Measure Q}
    (hbot : ∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥) (hum : Measurable (fun y : Q => u y))
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h)
    {M cMinus cPlus : ℝ} (hM : 0 < M) (hlo : ∀ t ≤ -M, h t = cMinus)
    (hhi : ∀ t, M ≤ t → h t = cPlus)
    (hcap : (∫ x in (Q : Set (Fin n → ℝ)),
        deriv h ((min (u x) ((M + 1 : ℝ) : EReal)).toReal) * φ x *
          dot (b x (if u x < ((M + 1 : ℝ) : EReal) then G x else 0))
            (if u x < ((M + 1 : ℝ) : EReal) then G x else 0)) +
      (∫ x in (Q : Set (Fin n → ℝ)),
        (h ((min (u x) ((M + 1 : ℝ) : EReal)).toReal) - cPlus) *
          dot (b x (if u x < ((M + 1 : ℝ) : EReal) then G x else 0))
            (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      ∫ y : Q, (h ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) - cPlus) * φ y ∂μ) :
    (∫ x in (Q : Set (Fin n → ℝ)), deriv h ((u x).toReal) * φ x *
        dot (b x (G x)) (G x)) +
      (∫ x in (Q : Set (Fin n → ℝ)), h ((u x).toReal) *
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      ∫ y : Q, (if u y = ⊤ then cPlus else if u y = ⊥ then cMinus
        else h (u y).toReal) * φ y ∂μ := by
  obtain ⟨⟨hfin, -, hlf, G', hG'S, hG'F, hid⟩, hGS⟩ := hμ
  have hk : M < M + 1 := by linarith
  have hk0 : 0 < M + 1 := by linarith
  have hGG' : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G' :=
      PLaplace.weakGradient_ae_eq_of_memLpLoc hGS hG'S
  have hcp : h (M + 1) = cPlus := hhi _ hk.le
  -- Above the level `M + 1` the profile is `c₊` and its derivative vanishes.
  have habove : ∀ t : ℝ, M + 1 ≤ t → h t = cPlus ∧ deriv h t = 0 := fun t ht =>
    ⟨hhi t (by linarith), KT3_deriv_eq_zero hlo hhi (by rw [abs_of_pos (by linarith)]; linarith)⟩
  -- The flux against `Dφ` and the Riesz identity for `G`.
  have hd : Integrable (fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine (PLaplace.integrable_flux hG'F hφ hφc hφQ).congr ?_
    filter_upwards [hGG'] with x hx
    rw [hx]
  have hRiesz : ∫ x in (Q : Set (Fin n → ℝ)),
      dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = ∫ y : Q, φ y ∂μ := by
    rw [← hid φ hφ hφc hφQ]
    refine integral_congr_ae ?_
    filter_upwards [hGG'] with x hx
    rw [hx]
  have hB := KT3_integrable_flux_term hGS.1 hG'F hGG' hφ hφc hφQ hh hM hlo hhi
  -- The first term: `h'(u) = h'(v)` and `G = 1_{u<k} G` wherever `h'(u) ≠ 0`.
  have hT1 : (∫ x in (Q : Set (Fin n → ℝ)), deriv h ((u x).toReal) * φ x *
      dot (b x (G x)) (G x)) = ∫ x in (Q : Set (Fin n → ℝ)),
        deriv h ((min (u x) ((M + 1 : ℝ) : EReal)).toReal) * φ x *
          dot (b x (if u x < ((M + 1 : ℝ) : EReal) then G x else 0))
            (if u x < ((M + 1 : ℝ) : EReal) then G x else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [hfin] with x hx
    by_cases hlt : u x < ((M + 1 : ℝ) : EReal)
    · simp only [min_eq_left hlt.le, hlt, ↓reduceIte]
    · have hge : ((M + 1 : ℝ) : EReal) ≤ u x := not_lt.1 hlt
      have ht : M + 1 ≤ (u x).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hx.2 hx.1]
        exact hge
      simp only [min_eq_right hge, EReal.toReal_coe, (habove _ ht).2, (habove _ le_rfl).2,
        zero_mul]
  -- The second term: subtract `c₊`.
  have hT2 : (∫ x in (Q : Set (Fin n → ℝ)), h ((u x).toReal) *
      dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      (∫ x in (Q : Set (Fin n → ℝ)),
        (h ((min (u x) ((M + 1 : ℝ) : EReal)).toReal) - cPlus) *
          dot (b x (if u x < ((M + 1 : ℝ) : EReal) then G x else 0))
            (fun i => fderiv ℝ φ x (Pi.single i 1))) +
        cPlus * ∫ x in (Q : Set (Fin n → ℝ)),
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    have e : (fun x => (h ((min (u x) ((M + 1 : ℝ) : EReal)).toReal) - cPlus) *
        dot (b x (if u x < ((M + 1 : ℝ) : EReal) then G x else 0))
          (fun i => fderiv ℝ φ x (Pi.single i 1)))
        =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] fun x =>
          h ((u x).toReal) * dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) -
            cPlus * dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      filter_upwards [hfin] with x hx
      by_cases hlt : u x < ((M + 1 : ℝ) : EReal)
      · simp only [min_eq_left hlt.le, hlt, ↓reduceIte]
        ring
      · have hge : ((M + 1 : ℝ) : EReal) ≤ u x := not_lt.1 hlt
        have ht : M + 1 ≤ (u x).toReal := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hx.2 hx.1]
          exact hge
        simp only [min_eq_right hge, EReal.toReal_coe, (habove _ ht).1, hcp, sub_self,
          zero_mul]
    rw [integral_congr_ae e, integral_sub hB (hd.const_mul cPlus), integral_const_mul]
    ring
  -- The right-hand side: `H(u) = (h(v) - c₊) + c₊` on `Q`.
  have : IsLocallyFiniteMeasure μ := hlf
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφm : Measurable (fun y : Q => φ y) :=
    (hφ.continuous.comp continuous_subtypeVal).measurable
  have hφ0 : ∀ y : Q, y ∉ (Subtype.val ⁻¹' tsupport φ : Set Q) → φ y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hφB : ∀ y : Q, |φ y| ≤ Cφ := fun y => by
    simpa [Real.norm_eq_abs] using hCφ (y : Fin n → ℝ)
  have hφμ : Integrable (fun y : Q => φ y) μ :=
    KT3_integrable_of_bdd μ (KT3_measure_tsupport_lt_top μ hφc hφQ) hφm hφB hφ0
  have hvμ : Integrable (fun y : Q =>
      (h ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) - cPlus) * φ y) μ := by
    have hm : Measurable (fun y : Q =>
        (h ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) - cPlus) * φ y) :=
      ((hh.continuous.measurable.comp (measurable_ereal_toReal.comp
        (hum.min measurable_const))).sub_const cPlus).mul hφm
    refine KT3_integrable_of_bdd μ (KT3_measure_tsupport_lt_top μ hφc hφQ) hm
      (B := (|h 0| + K * M + |cPlus|) * Cφ) (fun y => ?_) (fun y hy => ?_)
    · have hb1 := KT3_abs_le hh hM hlo hhi ((min (u y) ((M + 1 : ℝ) : EReal)).toReal)
      have hb2 : |h ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) - cPlus| ≤
          |h 0| + K * M + |cPlus| :=
        (abs_sub _ _).trans (by linarith)
      rw [abs_mul]
      refine mul_le_mul hb2 (hφB y) (abs_nonneg _) ?_
      linarith [abs_nonneg (h 0), abs_nonneg cPlus, mul_nonneg K.coe_nonneg hM.le]
    · rw [hφ0 y hy, mul_zero]
  have hR : (∫ y : Q, (if u y = ⊤ then cPlus else if u y = ⊥ then cMinus
      else h (u y).toReal) * φ y ∂μ) =
      (∫ y : Q, (h ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) - cPlus) * φ y ∂μ) +
        cPlus * ∫ y : Q, φ y ∂μ := by
    rw [← integral_const_mul, ← integral_add hvμ (hφμ.const_mul cPlus)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hyb : u y ≠ ⊥ := hbot y y.property
    by_cases hyt : u y = ⊤
    · simp only [hyt, ↓reduceIte, min_eq_right (le_top : ((M + 1 : ℝ) : EReal) ≤ ⊤),
        EReal.toReal_coe, hcp, sub_self, zero_mul, zero_add]
    · simp only [hyt, hyb, ↓reduceIte]
      by_cases hlt : u y < ((M + 1 : ℝ) : EReal)
      · rw [min_eq_left hlt.le]
        ring
      · have hge : ((M + 1 : ℝ) : EReal) ≤ u y := not_lt.1 hlt
        have ht : M + 1 ≤ (u y).toReal := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hyt hyb]
          exact hge
        rw [min_eq_right hge, EReal.toReal_coe, (habove _ ht).1, hcp]
        ring
  rw [hT1, hT2, hR, hRiesz, ← hcap]
  ring

end PLaplace.Testing
