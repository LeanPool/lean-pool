/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.FiniteEnergyTesting

/-!
# Cap measures and localization of the field

Identify the Riesz measures of the caps and their limit across heights,
and extend the field off the original open set for comparison on balls.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

open Metric

/-! ### The Riesz measure of a cap -/

/-- A local jet keeps its function under an a.e. change of the gradient. -/
theorem KT3_memSobolevLoc_congr {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {f : (Fin n → ℝ) → ℝ} {H1 H2 : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr f H1) (hH : H1 =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] H2) :
    MemSobolevLoc Q r hr f H2 :=
  ⟨h.1, fun V hVc hVQ => (h.2.1 V hVc hVQ).ae_eq
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) hH),
    PLaplace.hasWeakGradient_congr_ae h.2.2 (EventuallyEq.refl _ _) hH⟩

/-- For `2 < p < n`, a KKT field and a superharmonic `u` with a gradient `G` in `W^{1,1}_loc(Q)`,
each cap `min(u, k)` has a Riesz measure: a locally finite measure `σ` on `↥Q` with
`∫_Q b(x, 1_{u<k} G) · Dψ = ∫ ψ dσ` for smooth `ψ` with compact support in `Q`. The cap is a
supersolution (the upper truncation theorem) with gradient `1_{u<k} G` a.e. (the common gradient
of the caps), so the flux functional is positive, and
`PLaplace.exists_measure_of_nonneg_flux` represents it by a measure. -/
theorem KT3_exists_capMeasure {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 2 < p)
    (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ) (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : Positive.IsSuperharmonic Q p b u)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    (k : ℝ) :
    ∃ σ : Measure Q, IsLocallyFiniteMeasure σ ∧
      ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
        ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (if u x < (k : EReal) then G x else 0))
            (fun i => fderiv ℝ ψ x (Pi.single i 1)) = ∫ y : Q, ψ y ∂σ := by
  have hp1 : 1 < p := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1]
    nlinarith
  have hb' := PLaplace.structureOn_mono_growth hb (le_max_right ν Λ)
  obtain ⟨G₃, hG₃s, hG₃cap, -, -⟩ := Positive.exists_weakGradient_upperCaps (Q := Q)
    ⟨hp, hpn⟩ ⟨hν, le_max_left ν Λ⟩ hb' hm hu
  have hGG₃ : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G₃ :=
    PLaplace.weakGradient_ae_eq_of_memLpLoc hG (hG₃s 1 le_rfl hs1)
  have hk3 : (fun x => if u x < (k : EReal) then G₃ x else 0)
      =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
      fun x => if u x < (k : EReal) then G x else 0 := by
    filter_upwards [hGG₃] with x hx
    rw [hx]
  have hcap := KT3_memSobolevLoc_congr (hG₃cap k) hk3
  -- The flux is in `L¹_loc`.
  have hF : MemLpLoc Q 1 le_rfl (fun x => b x (if u x < (k : EReal) then G x else 0)) := by
    intro V hVc hVQ
    have hVQ' : (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hVQ
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
    have hbV : Positive.StructureOn V p ν Λ b :=
      ⟨hb.1, ⟨fun ξ => (hb.2.1.1 ξ).mono_measure (Measure.restrict_mono hVQ' le_rfl),
        ae_restrict_of_ae_restrict_of_subset hVQ' hb.2.1.2⟩,
        ae_restrict_of_ae_restrict_of_subset hVQ' hb.2.2⟩
    have hGV := hcap.2.1 V hVc hVQ
    have hlen := KT3_flux_memLp hp1 hbV hΛ.le hGV
    have hq : MemLp (fun x => b x (if u x < (k : EReal) then G x else 0))
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict (V : Set (Fin n → ℝ))) :=
      hlen.of_le (PLaplace.aestronglyMeasurable_flux hbV.2.1 hGV.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
          exact PLaplace.norm_le_len _)
    exact hq.mono_exponent (ENNReal.ofReal_le_ofReal ((one_le_div (by linarith)).2 (by linarith)))
  -- The flux functional is positive.
  have hpos : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (if u x < (k : EReal) then G x else 0))
        (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    intro φ hφ hφc hφQ hφ0
    obtain ⟨Gc, _hp', hGcS, hGct⟩ := Positive.super_upperCap_of_bSuper ⟨hp, hpn⟩
      ⟨hν, le_max_left ν Λ⟩ hb' hm hu k
    have hae : Gc =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        fun x => if u x < (k : EReal) then G x else 0 := PLaplace.weakGradient_ae_eq_of_memLpLoc
            hGcS hcap
    have h2 := (hGct φ hφ hφc hφQ hφ0).2
    rwa [integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])] at h2
  obtain ⟨σ, -, hlf, hid⟩ := PLaplace.exists_measure_of_nonneg_flux Q _ hF hpos
  exact ⟨σ, hlf, hid⟩

/-! ### The cap measures across levels -/

/-- Level consistency: for a bounded Lipschitz `g` vanishing on `[M, ∞)` and every level `l > M`,
every Riesz measure `σ` of the cap `min(u, l)` gives the same value
`∫ g(min(u, l)) φ dσ = ∫ g'(u) φ b(x, G) · G + ∫ g(u) b(x, G) · Dφ`, the left side of the target
for `g` (finite-energy testing at the level `l`; above `l` both `g` and `g'` vanish). -/
theorem KT3_level_test {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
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
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {B : ℝ} (hgB : ∀ t, |g t| ≤ B) {M : ℝ} (hgM : ∀ t, M ≤ t → g t = 0) {l : ℝ} (hMl : M < l)
    (hl : 0 < l) (σ : Measure Q) [IsLocallyFiniteMeasure σ]
    (hσ : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (if u x < (l : EReal) then G x else 0))
        (fun i => fderiv ℝ ψ x (Pi.single i 1)) = ∫ y : Q, ψ y ∂σ) :
    ∫ y : Q, g ((min (u y) (l : EReal)).toReal) * φ y ∂σ =
      (∫ x in (Q : Set (Fin n → ℝ)), deriv g ((u x).toReal) * φ x * dot (b x (G x)) (G x)) +
        ∫ x in (Q : Set (Fin n → ℝ)), g ((u x).toReal) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  have hp1 : 1 < p := by linarith
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1]
    nlinarith
  obtain ⟨G₃, hG₃s, hG₃cap, -, -⟩ := Positive.exists_weakGradient_upperCaps (Q := Q)
    ⟨hp, hpn⟩ ⟨hν, le_max_left ν Λ⟩ (PLaplace.structureOn_mono_growth hb (le_max_right ν Λ)) hm hu
  have hGG₃ : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G₃ :=
    PLaplace.weakGradient_ae_eq_of_memLpLoc hμ.2 (hG₃s 1 le_rfl hs1)
  have hcap : MemSobolevLoc Q p hp1.le (fun x => (min (u x) (l : EReal)).toReal)
      (fun x => if u x < (l : EReal) then G x else 0) :=
    KT3_memSobolevLoc_congr (hG₃cap l) (by
      filter_upwards [hGG₃] with x hx
      rw [hx])
  obtain ⟨z, -, hzae, -, hzqc, hzqe⟩ :=
    (truncationRep_of_superharmonic Q p ν Λ b u hp hpn hν hΛ hb hm hu).1.2.2.2 l hl
  have hzw : QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
      (fun x => z x = (min (u x) (l : EReal)).toReal) := by
    have hle : capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧
          ¬ z x = (min (u x) (l : EReal)).toReal} ≤
        capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ min (u x) (l : EReal) = (z x : EReal)} :=
      Capacity.wholeCap_mono hp1 (by
        rintro x ⟨hxQ, hx⟩
        refine ⟨hxQ, fun he => hx ?_⟩
        rw [he, EReal.toReal_coe])
    have h0 : capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧
        ¬ min (u x) (l : EReal) = (z x : EReal)} = 0 := hzqe
    exact le_antisymm (hle.trans h0.le) bot_le
  have key := KT3_finite_energy_test hn hp1 hb hΛ.le hcap hzae hzqc σ hσ hφ hφc hφQ hg hgB hzw
  rw [← key]
  -- Above the level `l` both `g` and `g'` vanish.
  have habove : ∀ t : ℝ, l ≤ t → g t = 0 ∧ deriv g t = 0 := by
    intro t ht
    refine ⟨hgM t (by linarith), ?_⟩
    have e : g =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show M < t by linarith)] with s hs using hgM s (le_of_lt hs)
    rw [e.deriv_eq]
    exact deriv_const t 0
  obtain ⟨hfin, -⟩ := hμ.1
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hfin] with x hx
    by_cases hlt : u x < (l : EReal)
    · simp only [min_eq_left hlt.le, hlt, ↓reduceIte]
    · have hge : (l : EReal) ≤ u x := not_lt.1 hlt
      have ht : l ≤ (u x).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hx.2 hx.1]
        exact hge
      simp only [min_eq_right hge, EReal.toReal_coe, (habove _ ht).2, (habove _ le_rfl).2,
        zero_mul]
  · refine integral_congr_ae ?_
    filter_upwards [hfin] with x hx
    by_cases hlt : u x < (l : EReal)
    · simp only [min_eq_left hlt.le, hlt, ↓reduceIte]
    · have hge : (l : EReal) ≤ u x := not_lt.1 hlt
      have ht : l ≤ (u x).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hx.2 hx.1]
        exact hge
      simp only [min_eq_right hge, EReal.toReal_coe, (habove _ ht).1, (habove _ le_rfl).1,
        zero_mul]

/-- Vague convergence of the cap measures: Riesz measures `σ j` of the caps `min(u, l j)` with
`l j → ∞` converge to the Riesz measure `μ` of `u` on smooth tests (dominated convergence; the
cap fluxes agree with `b(x, G)` below the level and vanish above it, since `b(x, 0) = 0` a.e.). -/
theorem KT3_tendsto_capMeasure {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 1 < p)
    (hb : Positive.StructureOn Q p ν Λ b) {u : (Fin n → ℝ) → EReal}
    (hum : Measurable (fun y : Q => u y)) {G : (Fin n → ℝ) → (Fin n → ℝ)} {μ : Measure Q}
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) (σ : ℕ → Measure Q)
    (hσ : ∀ j, ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (if u x < ((l j : ℝ) : EReal) then G x else 0))
        (fun i => fderiv ℝ ψ x (Pi.single i 1)) = ∫ y : Q, ψ y ∂(σ j))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψQ : tsupport ψ ⊆ (Q : Set (Fin n → ℝ))) :
    Tendsto (fun j => ∫ y : Q, ψ y ∂(σ j)) atTop (𝓝 (∫ y : Q, ψ y ∂μ)) := by
  obtain ⟨⟨hfin, -, -, G', hG'S, hG'F, hid⟩, hGS⟩ := hμ
  have hGG' : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G' :=
      PLaplace.weakGradient_ae_eq_of_memLpLoc hGS hG'S
  -- `b(x, 0) = 0` a.e. on `Q`.
  have hb0 : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), b x 0 = 0 := by
    filter_upwards [hb.2.2] with x hx
    have h := (hx 0).2
    have h0 : len (0 : Fin n → ℝ) = 0 := by simp [len, dot]
    rw [h0, Real.zero_rpow (by linarith), mul_zero] at h
    exact norm_le_zero_iff.1 ((PLaplace.norm_le_len _).trans h)
  have hd : Integrable (fun x => dot (b x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine (PLaplace.integrable_flux hG'F hψ hψc hψQ).congr ?_
    filter_upwards [hGG'] with x hx
    rw [hx]
  have hR : ∫ x in (Q : Set (Fin n → ℝ)),
      dot (b x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) = ∫ y : Q, ψ y ∂μ := by
    rw [← hid ψ hψ hψc hψQ]
    refine integral_congr_ae ?_
    filter_upwards [hGG'] with x hx
    rw [hx]
  have e : (fun j => ∫ y : Q, ψ y ∂(σ j)) = fun j => ∫ x in (Q : Set (Fin n → ℝ)),
      dot (b x (if u x < ((l j : ℝ) : EReal) then G x else 0))
        (fun i => fderiv ℝ ψ x (Pi.single i 1)) :=
    funext fun j => (hσ j ψ hψ hψc hψQ).symm
  rw [← hR, e]
  -- Below the level the cap flux is the flux of `u`; above it, it vanishes.
  have hS : ∀ j, MeasurableSet
      (Subtype.val '' {y : Q | u y < ((l j : ℝ) : EReal)} : Set (Fin n → ℝ)) := fun j =>
    MeasurableSet.subtype_image Q.isOpen.measurableSet (hum measurableSet_Iio)
  have hpt : ∀ j, (fun x => dot (b x (if u x < ((l j : ℝ) : EReal) then G x else 0))
        (fun i => fderiv ℝ ψ x (Pi.single i 1))) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
      (Subtype.val '' {y : Q | u y < ((l j : ℝ) : EReal)}).indicator
        (fun x => dot (b x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) := by
    intro j
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet, hb0] with x hxQ hx0
    by_cases hlt : u x < ((l j : ℝ) : EReal)
    · rw [Set.indicator_of_mem (show x ∈ (Subtype.val '' {y : Q | u y < ((l j : ℝ) : EReal)})
        from ⟨⟨x, hxQ⟩, hlt, rfl⟩)]
      simp only [hlt, ↓reduceIte]
    · have hxS : x ∉ (Subtype.val '' {y : Q | u y < ((l j : ℝ) : EReal)}) := by
        rintro ⟨y, hy, rfl⟩
        exact hlt hy
      rw [Set.indicator_of_notMem hxS]
      simp only [hlt, ↓reduceIte, hx0]
      simp [dot]
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖dot (b x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))‖) (fun j => ?_) hd.norm
    (fun j => ?_) ?_
  · exact (hd.aestronglyMeasurable.indicator (hS j)).congr (hpt j).symm
  · filter_upwards [hpt j] with x hx
    rw [hx]
    exact norm_indicator_le_norm_self _ _
  · filter_upwards [hfin] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl.eventually_gt_atTop (u x).toReal] with j hj
    have hlt : u x < ((l j : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hx.2 hx.1]
      exact EReal.coe_lt_coe_iff.2 hj
    simp only [hlt, ↓reduceIte]

/-! ### Polar sets -/

/-- A subset of a polar set is polar. -/
theorem KT3_isPolar_mono {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {E F : Set (Fin n → ℝ)} (hEF : E ⊆ F) (hF : IsPolar p F) : IsPolar p E :=
  le_antisymm ((Capacity.wholeCap_mono hp hEF).trans_eq hF) bot_le

/-! ### The `p`-Laplacian field and the extension of a field off `Q` -/

theorem KT3_dot_smul_sub {n : ℕ} (s t : ℝ) (ξ η : Fin n → ℝ) :
    dot (s • ξ - t • η) (ξ - η) = s * dot ξ ξ - (s + t) * dot ξ η + t * dot η η := by
  unfold dot
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem KT3_dot_smul_left {n : ℕ} (c : ℝ) (ξ η : Fin n → ℝ) :
    dot (c • ξ) η = c * dot ξ η := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem KT3_len_sq {n : ℕ} (ξ : Fin n → ℝ) : len ξ ^ 2 = dot ξ ξ :=
  Real.sq_sqrt (PLaplace.dot_self_nonneg ξ)

theorem KT3_eq_zero_of_len {n : ℕ} {ξ : Fin n → ℝ} (h : len ξ = 0) : ξ = 0 := by
  have h2 : dot ξ ξ = 0 := by rw [← KT3_len_sq, h]; ring
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (ξ i))).1 h2 i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.1 this

theorem KT3_rpow_sub_two_mul {x p : ℝ} (hx : 0 ≤ x) (hp : 2 < p) :
    x ^ (p - 2) * x = x ^ (p - 1) := by
  have := KT3_rpow_sub_one_mul hx (show p - 1 ≠ 0 by linarith)
  rwa [show p - 1 - 1 = p - 2 by ring] at this

theorem KT3_rpow_sub_two_mul_sq {x p : ℝ} (hx : 0 ≤ x) (hp : 2 < p) :
    x ^ (p - 2) * x ^ 2 = x ^ p := by
  rw [sq, ← mul_assoc, KT3_rpow_sub_two_mul hx hp,
    KT3_rpow_sub_one_mul hx (show p ≠ 0 by linarith)]

/-- The `p`-Laplacian field `ν |ξ|^{p-2} ξ`. -/
noncomputable def KT3_plap {n : ℕ} (ν p : ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  (ν * len ξ ^ (p - 2)) • ξ

theorem KT3_dot_plap {n : ℕ} {ν p : ℝ} (hp : 2 < p) (ξ : Fin n → ℝ) :
    dot (KT3_plap ν p ξ) ξ = ν * len ξ ^ p := by
  unfold KT3_plap
  rw [KT3_dot_smul_left, ← KT3_len_sq, mul_assoc, KT3_rpow_sub_two_mul_sq (PLaplace.len_nonneg
      ξ) hp]

theorem KT3_len_plap {n : ℕ} {ν p : ℝ} (hν : 0 ≤ ν) (hp : 2 < p) (ξ : Fin n → ℝ) :
    len (KT3_plap ν p ξ) = ν * len ξ ^ (p - 1) := by
  unfold KT3_plap
  rw [PLaplace.len_smul, abs_of_nonneg (mul_nonneg hν (Real.rpow_nonneg (PLaplace.len_nonneg ξ) _)),
    mul_assoc, KT3_rpow_sub_two_mul (PLaplace.len_nonneg ξ) hp]

theorem KT3_continuous_plap {n : ℕ} {ν p : ℝ} (hp : 2 < p) :
    Continuous (KT3_plap (n := n) ν p) := by
  unfold KT3_plap
  exact (continuous_const.mul (PLaplace.continuous_len.rpow_const fun _ => Or.inr (by
      linarith))).smul
    continuous_id

/-- The `p`-Laplacian field is strictly monotone. -/
theorem KT3_plap_strictMono {n : ℕ} {ν p : ℝ} (hν : 0 < ν) (hp : 2 < p) {ξ η : Fin n → ℝ}
    (h : ξ ≠ η) : 0 < dot (KT3_plap ν p ξ - KT3_plap ν p η) (ξ - η) := by
  have ha0 := PLaplace.len_nonneg ξ
  have hc0 := PLaplace.len_nonneg η
  have hd : dot ξ η ≤ len ξ * len η := (le_abs_self _).trans (KT3_abs_dot_le_len ξ η)
  have hdiff : dot (ξ - η) (ξ - η) = len ξ ^ 2 - 2 * dot ξ η + len η ^ 2 := by
    have := KT3_dot_smul_sub 1 1 ξ η
    rw [one_smul, one_smul] at this
    rw [this, KT3_len_sq, KT3_len_sq]
    ring
  have hpos : 0 < dot (ξ - η) (ξ - η) := by
    rcases (PLaplace.dot_self_nonneg (ξ - η)).eq_or_lt with h0 | h0
    · exfalso
      refine h (sub_eq_zero.1 (KT3_eq_zero_of_len ?_))
      unfold len
      rw [← h0, Real.sqrt_zero]
    · exact h0
  have hα := Real.rpow_nonneg ha0 (p - 2)
  have hγ := Real.rpow_nonneg hc0 (p - 2)
  unfold KT3_plap
  rw [KT3_dot_smul_sub, ← KT3_len_sq ξ, ← KT3_len_sq η]
  have e : ν * len ξ ^ (p - 2) * len ξ ^ 2 - (ν * len ξ ^ (p - 2) + ν * len η ^ (p - 2)) *
      dot ξ η + ν * len η ^ (p - 2) * len η ^ 2 =
      ν * ((len ξ ^ (p - 2) * len ξ - len η ^ (p - 2) * len η) * (len ξ - len η) +
        (len ξ ^ (p - 2) + len η ^ (p - 2)) * (len ξ * len η - dot ξ η)) := by ring
  rw [e, KT3_rpow_sub_two_mul ha0 hp, KT3_rpow_sub_two_mul hc0 hp]
  refine mul_pos hν ?_
  rcases lt_trichotomy (len ξ) (len η) with hac | hac | hac
  · have h1 : len ξ ^ (p - 1) < len η ^ (p - 1) := Real.rpow_lt_rpow ha0 hac (by linarith)
    have h2 : 0 < (len ξ ^ (p - 1) - len η ^ (p - 1)) * (len ξ - len η) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h3 : 0 ≤ (len ξ ^ (p - 2) + len η ^ (p - 2)) * (len ξ * len η - dot ξ η) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [hac]
    simp only [sub_self, mul_zero, zero_add]
    rcases hc0.eq_or_lt with h0 | h0
    · exfalso
      refine h ?_
      rw [KT3_eq_zero_of_len (hac.trans h0.symm), KT3_eq_zero_of_len h0.symm]
    · have hγ' : 0 < len η ^ (p - 2) := Real.rpow_pos_of_pos h0 _
      rw [hac] at hdiff
      refine mul_pos (by linarith) ?_
      nlinarith
  · have h1 : len η ^ (p - 1) < len ξ ^ (p - 1) := Real.rpow_lt_rpow hc0 hac (by linarith)
    have h2 : 0 < (len ξ ^ (p - 1) - len η ^ (p - 1)) * (len ξ - len η) :=
      mul_pos (by linarith) (by linarith)
    have h3 : 0 ≤ (len ξ ^ (p - 2) + len η ^ (p - 2)) * (len ξ * len η - dot ξ η) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

open Classical in
/-- The field `b` on `Q`, extended off `Q` by the `p`-Laplacian field `ν |ξ|^{p-2} ξ`. -/
noncomputable def KT3_extField {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν p : ℝ) :
    (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) :=
  fun x ξ => if x ∈ (Q : Set (Fin n → ℝ)) then b x ξ else KT3_plap ν p ξ

theorem KT3_extField_of_mem {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν p : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ (Q : Set (Fin n → ℝ))) (ξ : Fin n → ℝ) : KT3_extField Q b ν p x ξ = b x ξ := by
  simp [KT3_extField, hx]

/-- A property holding a.e. on `Q` and everywhere off `Q` holds a.e. on any `B`. -/
theorem KT3_ae_ext {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} (B : Set (Fin n → ℝ))
    {P : (Fin n → ℝ) → Prop} (hQ : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), P x)
    (hout : ∀ x, x ∉ (Q : Set (Fin n → ℝ)) → P x) :
    ∀ᵐ x ∂(volume.restrict B), P x := by
  have h := (ae_restrict_iff' Q.isOpen.measurableSet).1 hQ
  refine ae_restrict_of_ae ?_
  filter_upwards [h] with x hx
  by_cases hxQ : x ∈ (Q : Set (Fin n → ℝ))
  · exact hx hxQ
  · exact hout x hxQ

/-- The extended field is structural (constants `ν`, `max Λ ν`) and strictly monotone a.e. on
every open `B`. -/
theorem KT3_structureOn_extField {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 2 < p) (hν : 0 < ν)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (B : TopologicalSpace.Opens (Fin n → ℝ)) :
    Positive.StructureOn B p ν (max Λ ν) (KT3_extField Q b ν p) ∧
      ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (KT3_extField Q b ν p x ξ - KT3_extField Q b ν p x η) (ξ - η) := by
  have hout : ∀ x, x ∉ (Q : Set (Fin n → ℝ)) → KT3_extField Q b ν p x = KT3_plap ν p := by
    intro x hx
    funext ξ
    simp [KT3_extField, hx]
  refine ⟨⟨hb.1, ⟨fun z => ?_, ?_⟩, ?_⟩, ?_⟩
  · -- measurability in `x`
    have hU : AEMeasurable (fun x => KT3_extField Q b ν p x z)
        (volume.restrict ((Q : Set (Fin n → ℝ)) ∪ (Q : Set (Fin n → ℝ))ᶜ)) := by
      refine aemeasurable_union_iff.2 ⟨(hb.2.1.1 z).congr ?_,
        (aemeasurable_const (b := KT3_plap ν p z)).congr ?_⟩
      · filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
        exact (KT3_extField_of_mem hx z).symm
      · filter_upwards [ae_restrict_mem Q.isOpen.measurableSet.compl] with x hx
        rw [hout x hx]
    rw [Set.union_compl_self] at hU
    exact hU.mono_measure (Measure.restrict_mono (Set.subset_univ _) le_rfl)
  · refine KT3_ae_ext (Q := Q) (P := fun x => Continuous (KT3_extField Q b ν p x)) B ?_
      fun x hx => by rw [hout x hx]; exact KT3_continuous_plap hp
    filter_upwards [hb.2.1.2, ae_restrict_mem Q.isOpen.measurableSet] with x hx hxQ
    have e : KT3_extField Q b ν p x = b x := funext fun ξ => KT3_extField_of_mem hxQ ξ
    rw [e]
    exact hx
  · refine KT3_ae_ext (Q := Q) (P := fun x => ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (KT3_extField Q b ν p x ξ) ξ ∧
        len (KT3_extField Q b ν p x ξ) ≤ max Λ ν * len ξ ^ (p - 1)) B ?_ fun x hx ξ => ?_
    · filter_upwards [hb.2.2, ae_restrict_mem Q.isOpen.measurableSet] with x hx hxQ ξ
      rw [KT3_extField_of_mem hxQ]
      exact ⟨(hx ξ).1, (hx ξ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (PLaplace.len_nonneg _) _))⟩
    · rw [hout x hx, KT3_dot_plap hp, KT3_len_plap hν.le hp]
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (PLaplace.len_nonneg _) _)⟩
  · refine KT3_ae_ext (Q := Q) (P := fun x => ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (KT3_extField Q b ν p x ξ - KT3_extField Q b ν p x η) (ξ - η)) B ?_
      fun x hx ξ η hξη => ?_
    · filter_upwards [hm, ae_restrict_mem Q.isOpen.measurableSet] with x hx hxQ ξ η hξη
      rw [KT3_extField_of_mem hxQ, KT3_extField_of_mem hxQ]
      exact hx ξ η hξη
    · rw [hout x hx]
      exact KT3_plap_strictMono hν hp hξη

end PLaplace.Testing
