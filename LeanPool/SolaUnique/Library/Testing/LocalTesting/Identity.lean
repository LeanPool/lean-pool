/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.CapReduction
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.FiniteEnergyTesting
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.RieszCapMeasures
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.LocalizedTests
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.CapEnergy
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.PoleCutoffs
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.PoleEstimate

/-!
# The KKT local test identity for superharmonic functions

Pass to the diagonal limit and obtain the local test identity with the
diffuse and polar parts of the Riesz measure.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

/-- The unsplit diagonal identity with its integrability: for `2 < p < n`, a KKT field on `Q`,
a superharmonic `u` with Riesz measure `μ` and gradient `G`, a smooth test `φ` with compact support
in `Q` and a Lipschitz `h` constant `c₋` on `(-∞, -M]` and `c₊` on `[M, ∞)`, the two volume terms
and the extended profile `h(u) φ` (with `h(±∞) = c±`) are integrable and
`∫ h'(u) φ b(x, G) · G + ∫ h(u) b(x, G) · Dφ = ∫ h(u) φ dμ` (KKT Theorem 3.15 for `ū = u`). -/
theorem KT3_integral_test_core {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ)))
    (h : ℝ → ℝ) (K : ℝ≥0) (hh : LipschitzWith K h) (cMinus cPlus : ℝ)
    (ht : ∃ M : ℝ, 0 < M ∧ (∀ t ≤ -M, h t = cMinus) ∧ (∀ t, M ≤ t → h t = cPlus)) :
    Integrable (fun x => deriv h ((u x).toReal) * φ x * dot (b x (G x)) (G x))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      Integrable (fun x => h ((u x).toReal) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      Integrable (fun y : Q => (if u y = ⊤ then cPlus else if u y = ⊥ then cMinus
          else h (u y).toReal) * φ y) μ ∧
      (∫ x in (Q : Set (Fin n → ℝ)), deriv h ((u x).toReal) * φ x * dot (b x (G x)) (G x)) +
          (∫ x in (Q : Set (Fin n → ℝ)), h ((u x).toReal) *
            dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
        ∫ y : Q, (if u y = ⊤ then cPlus else if u y = ⊥ then cMinus
          else h (u y).toReal) * φ y ∂μ := by
  obtain ⟨M, hM, hlo, hhi⟩ := ht
  have hp1 : 1 < p := by linarith
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hum : Measurable (fun y : Q => u y) :=
    (truncationRep_of_superharmonic Q p ν Λ b u hp hpn hν hΛ hb hm hu).1.2.2.1
  have hR : Positive.IsRieszMeasure Q b u μ := hμ.1
  obtain ⟨⟨hfin, -, hlf, G', hG'S, hG'F, -⟩, hGS⟩ := hμ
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
  have : IsLocallyFiniteMeasure μ := hlf
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφm : Measurable (fun y : Q => φ y) :=
    (hφ.continuous.comp continuous_subtype_val).measurable
  have hIntμ : Integrable (fun y : Q => (if u y = ⊤ then cPlus else if u y = ⊥ then cMinus
      else h (u y).toReal) * φ y) μ := by
    refine KT3_integrable_of_bdd μ (KT3_measure_tsupport_lt_top μ hφc hφQ)
      (((KT3_measurable_ext hh.continuous cMinus cPlus).comp hum).mul hφm)
      (B := (|h 0| + K * M) * Cφ) (fun y => ?_) (fun y hy => ?_)
    · rw [abs_mul]
      exact mul_le_mul (KT3_abs_ext_le hh hM hlo hhi _)
        (by simpa [Real.norm_eq_abs] using hCφ (y : Fin n → ℝ)) (abs_nonneg _)
        ((abs_nonneg _).trans (KT3_abs_ext_le hh hM hlo hhi ⊤))
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  refine ⟨hA, hB, hIntμ, ?_⟩
  refine KT3_core_of_cap hu.2.2.1 hum ⟨hR, hGS⟩ hφ hφc hφQ hh hM hlo hhi ?_
  have hk0 : (0 : ℝ) < M + 1 := by linarith
  -- The cap measure and the level comparison.
  obtain ⟨σ, hσlf, hσ⟩ := KT3_exists_capMeasure hp hpn hν hΛ hb hm hu hGS (M + 1)
  have : IsLocallyFiniteMeasure σ := hσlf
  have hg : LipschitzWith K (fun t => h t - cPlus) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_sub_right]
      exact hh.dist_le_mul x y
  have hgB : ∀ t, |h t - cPlus| ≤ |h 0| + K * M + |cPlus| := fun t => by
    have := KT3_abs_le hh hM hlo hhi t
    exact (abs_sub _ _).trans (by linarith)
  have hgM : ∀ t, M ≤ t → h t - cPlus = 0 := fun t ht => by rw [hhi t ht, sub_self]
  have hlev : ∫ y : Q, (h ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) - cPlus) * φ y ∂σ =
      ∫ y : Q, (h ((min (u y) ((M + 1 : ℝ) : EReal)).toReal) - cPlus) * φ y ∂μ := by
    rw [KT3_level_test Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu ⟨hR, hGS⟩ hφ hφc hφQ hg hgB hgM
      (by linarith) hk0 σ hσ]
    exact KT3_key Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu ⟨hR, hGS⟩ hφ hφc hφQ hg hgB hgM
  rw [← hlev]
  -- The cap jet with the gradient `1_{u < k} G`.
  have hcap : MemSobolevLoc Q p hp1.le (fun x => (min (u x) ((M + 1 : ℝ) : EReal)).toReal)
      (fun x => if u x < ((M + 1 : ℝ) : EReal) then G x else 0) :=
    KT3_memSobolevLoc_congr (hG₃cap (M + 1)) (by
      filter_upwards [hGG₃] with x hx
      rw [hx])
  -- The quasi-continuous representative of the cap.
  obtain ⟨z, -, hzae, -, hzqc, hzqe⟩ :=
    (truncationRep_of_superharmonic Q p ν Λ b u hp hpn hν hΛ hb hm hu).1.2.2.2 (M + 1) hk0
  have hzw : QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
      (fun x => z x = (min (u x) ((M + 1 : ℝ) : EReal)).toReal) := by
    have hle : capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧
          ¬ z x = (min (u x) ((M + 1 : ℝ) : EReal)).toReal} ≤
        capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧
          ¬ min (u x) ((M + 1 : ℝ) : EReal) = (z x : EReal)} :=
      Capacity.wholeCap_mono hp1 (by
        rintro x ⟨hxQ, hx⟩
        refine ⟨hxQ, fun he => hx ?_⟩
        rw [he, EReal.toReal_coe])
    have h0 : capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧
        ¬ min (u x) ((M + 1 : ℝ) : EReal) = (z x : EReal)} = 0 := hzqe
    exact le_antisymm (hle.trans h0.le) bot_le
  have key := KT3_finite_energy_test hn hp1 hb hΛ.le hcap hzae hzqc σ hσ hφ hφc hφQ hg hgB hzw
  simp only [deriv_sub_const] at key
  exact key

/-- For `2 < p < n`, a KKT field on the open `Q` and a superharmonic `u` on `Q` with Riesz measure
`μ = μd + μc` (diffuse and polar parts) and gradient `G`, every truncation version `ū`, smooth
test `φ` with compact support in `Q`, and Lipschitz `h` constant `c₋` on `(-∞, -M]` and `c₊` on
`[M, ∞)` give integrable terms and
`∫ h'(u) φ b(x, G)·G + ∫ h(u) b(x, G)·Dφ = ∫ h(ū) φ dμd + c₊ ∫ φ dμc`, with `h(±∞) = c±`. -/
theorem integral_test_of_superharmonic {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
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
    (ht : ∃ M : ℝ, 0 < M ∧ (∀ t ≤ -M, h t = cMinus) ∧ (∀ t, M ≤ t → h t = cPlus)) :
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
  exact KT3_integral_test_of_core Q p ν Λ b u ū G μ μd μc hp hpn hν hΛ hb hm hu hμ hs hū φ hφ hφc
    hφQ h K hh cMinus cPlus ht (KT3_integral_test_core Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu hμ φ
      hφ hφc hφQ h K hh cMinus cPlus ht).2.2.2

end PLaplace.Testing
