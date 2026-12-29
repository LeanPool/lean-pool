/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.Step3

/-! `ratiop#step5`. Identification of the limiting measure. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported ENNReal

namespace PLaplace.Paper.ratiop

variable {n : ℕ} {Q Q' : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} {hp : 2 < p} {hpn : p < n}
  {b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {I : ℕ} {hI : 2 ≤ I} {mSeq : Fin I → ℕ → Radon.LocalSigned Q}
  {vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ}
  {v₁ v₂ : (Fin n → ℝ) → ℝ} {H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)}
  {u₁ u₂ : (Fin n → ℝ) → EReal} {cStar : ℝ} {m : Radon.LocalSigned Q}

private theorem identify (hp : 2 < p)
    {μ : Measure Q'} [IsFiniteMeasure μ] {P : Measure (↥Q' × unitInterval)}
    (hz : marginal P (ratioJ p hp (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) = 0)
    (hu : marginal P (fun t => (t : ℝ) ^ (p - 1)) = μ) :
    (∀ᵐ z ∂P, z.2 = (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∧
    P.map (bandProjection Q') = ENNReal.ofReal (2 ^ (p - 1)) • μ ∧
    P = ENNReal.ofReal (2 ^ (p - 1)) • μ.prod (Measure.dirac (⟨1 / 2, by norm_num, by norm_num⟩
        : unitInterval)) := by
  let t : unitInterval := (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
  have hm : Measurable (bandProjection Q') := measurable_fst
  have hj : Measurable (ratioJ p hp t) := by
    have he : ratioJ p hp t = fun y : unitInterval =>
        ((y : ℝ) ^ (p - 1) * (1 - (t : ℝ)) ^ p +
          (1 - (y : ℝ)) ^ (p - 1) * (t : ℝ) ^ p -
          (y : ℝ) ^ (p - 1) * (1 - (y : ℝ)) ^ (p - 1)) / p := by
      funext y
      rw [← A2_j3, mul_div_cancel_left₀ _ (by linarith : p ≠ 0)]
    rw [he]
    fun_prop
  have h0 := congrArg (fun M : Measure Q' => M Set.univ) hz
  simp only [marginal, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h0
  have hτ : ∀ᵐ z ∂P, z.2 = t := by
    have h := (lintegral_eq_zero_iff (f := fun z : ↥Q' × unitInterval =>
      ENNReal.ofReal (ratioJ p hp t z.2)) (hj.comp measurable_snd).ennreal_ofReal).mp h0
    filter_upwards [h] with z hz'
    exact (lem_jc p hp t z.2).2.1.2.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hz')
      (lem_jc p hp t z.2).2.1.1)
  have he : (fun z : ↥Q' × unitInterval => ENNReal.ofReal ((z.2 : ℝ) ^ (p - 1))) =ᵐ[P]
      fun _ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (p - 1)) := by
    filter_upwards [hτ] with z h
    rw [h]
  unfold marginal at hu
  rw [withDensity_congr_ae he, withDensity_const, Measure.map_smul _ hm.aemeasurable] at hu
  have hmass : P.map (bandProjection Q') = ENNReal.ofReal (2 ^ (p - 1)) • μ := by
    rw [← hu, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  refine ⟨hτ, hmass, ?_⟩
  have hg : Measurable (fun x : Q' => (x, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))) :=
    measurable_id.prodMk measurable_const
  rw [Measure.prod_dirac, ← Measure.map_smul _ hg.aemeasurable, ← hmass, Measure.map_map hg hm]
  refine Eq.trans (Measure.map_id (μ := P)).symm ?_
  apply Measure.map_congr
  filter_upwards [hτ] with z h
  exact Prod.ext rfl h

open Classical in
private theorem integrate_limit
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hn : m.neg = 0) [IsFiniteMeasure (localMass hset m)]
    (φ : C_c(↥Q' × unitInterval, ℝ)) :
    (∫ z, φ z ∂(ENNReal.ofReal (2 ^ (p - 1)) •
        (localMass hset m).prod (Measure.dirac (⟨1 / 2, by norm_num, by norm_num⟩ :
            unitInterval)))) =
      (2 : ℝ) ^ (p - 1) *
        ((∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
              φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.pos) -
          ∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
              φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.neg) := by
  have hq : Q' ≤ Q := subset_closure.trans hset.closure_subset
  have hi := (TopologicalSpace.Opens.isOpenEmbedding_of_le hq).measurableEmbedding
  let f : Q → ℝ := fun x => if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
              φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0
  have h := hi.integral_map (μ := localMass hset m) f
  rw [show (localMass hset m).map (Set.inclusion hq) = _ from hi.map_comap m.pos,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hh : (x : Fin n → ℝ) ∉ (Q' : Set (Fin n → ℝ)) := fun h => hx ⟨⟨x, h⟩, rfl⟩
      simp only [f, dite_eq_right hh])] at h
  rw [hn, integral_zero_measure, sub_zero, integral_smul_measure, ENNReal.toReal_ofReal (by
      positivity),
    smul_eq_mul, Measure.prod_dirac, integral_map_of_stronglyMeasurable
      (f := ⇑φ) (show Measurable (fun x : Q' => (x, (⟨1 / 2, by norm_num, by norm_num⟩ :
          unitInterval))) from
        measurable_id.prodMk measurable_const) φ.continuous.stronglyMeasurable]
  congr 1
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards with x
  have hx : ((Set.inclusion hq x : Q) : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) := x.property
  simp only [f, dite_eq_left hx, Set.projIcc_of_mem zero_le_one
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)]

open Classical in
/-- `ratiop#step5`. Given the vanishing conclusion of
Step 4 for each subsequential limit, identify every such limit and pass to the full family. -/
theorem step5
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    {Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval)}
    (hPi : ∀ N : Set.Ici (1 : ℝ), IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
        cStar hset A E hAE
      N N.property (Pi N))
    (hz : ∀ (s : ℕ → Set.Ici (1 : ℝ)), Tendsto s atTop atTop →
      ∀ P : Measure (↥Q' × unitInterval), IsLocallyFiniteMeasure P →
      (∀ φ : C_c(↥Q' × unitInterval, ℝ),
        Tendsto (fun j => ∫ z, φ z ∂Pi (s j)) atTop (𝓝 (∫ z, φ z ∂P))) →
      marginal P (ratioJ p hp (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) = 0) :
    (∀ (s : ℕ → Set.Ici (1 : ℝ)), Tendsto s atTop atTop →
      ∀ P : Measure (↥Q' × unitInterval), IsLocallyFiniteMeasure P →
      (∀ φ : C_c(↥Q' × unitInterval, ℝ),
        Tendsto (fun j => ∫ z, φ z ∂Pi (s j)) atTop (𝓝 (∫ z, φ z ∂P))) →
      (∀ᵐ z ∂P, z.2 = (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∧
      P.map (bandProjection Q') = ENNReal.ofReal (2 ^ (p - 1)) • localMass hset m ∧
      P = ENNReal.ofReal (2 ^ (p - 1)) • (localMass hset m).prod
        (Measure.dirac (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))) ∧
    ∀ φ : C_c(↥Q' × unitInterval, ℝ),
      Tendsto (fun N : Set.Ici (1 : ℝ) => ∫ z, φ z ∂(Pi N)) atTop
        (𝓝 ((2 : ℝ) ^ (p - 1) *
          ((∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
                φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.pos) -
            ∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
                φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.neg))) := by
  constructor
  · intro s hs P hl hv
    have h := step3 hset hAE hm hpol hPi hs hv
    have := h.2.2.2.2.2.1
    exact identify hp (hz s hs P hl hv) h.1.1
  · intro φ
    apply tendsto_of_subseq_tendsto
    intro s hs
    obtain ⟨_, _, _, _, _, _, _, _, _, hA, _⟩ := id hAE
    obtain ⟨k, hk, P, hl, hv⟩ := ((step1 hset hAE hA).2 Pi hPi).2 s hs
    have h := step3 hset hAE hm hpol hPi (hs.comp hk.tendsto_atTop) (P := P) hv
    have := h.2.2.2.2.2.1
    have he := (identify hp (hz _ (hs.comp hk.tendsto_atTop) P hl hv) h.1.1).2.2
    refine ⟨k, ?_⟩
    rw [← integrate_limit hset h.2.2.2.2.1 φ, ← he]
    exact hv φ

end PLaplace.Paper.ratiop

end
