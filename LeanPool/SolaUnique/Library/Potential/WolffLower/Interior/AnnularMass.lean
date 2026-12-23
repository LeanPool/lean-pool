/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior.DyadicWolffSum
public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior.GradientEstimate
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Gradient
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs

/-!
# The annular mass estimate

The gradient estimate bounds the flux of finite caps. Passing to the
uncapped Riesz measure gives the mass control used in the dyadic sum.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open scoped ContDiff Pointwise

/-- **Reduction of the cap estimate to the gradient estimate.** The cap `min(u, k)` is a weak
supersolution (the upper truncation theorem) whose gradient agrees a.e. with `G_k`; testing it
with `η - φ ≥ 0`, for the
rescaled cutoff `η = η₀((· - x)/r)` (`η = 1` on `B(x, r)`, support in `B(x, 5r/4)`,
`|Dη| ≤ M/r`), gives `∫ b(·, G_k) · Dφ ≤ ∫ b(·, G_k) · Dη ≤ (Λ M / r) ∫_{B(x, 4r/3)} |G_k|^{p-1}`,
and the gradient estimate, with `ℓ = m_k(2r)` and `m = m_k(r)`, bounds the last integral. -/
theorem WI2_cap_of_super_grad {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hd : ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ 2 * r} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        Positive.IsSupersolution U p b v H →
      ∀ ℓ m : ℝ, (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), ℓ ≤ v y) →
        essInf (fun y => (v y : EReal)) (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) =
          (m : EReal) →
        IntegrableOn (fun y => len (H y) ^ (p - 1)) (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))
          volume ∧
        ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (H y) ^ (p - 1) ≤
          C * r ^ ((n : ℝ) - p + 1) * (m - ℓ) ^ (p - 1)) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ 2 * r} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ u : (Fin n → ℝ) → EReal, Positive.IsSuperharmonic U p b u →
        (∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), 0 ≤ u y) →
      ∀ (k : ℝ) (Gk : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc U p (by linarith) (fun y => (min (u y) (k : EReal)).toReal) Gk →
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (euclidBall x r : Set (Fin n → ℝ)) → (∀ y, 0 ≤ φ y) → (∀ y, φ y ≤ 1) →
        ∫ y in (U : Set (Fin n → ℝ)), dot (b y (Gk y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤
          C₁ ^ (p - 1) * r ^ ((n : ℝ) - p) *
            ((min (essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
                (k : EReal)).toReal -
              (min (essInf u (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))))
                (k : EReal)).toReal) ^ (p - 1) := by
  obtain ⟨C, hC1, hC⟩ := hd
  obtain ⟨η₀, hη₀s, hη₀r, hη₀1, hη₀ne, -, M, hM0, hM⟩ :=
    WI2_exists_unit_cutoff n (c := 5 / 4) (by norm_num)
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hK0 : 0 ≤ Λ * M * C := by positivity
  refine ⟨max 1 ((Λ * M * C) ^ (1 / (p - 1))), le_max_left _ _, ?_⟩
  intro U b hb hm x r hr hsub u hu hnn k Gk hGk φ hφs hφc hφB hφ0 hφ1
  have hball_mono : ∀ s s' : ℝ, s ≤ s' →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ (euclidBall x s' : Set (Fin n → ℝ)) :=
    fun s s' h y hy => lt_of_lt_of_le hy h
  have hBU : ∀ s : ℝ, s ≤ 2 * r →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ (U : Set (Fin n → ℝ)) :=
    fun s hs y hy => hsub (le_of_lt (lt_of_lt_of_le hy hs))
  -- the cap is a weak supersolution, with gradient `G_k` a.e.
  obtain ⟨Gc, hGc⟩ := Positive.super_upperCap_of_bSuper ⟨hp, hpn⟩ ⟨hν, le_max_right Λ ν⟩
    (WI2_structureOn_max hb) hm hu k
  have hGcGk : Gc =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] Gk :=
    WI2_ae_eq_of_hasWeakGradient hGc.2.1.2.2 hGk.2.2 (WI2_memLpLoc_one _ hGc.2.1.2.1)
      (WI2_memLpLoc_one _ hGk.2.1)
  -- the rescaled cutoff
  set η : (Fin n → ℝ) → ℝ := fun y => η₀ (r⁻¹ • (y - x)) with hηdef
  have hηs : ContDiff ℝ ∞ η := hη₀s.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hlenA : ∀ y, len (r⁻¹ • (y - x)) = r⁻¹ * len (y - x) := fun y => by
    rw [PLaplace.len_smul, abs_inv, abs_of_pos hr]
  have hη1 : ∀ y ∈ (euclidBall x r : Set (Fin n → ℝ)), η y = 1 := by
    intro y hy
    refine hη₀1 _ ?_
    rw [hlenA, inv_mul_le_iff₀ hr, mul_one]
    exact (show len (y - x) < r from hy).le
  have hηne : ∀ y, η y ≠ 0 → len (y - x) < 5 / 4 * r := by
    intro y hy
    have h := hη₀ne _ hy
    rw [hlenA, inv_mul_lt_iff₀ hr] at h
    linarith
  have htsη : tsupport η ⊆ {y | len (y - x) ≤ 5 / 4 * r} :=
    closure_minimal (fun y hy => (hηne y hy).le)
      (isClosed_le (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
          continuous_const)
  have hηc : HasCompactSupport η :=
    (PLaplace.isCompact_euclidClosedBall x _).of_isClosed_subset (isClosed_tsupport _) htsη
  have htsηB : tsupport η ⊆ (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)) := fun y hy => by
    change len (y - x) < 4 / 3 * r
    have h : len (y - x) ≤ 5 / 4 * r := htsη hy
    linarith
  have htsηU : tsupport η ⊆ (U : Set (Fin n → ℝ)) := htsηB.trans (hBU _ (by linarith))
  have hDη : ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ M / r := by
    intro y
    rw [hηdef, WI2_fderiv_scaled hη₀s x r y, PLaplace.len_smul, abs_inv, abs_of_pos hr,
        div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 hr.le)
  have hDη0 : ∀ y, y ∉ (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)) →
      (fun i => fderiv ℝ η y (Pi.single i 1)) = 0 := by
    intro y hy
    funext i
    exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ η z (Pi.single i 1))
      (fun h => hy (htsηB (tsupport_fderiv_apply_subset ℝ _ h)))
  -- `φ ≤ η`, and the supersolution tested with `η - φ`
  have hφη : ∀ y, φ y ≤ η y := by
    intro y
    by_cases hy : y ∈ tsupport φ
    · rw [hη1 y (hφB hy)]
      exact hφ1 y
    · rw [image_eq_zero_of_notMem_tsupport hy]
      exact (hη₀r _).1
  have hφU : tsupport φ ⊆ (U : Set (Fin n → ℝ)) := hφB.trans (hBU r (by linarith))
  have htest := hGc.2.2
  obtain ⟨hIη, -⟩ := htest η hηs hηc htsηU fun y => (hη₀r _).1
  obtain ⟨hIφ, -⟩ := htest φ hφs hφc hφU hφ0
  have hψs : ContDiff ℝ ∞ (fun y => η y - φ y) := hηs.sub hφs
  have hψc : HasCompactSupport (fun y => η y - φ y) := hηc.sub hφc
  have hψU : tsupport (fun y => η y - φ y) ⊆ (U : Set (Fin n → ℝ)) :=
    (tsupport_sub _ _).trans (Set.union_subset htsηU hφU)
  obtain ⟨-, hψ⟩ := htest (fun y => η y - φ y) hψs hψc hψU fun y => sub_nonneg.2 (hφη y)
  have hDψ : ∀ y, (fun i => fderiv ℝ (fun y => η y - φ y) y (Pi.single i 1)) =
      (fun i => fderiv ℝ η y (Pi.single i 1)) - (fun i => fderiv ℝ φ y (Pi.single i 1)) := by
    intro y
    funext i
    rw [fderiv_fun_sub ((hηs.differentiable (by simp)) y) ((hφs.differentiable (by simp)) y)]
    rfl
  simp only [hDψ, ← PLaplace.dot_sub_right] at hψ
  rw [integral_sub hIη hIφ] at hψ
  have hφle : ∫ y in (U : Set (Fin n → ℝ)),
      dot (b y (Gc y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤
      ∫ y in (U : Set (Fin n → ℝ)), dot (b y (Gc y)) (fun i => fderiv ℝ η y (Pi.single i 1)) := by
    linarith
  -- the levels `ℓ = m_k(2r) ≤ m = m_k(r)`
  set m1 := essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) with hm1
  set m2 := essInf u (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))) with hm2
  have hm21 : m2 ≤ m1 := essInf_antitone_measure (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono_set _ (hball_mono r (2 * r) (by linarith))))
  have hm20 : 0 ≤ m2 := by
    refine le_essInf_of_ae_le 0 ?_
    filter_upwards [ae_restrict_mem (euclidBall x (2 * r)).isOpen.measurableSet] with y hy
    exact hnn y hy
  have hmin_top : ∀ e : EReal, min e (k : EReal) ≠ ⊤ := fun e =>
    ne_top_of_le_ne_top (EReal.coe_ne_top k) (min_le_right _ _)
  have hmin_bot : ∀ e : EReal, e ≠ ⊥ → min e (k : EReal) ≠ ⊥ := fun e he => by
    rcases min_choice e (k : EReal) with h | h <;> rw [h]
    · exact he
    · exact EReal.coe_ne_bot k
  have hm2bot : m2 ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hm20
  have hm1bot : m1 ≠ ⊥ := ne_bot_of_le_ne_bot hm2bot hm21
  set ℓ := (min m2 (k : EReal)).toReal with hℓ
  set mm := (min m1 (k : EReal)).toReal with hmm
  have hℓmm : ℓ ≤ mm := EReal.toReal_le_toReal (min_le_min_right _ hm21)
    (hmin_bot _ hm2bot) (hmin_top _)
  have hrnz : volume.restrict (euclidBall x r : Set (Fin n → ℝ)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    have hx : x ∈ (euclidBall x r : Set (Fin n → ℝ)) := by
      change len (x - x) < r
      simp [len, dot, hr]
    exact (euclidBall x r).isOpen.measure_ne_zero volume ⟨x, hx⟩
  have hmEq : essInf (fun y => (((min (u y) (k : EReal)).toReal : ℝ) : EReal))
      (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (mm : EReal) := by
    have hcongr : (fun y => (((min (u y) (k : EReal)).toReal : ℝ) : EReal)) =ᵐ[volume.restrict
        (euclidBall x r : Set (Fin n → ℝ))] fun y => min (u y) (k : EReal) := by
      filter_upwards [ae_restrict_mem (euclidBall x r).isOpen.measurableSet] with y hy
      exact EReal.coe_toReal (hmin_top _)
        (hmin_bot _ (hu.2.2.1 y (hBU r (by linarith) hy)))
    rw [essInf_congr_ae hcongr, WI2_essInf_min hrnz, hmm,
      EReal.coe_toReal (hmin_top _) (hmin_bot _ hm1bot)]
  have hℓv : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))),
      ℓ ≤ (min (u y) (k : EReal)).toReal := by
    filter_upwards [ae_essInf_le (μ := volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ)))
      (f := u), ae_restrict_mem (euclidBall x (2 * r)).isOpen.measurableSet] with y hy hyB
    exact EReal.toReal_le_toReal (min_le_min_right _ hy) (hmin_bot _ hm2bot) (hmin_top _)
  obtain ⟨hint, hbound⟩ := hC U b hb x r hr hsub (fun y => (min (u y) (k : EReal)).toReal) Gc
    hGc ℓ mm hℓv hmEq
  -- the flux through `B(x, 4r/3)`
  have hBm : MeasurableSet (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)) :=
    (euclidBall x (4 / 3 * r)).isOpen.measurableSet
  have hBU' : (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)) ⊆ (U : Set (Fin n → ℝ)) :=
    hBU _ (by linarith)
  have hpt : ∀ᵐ y ∂(volume.restrict (U : Set (Fin n → ℝ))),
      dot (b y (Gc y)) (fun i => fderiv ℝ η y (Pi.single i 1)) ≤
        Λ * (M / r) * (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)).indicator
          (fun y => len (Gc y) ^ (p - 1)) y := by
    filter_upwards [hb.2.2] with y hy
    by_cases hyB : y ∈ (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem hyB]
      calc dot (b y (Gc y)) (fun i => fderiv ℝ η y (Pi.single i 1))
          ≤ |dot (b y (Gc y)) (fun i => fderiv ℝ η y (Pi.single i 1))| := le_abs_self _
        _ ≤ len (b y (Gc y)) * len (fun i => fderiv ℝ η y (Pi.single i 1)) :=
            PLaplace.abs_dot_le _ _
        _ ≤ (Λ * len (Gc y) ^ (p - 1)) * (M / r) :=
            mul_le_mul (hy (Gc y)).2 (hDη y) (Real.sqrt_nonneg _)
              (mul_nonneg hΛ.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
        _ = Λ * (M / r) * len (Gc y) ^ (p - 1) := by ring
    · rw [Set.indicator_of_notMem hyB, hDη0 y hyB]
      simp [dot]
  have hgint : Integrable (fun y => Λ * (M / r) * (euclidBall x (4 / 3 * r) :
      Set (Fin n → ℝ)).indicator (fun y => len (Gc y) ^ (p - 1)) y)
      (volume.restrict (U : Set (Fin n → ℝ))) := by
    refine Integrable.const_mul ?_ _
    refine IntegrableOn.integrable_indicator (μ := volume.restrict (U : Set (Fin n → ℝ))) ?_ hBm
    exact hint.mono_measure Measure.restrict_le_self
  have hflux : ∫ y in (U : Set (Fin n → ℝ)),
      dot (b y (Gc y)) (fun i => fderiv ℝ η y (Pi.single i 1)) ≤
      Λ * (M / r) * ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (Gc y) ^ (p - 1) := by
    refine (integral_mono_ae hIη hgint hpt).trans_eq ?_
    rw [integral_const_mul, integral_indicator hBm, Measure.restrict_restrict hBm,
      Set.inter_eq_left.2 hBU']
  -- conclusion
  have hGk_eq : ∫ y in (U : Set (Fin n → ℝ)),
      dot (b y (Gk y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) =
      ∫ y in (U : Set (Fin n → ℝ)), dot (b y (Gc y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [hGcGk] with y hy
    rw [hy]
  rw [hGk_eq]
  have hmm0 : 0 ≤ (mm - ℓ) ^ (p - 1) := Real.rpow_nonneg (sub_nonneg.2 hℓmm) _
  have hrp : r ^ ((n : ℝ) - p + 1) = r ^ ((n : ℝ) - p) * r := Real.rpow_add_one hr.ne' _
  have hC₁ : Λ * M * C ≤ (max 1 ((Λ * M * C) ^ (1 / (p - 1)))) ^ (p - 1) := by
    calc Λ * M * C = ((Λ * M * C) ^ (1 / (p - 1))) ^ (p - 1) := by
          rw [← Real.rpow_mul hK0, one_div, inv_mul_cancel₀ hp1.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hK0 _) (le_max_right _ _) hp1.le
  calc ∫ y in (U : Set (Fin n → ℝ)), dot (b y (Gc y)) (fun i => fderiv ℝ φ y (Pi.single i 1))
      ≤ ∫ y in (U : Set (Fin n → ℝ)),
          dot (b y (Gc y)) (fun i => fderiv ℝ η y (Pi.single i 1)) := hφle
    _ ≤ Λ * (M / r) *
          ∫ y in (euclidBall x (4 / 3 * r) : Set (Fin n → ℝ)), len (Gc y) ^ (p - 1) := hflux
    _ ≤ Λ * (M / r) * (C * r ^ ((n : ℝ) - p + 1) * (mm - ℓ) ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = Λ * M * C * r ^ ((n : ℝ) - p) * (mm - ℓ) ^ (p - 1) := by
        rw [hrp]
        field_simp
    _ ≤ (max 1 ((Λ * M * C) ^ (1 / (p - 1)))) ^ (p - 1) * r ^ ((n : ℝ) - p) *
          (mm - ℓ) ^ (p - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (by positivity)) hmm0

/-- **The annular estimate at a fixed cap height.**
For `2 < p < n` and `ν, Λ > 0` there is `C₁ = C₁(n, p, ν, Λ) ≥ 1` such that for every open `U`,
structural strictly monotone field `b` on `U`, closed ball `Bc(x, 2r) ⊆ U`, `r > 0`, superharmonic
`u` on `U`, nonnegative on `B(x, 2r)`, cap height `k` and weak gradient `G_k` of the cap
`min(u, k)` in `W^{1,p}_loc(U)`, and smooth `0 ≤ φ ≤ 1` with compact support in `B(x, r)`:
`∫_U b(·, G_k) · Dφ ≤ C₁^{p-1} r^{n-p} (m_k(r) - m_k(2r))^{p-1}`, where `m_k(s)` is
`min(m(s), k)` and `m(s)` is the essential infimum of `u` on `B(x, s)`. (The left side is
`∫ φ dμ_k ≤ μ_k(B(x, r))` for the Riesz measure `μ_k` of the cap.) It follows from the gradient
estimate `PLaplace.WI2_super_grad_le`
by `PLaplace.WI2_cap_of_super_grad`. -/
theorem WI2_cap_annular_estimate {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ 2 * r} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ u : (Fin n → ℝ) → EReal, Positive.IsSuperharmonic U p b u →
        (∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), 0 ≤ u y) →
      ∀ (k : ℝ) (Gk : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc U p (by linarith) (fun y => (min (u y) (k : EReal)).toReal) Gk →
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (euclidBall x r : Set (Fin n → ℝ)) → (∀ y, 0 ≤ φ y) → (∀ y, φ y ≤ 1) →
        ∫ y in (U : Set (Fin n → ℝ)), dot (b y (Gk y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤
          C₁ ^ (p - 1) * r ^ ((n : ℝ) - p) *
            ((min (essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
                (k : EReal)).toReal -
              (min (essInf u (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))))
                (k : EReal)).toReal) ^ (p - 1) :=
  WI2_cap_of_super_grad p hp hpn ν Λ hν hΛ (WI2_super_grad_le p hp hpn ν Λ hν)

private theorem WI2_truncated_flux_limit {n : ℕ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} {W : Set (Fin n → ℝ)} (hWU : W ⊆ U)
    {φ : (Fin n → ℝ) → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (htsW : tsupport φ ⊆ W)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {G₀ : (Fin n → ℝ) → (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal} (hflint : Integrable (fun y => b y (G₀ y)) (volume.restrict W))
    (hum : AEStronglyMeasurable (fun y => (u y).toReal) (volume.restrict W))
    (hWae : ∀ᵐ y ∂volume.restrict W, u y ≠ ⊥ ∧ u y ≠ ⊤ ∧ b y 0 = 0) :
    Tendsto (fun N : ℕ => ∫ y in (U : Set (Fin n → ℝ)),
      dot (b y (if u y < ((N : ℝ) : EReal) then G₀ y else 0))
        (fun i => fderiv ℝ φ y (Pi.single i 1))) atTop
      (𝓝 (∫ y in (U : Set (Fin n → ℝ)), dot (b y (G₀ y))
        (fun i => fderiv ℝ φ y (Pi.single i 1)))) := by
  -- dominated convergence on `W`, outside of which every integrand vanishes
  have hDz : ∀ y, y ∉ W → (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := by
    intro y hy
    funext i
    have : y ∉ tsupport (fun z => fderiv ℝ φ z (Pi.single i 1)) := fun h =>
      hy (htsW (tsupport_fderiv_apply_subset ℝ (Pi.single i 1) h))
    exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ φ z (Pi.single i 1)) this
  have hdot0 : ∀ v : Fin n → ℝ, dot v 0 = 0 := fun v => by simp [dot]
  have hUW : ∀ f : (Fin n → ℝ) → (Fin n → ℝ),
      ∫ y in (U : Set (Fin n → ℝ)), dot (f y) (fun i => fderiv ℝ φ y (Pi.single i 1)) =
        ∫ y in W, dot (f y) (fun i => fderiv ℝ φ y (Pi.single i 1)) := by
    intro f
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [hDz y (fun h => hy (hWU h)), hdot0]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hDz y hy, hdot0])]
  have hUWN : ∀ N : ℕ, ∫ y in (U : Set (Fin n → ℝ)),
      dot (b y (if u y < ((N : ℝ) : EReal) then G₀ y else 0))
        (fun i => fderiv ℝ φ y (Pi.single i 1)) =
      ∫ y in W, dot (b y (if u y < ((N : ℝ) : EReal) then G₀ y else 0))
        (fun i => fderiv ℝ φ y (Pi.single i 1)) := fun N => hUW _
  simp only [hUWN]
  rw [hUW (fun y => b y (G₀ y))]
  have hDcont : ∀ i : Fin n, Continuous (fun y => fderiv ℝ φ y (Pi.single i 1)) := fun i =>
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hFint : Integrable (fun y => dot (b y (G₀ y)) (fun i => fderiv ℝ φ y (Pi.single i 1)))
      (volume.restrict W) := by
    unfold dot
    refine integrable_finsetSum _ fun i _ => ?_
    obtain ⟨C, hC⟩ := (hDcont i).bounded_above_of_compact_support
      (hφc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1))
    exact (WI2_integrable_coord hflint i).mul_bdd (hDcont i).aestronglyMeasurable
      (ae_of_all _ hC)
  have hpt : ∀ᵐ y ∂(volume.restrict W), ∀ N : ℕ,
      dot (b y (if u y < ((N : ℝ) : EReal) then G₀ y else 0))
          (fun i => fderiv ℝ φ y (Pi.single i 1)) =
        (if (u y).toReal < (N : ℝ) then (1 : ℝ) else 0) *
          dot (b y (G₀ y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) := by
    filter_upwards [hWae] with y hy N
    have hyc : u y = ((u y).toReal : EReal) := (EReal.coe_toReal hy.2.1 hy.1).symm
    by_cases h : (u y).toReal < (N : ℝ)
    · have h' : u y < ((N : ℝ) : EReal) := by
        rw [hyc]
        exact_mod_cast h
      rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h),
        one_mul]
    · have h' : ¬ u y < ((N : ℝ) : EReal) := by
        rw [hyc]
        exact_mod_cast h
      rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h),
        zero_mul,
        hy.2.2]
      simp [dot]
  refine tendsto_integral_of_dominated_convergence
    (fun y => ‖dot (b y (G₀ y)) (fun i => fderiv ℝ φ y (Pi.single i 1))‖) ?_ hFint.norm ?_ ?_
  · intro N
    have hg : AEStronglyMeasurable (fun y => if (u y).toReal < (N : ℝ) then (1 : ℝ) else 0)
        (volume.restrict W) :=
      ((Measurable.ite measurableSet_Iio measurable_const measurable_const).comp_aemeasurable
        hum.aemeasurable).aestronglyMeasurable
    exact (hg.mul hFint.1).congr (hpt.mono fun y hy => (hy N).symm)
  · intro N
    filter_upwards [hpt] with y hy
    rw [hy N]
    split_ifs <;> simp
  · filter_upwards [hpt, hWae] with y hy hy'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (⌊(u y).toReal⌋₊ + 1)] with N hN
    have hlt : (u y).toReal < (N : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hN)
    rw [hy N]
    simp [hlt]

/-- **Reduction of the annular estimate to a fixed cap height.** The ball mass `μ(B(x, r))` is
the supremum of `μ(K)` over compact `K ⊆ B(x, r)` (regularity of `μ`); for a smooth cutoff
`0 ≤ φ ≤ 1` equal to `1` on `K` with compact support in `B(x, r)`,
`μ(K) ≤ ∫ φ dμ = ∫_U b(·, G) · Dφ` (the Riesz identity), and `∫_U b(·, 1_{u<k} G) · Dφ` tends
to it as `k → ∞` by dominated convergence (`b(·, 0) = 0`, `u` finite a.e.); the cap estimate
bounds each of these, and for `k ≥ m(r)` its right side no longer depends on `k`. The gradient
of the caps and the gradient in the Riesz identity agree a.e. -/
theorem WI2_annular_of_cap {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν)
    (hcap : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ 2 * r} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ u : (Fin n → ℝ) → EReal, Positive.IsSuperharmonic U p b u →
        (∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), 0 ≤ u y) →
      ∀ (k : ℝ) (Gk : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc U p (by linarith) (fun y => (min (u y) (k : EReal)).toReal) Gk →
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (euclidBall x r : Set (Fin n → ℝ)) → (∀ y, 0 ≤ φ y) → (∀ y, φ y ≤ 1) →
        ∫ y in (U : Set (Fin n → ℝ)), dot (b y (Gk y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤
          C₁ ^ (p - 1) * r ^ ((n : ℝ) - p) *
            ((min (essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
                (k : EReal)).toReal -
              (min (essInf u (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))))
                (k : EReal)).toReal) ^ (p - 1)) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ 2 * r} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure U), Positive.IsSuperharmonic U p b u →
        Positive.IsRieszMeasure U b u μ →
        (∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), 0 ≤ u y) →
        (((μ.map Subtype.val {y | len (y - x) < r} / ENNReal.ofReal r ^ ((n : ℝ) - p)) ^
            (1 / (p - 1)) : ENNReal) : EReal) ≤
          (C₁ : EReal) * (essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) -
            essInf u (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ)))) := by
  obtain ⟨C₁, hC₁, hC⟩ := hcap
  refine ⟨C₁, hC₁, ?_⟩
  intro U b hb hm x r hr hsub u μ hu hμ hnn
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hball_mono : ∀ s s' : ℝ, s ≤ s' →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ (euclidBall x s' : Set (Fin n → ℝ)) :=
    fun s s' h y hy => lt_of_lt_of_le hy h
  have hBU : ∀ s : ℝ, s ≤ 2 * r →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ (U : Set (Fin n → ℝ)) :=
    fun s hs y hy => hsub (le_of_lt (lt_of_lt_of_le hy hs))
  -- the two essential infima are finite
  set m1 := essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) with hm1
  set m2 := essInf u (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))) with hm2
  have hm21 : m2 ≤ m1 := essInf_antitone_measure (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono_set _ (hball_mono r (2 * r) (by linarith))))
  have hm20 : 0 ≤ m2 := by
    refine le_essInf_of_ae_le 0 ?_
    filter_upwards [ae_restrict_mem (euclidBall x (2 * r)).isOpen.measurableSet] with y hy
    exact hnn y hy
  have hm1top : m1 ≠ ⊤ := WI2_essInf_ne_top hμ.1 hr (hBU r (by linarith))
  have hm1bot : m1 ≠ ⊥ :=
    ne_bot_of_le_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot hm20) hm21
  have hm2top : m2 ≠ ⊤ := ne_top_of_le_ne_top hm1top hm21
  have hm2bot : m2 ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hm20
  obtain ⟨M1, hm1M⟩ : ∃ M1 : ℝ, m1 = (M1 : EReal) :=
    ⟨m1.toReal, (EReal.coe_toReal hm1top hm1bot).symm⟩
  obtain ⟨M2, hm2M⟩ : ∃ M2 : ℝ, m2 = (M2 : EReal) :=
    ⟨m2.toReal, (EReal.coe_toReal hm2top hm2bot).symm⟩
  have hM21 : M2 ≤ M1 := by
    have h := hm21
    rw [hm1M, hm2M] at h
    exact_mod_cast h
  have hM20 : 0 ≤ M2 := by
    have h := hm20
    rw [hm2M] at h
    exact_mod_cast h
  -- the key bound: the ball mass is at most `C₁^{p-1} r^{n-p} (M1 - M2)^{p-1}`
  have hkey : μ.map Subtype.val {y | len (y - x) < r} ≤
      ENNReal.ofReal (C₁ ^ (p - 1) * r ^ ((n : ℝ) - p) * (M1 - M2) ^ (p - 1)) := by
    have hBmeas : MeasurableSet {y : Fin n → ℝ | len (y - x) < r} :=
      (euclidBall x r).isOpen.measurableSet
    rw [Measure.map_apply measurable_subtype_coe hBmeas]
    have hO : IsOpen (Subtype.val ⁻¹' {y : Fin n → ℝ | len (y - x) < r} : Set U) :=
      (euclidBall x r).isOpen.preimage continuous_subtype_val
    have : μ.Regular := hμ.2.1
    have : IsLocallyFiniteMeasure μ := hμ.2.2.1
    rw [hO.measure_eq_iSup_isCompact μ]
    refine iSup₂_le fun K hKO => iSup_le fun hK => ?_
    -- a smooth cutoff `φ`, equal to `1` on `K`, with compact support in `B(x, r)`
    have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hK'B : Subtype.val '' K ⊆ (euclidBall x r : Set (Fin n → ℝ)) := by
      rintro _ ⟨y, hy, rfl⟩
      exact hKO hy
    obtain ⟨L, hLc, hLcl, hKL, hLB⟩ :=
      exists_compact_closed_between hK' (euclidBall x r).isOpen hK'B
    obtain ⟨W, hWo, hLW, hWB, hWc⟩ :=
      exists_open_between_and_isCompact_closure hLc (euclidBall x r).isOpen hLB
    obtain ⟨φ, hφs, hφr, hφsupp, hφ1⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior
        hK'.isClosed hKL
    have hφ0 : ∀ y, 0 ≤ φ y := fun y => (hφr ⟨y, rfl⟩).1
    have hφle : ∀ y, φ y ≤ 1 := fun y => (hφr ⟨y, rfl⟩).2
    have htsL : tsupport φ ⊆ L := by
      rw [tsupport, hφsupp]
      exact closure_minimal interior_subset hLcl
    have hφc : HasCompactSupport φ := hLc.of_isClosed_subset (isClosed_tsupport φ) htsL
    have htsB : tsupport φ ⊆ (euclidBall x r : Set (Fin n → ℝ)) := htsL.trans hLB
    have htsU : tsupport φ ⊆ (U : Set (Fin n → ℝ)) := htsB.trans (hBU r (by linarith))
    have htsW : tsupport φ ⊆ W := htsL.trans hLW
    have hWclU : closure W ⊆ (U : Set (Fin n → ℝ)) := hWB.trans (hBU r (by linarith))
    have hWU : W ⊆ (U : Set (Fin n → ℝ)) := subset_closure.trans hWclU
    -- `μ(K) ≤ ∫ φ dμ`
    obtain ⟨G₀, hG₀s, hG₀flux, hG₀id⟩ := hμ.2.2.2
    have hid := hG₀id φ hφs hφc htsU
    have himg : Subtype.val '' (Subtype.val ⁻¹' tsupport φ : Set U) = tsupport φ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨⟨y, htsU hy⟩, hy, rfl⟩
    have hφUc : HasCompactSupport (fun y : U => φ y) := by
      refine HasCompactSupport.intro (K := Subtype.val ⁻¹' tsupport φ) ?_ ?_
      · rw [Subtype.isCompact_iff, himg]
        exact hφc
      · intro y hy
        exact image_eq_zero_of_notMem_tsupport hy
    have hφUcont : Continuous (fun y : U => φ y) := hφs.continuous.comp continuous_subtype_val
    have hφUint : Integrable (fun y : U => φ y) μ :=
      hφUcont.integrable_of_hasCompactSupport hφUc
    have hKle : μ K ≤ ENNReal.ofReal (∫ y : U, φ y ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hφUint (ae_of_all _ fun y => hφ0 y)]
      calc μ K = ∫⁻ _ in K, 1 ∂μ := (setLIntegral_one K).symm
        _ ≤ ∫⁻ y in K, ENNReal.ofReal (φ y) ∂μ := by
            refine setLIntegral_mono hφUcont.measurable.ennreal_ofReal fun y hy => ?_
            rw [(hφ1 y).1 ⟨y, hy, rfl⟩, ENNReal.ofReal_one]
        _ ≤ ∫⁻ y, ENNReal.ofReal (φ y) ∂μ := setLIntegral_le_lintegral _ _
    refine hKle.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hid]
    -- the common gradient of the caps agrees with `G₀` a.e. on `U`
    obtain ⟨G, hGs, hGcap, -, -⟩ := Positive.exists_weakGradient_upperCaps ⟨hp, hpn⟩
      ⟨hν, le_max_right Λ ν⟩ (WI2_structureOn_max hb) hm hu
    have hG1 := hGs 1 le_rfl (WI2_one_lt_exponent hp hpn)
    have hGG₀ : G =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] G₀ :=
      WI2_ae_eq_of_hasWeakGradient hG1.2.2 hG₀s.2.2 hG1.2.1 hG₀s.2.1
    -- the cap estimate at the integer heights `N`
    have hbound : ∀ N : ℕ, ∫ y in (U : Set (Fin n → ℝ)),
        dot (b y (if u y < ((N : ℝ) : EReal) then G₀ y else 0))
          (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤
        C₁ ^ (p - 1) * r ^ ((n : ℝ) - p) *
          ((min m1 ((N : ℝ) : EReal)).toReal - (min m2 ((N : ℝ) : EReal)).toReal) ^ (p - 1) := by
      intro N
      have h := hC U b hb hm x r hr hsub u hu hnn (N : ℝ) _ (hGcap (N : ℝ)) φ hφs hφc htsB
        hφ0 hφle
      refine (integral_congr_ae ?_).trans_le h
      filter_upwards [hGG₀] with y hy
      rw [hy]
    have hev : ∀ᶠ N : ℕ in atTop, ∫ y in (U : Set (Fin n → ℝ)),
        dot (b y (if u y < ((N : ℝ) : EReal) then G₀ y else 0))
          (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤
        C₁ ^ (p - 1) * r ^ ((n : ℝ) - p) * (M1 - M2) ^ (p - 1) := by
      filter_upwards [eventually_ge_atTop ⌈M1⌉₊] with N hN
      have hN' : M1 ≤ (N : ℝ) := (Nat.le_ceil M1).trans (by exact_mod_cast hN)
      have e1 : min m1 ((N : ℝ) : EReal) = m1 :=
        min_eq_left (by rw [hm1M]; exact_mod_cast hN')
      have e2 : min m2 ((N : ℝ) : EReal) = m2 :=
        min_eq_left (by rw [hm2M]; exact_mod_cast hM21.trans hN')
      have h := hbound N
      rwa [e1, e2, hm1M, hm2M, EReal.toReal_coe, EReal.toReal_coe] at h
    refine le_of_tendsto ?_ hev
    let W' : TopologicalSpace.Opens (Fin n → ℝ) := ⟨W, hWo⟩
    have hflW := hG₀flux W' hWc hWclU
    rw [ENNReal.ofReal_one] at hflW
    have hflint : Integrable (fun y => b y (G₀ y)) (volume.restrict W) :=
      memLp_one_iff_integrable.1 hflW
    have hum : AEStronglyMeasurable (fun y => (u y).toReal) (volume.restrict W) :=
      (hG₀s.1 W' hWc hWclU).aestronglyMeasurable
    have hWae : ∀ᵐ y ∂(volume.restrict W), u y ≠ ⊥ ∧ u y ≠ ⊤ ∧ b y 0 = 0 := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hWU hμ.1
      have h2 := ae_restrict_of_ae_restrict_of_subset hWU (PLaplace.flux_at_zero hb)
      filter_upwards [h1, h2] with y hy1 hy2
      exact ⟨hy1.1, hy1.2, hy2⟩
    exact WI2_truncated_flux_limit hWU hφs hφc htsW hflint hum hWae
  -- conclusion
  have hc0 : 0 ≤ C₁ ^ (p - 1) * (M1 - M2) ^ (p - 1) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have hsplit : ENNReal.ofReal (C₁ ^ (p - 1) * r ^ ((n : ℝ) - p) * (M1 - M2) ^ (p - 1)) =
      ENNReal.ofReal (C₁ ^ (p - 1) * (M1 - M2) ^ (p - 1)) *
        ENNReal.ofReal r ^ ((n : ℝ) - p) := by
    rw [ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul hc0]
    congr 1
    ring
  have hdiv : μ.map Subtype.val {y | len (y - x) < r} / ENNReal.ofReal r ^ ((n : ℝ) - p) ≤
      ENNReal.ofReal (C₁ ^ (p - 1) * (M1 - M2) ^ (p - 1)) :=
    ENNReal.div_le_of_le_mul (hsplit ▸ hkey)
  have hq : 0 ≤ 1 / (p - 1) := by positivity
  have hpow : (μ.map Subtype.val {y | len (y - x) < r} / ENNReal.ofReal r ^ ((n : ℝ) - p)) ^
      (1 / (p - 1)) ≤ ENNReal.ofReal (C₁ * (M1 - M2)) := by
    refine (ENNReal.rpow_le_rpow hdiv hq).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hc0 hq,
      Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _),
      one_div, Real.rpow_rpow_inv (by linarith) hp1.ne',
      Real.rpow_rpow_inv (by linarith) hp1.ne']
  have hy0 : 0 ≤ C₁ * (M1 - M2) := mul_nonneg (by linarith) (by linarith)
  calc (((μ.map Subtype.val {y | len (y - x) < r} / ENNReal.ofReal r ^ ((n : ℝ) - p)) ^
          (1 / (p - 1)) : ENNReal) : EReal)
      ≤ ((ENNReal.ofReal (C₁ * (M1 - M2)) : ENNReal) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 hpow
    _ = (C₁ : EReal) * (m1 - m2) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hy0, hm1M, hm2M, ← EReal.coe_sub,
          ← EReal.coe_mul]

/-- **The annular estimate.** For `2 < p < n` and `ν, Λ > 0` there is
`C₁ = C₁(n, p, ν, Λ) ≥ 1` such that for every open `U`, structural strictly
monotone field `b` on `U`, closed ball `Bc(x, 2r) ⊆ U`, `r > 0`, and superharmonic `u` on `U` with
Riesz measure `μ`, nonnegative on `B(x, 2r)`:
`(μ(B(x, r)) / r^{n-p})^{1/(p-1)} ≤ C₁ (m(r) - m(2r))` in `EReal`, where `m(s)` is the essential
infimum of `u` on `B(x, s)`. It follows from the estimate at a fixed cap height. -/
theorem WI2_annular_estimate {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ 2 * r} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure U), Positive.IsSuperharmonic U p b u →
        Positive.IsRieszMeasure U b u μ →
        (∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), 0 ≤ u y) →
        (((μ.map Subtype.val {y | len (y - x) < r} / ENNReal.ofReal r ^ ((n : ℝ) - p)) ^
            (1 / (p - 1)) : ENNReal) : EReal) ≤
          (C₁ : EReal) * (essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) -
            essInf u (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ)))) :=
  WI2_annular_of_cap p hp hpn ν Λ hν (WI2_cap_annular_estimate p hp hpn ν Λ hν hΛ)

end PLaplace

end
