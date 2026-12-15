/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FiniteSortYBridge
public import LeanPool.C149.C149ClippedInputCost
public import LeanPool.C149.C149.DRE32TracialTools
public import LeanPool.C149.C149PhysicalInputJoin

/-! The actual additive-floor logarithmic generator is asymptotically the
accepted capped CFC generator.  This identifies the raw physical rate-layer
limit with the source's admissible capped generator. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.RawRateAdmissibility
open C149.ClippedReference C149.ClippedInputCost
open C149.DRE44.PhysicalRateFrame
open C149.DRE44.PhysicalCrossedExtraction
open C003B.QuantumEntropy C149.DRE32TracialFunctional
open C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.PhysicalWitness

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The additive floor can make a finite-time rate slightly negative, but
the negative allowance is `log 2 / T`, not a fixed `log 2`. -/
theorem additive_floor_eigen_rate_lower_time
    {A : Matrix H H ℂ} (hA : A.PosSemidef) (hA1 : A ≤ 1)
    {b T : ℝ} (hb : 0 ≤ b) (hT : 1 ≤ T) (i : H) :
    -Real.log 2 / T ≤
      -Real.log ((additive_floor_posDef hA b T).isHermitian.eigenvalues i) / T := by
  let δ : ℝ := Real.exp (-b*T)
  let B : Matrix H H ℂ := additiveFloor A b T
  let hB : B.PosDef := additive_floor_posDef hA b T
  have hTp : 0 < T := by linarith
  have hδle : δ ≤ 1 := by
    change Real.exp (-b*T) ≤ 1
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hb hTp.le]
  have hB_hi : B ≤ (2:ℝ) • (1 : Matrix H H ℂ) := by
    have hs : δ • (1 : Matrix H H ℂ) ≤ (1:ℝ) • (1 : Matrix H H ℂ) :=
      smul_le_smul_of_nonneg_right hδle Matrix.PosSemidef.one.nonneg
    calc
      B = A + δ • (1 : Matrix H H ℂ) := rfl
      _ ≤ 1 + (1:ℝ) • (1 : Matrix H H ℂ) := add_le_add hA1 hs
      _ = (2:ℝ) • (1 : Matrix H H ℂ) := by module
  have heighi : hB.isHermitian.eigenvalues i ≤ 2 := by
    have hm := (le_algebraMap_iff_spectrum_le (a := B)
      hB.isHermitian.isSelfAdjoint).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hB_hi)
    exact hm _ (hB.isHermitian.eigenvalues_mem_spectrum_real i)
  have hloghi : Real.log (hB.isHermitian.eigenvalues i) ≤ Real.log 2 :=
    Real.log_le_log (hB.eigenvalues_pos i) heighi
  exact (div_le_div_iff_of_pos_right hTp).2 (by linarith)

/-- Every convergent physical raw eigenvalue exponent has a nonnegative
limit.  This applies to arbitrary moving PSD blocks and changing spectral
bases, with no simplicity assumption. -/
theorem additive_floor_eigen_rate_limit_nonneg
    (A : ℕ → Matrix H H ℂ) (hA : ∀ k, (A k).PosSemidef)
    (hA1 : ∀ k, A k ≤ 1) (b : ℝ) (hb : 0 ≤ b)
    (time : ℕ → ℝ) (htime1 : ∀ k, 1 ≤ time k)
    (htime : Tendsto time atTop atTop) (i : H) (r : ℝ)
    (hr : Tendsto (fun k =>
      -Real.log ((additive_floor_posDef (hA k) b (time k)).isHermitian.eigenvalues i) /
        time k) atTop (𝓝 r)) :
    0 ≤ r := by
  have hleft : Tendsto (fun k => -Real.log 2 / time k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).comp htime).const_mul
        (-Real.log 2)
  apply le_of_tendsto_of_tendsto hleft hr
  filter_upwards [] with k
  exact additive_floor_eigen_rate_lower_time (hA k) (hA1 k) hb (htime1 k) i

theorem additive_floor_eigen_rate_limit_bounds
    (A : ℕ → Matrix H H ℂ) (hA : ∀ k, (A k).PosSemidef)
    (hA1 : ∀ k, A k ≤ 1) (b : ℝ) (hb : 0 ≤ b)
    (time : ℕ → ℝ) (htime1 : ∀ k, 1 ≤ time k)
    (htime : Tendsto time atTop atTop) (i : H) (r : ℝ)
    (hr : Tendsto (fun k =>
      -Real.log ((additive_floor_posDef (hA k) b (time k)).isHermitian.eigenvalues i) /
        time k) atTop (𝓝 r)) :
    0 ≤ r ∧ r ≤ b := by
  refine ⟨additive_floor_eigen_rate_limit_nonneg A hA hA1 b hb time htime1 htime i r hr, ?_⟩
  apply le_of_tendsto_of_tendsto hr tendsto_const_nhds
  filter_upwards [] with k
  exact (additive_floor_eigen_rate_bounds (hA k) (hA1 k) hb (htime1 k) i).2

/-- Each coordinate of a convergent raw crossed-floor rate vector has its
actual label cap and nonnegative limit, including tied or formerly singular
physical spectra. -/
theorem physical_crossed_raw_limit_bounds
    (A₀ A₁ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ) (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime1 : ∀ k, 1 ≤ time k)
    (φ : ℕ → ℕ) (htimeφ : Tendsto (time ∘ φ) atTop atTop)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (r : H ⊕ H → ℝ)
    (hr : Tendsto (fun k => crossedRawRates
      (A₀ (φ k)) (A₁ (φ k)) (hA₀ (φ k)) (hA₁ (φ k))
      α β (time (φ k))) atTop (𝓝 r)) :
    ∀ i, 0 ≤ r i ∧ r i ≤ Sum.elim (fun _ : H => β) (fun _ : H => α) i := by
  have hA₀1 (k : ℕ) : A₀ (φ k) ≤ 1 := by
    calc
      A₀ (φ k) ≤ A₀ (φ k) + A₁ (φ k) := le_add_of_nonneg_right (hA₁ (φ k)).nonneg
      _ = τ := hsum (φ k)
      _ ≤ 1 := hτ1
  have hA₁1 (k : ℕ) : A₁ (φ k) ≤ 1 := by
    calc
      A₁ (φ k) ≤ A₀ (φ k) + A₁ (φ k) := le_add_of_nonneg_left (hA₀ (φ k)).nonneg
      _ = τ := hsum (φ k)
      _ ≤ 1 := hτ1
  intro i
  cases i with
  | inl j =>
      have hcoord := ((continuous_apply (Sum.inl j)).tendsto r).comp hr
      have hrate : Tendsto (fun k =>
          -Real.log ((additive_floor_posDef (hA₀ (φ k)) β (time (φ k))).isHermitian.eigenvalues j) /
            time (φ k)) atTop (𝓝 (r (Sum.inl j))) := by
        simpa [crossedRawRates, Function.comp_def] using hcoord
      exact additive_floor_eigen_rate_limit_bounds (A₀ ∘ φ)
        (fun k => hA₀ (φ k)) hA₀1 β hβ (time ∘ φ)
        (fun k => htime1 (φ k)) htimeφ j (r (Sum.inl j)) hrate
  | inr j =>
      have hcoord := ((continuous_apply (Sum.inr j)).tendsto r).comp hr
      have hrate : Tendsto (fun k =>
          -Real.log ((additive_floor_posDef (hA₁ (φ k)) α (time (φ k))).isHermitian.eigenvalues j) /
            time (φ k)) atTop (𝓝 (r (Sum.inr j))) := by
        simpa [crossedRawRates, Function.comp_def] using hcoord
      exact additive_floor_eigen_rate_limit_bounds (A₁ ∘ φ)
        (fun k => hA₁ (φ k)) hA₁1 α hα (time ∘ φ)
        (fun k => htime1 (φ k)) htimeφ j (r (Sum.inr j)) hrate

/-- Scale the matrix logarithm of the additively floored state by `-T⁻¹`. -/
def rawGenerator (A : Matrix H H ℂ) (b T : ℝ) : Matrix H H ℂ :=
  (-T⁻¹) • CFC.log (additiveFloor A b T)

/-- The physical raw logarithmic generator is the matrix of the exact raw
additive-floor eigenvalue rates in its own paired eigenframe. -/
theorem rawGenerator_eq_spectral_rates
    {A : Matrix H H ℂ} (hA : A.PosSemidef) (b T : ℝ) :
    rawGenerator A b T =
      spectralState (additive_floor_posDef hA b T).isHermitian.eigenvectorUnitary
        (fun i => -Real.log ((additive_floor_posDef hA b T).isHermitian.eigenvalues i) / T) := by
  let B : Matrix H H ℂ := additiveFloor A b T
  let hB : B.PosDef := additive_floor_posDef hA b T
  have hspec : B = spectralState hB.isHermitian.eigenvectorUnitary
      hB.isHermitian.eigenvalues := by
    simpa [spectralState, realDiagonal, Function.comp_def, star_eq_conjTranspose,
      Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
  rw [rawGenerator]
  change (-T⁻¹) • CFC.log B = _
  rw [hspec]
  change (-T⁻¹) • matrixLog
    (spectralState hB.isHermitian.eigenvectorUnitary hB.isHermitian.eigenvalues) = _
  rw [matrixLog_spectralState, spectralState_real_smul]
  congr 1
  funext i
  simp only [Function.comp_apply]
  ring

/-- The raw additive-floor logarithm differs from the capped one by at most
`log 2 / T` in operator norm, even for singular or tied physical blocks. -/
theorem rawGenerator_sub_clipped_norm_le {A : Matrix H H ℂ}
    (hA : A.PosSemidef) {b T : ℝ} (hT : 0 < T) :
    ‖rawGenerator A b T - clippedGenerator A b T‖ ≤ Real.log 2 / T := by
  obtain ⟨hlo, hhi⟩ := clipped_additive_log_bounds hA b T
  let D : Matrix H H ℂ :=
    CFC.log (additiveFloor A b T) - CFC.log (clippedBlock A b T)
  have hD0 : 0 ≤ D := sub_nonneg.mpr hlo
  have hD2 : D ≤ Real.log 2 • (1 : Matrix H H ℂ) := by
    dsimp [D]
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hhi)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hDn : ‖D‖ ≤ Real.log 2 := by
    exact (CStarAlgebra.norm_le_iff_le_algebraMap D hlog2 hD0).2 (by
      simpa only [Algebra.algebraMap_eq_smul_one] using hD2)
  have hTinv : 0 ≤ T⁻¹ := (inv_pos.mpr hT).le
  rw [rawGenerator, clippedGenerator_eq_log hA.isHermitian b T]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hTinv]
  change T⁻¹ * ‖D‖ ≤ Real.log 2 / T
  calc
    T⁻¹ * ‖D‖ ≤ T⁻¹ * Real.log 2 := mul_le_mul_of_nonneg_left hDn hTinv
    _ = Real.log 2 / T := by ring

/-- Along any physical large-time sequence the raw logarithmic generator and
the capped generator have the same matrix limit. -/
theorem rawGenerator_sub_clipped_tendsto_zero
    (A : ℕ → Matrix H H ℂ) (hA : ∀ k, (A k).PosSemidef)
    (b : ℝ) (time : ℕ → ℝ) (htime : Tendsto time atTop atTop) :
    Tendsto (fun k => rawGenerator (A k) b (time k) -
      clippedGenerator (A k) b (time k)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : ∀ᶠ k in atTop, ‖rawGenerator (A k) b (time k) -
      clippedGenerator (A k) b (time k)‖ ≤ Real.log 2 / time k := by
    filter_upwards [htime.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact rawGenerator_sub_clipped_norm_le (hA k) hk
  have hc : Tendsto (fun k => Real.log 2 / time k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).comp htime).const_mul
        (Real.log 2)
  simpa only [sub_zero] using squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) hb hc

theorem rawGenerator_tendsto_of_clipped
    (A : ℕ → Matrix H H ℂ) (hA : ∀ k, (A k).PosSemidef)
    (b : ℝ) (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (G : Matrix H H ℂ)
    (hG : Tendsto (fun k => clippedGenerator (A k) b (time k)) atTop (𝓝 G)) :
    Tendsto (fun k => rawGenerator (A k) b (time k)) atTop (𝓝 G) := by
  have hz := rawGenerator_sub_clipped_tendsto_zero A hA b time htime
  simpa only [zero_add, sub_add_cancel] using hz.add hG

theorem clippedGenerator_tendsto_of_raw
    (A : ℕ → Matrix H H ℂ) (hA : ∀ k, (A k).PosSemidef)
    (b : ℝ) (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (G : Matrix H H ℂ)
    (hG : Tendsto (fun k => rawGenerator (A k) b (time k)) atTop (𝓝 G)) :
    Tendsto (fun k => clippedGenerator (A k) b (time k)) atTop (𝓝 G) := by
  have hz := rawGenerator_sub_clipped_tendsto_zero A hA b time htime
  have hh := hz.neg.add hG
  convert hh using 1
  · funext k
    module
  · simp

/-- The source's input coefficient bound is available for the *raw* crossed
generator limit under an explicit actual Umegaki input-cost limit and the
source's support premise.  These assumptions are displayed rather than
inferred from the existence of rates or a spectral frame. -/
theorem supported_raw_moving_input_limit
    (R S : ℕ → Matrix (Fin 2 × H) (Fin 2 × H) ℂ)
    (τ : Matrix H H ℂ) (time : ℕ → ℝ)
    (hτ : τ.PosDef) (hτTr : rTr τ = 1)
    (hR : ∀ k, (R k).PosSemidef) (hS : ∀ k, (S k).PosSemidef)
    (hRτ : ∀ k, helperMarginal (R k) = τ)
    (hSτ : ∀ k, helperMarginal (S k) = τ)
    (hsupp : ∀ k, C003B.SupportedRegularization.KernelSupported (R k) (S k) (hS k))
    (htimepos : ∀ k, 0 < time k) (htime : Tendsto time atTop atTop)
    (α β ξ : ℝ) (C₀ G₀ G₁ : Matrix H H ℂ)
    (hC₀ : Tendsto (fun k => physicalLabelBlock (R k) 0) atTop (𝓝 C₀))
    (hG₀ : Tendsto (fun k => rawGenerator (physicalLabelBlock (S k) 0) β (time k))
      atTop (𝓝 G₀))
    (hG₁ : Tendsto (fun k => rawGenerator (physicalLabelBlock (S k) 1) α (time k))
      atTop (𝓝 G₁))
    (hcost : Tendsto (fun k => quantumRelEntropy (R k) (S k) / time k)
      atTop (𝓝 ξ)) :
    rTr (C₀*G₀) + rTr ((τ-C₀)*G₁) ≤ ξ := by
  have hA₀ (k : ℕ) : (physicalLabelBlock (S k) 0).PosSemidef := (hS k).submatrix _
  have hA₁ (k : ℕ) : (physicalLabelBlock (S k) 1).PosSemidef := (hS k).submatrix _
  have hG₀clip := clippedGenerator_tendsto_of_raw
    (fun k => physicalLabelBlock (S k) 0) hA₀ β time htime G₀ hG₀
  have hG₁clip := clippedGenerator_tendsto_of_raw
    (fun k => physicalLabelBlock (S k) 1) hA₁ α time htime G₁ hG₁
  exact C149.PhysicalInputJoin.supported_moving_input_limit
    R S τ time hτ hτTr hR hS hRτ hSτ hsupp htimepos htime
    α β ξ C₀ G₀ G₁ hC₀ hG₀clip hG₁clip hcost

/-- From actual PSD two-label physical blocks and their crossed additive
floors, extract one large-time subsequence whose *raw* log generators have
source-admissible limits.  In particular `G₀ τ G₁ = 0` follows from the
physical block identity; it is not an admissibility premise. -/
theorem physical_raw_pair_admissible_subsequence
    (A₀ A₁ C₀ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ) (time : ℕ → ℝ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (hC₀ : ∀ k, (C₀ k).PosSemidef ∧ C₀ k ≤ τ)
    (hτ1 : τ ≤ 1)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (htime : Tendsto time atTop atTop) (htimepos : ∀ k, 0 < time k) :
    ∃ (φ : ℕ → ℕ) (A₀lim A₁lim C₀lim G₀lim G₁lim : Matrix H H ℂ),
      StrictMono φ ∧
      Tendsto (A₀ ∘ φ) atTop (𝓝 A₀lim) ∧
      Tendsto (A₁ ∘ φ) atTop (𝓝 A₁lim) ∧
      Tendsto (C₀ ∘ φ) atTop (𝓝 C₀lim) ∧
      Tendsto (fun k => rawGenerator (A₀ (φ k)) β (time (φ k)))
        atTop (𝓝 G₀lim) ∧
      Tendsto (fun k => rawGenerator (A₁ (φ k)) α (time (φ k)))
        atTop (𝓝 G₁lim) ∧
      A₀lim + A₁lim = τ ∧
      0 ≤ A₀lim ∧ 0 ≤ A₁lim ∧
      0 ≤ C₀lim ∧ C₀lim ≤ τ ∧
      0 ≤ G₀lim ∧ G₀lim ≤ β • (1 : Matrix H H ℂ) ∧
      0 ≤ G₁lim ∧ G₁lim ≤ α • (1 : Matrix H H ℂ) ∧
      G₀lim * τ * G₁lim = 0 := by
  obtain ⟨φ, A₀lim, A₁lim, C₀lim, G₀lim, G₁lim,
    hφ, hA₀lim, hA₁lim, hC₀lim, hG₀clip, hG₁clip,
    hsumlim, hA₀nonneg, hA₁nonneg, hC₀nonneg, hC₀bound,
    hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap, hcompat⟩ :=
    C149.CompactExtraction.physical_moving_pair_subsequence
      A₀ A₁ C₀ τ time hA₀ hA₁ hsum hC₀ hτ1 hα hβ htime htimepos
  have htφ : Tendsto (time ∘ φ) atTop atTop := htime.comp hφ.tendsto_atTop
  have hG₀raw := rawGenerator_tendsto_of_clipped (A₀ ∘ φ)
    (fun k => hA₀ (φ k)) β (time ∘ φ) htφ G₀lim hG₀clip
  have hG₁raw := rawGenerator_tendsto_of_clipped (A₁ ∘ φ)
    (fun k => hA₁ (φ k)) α (time ∘ φ) htφ G₁lim hG₁clip
  exact ⟨φ, A₀lim, A₁lim, C₀lim, G₀lim, G₁lim,
    hφ, hA₀lim, hA₁lim, hC₀lim, hG₀raw, hG₁raw,
    hsumlim, hA₀nonneg, hA₁nonneg, hC₀nonneg, hC₀bound,
    hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap, hcompat⟩

/-- One physical subsequence simultaneously carries the native two-label
raw spectral rates, a full sorted eigenframe, and a pair of source-admissible
raw matrix generators.  The source support compatibility is a conclusion,
not a premise, and distinct or strictly positive spectra are unnecessary. -/
theorem physical_crossed_raw_admissible_subsequence
    [Nonempty H]
    (A₀ A₁ C₀ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (hC₀ : ∀ k, (C₀ k).PosSemidef ∧ C₀ k ≤ τ)
    (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : IsUnit (C149.DRE41.NoisyOutputOrder.frame (H := H) V)) :
    let raw k := crossedRawRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let sortedFrame k := crossedSortedFrame (A₀ k) (A₁ k)
      (hA₀ k) (hA₁ k) α β (time k)
    let e₀ := C149.DRE41.SortedOutputLog.fullCoordinateEquiv (H := H)
    let e k := C149.DRE41.SortedOutputLog.sortedIndexEquiv e₀ (raw k)
    ∃ (φ : ℕ → ℕ)
      (eInf : (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1))
      (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ)
      (EInf : Matrix.unitaryGroup
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)
      (C₀lim G₀ G₁ : Matrix H H ℂ),
      StrictMono φ ∧ (∀ k, e (φ k) = eInf) ∧
      Tendsto (time ∘ φ) atTop atTop ∧
      Tendsto (raw ∘ φ) atTop (𝓝 (rhoInf ∘ eInf)) ∧
      Tendsto (fun k => (sortedFrame (φ k) : Matrix
        (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)) atTop
        (𝓝 (EInf : Matrix _ _ ℂ)) ∧
      Tendsto (C₀ ∘ φ) atTop (𝓝 C₀lim) ∧
      Tendsto (fun k => rawGenerator (A₀ (φ k)) β (time (φ k))) atTop (𝓝 G₀) ∧
      Tendsto (fun k => rawGenerator (A₁ (φ k)) α (time (φ k))) atTop (𝓝 G₁) ∧
      (∀ i : H ⊕ H, 0 ≤ rhoInf (eInf i) ∧
        rhoInf (eInf i) ≤ Sum.elim (fun _ : H => β) (fun _ : H => α) i) ∧
      0 ≤ G₀ ∧ G₀ ≤ β • (1 : Matrix H H ℂ) ∧
      0 ≤ G₁ ∧ G₁ ≤ α • (1 : Matrix H H ℂ) ∧
      G₀ * τ * G₁ = 0 := by
  dsimp only
  let raw k := crossedRawRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let sortedFrame k := crossedSortedFrame (A₀ k) (A₁ k)
    (hA₀ k) (hA₁ k) α β (time k)
  let e₀ := C149.DRE41.SortedOutputLog.fullCoordinateEquiv (H := H)
  let e k := C149.DRE41.SortedOutputLog.sortedIndexEquiv e₀ (raw k)
  let rho k := crossedSortedRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  have hβ : 0 ≤ β := hα.trans hαβ
  obtain ⟨φ₀, eInf, rhoInf, EInf, hφ₀, he, ht₀, hrho, hE, _⟩ :=
    C149.DRE44.FiniteSortYBridge.physical_crossed_constant_sort_subsequence
      A₀ A₁ τ hA₀ hA₁ hsum hτ1 time htime htime1 α β hα hαβ V hV
  have hdef (k : ℕ) : rho k = raw k ∘ (e k).symm := rfl
  have hraw₀ : Tendsto (raw ∘ φ₀) atTop (𝓝 (rhoInf ∘ eInf)) :=
    C149.DRE44.FiniteSortYBridge.unsorted_rates_tendsto_of_constant_sort
      e raw rho hdef φ₀ eInf rhoInf he hrho
  obtain ⟨ψ, _, _, C₀lim, G₀, G₁, hψ, _, _, hC₀lim, hG₀, hG₁,
    _, _, _, _, _, hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap, hcompat⟩ :=
    physical_raw_pair_admissible_subsequence
      (A₀ ∘ φ₀) (A₁ ∘ φ₀) (C₀ ∘ φ₀) τ (time ∘ φ₀)
      (fun k => hA₀ (φ₀ k)) (fun k => hA₁ (φ₀ k))
      (fun k => hsum (φ₀ k)) (fun k => hC₀ (φ₀ k)) hτ1
      hα hβ ht₀ (fun k => by
        simpa only [Function.comp_apply] using
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (htime1 (φ₀ k))))
  let φ := φ₀ ∘ ψ
  have hφ : StrictMono φ := hφ₀.comp hψ
  have ht : Tendsto (time ∘ φ) atTop atTop := ht₀.comp hψ.tendsto_atTop
  have hraw : Tendsto (raw ∘ φ) atTop (𝓝 (rhoInf ∘ eInf)) :=
    hraw₀.comp hψ.tendsto_atTop
  have hrate_bounds := physical_crossed_raw_limit_bounds A₀ A₁ τ
    hA₀ hA₁ hsum hτ1 time htime1 φ ht α β hα hβ (rhoInf ∘ eInf) hraw
  refine ⟨φ, eInf, rhoInf, EInf, C₀lim, G₀, G₁, hφ, ?_, ht,
    hraw, ?_, hC₀lim, ?_, ?_, hrate_bounds, hG₀nonneg, hG₀cap,
    hG₁nonneg, hG₁cap, hcompat⟩
  · intro k
    exact he (ψ k)
  · exact hE.comp hψ.tendsto_atTop
  · exact hG₀
  · exact hG₁

end C149.DRE44.RawRateAdmissibility
