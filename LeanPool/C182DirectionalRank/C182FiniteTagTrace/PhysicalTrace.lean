/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagHS.Exhaustion
public import LeanPool.C182DirectionalRank.C182Infinite.DiagonalTrace
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency

/-! Printed C182 §3, Eq. (6), trace component: one actual common
tagged void witness gives exactly the real trace of ψ(B), where
B is the original CFC-whitened exterior Gram. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set ContinuousLinearMap
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace Matrix Topology
namespace C182FiniteTag
open C182TriadOp C182Ratio C182Infinite
open C182Joint (Config)
variable {d m k : ℕ} {J : Type*}

/-- The trace in Eq. (6) exists as an absolutely convergent diagonal
series of the genuine CFC operator ψ(B), and equals the measured excess
on one actual Slater spatial law, simultaneously for all input Hilbert
bases of the chosen index type. No trace or determinant premise. -/
theorem actual_common_masked_logDefect_trace
    (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) (e : HilbertBasis J ℂ (H2 (probeMeasure S Ω))) :
    let B := actualNormalizedB u unit S Ω A bound hA R
    let D := logDefect B
    ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
      (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
        commonMaskedHole P U = ∑' n, (-1:ℝ)^n * modeCoefficient u U Ω A R n) ∧
      ∀ f : HilbertBasis J ℂ (H2 (probeMeasure S Ω)),
        Summable (fun j => (⟪f j,D (f j)⟫_ℂ).re) ∧
        (∑' j, (⟪f j,D (f j)⟫_ℂ).re) = commonMaskedExcess P := by
  classical
  dsimp only
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  let p := actualTagBlocks S Ω
  let B := actualNormalizedB u unit S Ω A bound hA R
  obtain ⟨I,b,_⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=H2 (spinMeasure (k:=k) A))
  let T (F : Finset I) := actualSectionAdjoint u unit S Ω A bound hA R b F
  let Kf := actualCutCovariance u unit S Ω A bound hA R b
  let L (F : Finset I) := -Real.log
    ((1-actualApertureSection u unit S Ω A bound hA R b F).det.re /
      ∏ i ∈ S, (1-actualApertureSection u unit {i} Ω A bound hA R b F).det.re)
  obtain ⟨P,hP,hH,hKfin,hKffin,_,sections,hKconv,hL⟩ :=
    actual_common_sections_hs_and_excess hd u unit S Ω A meas bound sep hA ma abound R hR b e
  let Bf (n : ℕ) := p.normalizedGram (Kf (sections n))
  let q := ‖X‖^2
  have qlt : q < 1 := by
    have hX : ‖X‖ < 1 :=
      actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma abound hR u unit
    simpa only [one_pow] using pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hKf (F : Finset I) : 0 ≤ Kf F :=
    nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint (T F))
  have Kq : ‖K‖ ≤ q := by
    change ‖X.adjoint.comp X‖ ≤ ‖X‖^2
    rw [norm_adjoint_comp_self,pow_two]
  have Tq (F : Finset I) : ‖T F‖ ≤ ‖X‖ := by
    let V := actualSectionSpace b F
    change ‖X.adjoint.comp V.subtypeL‖ ≤ ‖X‖
    refine (opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_left V.norm_subtypeL_le (norm_nonneg X)).trans_eq (mul_one _)
  have Kfq (F : Finset I) : ‖Kf F‖ ≤ q := by
    have h : ‖Kf F‖ = ‖T F‖ * ‖T F‖ := by
      change ‖(T F).comp (T F).adjoint‖ = _
      calc
        _ = ‖(T F).adjoint.adjoint.comp (T F).adjoint‖ := by rw [adjoint_adjoint]
        _ = _ := by rw [norm_adjoint_comp_self,LinearIsometryEquiv.norm_map]
    rw [h]
    change ‖T F‖ * ‖T F‖ ≤ ‖X‖^2
    rw [pow_two]
    exact mul_le_mul (Tq F) (Tq F) (norm_nonneg (T F)) (norm_nonneg X)
  have Klt : ‖K‖ < 1 := Kq.trans_lt qlt
  have Kflt (F : Finset I) : ‖Kf F‖ < 1 := (Kfq F).trans_lt qlt
  have HB : IsSelfAdjoint B := (p.normalizedGram_strict K hK Klt).isSelfAdjoint
  have HBf (n : ℕ) : IsSelfAdjoint (Bf n) :=
    (p.normalizedGram_strict _ (hKf (sections n)) (Kflt (sections n))).isSelfAdjoint
  have Bs : spectrum ℝ B ⊆ Set.Icc (1-q) (1-q)⁻¹ :=
    normalized_spectrum_interval p K hK Kq qlt
  have Bfs (n : ℕ) : spectrum ℝ (Bf n) ⊆ Set.Icc (1-q) (1-q)⁻¹ :=
    normalized_spectrum_interval p _ (hKf (sections n)) (Kfq (sections n)) qlt
  have Bhs : hsEnergy e (B-1) ≠ ⊤ :=
    normalized_minus_one_hs_finite e p K hK Klt hKfin
  have Bfhs (n : ℕ) : hsEnergy e (Bf n-1) ≠ ⊤ :=
    normalized_minus_one_hs_finite e p _ (hKf (sections n)) (Kflt (sections n))
      (hKffin (sections n))
  have hz : HSConverges e (fun n => Bf n-1) (B-1) :=
    normalized_minus_one_hs_tendsto e p hKconv hKfin qlt
      (fun n => hKf (sections n)) hK (fun n => Kfq (sections n)) Kq
  have hb : Tendsto Bf atTop (𝓝 B) := by
    simpa only [sub_add_cancel] using (hz.opNorm e).add
      (tendsto_const_nhds (x := (1 : End (H2 (probeMeasure S Ω)))))
  let w (x : ℝ) := Real.sqrt (logReg x)
  have hw : ContinuousOn w (Set.Icc (1-q) (1-q)⁻¹) := fun x hx =>
    (Real.continuous_sqrt.continuousAt.comp
      (logReg_continuousAt ((sub_pos.mpr qlt).trans_le hx.1))).continuousWithinAt
  have hc := hb.cfc isCompact_Icc w (Eventually.of_forall Bfs)
    (Eventually.of_forall HBf) Bs HB hw
  have hWeight : HSConverges e (fun n => logWeight (Bf n)) (logWeight B) :=
    hz.mul_left e hc Bhs
  have hTrace : Tendsto (fun n => regularizedTrace e (Bf n)) atTop
      (𝓝 (regularizedTrace e B)) :=
    hWeight.toReal_energy e (fun n => logWeight_finite e _ (Bfhs n)) (logWeight_finite e _ Bhs)
  have atSection (n : ℕ) : regularizedTrace e (Bf n) = L (sections n) := by
    let F := sections n
    have hn : ‖(T F).comp (T F).adjoint‖ < 1 := Kflt F
    have t := (regularizedTrace_eq_supportTrace e p (T F) hn).trans
      (support_trace_log_factor p (T F) hn)
    have h := actual_section_covariance_joint_and_blocks u unit S Ω A meas bound hA R b F
    dsimp only at t h
    rw [h.2.1,h.2.2] at t
    exact t
  rw [funext atSection] at hTrace
  have same : commonMaskedExcess P = regularizedTrace e B :=
    tendsto_nhds_unique hL hTrace
  have Bpos : ∀ x ∈ spectrum ℝ B, 0 < x := fun x hx =>
    (sub_pos.mpr qlt).trans_le (Bs hx).1
  refine ⟨P,hP,hH,fun f => ?_⟩
  have hfe : hsEnergy e (B-1) = hsEnergy f (B-1) :=
    hsEnergy_basis_independent e f (B-1)
  have Bhsf : hsEnergy f (B-1) ≠ ⊤ := hfe ▸ Bhs
  obtain ⟨hSum,hEq⟩ := regularizedTrace_eq_summable_diagonal f B HB Bpos Bhsf
  exact ⟨hSum,hEq.symm.trans ((regularizedTrace_basis_independent f e B).trans same.symm)⟩

end C182FiniteTag
