/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.ZeroLimits.Step3
public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Excess.Trunc
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp
public import LeanPool.SolaUnique.Paper.Excess.Tcor
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.FluxLimits

/-! # Zero Limits: Step4 -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

private theorem bounded_on_closure
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {E : Type*} [NormedAddCommGroup E]
    {f : (Fin n → ℝ) → E} (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ‖f x‖ ≤ B := by
  have hK := (Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hb.closure⟩ :
    IsCompact (closure (Ω : Set (Fin n → ℝ))))
  obtain ⟨C, hC⟩ := (hK.image hf.norm).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

private theorem memLp_smooth_test
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    MemSobolev Ω p Fact.out φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ C := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
  have hc : Continuous Dφ :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B, -, hB⟩ := bounded_on_closure hb hc
  obtain ⟨A, -, hA⟩ := bounded_on_closure hb hφ.continuous
  have hb' : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ‖Dφ x‖ ≤ B :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hB x (subset_closure hx)
  have ha' : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ‖φ x‖ ≤ A :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hA x (subset_closure hx)
  refine ⟨⟨MemLp.of_bound hφ.continuous.aestronglyMeasurable A ha',
    MemLp.of_bound hc.aestronglyMeasurable B hb', hasWeakGradient_of_contDiff hφ⟩, ?_⟩
  obtain ⟨C, hC, hDC⟩ := bounded_on_closure hb (continuous_len.comp hc)
  exact ⟨C, hC, (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
    (Real.le_norm_self _).trans (hDC x (subset_closure hx))⟩

private theorem smooth_test_measure_limit (P : Problem)
    (σ : SignedMeasure ↥(P.carrier Ω)) (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hconv : match P, σs, σ with
      | .dirichlet, σs, σ => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ))
      | .neumann, σs, σ => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ)))
    (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
    Tendsto (fun j => ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(σs j)) atTop
      (𝓝 (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ)) := by
  cases P with
  | dirichlet =>
    let f : C_c(↥(Problem.dirichlet.carrier Ω), ℝ) :=
      ⟨⟨φ ∘ Subtype.val, hφ.1.continuous.comp continuous_subtype_val⟩, ?_⟩
    · exact hconv f
    · have hK : IsCompact (Subtype.val ⁻¹' tsupport φ : Set (Problem.dirichlet.carrier Ω)) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
        convert hφ.2.1.isCompact using 1
        exact Set.inter_eq_right.2 hφ.2.2
      exact hK.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset_preimage φ continuous_subtype_val)
  | neumann =>
    have hs : ContDiff ℝ ∞ φ := hφ
    exact hconv ⟨φ ∘ Subtype.val, hs.continuous.comp continuous_subtype_val⟩

private theorem energy_equation_smooth_test {P : Problem}
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {a : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {σ : SignedMeasure ↥(P.carrier Ω)} {W : SobolevSpace Ω p}
    (hEq : SatisfiesEnergyEquation P Ω hb hL p a σ 0 W)
    (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) (hφs : ContDiff ℝ ∞ φ) :
    Integrable (fun x => dot (a x (WithLp.ofLp (W.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (W.grad x)))
      (fun i => fderiv ℝ φ x (Pi.single i 1))) = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ := by
  obtain ⟨L, hL, hT⟩ := hEq
  obtain ⟨v, hφv, -, hval⟩ := hL φ hφ
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev_fact (memLp_smooth_test (p := p) hb hφs).1
  have hae := (sobolev_ofLp_grad_ae_eq (hφv.trans hzv.symm)).trans hzg
  have himp : (fun x => dot (a x (WithLp.ofLp (W.grad x))) (WithLp.ofLp ((v : SobolevSpace Ω
      p).grad x)))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => dot (a x (WithLp.ofLp (W.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1))) :=
    hae.mono fun x hx => congrArg (dot (a x (WithLp.ofLp (W.grad x)))) hx
  refine ⟨(hT v).1.congr himp, (integral_congr_ae himp.symm).trans ?_⟩
  simpa only [zero_apply, add_zero, hval] using (hT v).2

private theorem strong_tested_pairing {U : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    {F D : (Fin n → ℝ) → Fin n → ℝ}
    (hU : ∀ j, MemLp (U j) 1 (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hF : MemLp F 1 (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hm : AEStronglyMeasurable D (volume.restrict (Ω : Set (Fin n → ℝ))))
    {C : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), len (D x) ≤ C)
    (hlim : Tendsto (fun j => eLpNorm (fun x => U j x - F x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    Integrable (fun x => dot (F x) (D x)) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), dot (U j x) (D x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (D x))) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hdot {A : (Fin n → ℝ) → Fin n → ℝ} (hA : MemLp A 1 μ) :
      Integrable (fun x => dot (A x) (D x)) μ := by
    refine ((memLp_one_iff_integrable.1 hA).norm.const_mul ((n : ℝ) * C)).mono'
      (continuous_dot.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hm)) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs]
    calc |dot (A x) (D x)| ≤ len (A x) * len (D x) := abs_dot_le _ _
      _ ≤ ((n : ℝ) * C) * ‖A x‖ := by
        have h := mul_le_mul (len_le (A x)) hx (len_nonneg _) (by positivity)
        exact h.trans_eq (by ring)
  refine ⟨hdot hF, ?_⟩
  have hE : Tendsto (fun j => (eLpNorm (fun x => U j x - F x) 1 μ).toReal)
      atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun j => eLpNorm (fun x => U j x - F x) 1 μ)
      atTop (𝓝 ((0 : ENNReal).toReal))
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  have hI : Tendsto (fun j => (∫ x, dot (U j x) (D x) ∂μ) - ∫ x, dot (F x) (D x) ∂μ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j => ((n : ℝ) * C) *
      (eLpNorm (fun x => U j x - F x) 1 μ).toReal) ?_ (by simpa using hE.const_mul ((n : ℝ) * C))
    intro j
    rw [← integral_sub (hdot (hU j)) (hdot hF)]
    have h := memLp_one_iff_integrable.1 ((hU j).sub hF)
    have e : (eLpNorm (fun x => U j x - F x) 1 μ).toReal = ∫ x, ‖U j x - F x‖ ∂μ := by
      change (eLpNorm (U j - F) 1 μ).toReal = ∫ x, ‖(U j - F) x‖ ∂μ
      rw [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable,
        integral_norm_eq_lintegral_eNorm h.aestronglyMeasurable]
    rw [e, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (h.norm.const_mul ((n : ℝ) * C)) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, ← dot_sub_left]
    exact (abs_dot_le _ _).trans ((mul_le_mul (len_le _) hx (len_nonneg _) (by
        positivity)).trans_eq (by ring))
  simpa only [sub_add_cancel, zero_add] using hI.add
    (tendsto_const_nhds (x := ∫ x, dot (F x) (D x) ∂μ))

private theorem limit_truncation_gradient {W : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hW : MemSobolevLoc Ω 1 le_rfl W G) (k : ℝ) (hk : 0 < k) {v : SobolevSpace Ω p}
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (W x))) :
    (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if |W x| < k then G x else 0) := by
  have hvjet := memSobolevLoc_of_sobolevSpace (Fact.out : 1 ≤ p) v
  refine weakGradient_ae_eq_of_memLpLoc (r := p) (r' := 1) (hr := Fact.out) (hr' := le_rfl)
    (f := fun x => trunc k hk (W x)) ?_ (trunc_locJet le_rfl k hk hW)
  exact ⟨fun V hVc hV => (hvjet.1 V hVc hV).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hV) hv),
    hvjet.2.1, hasWeakGradient_congr_ae hvjet.2.2 hv (EventuallyEq.refl _ _)⟩

private theorem fixed_truncation_flux_limit
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (has : ∀ j, IsCaratheodory Ω (as j))
    (hsg : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hzl : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => as j x (zs j)) atTop (𝓝 (a x z)))
    (Ws : ℕ → SobolevSpace Ω p) {W : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hW : MemSobolevLoc Ω 1 le_rfl W G)
    (hWae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (Ws j).value x) atTop (𝓝 (W x)))
    (hGae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => WithLp.ofLp ((Ws j).grad x)) atTop (𝓝 (G x)))
    (M₀ : NNReal) (k : ℝ) (hk : 0 < k) (v : ℕ → SobolevSpace Ω p)
    (hv : ∀ j, IsTruncationOf k hk (Ws j) (v j))
    (hvE : ∀ j, ν * (∫ x in (Ω : Set (Fin n → ℝ)), ‖(v j).grad x‖ ^ p) ≤ k * M₀)
    (w : SobolevSpace Ω p)
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (W x))) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let r := ENNReal.ofReal (p / (p - 1))
    let Aj := fun j x => as j x (WithLp.ofLp ((v j).grad x))
    let A := fun x => a x (WithLp.ofLp (w.grad x))
    (∀ j, MemLp (fun x => len (Aj j x)) r μ) ∧
    MemLp (fun x => len (A x)) r μ ∧
    ∀ B : (Fin n → ℝ) → Fin n → ℝ, AEStronglyMeasurable B μ →
      MemLp (fun x => len (B x)) (ENNReal.ofReal p) μ →
      (∀ j, Integrable (fun x => dot (Aj j x) (B x)) μ) ∧
      Integrable (fun x => dot (A x) (B x)) μ ∧
      Tendsto (fun j => ∫ x, dot (Aj j x) (B x) ∂μ) atTop (𝓝 (∫ x, dot (A x) (B x) ∂μ)) := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hfin : μ Set.univ < ⊤ := by simpa [μ] using hb.measure_lt_top (μ := volume)
  have : IsFiniteMeasure μ := ⟨hfin⟩
  let r := p / (p - 1)
  have h1p : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hr : 1 < r := by dsimp [r]; rw [one_lt_div (by linarith)]; linarith
  have hrp : r / (r - 1) = p := by
    dsimp [r]
    have hnz : p - 1 ≠ 0 := by linarith
    have e : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
    rw [e, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hnz]
  have hΛ : 0 < Λ := hν.trans hνΛ
  let Aj := fun j x => as j x (WithLp.ofLp ((v j).grad x))
  let A := fun x => a x (WithLp.ofLp (w.grad x))
  have hga : ∀ᵐ x ∂μ, Tendsto (fun j => WithLp.ofLp ((v j).grad x)) atTop (𝓝 (WithLp.ofLp
      (w.grad x))) := by
    have hlev : volume ({-k, k} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
    have hG₀ := (lem_chain Ω p hp hpn).1 W G hW {-k, k} hlev
    filter_upwards [hWae, hGae, hG₀, limit_truncation_gradient hW k hk hw,
      ae_all_iff.2 fun j => (hv j).2] with x hx hGx h0 hwx hvx
    have hG₀ (he : |W x| = k) : G x = 0 := by
      rcases eq_or_eq_neg_of_abs_eq he with h | h <;> apply h0 <;> simp [h]
    have hT := T5_tendsto_ite k hx hGx hG₀
    rw [hwx]
    refine hT.congr fun j => ?_
    rw [hvx j]
    split_ifs <;> simp
  have hAae : ∀ᵐ x ∂μ, Tendsto (fun j => Aj j x) atTop (𝓝 (A x)) := by
    filter_upwards [hga, hzl] with x hx hzx
    exact hzx _ _ hx
  have hAg (j : ℕ) : ∀ᵐ x ∂μ, 0 ≤ Λ ∧
      ∀ ξ : Fin n → ℝ, len (as j x ξ) ≤ Λ * len ξ ^ (p - 1) + Λ := by
    filter_upwards [hsg j] with x hx
    refine ⟨hΛ.le, fun ξ => (hx ξ 0 0).1.trans_eq ?_⟩
    ring
  have hCst : MemLp (fun _ : Fin n → ℝ => Λ) (ENNReal.ofReal r) μ := memLp_const _
  have hAj j := Testing.RR4_flux_memLp h1p (has j) hΛ hCst (hAg j) (v j).grad
  let K : ℝ := (k * (M₀ : ℝ) / ν) ^ p⁻¹
  have hKv (j : ℕ) : ‖(v j).grad‖ ≤ K := by
    have h := hvE j
    rw [integral_Lp_norm_rpow] at h
    have h' : ‖(v j).grad‖ ^ p ≤ k * (M₀ : ℝ) / ν :=
      (le_div_iff₀ hν).2 (by simpa only [mul_comm] using h)
    exact (Real.rpow_le_rpow (by positivity) h' (inv_nonneg.2 hp0.le)).trans_eq' (by
      rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp0.ne', Real.rpow_one])
  let C := ‖Λ‖ₑ * ENNReal.ofReal K ^ (p - 1) + eLpNorm (fun _ : Fin n → ℝ => Λ) (ENNReal.ofReal r) μ
  have hCf : C ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top eNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top), hCst.eLpNorm_ne_top⟩
  have hCb (j : ℕ) : eLpNorm (fun x => len (Aj j x)) (ENNReal.ofReal r) μ ≤ (C.toNNReal :
      ENNReal) := by
    rw [ENNReal.coe_toNNReal hCf]
    exact Testing.RR4_flux_eLpNorm_le h1p (has j) hΛ hCst (hAg j) (v j).grad (hKv j)
  obtain ⟨⟨hAmeas, hA⟩, hweak⟩ :=
    vec_weak_limit_at_exponent Ω.isOpen.measurableSet.nullMeasurableSet hfin Aj A (fun j => (hAj
        j).1)
      (tendstoInMeasure_of_tendsto_ae (fun j => (hAj j).1) hAae) r hr C.toNNReal hCb
  refine ⟨fun j => (hAj j).2, hA, fun B hBm hB => ?_⟩
  have hconj : (ENNReal.ofReal r).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent h1p).symm.ennrealOfReal
  let : (ENNReal.ofReal r).HolderConjugate (ENNReal.ofReal p) := hconj
  exact ⟨fun j => V2_integrable_dot (hAj j).1 hBm (hAj j).2.eLpNorm_lt_top hB.eLpNorm_lt_top,
    V2_integrable_dot hAmeas hBm hA.eLpNorm_lt_top hB.eLpNorm_lt_top,
    hweak B hBm (by rwa [hrp])⟩


/-- `lem:zero-limits#step4`.
The fixed-height fluxes converge weakly. The limit satisfies (T) with the same bound,
has datum `σ`, and satisfies the energy, strict convergence, and renormalized conclusions. -/
theorem lem_zero_limits.step4 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (has : ∀ j, IsCaratheodory Ω (as j))
    (hsg : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (hzl : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => as j x (zs j)) atTop (𝓝 (a x z)))
    (σ : SignedMeasure ↥(P.carrier Ω)) (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hconv : match P, σs, σ with
      | .dirichlet, σs, σ => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ))
      | .neumann, σs, σ => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
          Tendsto (fun j => ∫ᵛ x, φ x ∂<•(σs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•σ)))
    (M₀ : NNReal)
    (Ws : ℕ → SobolevSpace Ω p)
    (hWs : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p (as j) (σs j) 0 (Ws j))
    (W : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → Fin n → ℝ)
    (hW : MemSobolev Ω 1 le_rfl W G)
    (hWae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (Ws j).value x) atTop (𝓝 (W x)))
    (hGae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => WithLp.ofLp ((Ws j).grad x)) atTop (𝓝 (G x)))
    (hFlux : (∀ j, MemLp (fun x => as j x (WithLp.ofLp ((Ws j).grad x))) 1
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      MemLp (fun x => a x (G x)) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Tendsto (fun j => eLpNorm (fun x => as j x (WithLp.ofLp ((Ws j).grad x)) - a x (G x)) 1
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hTj : ∀ j (k : ℝ) (hk : 0 < k),
      ∃ w : ↥(P.testSubmodule Ω p), IsTruncationOf k hk (Ws j) w ∧
        ν * (∫ x in (Ω : Set (Fin n → ℝ)), ‖(w : SobolevSpace Ω p).grad x‖ ^ p) ≤ k * M₀ ∧
        ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
          |∫ x in (Ω : Set (Fin n → ℝ)), dot (as j x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
            (M₀ : ℝ) * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (W x))) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ (k : ℝ) (hk : 0 < k) (v : ℕ → SobolevSpace Ω p) (w : SobolevSpace Ω p),
      (∀ j, IsTruncationOf k hk (Ws j) (v j)) →
      w.value =ᵐ[μ] (fun x => trunc k hk (W x)) →
      let Aj := fun j x => as j x (WithLp.ofLp ((v j).grad x))
      let A := fun x => a x (WithLp.ofLp (w.grad x))
      (∀ j, MemLp (fun x => len (Aj j x)) (ENNReal.ofReal (p / (p - 1))) μ) ∧
      MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1))) μ ∧
      ∀ B : (Fin n → ℝ) → Fin n → ℝ, AEStronglyMeasurable B μ →
        MemLp (fun x => len (B x)) (ENNReal.ofReal p) μ →
        (∀ j, Integrable (fun x => dot (Aj j x) (B x)) μ) ∧
        Integrable (fun x => dot (A x) (B x)) μ ∧
        Tendsto (fun j => ∫ x, dot (Aj j x) (B x) ∂μ) atTop (𝓝 (∫ x, dot (A x) (B x) ∂μ))) ∧
      -- (zl2) assumption (T) with the constant `M₀`, and the measure of (eq:T-mu) is `σ`
      (HasUniformTruncationFluxBound P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 W ∧
        (∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => trunc k hk (W x)) ∧
          ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
            Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
                (fun i => fderiv ℝ φ x (Pi.single i 1)))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            |∫ x in (Ω : Set (Fin n → ℝ)),
                dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
                  (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
              (M₀ : ℝ) * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)) ∧
        ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
          Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ) ∧
      -- (zl3)
      ∀ m : ℝ → SignedMeasure ↥(P.carrier Ω),
        (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (W x)) →
          ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
            ∫ x in (Ω : Set (Fin n → ℝ)),
                dot (a x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
              ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)) →
        (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (W x)) →
          w ∈ P.testSubmodule Ω p ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p a (m k) 0 w) ∧
        (∀ f : (Fin n → ℝ) → ℝ, Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) →
          ∀ ks : ℕ → ℝ, (∀ i, 0 < ks i) → Tendsto ks atTop atTop →
            IsStrictlyConvergent P Ω hΩb
              (fun i => m (ks i) -
                (Measure.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ)) volume).withDensityᵥ
                  (fun x => f (x : Fin n → ℝ)))
              (σ - (Measure.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ)) volume).withDensityᵥ
                  (fun x => f (x : Fin n → ℝ)))) ∧
        (match P, σ with
          | .dirichlet, σ => IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a σ 0 0 W
          | .neumann, σ => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a σ 0 W) := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hWloc : MemSobolevLoc Ω 1 le_rfl W G :=
    ⟨fun _ _ hV => hW.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      fun _ _ hV => hW.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      hW.2.2⟩
  have hWeak (k : ℝ) (hk : 0 < k) (v : ℕ → SobolevSpace Ω p) (w : SobolevSpace Ω p)
      (hv : ∀ j, IsTruncationOf k hk (Ws j) (v j))
      (hw : w.value =ᵐ[μ] (fun x => trunc k hk (W x))) :=
    fixed_truncation_flux_limit hΩb hp hpn ν Λ hν hνΛ as has hsg a hzl Ws hWloc hWae hGae M₀
      k hk v hv (fun j => by
        obtain ⟨z, hz, hzE, -⟩ := hTj j k hk
        rw [(exists_truncation k hk (Ws j)).unique (hv j) hz]
        exact hzE) w hw
  have hTest (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) : ContDiff ℝ ∞ φ := by
    cases P
    · exact hφ.1
    · exact hφ
  have hTbound (k : ℝ) (hk : 0 < k) :
      ∃ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[μ]
        (fun x => trunc k hk (W x)) ∧
        ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
          Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1))) μ ∧
          |∫ x, dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂μ| ≤
            (M₀ : ℝ) * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|) := by
    obtain ⟨w, hw⟩ := hT k hk
    choose v hv hvE hvB using fun j => hTj j k hk
    have h := hWeak k hk (fun j => v j) w hv hw
    refine ⟨w, hw, fun φ hφ => ?_⟩
    let B := fun x i => fderiv ℝ φ x (Pi.single i 1)
    have hφs := hTest φ hφ
    obtain ⟨hφm, C, -, hC⟩ := memLp_smooth_test (p := p) hΩb hφs
    have hB : MemLp (fun x => len (B x)) (ENNReal.ofReal p) μ :=
      MemLp.of_bound (continuous_len.comp_aestronglyMeasurable hφm.2.1.aestronglyMeasurable)
        C (hC.mono fun x hx => by rwa [norm_len])
    obtain ⟨-, hI, hlim⟩ := h.2.2 B hφm.2.1.aestronglyMeasurable hB
    exact ⟨hI, le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun j => hvB j φ hφ)⟩
  have hWi : Integrable W μ := memLp_one_iff_integrable.1 (by simpa using hW.1)
  have hT' : HasUniformTruncationFluxBound P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
      a ha hgrowth ha0 W := ⟨hWi, (M₀ : ℝ), hTbound⟩
  have hσ' (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
        Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) μ ∧
        (∫ x, dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂μ) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ := by
    have hφs := hTest φ hφ
    obtain ⟨hφm, C, -, hBC⟩ := memLp_smooth_test (p := p) hΩb hφs
    obtain ⟨hI, hlim⟩ := strong_tested_pairing hFlux.1 hFlux.2.1
      hφm.2.1.aestronglyMeasurable hBC hFlux.2.2
    have hEq j := (energy_equation_smooth_test hΩb hΩL (hWs j) φ hφ hφs).2
    have hmlim : Tendsto (fun j => ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(σs j)) atTop
        (𝓝 (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ)) := by
      cases P
      · exact smooth_test_measure_limit Problem.dirichlet σ σs hconv φ hφ
      · exact smooth_test_measure_limit Problem.neumann σ σs hconv φ hφ
    exact ⟨hI, tendsto_nhds_unique hlim (hmlim.congr fun j => (hEq j).symm)⟩
  refine ⟨hWeak, ⟨hT', hTbound, hσ'⟩, ?_⟩
  intro m hm
  have hφi (lam : SignedMeasure ↥(P.carrier Ω)) (φ : (Fin n → ℝ) → ℝ)
      (hφ : P.IsSmoothTest Ω φ) : lam.Integrable (fun x => φ (x : Fin n → ℝ)) := by
    have hc := (hTest φ hφ).continuous
    obtain ⟨C, -, hC⟩ := bounded_on_closure hΩb hc
    refine Radon.R2_integrable_of_bound lam (hc.measurable.comp measurable_subtype_coe) C fun x
        => ?_
    have hx : (x : Fin n → ℝ) ∈ closure (Ω : Set (Fin n → ℝ)) := by
      cases P
      · exact subset_closure x.property
      · exact x.property
    simpa only [Real.norm_eq_abs] using hC x hx
  have hm' (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p, w.value =ᵐ[μ] (fun x => trunc k hk (W x)) →
        (∫ x, dot (a x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂μ) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k) :=
    ⟨hφi (m k) φ hφ, fun w hw => hm k hk w hw φ hφ⟩
  have hμ (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :=
    And.intro (hφi σ φ hφ) (hσ' φ hφ).2
  have hDG (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p)
      (hv : v.value =ᵐ[μ] (fun x => trunc k hk (W x))) :=
    limit_truncation_gradient hWloc k hk hv
  have hTE := (eq_T_eq P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 W hWi M₀
      hTbound).2.1 m hm'
  obtain ⟨-, _, _, _, _, _, ⟨ut, hutM, hut⟩, mstar, -, -, hstar, -⟩ :=
    lem_trunc P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 W hWi M₀ hTbound m hm'
  have hNE := no_excessp P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 W hWi M₀
    hTbound m hm' ut hutM hut G hDG mstar (hstar ut hutM hut).1 σ hμ
  refine ⟨fun k hk => (hTE k hk).2.2.1,
    fun f hf ks _ hks => hNE.2.2.2.1 f hf ks hks, ?_⟩
  have hR := Tcor P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 W hT' G hDG σ hμ
  cases P <;> exact hR

end PLaplace.Paper

end
