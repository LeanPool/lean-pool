/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.LEq2
public import LeanPool.SolaUnique.Paper.Prelim.SsecLocalReg
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityRepresentatives
import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.FiniteEnergyTesting
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Super: Step1 -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff

namespace PLaplace.Paper

private theorem cap_jet {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 1 ≤ p) {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hv : MemSobolevLoc Q p hp v G) (k : ℝ) :
    MemSobolevLoc Q p hp (fun x => min (v x) k) (fun x => if v x < k then G x else 0) := by
  have hc := lipschitz_comp_locJet hp hv (LipschitzWith.id.min_const k)
  have hz := grad_zero_on_null_preimage hp hv (Z := {k}) Real.volume_singleton
  refine memSobolevLoc_congr hc (fun _ _ => rfl) ?_
  filter_upwards [hz] with x hx
  change deriv (fun s : ℝ => min s k) (v x) • G x = _
  rcases lt_trichotomy (v x) k with h | h | h
  · have e : (fun s : ℝ => min s k) =ᶠ[𝓝 (v x)] fun s => s := by
      filter_upwards [Iio_mem_nhds h] with s hs using min_eq_left hs.le
    rw [e.deriv_eq, deriv_id'', one_smul, ite_eq_left h]
  · have hG := hx (Set.mem_singleton_iff.mpr h)
    simp [hG]
  · have e : (fun s : ℝ => min s k) =ᶠ[𝓝 (v x)] fun _ => k := by
      filter_upwards [Ioi_mem_nhds h] with s hs using min_eq_right hs.le
    rw [e.deriv_eq, deriv_const, zero_smul, ite_eq_right h.not_gt]

private theorem bounded_product_test {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 1 ≤ p) {w φ : (Fin n → ℝ) → ℝ} {Dw : (Fin n → ℝ) → Fin n → ℝ}
    (hw : MemSobolevLoc Q p hp w Dw) (hwB : ∀ x, |w x| ≤ 1)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφQ : tsupport φ ⊆ (Q : Set _)) :
    MemSobolev Q p hp (fun x => w x * φ x)
      (fun x => w x • (fun l => fderiv ℝ φ x (Pi.single l 1)) + φ x • Dw x) ∧
    MemLp (fun x => w x * φ x) ⊤ (volume.restrict (Q : Set _)) := by
  let Dφ (x : Fin n → ℝ) (l : Fin n) := fderiv ℝ φ x (Pi.single l 1)
  have hDφc : Continuous Dφ :=
    continuous_pi fun l => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφ0 {x : Fin n → ℝ} (hx : x ∉ tsupport φ) : Dφ x = 0 := by
    funext l
    simp [Dφ, fderiv_of_notMem_tsupport ℝ hx]
  have hDφs : HasCompactSupport Dφ := HasCompactSupport.intro hφc (fun _ => hDφ0)
  have hφJ : MemSobolevLoc Q p hp φ Dφ := P4_memSobolevLoc hp
    ((hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hφc).restrict _)
    ((hDφc.memLp_of_hasCompactSupport (μ := volume) hDφs).restrict _)
    (hasWeakGradient_of_contDiff hφ)
  obtain ⟨hprod, htop⟩ := bounded_mul_locJet hp hw hφJ
    (fun V hVc hVQ => memLp_top_of_bound (hw.1 V hVc hVQ).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hwB x))
    (fun V _ _ => (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hφc).restrict V)
  obtain ⟨V, hKV, hVc, hVQ⟩ := exists_open_between_compact_and_open hφc hφQ
  have h₀ x (hx : x ∉ (V : Set _)) : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx
      (hKV h))
  have h₁ x (hx : x ∉ (V : Set _)) : w x * φ x = 0 := by rw [h₀ x hx, mul_zero]
  have h₂ x (hx : x ∉ (V : Set _)) : w x • Dφ x + φ x • Dw x = 0 := by
    rw [hDφ0 (fun h => hx (hKV h)), h₀ x hx, smul_zero, zero_smul, add_zero]
  have hz : MemLp (fun x => w x * φ x) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    memLp_of_vanish (Q : Set (Fin n → ℝ)) V.isOpen.measurableSet (hprod.1 V hVc hVQ) h₁
  have hd : MemLp (fun x => w x • Dφ x + φ x • Dw x) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    memLp_of_vanish (Q : Set (Fin n → ℝ)) V.isOpen.measurableSet (hprod.2.1 V hVc hVQ) h₂
  have htopQ : MemLp (fun x => w x * φ x) ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) :=
    memLp_of_vanish (Q : Set (Fin n → ℝ)) V.isOpen.measurableSet (htop V hVc hVQ) h₁
  change MemSobolev Q p hp (fun x => w x * φ x) (fun x => w x • Dφ x + φ x • Dw x) ∧ _
  exact ⟨⟨hz, hd, hprod.2.2⟩, htopQ⟩

private theorem ramp_cutoff_lipschitz (k ε : ℝ) (hε : 0 < ε) :
    LipschitzWith (ε⁻¹).toNNReal (fun s => 1 - ramp (k - ε) ε hε s) := by
  have h : LipschitzWith (ε⁻¹).toNNReal (fun s : ℝ => max (s - (k - ε)) 0 / ε) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hb := (lipschitzWith_shifted_posPart (k - ε)).dist_le_mul x y
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hε,
      Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by simpa [Real.dist_eq] using hb) hε.le
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_sub_left]
  exact (h.const_min 1).dist_le_mul x y

/-- `lem:super#step1`: an upper cap of an approximant lies in
local `W¹ᵖ` and is a weak supersolution, using its upper truncation gradient. -/
theorem lem_super.step1 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ)
    (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0) (i : Fin I) :
    ∀ (j : ℕ) (k : ℝ), 0 < k → ∀ G : (Fin n → ℝ) → Fin n → ℝ,
      MemSobolevLoc Q p (by linarith) (vSeq i j) G →
      let Gk := fun x => if vSeq i j x < k then G x else 0
      MemSobolevLoc Q p (by linarith) (fun x => min (vSeq i j x) k) Gk ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Q : Set _) → (∀ x, 0 ≤ φ x) →
        let Dφ x l := fderiv ℝ φ x (Pi.single l 1)
        IntegrableOn (fun x => dot (b x (Gk x)) (Dφ x)) Q ∧
          0 ≤ ∫ x in (Q : Set _), dot (b x (Gk x)) (Dφ x) := by
  classical
  intro j k _ G hG
  let v := vSeq i j
  let μ := volume.restrict (Q : Set (Fin n → ℝ))
  have hp1 : 1 ≤ p := by linarith
  let : Fact (1 ≤ p) := ⟨hp1⟩
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  obtain ⟨ν, Λ, hb⟩ := hL.1
  have hco := (fieldlem Q p hp hpn ν Λ b hb).1
  have hvmeas := (locallyIntegrableOn_of_memLpLoc hG.1).aestronglyMeasurable
  dsimp only
  refine ⟨cap_jet hp1 hG k, ?_⟩
  intro φ hφ hφc hφQ hφ0
  let Dφ (x : Fin n → ℝ) (l : Fin n) := fderiv ℝ φ x (Pi.single l 1)
  let F := fun x => dot (b x (G x)) (Dφ x)
  have hdata := hL
  obtain ⟨_, G', hG', hEq, -, -⟩ := hdata
  have he := (hEq i j).2 φ ⟨hφ, hφc, hφQ⟩
  have hFF : Integrable F μ := he.1.congr (by
    filter_upwards [weakGradient_ae_eq_of_memLpLoc (hG' i j) hG] with x hx
    simp only [F, Dφ, ofLp_smoothGradient, hx])
  have hεtest (ε : ℝ) (hε : 0 < ε) :
      0 ≤ ∫ x, (1 - ramp (k - ε) ε hε (v x)) * F x ∂μ := by
    let C : ℝ → ℝ := fun s => 1 - ramp (k - ε) ε hε s
    have hC := ramp_cutoff_lipschitz k ε hε
    have hC01 (s : ℝ) : 0 ≤ C s ∧ C s ≤ 1 := by
      have hR : 0 ≤ ramp (k - ε) ε hε s := le_min zero_le_one (div_nonneg (le_max_right _ _) hε.le)
      exact ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ hR⟩
    have hCA : Antitone C := by
      intro s t hst
      exact sub_le_sub_left (min_le_min_left _ (div_le_div_of_nonneg_right
        (max_le_max_right _ (sub_le_sub_right hst _)) hε.le)) _
    have hCJ := lipschitz_comp_locJet hp1 hG hC
    obtain ⟨hTest, hTestTop⟩ := bounded_product_test hp1 hCJ
      (fun x => by rw [Function.comp_apply, abs_of_nonneg (hC01 _).1]; exact (hC01 _).2)
      hφ hφc hφQ
    let w := fun x => C (v x) * φ x
    have hvan : ∀ᵐ x ∂μ, x ∉ tsupport φ → w x = 0 :=
      Eventually.of_forall fun x hx => by dsimp [w]; rw [image_eq_zero_of_notMem_tsupport hx,
          mul_zero]
    obtain ⟨W, hW, -⟩ := Testing.KT3_exists_elem hTest
    have hW0 := mem_zeroTraceSubspace_of_isCompact W hφc hφQ (by
      filter_upwards [hW, hvan] with x hx hzero hxK
      exact hx.trans (hzero hxK))
    obtain ⟨f, hfqc, hf⟩ := exists_quasiContinuous_zeroTrace_rep hn (by linarith : 1 < p) Q W hW0
    let fpos := fun x => max (f x) 0
    have hfposqc : IsQuasiContinuousOn p (Q : Set _) fpos :=
      DMOP.DP1_qc_comp hfqc Subset.rfl (continuous_id.max continuous_const)
    have hfeq : fpos =ᵐ[μ] w := by
      filter_upwards [hf.trans hW] with x hx
      exact (congrArg (fun t => max t 0) hx).trans (max_eq_left (mul_nonneg (hC01 _).1 (hφ0 _)))
    obtain ⟨hInt, -, -, htest⟩ := (eq_L_eq2 Q p hp hpn b I hI mSeq vSeq hL i j G hG).1
      _ _ hTest hTestTop ⟨tsupport φ, hφc, hφQ, hvan⟩ fpos hfposqc hfeq
    have htest0 : 0 ≤ ∫ x : Q, fpos x ∂(mSeq i j).pos := integral_nonneg (μ := (mSeq i j).pos)
        (f := fun x : Q => fpos x)
      fun _ => le_max_right _ _
    rw [hnonneg i j, integral_zero_measure, sub_zero] at htest
    have hpoint : ∀ᵐ x ∂μ,
        dot (b x (G x)) (C (v x) • Dφ x + φ x • (deriv C (v x) • G x)) ≤ C (v x) * F x := by
      filter_upwards [hco] with x hx
      rw [dot_add_right, dot_smul, dot_smul, dot_smul]
      have hnonnegG : 0 ≤ dot (b x (G x)) (G x) :=
        (mul_nonneg hb.2.1.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hx.2 _)
      have hd : φ x * (deriv C (v x) * dot (b x (G x)) (G x)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hφ0 _) (mul_nonpos_of_nonpos_of_nonneg hCA.deriv_nonpos
            hnonnegG)
      change C (v x) * F x + _ ≤ C (v x) * F x
      linarith only [hd]
    have hi : Integrable (fun x => C (v x) * F x) μ := hFF.abs.mono'
      ((hC.continuous.comp_aestronglyMeasurable hvmeas).mul hFF.aestronglyMeasurable) (by
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hC01 _).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hC01 _).2)
    exact (htest.symm ▸ htest0).trans (integral_mono_ae hInt hi hpoint)
  -- Let the width of the decreasing ramp tend to zero.
  let ε : ℕ → ℝ := fun l => (1 / ((l : ℝ) + 1)) / 2
  have hε l : 0 < ε l := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 : ℝ)
  let f l x := (1 - ramp (k - ε l) (ε l) (hε l) (v x)) * F x
  let fk x := dot (b x (if v x < k then G x else 0)) (Dφ x)
  have hfk : fk =ᵐ[μ] fun x => if v x < k then F x else 0 := by
    filter_upwards [hco] with x hx
    by_cases h : v x < k
    · simp [fk, F, h]
    · simp [fk, h, hx.1, dot]
  have hfm l : AEStronglyMeasurable (f l) μ :=
    ((ramp_cutoff_lipschitz k (ε l) (hε l)).continuous.comp_aestronglyMeasurable hvmeas).mul
      hFF.aestronglyMeasurable
  have hbnd l : ∀ᵐ x ∂μ, ‖f l x‖ ≤ |F x| := by
    filter_upwards with x
    have h : 0 ≤ ramp (k - ε l) (ε l) (hε l) (v x) :=
      le_min zero_le_one (div_nonneg (le_max_right _ _) (hε l).le)
    rw [Real.norm_eq_abs, show f l x = _ from rfl, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun l => f l x) atTop (𝓝 (fk x)) := by
    filter_upwards [hfk] with x hx
    rw [hx]
    by_cases hvk : v x < k
    · rw [ite_eq_left hvk]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hεlim.eventually (gt_mem_nhds (sub_pos.mpr hvk))] with l hl
      have hle : v x ≤ k - ε l := by change ε l < k - v x at hl; linarith
      simp [f, (ramp_spec _ _ (hε l)).1 _ hle]
    · rw [ite_eq_right hvk]
      refine tendsto_const_nhds.congr fun l => ?_
      have hle : k - ε l + ε l ≤ v x := by linarith [le_of_not_gt hvk]
      simp [f, (ramp_spec _ _ (hε l)).2.1 _ hle]
  have hfi : Integrable fk μ := by
    refine hFF.abs.mono' (aestronglyMeasurable_of_tendsto_ae atTop hfm hlim) ?_
    filter_upwards [hfk] with x hx
    rw [hx]
    split_ifs <;> simp [Real.norm_eq_abs]
  exact ⟨hfi, ge_of_tendsto' (tendsto_integral_of_dominated_convergence _ hfm hFF.abs hbnd hlim)
    (fun l => hεtest (ε l) (hε l))⟩

end PLaplace.Paper

end
