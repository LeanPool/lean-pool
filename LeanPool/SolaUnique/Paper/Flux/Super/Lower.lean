/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Paper.Ratio.UVS
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Prelim.LocalReg
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Super: Lower -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff

namespace PLaplace.Paper

private theorem local_l1_bound {n : ℕ} {V : TopologicalSpace.Opens (Fin n → ℝ)}
    {v : (Fin n → ℝ) → ℝ} {vs : ℕ → (Fin n → ℝ) → ℝ}
    (hv : MemLp v 1 (volume.restrict (V : Set (Fin n → ℝ))))
    (hvs : ∀ j, MemLp (vs j) 1 (volume.restrict (V : Set (Fin n → ℝ))))
    (hconv : Tendsto (fun j => eLpNorm (vs j - v) 1 (volume.restrict (V : Set (Fin n → ℝ))))
      atTop (𝓝 0)) :
    ∃ B : ℝ≥0, ∀ j, ∫⁻ x in (V : Set (Fin n → ℝ)), ENNReal.ofReal |vs j x| ≤ B := by
  let μ := volume.restrict (V : Set (Fin n → ℝ))
  have hlim : Tendsto (fun j => (eLpNorm (vs j - v) 1 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def, μ] using (ENNReal.continuousAt_toReal
        ENNReal.zero_ne_top).tendsto.comp hconv
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  refine ⟨B.toNNReal + (eLpNorm v 1 μ).toNNReal, fun j => ?_⟩
  have hj := (hvs j).sub hv
  calc
    (∫⁻ x in (V : Set (Fin n → ℝ)), ENNReal.ofReal |vs j x|) = eLpNorm (vs j) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hvs j).aestronglyMeasurable]
      exact lintegral_congr (fun x => (Real.eNorm_eq_ofReal_abs (vs j x)).symm)
    _ ≤ eLpNorm (vs j - v) 1 μ + eLpNorm v 1 μ := by
      simpa only [sub_add_cancel] using eLpNorm_add_le (p := (1 : ℝ≥0∞)) (f := vs j - v) (g :=
          v) (μ := μ) le_rfl
    _ ≤ (↑(B.toNNReal + (eLpNorm v 1 μ).toNNReal) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hv.eLpNorm_ne_top]
      apply add_le_add_left
      calc
        eLpNorm (vs j - v) 1 μ = ENNReal.ofReal (eLpNorm (vs j - v) 1 μ).toReal :=
          (ENNReal.ofReal_toReal hj.eLpNorm_ne_top).symm
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hB ⟨j, rfl⟩)
        _ = (B.toNNReal : ENNReal) := rfl

/-- `lem:super#lower`: the approximants
and their limit admit a common almost-everywhere lower bound on each interior compact set. -/
theorem lem_super.lower {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ)
    (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0)
    (i : Fin I) (v : (Fin n → ℝ) → ℝ) (Dv : (Fin n → ℝ) → (Fin n → ℝ))
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v Dv) :
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) → ∃ CK : ℝ,
      (∀ j : ℕ, ∀ᵐ x ∂volume.restrict K, -CK ≤ vSeq i j x) ∧
        ∀ᵐ x ∂volume.restrict K, -CK ≤ v x := by
  classical
  have hp1 : 1 ≤ p := by linarith
  have hs : 1 < sStar n p hp hpn := by
    linarith [(sStar_spec n p hp hpn).1]
  obtain ⟨⟨ν, Λ, hb⟩, G, hG, hL1, -, -⟩ := hL
  obtain ⟨G', hG', hconv, -⟩ := hv
  obtain ⟨hv1, hconv1⟩ := hconv 1 le_rfl hs
  obtain ⟨hbNeg, -, hneg⟩ := (fieldlem Q p hp hpn ν Λ b hb).2.1
  obtain ⟨c, β, -, -, -, hreg⟩ := lem_local_reg n p hp hpn ν Λ
  have hsub j : IsLocalWeakSolution Q p hp hpn (conjugateField b) ⟨ν, Λ, hbNeg⟩
      (fun x => -vSeq i j x) .lt := by
    obtain ⟨hgrad, heq⟩ := hneg (vSeq i j) (G i j) (hG i j)
    let := (mSeq i j).pos_lf
    let := (mSeq i j).neg_lf
    have hweak : fieldlem.WeakEquation Q b (G i j) (mSeq i j).pos (mSeq i j).neg := by
      intro φ hφ hc hφQ
      simpa only [ofLp_smoothGradient] using (hL1 i j).2 φ ⟨hφ, hc, hφQ⟩
    have hweakNeg := (heq _ hgrad (mSeq i j).pos (mSeq i j).neg).mp hweak
    refine ⟨_, hgrad, fun φ hφ hc hφQ hφ0 => ?_⟩
    rw [(hweakNeg φ hφ hc hφQ).2, hnonneg i j, integral_zero_measure, zero_sub]
    exact neg_nonpos.mpr (integral_nonneg fun x => hφ0 x)
  have hball : ∀ x₀ ∈ (Q : Set (Fin n → ℝ)), ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ j, ∀ᵐ x ∂volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ)), -C ≤ vSeq i j x := by
    intro x₀ hx₀
    obtain ⟨t, ht, htQ⟩ := exists_euclidBall_sub Q.isOpen hx₀
    let r := t / 3
    have hr : 0 < r := by dsimp [r]; positivity
    let V := euclidBall x₀ (2 * r)
    have hclosed : {y | len (y - x₀) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) :=
      fun x hx => htQ (show len (x - x₀) < t from lt_of_le_of_lt hx (by dsimp [r]; linarith))
    have hcl : closure (V : Set (Fin n → ℝ)) ⊆ {y | len (y - x₀) ≤ 2 * r} :=
      closure_minimal (fun y hy => (show len (y - x₀) < 2 * r from hy).le)
        (isClosed_le (continuous_len_sub x₀) continuous_const)
    have hcV : IsCompact (closure (V : Set (Fin n → ℝ))) :=
      (isCompact_euclidClosedBall x₀ (2 * r)).of_isClosed_subset isClosed_closure hcl
    have hVQ := hcl.trans hclosed
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hcV.measure_lt_top).ne
    obtain ⟨B, hB⟩ := local_l1_bound (by simpa using hv1.1 V hcV hVQ)
      (fun j => (hG i j).1 V hcV hVQ |>.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp1))
      (by simpa using (hconv1 V hcV hVQ).1)
    have hμ : volume (V : Set (Fin n → ℝ)) ≠ 0 :=
      volume_euclidBall_ne_zero x₀ (by positivity)
    let A : ℝ≥0∞ := ENNReal.ofReal c * ((B : ℝ≥0∞) / volume (V : Set (Fin n → ℝ)))
    have hAfin : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.div_ne_top ENNReal.coe_ne_top hμ)
    refine ⟨r, hr, A.toReal, ENNReal.toReal_nonneg, fun j => ?_⟩
    have hbnd := (hreg Q _ hbNeg).1 _ (hsub j) x₀ r hr hclosed
    have hmean : (⨍⁻ x in (V : Set (Fin n → ℝ)), ENNReal.ofReal (-vSeq i j x) ∂volume)
        ≤ (B : ℝ≥0∞) / volume (V : Set (Fin n → ℝ)) := by
      rw [laverage_eq, Measure.restrict_apply_univ]
      apply ENNReal.div_le_div_right
      exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans (hB j)
    filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ)))
      (fun x => ENNReal.ofReal (-vSeq i j x))] with x hx
    have hle : ENNReal.ofReal (-vSeq i j x) ≤ ENNReal.ofReal A.toReal := by
      rw [ENNReal.ofReal_toReal hAfin]
      exact hx.trans (hbnd.trans (mul_le_mul_right hmean _))
    exact neg_le.mp ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle)
  intro K hK hKQ
  choose r hr C hC0 hC using fun x : K => hball x (hKQ x.property)
  let balls (x : K) : Set (Fin n → ℝ) := euclidBall (x : Fin n → ℝ) (r x)
  have hcover : K ⊆ ⋃ x, balls x := by
    intro x hx
    let y : K := ⟨x, hx⟩
    exact mem_iUnion.2 ⟨y, mem_euclidBall_self x (hr y)⟩
  obtain ⟨s, hsK⟩ := hK.elim_finite_subcover balls
    (fun x => (euclidBall (x : Fin n → ℝ) (r x)).isOpen) hcover
  let CK := ∑ x ∈ s, C x
  have hKj j : ∀ᵐ x ∂volume.restrict K, -CK ≤ vSeq i j x := by
    apply ae_restrict_of_ae_restrict_of_subset hsK
    rw [ae_restrict_biUnion_finset_iff]
    intro x hx
    exact (hC x j).mono (fun y hy => (neg_le_neg (Finset.single_le_sum (fun a _ => hC0 a)
        hx)).trans hy)
  refine ⟨CK, hKj, ?_⟩
  obtain ⟨V, hKV, hVc, hVQ⟩ := exists_open_between_compact_and_open hK hKQ
  have ht : Tendsto (fun j => eLpNorm (vSeq i j - v) 1
      (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    simpa using (hconv1 V hVc hVQ).1
  obtain ⟨σ, -, hσ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht).exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKV hσ, ae_all_iff.mpr hKj] with x hx hxj
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hx (fun j => hxj (σ j))

end PLaplace.Paper

end
