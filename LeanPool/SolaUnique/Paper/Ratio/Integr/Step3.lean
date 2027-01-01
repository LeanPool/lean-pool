/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.PiN
public import LeanPool.SolaUnique.Paper.Ratio.CvLocal
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Integr: Step3 -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem lintegral_tail_tendsto_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : X → ℝ} (hS : AEMeasurable S μ) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hfin : (∫⁻ x, f x ∂μ) ≠ ⊤) :
    Tendsto (fun N : Ici (1 : ℝ) => ∫⁻ x in {x | (N : ℝ) < S x}, f x ∂μ)
      atTop (𝓝 0) := by
  let tail (N : Ici (1 : ℝ)) : Set X := {x | (N : ℝ) < S x}
  have hm (N : Ici (1 : ℝ)) : NullMeasurableSet (tail N) μ :=
    nullMeasurableSet_lt aemeasurable_const hS
  have ht := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ) (l := atTop)
    (F := fun N => (tail N).indicator f) (f := fun _ => 0) f
    (Eventually.of_forall fun N => hf.indicator₀ (hm N))
    (Eventually.of_forall fun N => ae_of_all _ fun x => Set.indicator_le_self' (fun _ _ =>
        zero_le) x)
    hfin (ae_of_all _ fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (⟨max 1 (S x), le_max_left _ _⟩ : Ici (1 : ℝ))]
        with N hN
      exact (Set.indicator_of_notMem
        (show x ∉ tail N from not_lt_of_ge ((le_max_right 1 (S x)).trans hN)) f).symm)
  simpa only [lintegral_zero, lintegral_indicator₀ (hm _), tail] using ht

/-- `lem:integr#step3`: the normalized band energy is bounded by
twice the tail of the weighted energy on `K ∩ {S > N}` and tends to zero. Here `S` is real-valued.
-/
theorem lem_integr.step3 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (I : ℕ) (hI : 2 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
    (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (_hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (m : Radon.LocalSigned Q) (_hm : IsLocalFluxLimitMeasure Q mSeq m)
    (_hpolar : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKQ : K ⊆ (Q' : Set (Fin n → ℝ))) :
    let S := ratioS v₁ v₂ cStar
    let R := fun x => len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
      len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn
    let P := fun x => len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p
    IntegrableOn (fun x => R x / S x) K →
    IntegrableOn (fun x => P x / S x) K →
    (∀ N : Ici (1 : ℝ), ENNReal.ofReal (1 / (N : ℝ)) *
        (∫⁻ x in K ∩ ratioBand Q' v₁ v₂ cStar N N.property,
          ENNReal.ofReal (len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p +
            len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
            len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn)) ≤
        2 * ∫⁻ x in K ∩ {x | (N : ℝ) < S x}, ENNReal.ofReal ((P x + R x) / S x)) ∧
    Tendsto (fun N : Ici (1 : ℝ) => ENNReal.ofReal (1 / (N : ℝ)) *
        ∫⁻ x in K ∩ ratioBand Q' v₁ v₂ cStar N N.property,
          ENNReal.ofReal (len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p +
            len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
            len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn))
      atTop (𝓝 0) := by
  dsimp only
  intro hR hP
  let S := ratioS v₁ v₂ cStar
  let P := fun x => len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p
  let e₁ := fun x => len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn
  let e₂ := fun x => len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn
  let f := fun x => (P x + (e₁ x + e₂ x)) / S x
  have hf : IntegrableOn f K := by
    convert hP.add hR using 1
    funext x
    exact add_div _ _ _
  have hKQ₀ : K ⊆ (Q : Set (Fin n → ℝ)) :=
    hKQ.trans (subset_closure.trans hset.closure_subset)
  obtain ⟨hu, hv⟩ := hset.gradients (p - 1) (by linarith) (sStar_spec n p hp hpn).1
  have hS : AEMeasurable S (volume.restrict K) :=
    (memLp_of_isCompact hu.1 hK hKQ₀).aemeasurable.add (memLp_of_isCompact hv.1 hK
        hKQ₀).aemeasurable
  have htail (N : Ici (1 : ℝ)) :
      NullMeasurableSet {x | (N : ℝ) < S x} (volume.restrict K) :=
    nullMeasurableSet_lt aemeasurable_const hS
  have hlim := lintegral_tail_tendsto_zero hS hf.aemeasurable.ennreal_ofReal
    ((lintegral_ofReal_le_lintegral_eNorm f).trans_lt hf.2).ne
  have hlim' : Tendsto (fun N : Ici (1 : ℝ) =>
      2 * ∫⁻ x in K ∩ {x | (N : ℝ) < S x}, ENNReal.ofReal (f x)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) hlim (Or.inr (by simp))
    simp only [mul_zero] at this
    convert this using 2
    rw [Measure.restrict_restrict₀ (htail _), inter_comm]
  have hbound (N : Ici (1 : ℝ)) :
      ENNReal.ofReal (1 / (N : ℝ)) *
        (∫⁻ x in K ∩ ratioBand Q' v₁ v₂ cStar N N.property,
          ENNReal.ofReal (P x + e₁ x + e₂ x)) ≤
        2 * ∫⁻ x in K ∩ {x | (N : ℝ) < S x}, ENNReal.ofReal (f x) := by
    let B := K ∩ ratioBand Q' v₁ v₂ cStar N N.property
    have hN : 0 < (N : ℝ) := zero_lt_one.trans_le N.property
    have hB : NullMeasurableSet (ratioBand Q' v₁ v₂ cStar N N.property) (volume.restrict K) :=
      (Q'.isOpen.measurableSet.nullMeasurableSet.inter
        ((htail N).inter (nullMeasurableSet_lt hS aemeasurable_const)))
    have hmem : ∀ᵐ x ∂volume.restrict B, x ∈ ratioBand Q' v₁ v₂ cStar N N.property := by
      rw [show B = ratioBand Q' v₁ v₂ cStar N N.property ∩ K from inter_comm _ _,
        ← Measure.restrict_restrict₀ hB]
      exact ae_restrict_mem₀ hB
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    · refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (fun _ hx => ⟨hx.1, hx.2.2.1⟩))
      filter_upwards [hmem] with x hx
      have hpos : 0 < S x := hN.trans hx.2.1
      have hfac : 1 / (N : ℝ) ≤ 2 / S x := by
        apply (div_le_div_iff₀ hN hpos).2
        linarith [hx.2.2]
      rw [← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2 / S x) * (P x + e₁ x + e₂ x) := mul_le_mul_of_nonneg_right hfac
          (add_nonneg (add_nonneg (Real.rpow_nonneg (len_nonneg _) _)
            (Real.rpow_nonneg (len_nonneg _) _)) (Real.rpow_nonneg (len_nonneg _) _))
        _ = _ := by dsimp [f]; ring
  exact ⟨hbound, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim' (fun _ => zero_le) hbound⟩

end PLaplace.Paper

end
