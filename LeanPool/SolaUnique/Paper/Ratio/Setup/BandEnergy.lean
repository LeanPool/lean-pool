/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.UVS
import LeanPool.SolaUnique.Paper.Flux.Super.LinearEnergy
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Band energy of the two gradients (`lem:setup#band-energy`)

Clause (i) of Lemma `lem:setup`: "For every
compact set `K ⊂ Q'` there exists a constant `C_K` such that
`∫_{K ∩ {S < 2H}} 𝒢^p dx ≤ C_K H` holds for all `H ≥ 1`."

The clause (i) of `lem_setup`, word for word, in the setting `IsRatioSetting` (`eq:UVS`). It
is stated with the lower Lebesgue integral, so that it includes the finiteness of the integral.
`C_K` is chosen after `K` and before `H`.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace PLaplace.Paper

/-- `lem:setup#band-energy`: in the setting `eq:UVS`, for every compact
`K ⊂ Q'` there is `C_K` with `∫_{K ∩ {S < 2H}} 𝒢^p dx ≤ C_K H` for all `H ≥ 1`. -/
theorem lem_setup.band_energy {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ)
    (hI : 2 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar) :
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
      ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H →
        ∫⁻ x in K ∩ {x | ratioS v₁ v₂ cStar x < 2 * H},
            ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p) ≤ ENNReal.ofReal (C * H) := by
  intro K hK hKQ'
  have hp1 : 1 ≤ p := by linarith
  have hs : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  have hKQ := hKQ'.trans (subset_closure.trans hset.closure_subset)
  obtain ⟨C₁, _, he₁⟩ :=
    lem_super.linear_energy Q p hp hpn b I (by omega) mSeq vSeq hset.localFlux hset.nonneg
      ⟨0, by omega⟩ v₁ H₁ hset.limit₁ K hK hKQ
  obtain ⟨C₂, _, he₂⟩ :=
    lem_super.linear_energy Q p hp hpn b I (by omega) mSeq vSeq hset.localFlux hset.nonneg
      ⟨1, by omega⟩ v₂ H₂ hset.limit₂ K hK hKQ
  obtain ⟨_, _, hv₁, _⟩ := hset.limit₁
  obtain ⟨_, _, hv₂, _⟩ := hset.limit₂
  let c : ℝ := (2 : ℝ) ^ (p - 1)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  let C := max C₁ 0 + max C₂ 0
  have hC : 0 ≤ C := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨c * C * (2 + |cStar|), ?_⟩
  intro H hH
  let k := 2 * H + |cStar|
  have hk : 0 < k := by dsimp [k]; linarith [abs_nonneg cStar]
  let g₁ := fun x => if |v₁ x| < k then H₁ x else 0
  let g₂ := fun x => if |v₂ x| < k then H₂ x else 0
  let f₁ := fun x => len (g₁ x) ^ p
  let f₂ := fun x => len (g₂ x) ^ p
  obtain ⟨hf₁, hi₁⟩ :=
    he₁ k hk g₁ (trunc_locJet le_rfl k hk (hv₁ 1 le_rfl hs).1)
  obtain ⟨hf₂, hi₂⟩ :=
    he₂ k hk g₂ (trunc_locJet le_rfl k hk (hv₂ 1 le_rfl hs).1)
  have hS : AEMeasurable (ratioS v₁ v₂ cStar) (volume.restrict (Q' : Set (Fin n → ℝ))) := by
    obtain ⟨hU, hV⟩ := hset.gradients 1 le_rfl hs
    exact (hU.1 Q' hset.compact_closure hset.closure_subset).aemeasurable.add
      (hV.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  let A := K ∩ {x | ratioS v₁ v₂ cStar x < 2 * H}
  have hAK : A ⊆ K := inter_subset_left
  have hAQ' := hAK.trans hKQ'
  have hA : NullMeasurableSet A (volume.restrict (Q' : Set (Fin n → ℝ))) :=
    hK.isClosed.measurableSet.nullMeasurableSet.inter
      (nullMeasurableSet_lt hS aemeasurable_const)
  have hxA : ∀ᵐ x ∂volume.restrict A, x ∈ A := by
    rw [← Measure.restrict_restrict_of_subset hAQ']
    exact ae_restrict_mem₀ hA
  have hpoint : ∀ᵐ x ∂volume.restrict A,
      ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p) ≤
        ENNReal.ofReal (c * (f₁ x + f₂ x)) := by
    filter_upwards [hxA, ae_restrict_of_ae_restrict_of_subset hAQ' hset.ae_bounds] with x hx hb
    have hlt : ratioS v₁ v₂ cStar x < 2 * H := hx.2
    have hv₁' : |v₁ x| < k := by
      have hU : 1 ≤ v₁ x + cStar := hb.1
      have hV : 1 ≤ v₂ x + cStar := hb.2.1
      change v₁ x + cStar + (v₂ x + cStar) < 2 * H at hlt
      exact abs_lt.mpr ⟨by dsimp [k]; linarith [le_abs_self cStar],
        by dsimp [k]; linarith [neg_abs_le cStar]⟩
    have hv₂' : |v₂ x| < k := by
      have hU : 1 ≤ v₁ x + cStar := hb.1
      have hV : 1 ≤ v₂ x + cStar := hb.2.1
      change v₁ x + cStar + (v₂ x + cStar) < 2 * H at hlt
      exact abs_lt.mpr ⟨by dsimp [k]; linarith [le_abs_self cStar],
        by dsimp [k]; linarith [neg_abs_le cStar]⟩
    apply ENNReal.ofReal_le_ofReal
    simp only [f₁, f₂, g₁, g₂, ite_eq_left hv₁', ite_eq_left hv₂', ratioGradSum, ratioXi,
        ratioZeta, c]
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      ⟨len (H₁ x), len_nonneg _⟩ ⟨len (H₂ x), len_nonneg _⟩ hp1
  have hint : IntegrableOn (fun x => c * (f₁ x + f₂ x)) K :=
    (hf₁.add hf₂).const_mul c
  have hnn : 0 ≤ᵐ[volume.restrict K] fun x => c * (f₁ x + f₂ x) :=
    Eventually.of_forall fun x => mul_nonneg hc (add_nonneg
      (Real.rpow_nonneg (len_nonneg _) _) (Real.rpow_nonneg (len_nonneg _) _))
  calc
    (∫⁻ x in A, ENNReal.ofReal (ratioGradSum H₁ H₂ x ^ p)) ≤
        ∫⁻ x in A, ENNReal.ofReal (c * (f₁ x + f₂ x)) := lintegral_mono_ae hpoint
    _ ≤ ∫⁻ x in K, ENNReal.ofReal (c * (f₁ x + f₂ x)) :=
      lintegral_mono' (Measure.restrict_mono hAK le_rfl) le_rfl
    _ = ENNReal.ofReal (c * ((∫ x in K, f₁ x) + (∫ x in K, f₂ x))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul, integral_add hf₁ hf₂]
    _ ≤ ENNReal.ofReal (c * C * (2 + |cStar|) * H) := by
      apply ENNReal.ofReal_le_ofReal
      have hI₁ : ∫ x in K, f₁ x ≤ max C₁ 0 * k :=
        hi₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hk.le)
      have hI₂ : ∫ x in K, f₂ x ≤ max C₂ 0 * k :=
        hi₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hk.le)
      have hheight : k ≤ (2 + |cStar|) * H := by
        dsimp [k]
        nlinarith [mul_nonneg (abs_nonneg cStar) (sub_nonneg.mpr hH)]
      calc
        c * ((∫ x in K, f₁ x) + (∫ x in K, f₂ x)) ≤ c * (C * k) :=
          mul_le_mul_of_nonneg_left (by
            dsimp [C]
            rw [add_mul]
            exact add_le_add hI₁ hI₂) hc
        _ ≤ c * (C * ((2 + |cStar|) * H)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hheight hC) hc
        _ = c * C * (2 + |cStar|) * H := by ring

end PLaplace.Paper

end
