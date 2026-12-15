/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Data.Finset.Sort

/-! Finite minima with independent prices and perturbations. -/

public section

open MeasureTheory Set Filter

namespace FPPCurvature

theorem bm_exists_minimum {I : Type*} [Finite I] [Nonempty I] (f : I → ℝ) :
    ∃ i, (⨅ j, f j) = f i := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  exact ⟨i, le_antisymm (ciInf_le (Finite.bddBelow_range _) i)
    (le_ciInf fun j => hi j (Finset.mem_univ _))⟩

theorem bm_abs_sub_minima_le {I : Type*} [Finite I] [Nonempty I]
    (f g : I → ℝ) {a : ℝ} (h : ∀ i, |f i - g i| ≤ a) :
    |(⨅ i, f i) - ⨅ i, g i| ≤ a := by
  obtain ⟨i, hi⟩ := bm_exists_minimum f
  obtain ⟨j, hj⟩ := bm_exists_minimum g
  have hf := ciInf_le (Finite.bddBelow_range f) j
  have hg := ciInf_le (Finite.bddBelow_range g) i
  rw [hi] at hf
  rw [hj] at hg
  rw [hi, hj]
  exact abs_le.mpr ⟨by linarith only [hg, (abs_le.mp (h i)).1],
    by linarith only [hf, (abs_le.mp (h j)).2]⟩

theorem bm_integrable_minimum {I Ω : Type*} [Finite I] [Nonempty I] [MeasurableSpace Ω]
    {ρ : Measure Ω} {f : I → Ω → ℝ} (hf : ∀ i, Integrable (f i) ρ) :
    Integrable (fun z => ⨅ i, f i z) ρ := by
  classical
  let := Fintype.ofFinite I
  let g (z : Ω) := ∑ i, |f i z|
  have hg : Integrable g ρ := integrable_finsetSum _ (fun i _ => (hf i).abs)
  refine hg.mono' ?_ (ae_of_all _ ?_)
  · exact (AEMeasurable.iInf (fun i => (hf i).aemeasurable)).aestronglyMeasurable
  · intro z
    obtain ⟨i, hi⟩ := bm_exists_minimum (fun i => f i z)
    rw [hi, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (f j z)) (Finset.mem_univ i)

theorem bm_abs_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f g a : Ω → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ) (ha : Integrable a ρ)
    (h : ∀ᵐ z ∂ρ, |f z - g z| ≤ a z) :
    |(∫ z, f z ∂ρ) - ∫ z, g z ∂ρ| ≤ ∫ z, a z ∂ρ := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hf.sub hg).abs ha h)

theorem bm_integral_compare_rounded {I J Ω A B : Type*} [Finite I] [Nonempty I]
    [Finite J] [Nonempty J] [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) (ρ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (r : I → J) (hr : Function.Surjective r) (K : I → Ω → ℝ)
    (F : I → A → ℝ) (G : I → B → ℝ)
    (F' : J → A → ℝ) (G' : J → B → ℝ)
    (hK : ∀ i, Integrable (K i) P)
    (hF : ∀ i, Integrable (F i) ρ) (hG : ∀ i, Integrable (G i) ν)
    (hF' : ∀ j, Integrable (F' j) ρ) (hG' : ∀ j, Integrable (G' j) ν)
    (ΔF : A → ℝ) (ΔG : B → ℝ) (hΔF : Integrable ΔF ρ) (hΔG : Integrable ΔG ν)
    (hf : ∀ᵐ z ∂ρ, ∀ i, |F i z - F' (r i) z| ≤ ΔF z)
    (hg : ∀ᵐ z ∂ν, ∀ i, |G i z - G' (r i) z| ≤ ΔG z)
    {ε : ℝ}
    (hcmp : ∀ u : J → ℝ, |(∫ z, ⨅ j, (u j + F' j z) ∂ρ) -
      ∫ z, ⨅ j, (u j + G' j z) ∂ν| ≤ ε) :
    |(∫ z, ⨅ i, (K i z.1 + F i z.2) ∂(P.prod ρ)) -
      ∫ z, ⨅ i, (K i z.1 + G i z.2) ∂(P.prod ν)| ≤
        (∫ z, ΔF z ∂ρ) + ε + ∫ z, ΔG z ∂ν := by
  classical
  let roundedF (z : Ω × A) := ⨅ i, (K i z.1 + F' (r i) z.2)
  let roundedG (z : Ω × B) := ⨅ i, (K i z.1 + G' (r i) z.2)
  have hIF : Integrable roundedF (P.prod ρ) :=
    bm_integrable_minimum fun i => ((hK i).comp_fst ρ).add ((hF' (r i)).comp_snd P)
  have hIG : Integrable roundedG (P.prod ν) :=
    bm_integrable_minimum fun i => ((hK i).comp_fst ν).add ((hG' (r i)).comp_snd P)
  have herrF : |(∫ z, ⨅ i, (K i z.1 + F i z.2) ∂(P.prod ρ)) -
      ∫ z, roundedF z ∂(P.prod ρ)| ≤ ∫ z, ΔF z ∂ρ := by
    have hh := bm_abs_integral_sub_le
      (bm_integrable_minimum (f := fun i (z : Ω × A) => K i z.1 + F i z.2)
        (fun i => ((hK i).comp_fst ρ).add ((hF i).comp_snd P)))
      hIF (hΔF.comp_snd P) ?_
    · simpa only [integral_fun_snd, probReal_univ, one_smul] using hh
    · filter_upwards [(measurePreserving_snd (μ := P) (ν := ρ)).quasiMeasurePreserving.ae hf] with
        z hz
      apply bm_abs_sub_minima_le
      intro i
      simpa only [add_sub_add_left_eq_sub] using hz i
  have herrG : |(∫ z, ⨅ i, (K i z.1 + G i z.2) ∂(P.prod ν)) -
      ∫ z, roundedG z ∂(P.prod ν)| ≤ ∫ z, ΔG z ∂ν := by
    have hh := bm_abs_integral_sub_le
      (bm_integrable_minimum (f := fun i (z : Ω × B) => K i z.1 + G i z.2)
        (fun i => ((hK i).comp_fst ν).add ((hG i).comp_snd P)))
      hIG (hΔG.comp_snd P) ?_
    · simpa only [integral_fun_snd, probReal_univ, one_smul] using hh
    · have hgProd := (measurePreserving_snd (μ := P) (ν := ν)).quasiMeasurePreserving.ae hg
      filter_upwards [hgProd] with z hz
      apply bm_abs_sub_minima_le
      intro i
      simpa only [add_sub_add_left_eq_sub] using hz i
  let u (ω : Ω) (j : J) := ⨅ i : {i // r i = j}, K i ω
  have regroup (ω : Ω) (b : J → ℝ) :
      (⨅ i, (K i ω + b (r i))) = ⨅ j, (u ω j + b j) := by
    have fiber (j : J) : ∃ i : {i // r i = j}, u ω j = K i ω := by
      let : Nonempty {i // r i = j} := ⟨⟨(hr j).choose, (hr j).choose_spec⟩⟩
      exact bm_exists_minimum _
    apply le_antisymm
    · apply le_ciInf
      intro j
      obtain ⟨i, hi⟩ := fiber j
      rw [hi]
      simpa only [i.property] using
        (ciInf_le (Finite.bddBelow_range (fun i => K i ω + b (r i))) i.val)
    · apply le_ciInf
      intro i
      apply (ciInf_le (Finite.bddBelow_range _) (r i)).trans
      exact add_le_add_left (ciInf_le (Finite.bddBelow_range
        (fun j : {j // r j = r i} => K j ω)) ⟨i, rfl⟩) _
  have hround : |(∫ z, roundedF z ∂(P.prod ρ)) - ∫ z, roundedG z ∂(P.prod ν)| ≤ ε := by
    rw [integral_prod _ hIF, integral_prod _ hIG]
    have hh := bm_abs_integral_sub_le hIF.integral_prod_left hIG.integral_prod_left
      (integrable_const ε) ?_
    · simpa only [integral_const, probReal_univ, one_smul] using hh
    · apply ae_of_all
      intro ω
      change |(∫ z, (⨅ i, (K i ω + F' (r i) z)) ∂ρ) -
        ∫ z, (⨅ i, (K i ω + G' (r i) z)) ∂ν| ≤ ε
      rw [integral_congr_ae (ae_of_all ρ fun z => regroup ω (fun j => F' j z)),
        integral_congr_ae (ae_of_all ν fun z => regroup ω (fun j => G' j z))]
      exact hcmp (u ω)
  have h := abs_sub_le
    (∫ z, ⨅ i, (K i z.1 + F i z.2) ∂(P.prod ρ))
    (∫ z, roundedF z ∂(P.prod ρ))
    (∫ z, ⨅ i, (K i z.1 + G i z.2) ∂(P.prod ν))
  have h' := abs_sub_le (∫ z, roundedF z ∂(P.prod ρ))
    (∫ z, roundedG z ∂(P.prod ν))
    (∫ z, ⨅ i, (K i z.1 + G i z.2) ∂(P.prod ν))
  rw [abs_sub_comm (∫ z, roundedG z ∂(P.prod ν))] at h'
  linarith only [h, h', herrF, herrG, hround]

end FPPCurvature
