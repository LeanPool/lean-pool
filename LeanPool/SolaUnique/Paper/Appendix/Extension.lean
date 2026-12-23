/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
public import LeanPool.SolaUnique.Paper.Prelim.Charts

/-! # Appendix: Extension -/

public section

open MeasureTheory Filter TopologicalSpace Topology
open scoped NNReal ContDiff

namespace PLaplace.Paper

/-- Only the part of the closure missed by the boundary charts needs an interior patch. -/
private theorem exists_extension_interior {n m : ℕ} (Ω : Opens (Fin n → ℝ))
    (hC : IsCompact (closure (Ω : Set (Fin n → ℝ)))) (U : Fin m → Opens (Fin n → ℝ))
    (hcov : frontier (Ω : Set (Fin n → ℝ)) ⊆ ⋃ j, (U j : Set (Fin n → ℝ))) :
    ∃ U₀ : Opens (Fin n → ℝ), closure (U₀ : Set (Fin n → ℝ)) ⊆ Ω ∧
      IsCompact (closure (U₀ : Set (Fin n → ℝ))) ∧
      closure (Ω : Set (Fin n → ℝ)) ⊆ ⋃ i : Option (Fin m), ((i.elim U₀ U : Opens (Fin n → ℝ)) :
          Set (Fin n → ℝ)) := by
  let K := closure (Ω : Set (Fin n → ℝ)) \ ⋃ j, (U j : Set (Fin n → ℝ))
  have hK : IsCompact K := hC.diff (isOpen_iUnion fun j => (U j).isOpen)
  have hKΩ : K ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    exact hx.2 (hcov ⟨hx.1, by rwa [Ω.isOpen.interior_eq]⟩)
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  refine ⟨⟨V, hVo⟩, hVΩ, hVc, fun x hx => ?_⟩
  by_cases hxU : x ∈ ⋃ j, (U j : Set (Fin n → ℝ))
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxU
    exact Set.mem_iUnion.2 ⟨some j, hj⟩
  · exact Set.mem_iUnion.2 ⟨none, hKV ⟨hx, hxU⟩⟩

private theorem weighted_sum_bounds {ι : Type*} [Fintype ι] {c v : ι → ℝ} {a b : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hv : ∀ i, c i ≠ 0 → a ≤ v i ∧ v i ≤ b) :
    (∑ i, c i) * a ≤ ∑ i, c i * v i ∧ (∑ i, c i * v i) ≤ (∑ i, c i) * b := by
  rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : c i = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hv i h).1 (hc i)
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : c i = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hv i h).2 (hc i)

/-- Glue the local Sobolev maps with a smooth partition and keep its common neighborhood. -/
private theorem extension_on_cover {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {ι : Type} [Fintype ι]
    (Ω : Opens (Fin n → ℝ)) (hC : IsCompact (closure (Ω : Set (Fin n → ℝ))))
    (T : ι → Opens (Fin n → ℝ)) (fold : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (hcoverT : closure (Ω : Set (Fin n → ℝ)) ⊆ ⋃ i, (T i : Set (Fin n → ℝ)))
    (P : ∀ i, SobolevSpace Ω p →L[ℝ] SobolevSpace (T i) p)
    (hP : ∀ i w, (P i w).value =ᵐ[volume.restrict (T i : Set (Fin n → ℝ))] fun x => w.value
        (fold i x))
    (hmaps : ∀ i, Set.MapsTo (fold i) (T i : Set (Fin n → ℝ)) (closure (Ω : Set (Fin n → ℝ))))
    (hfix : ∀ i, ∀ x ∈ (T i : Set (Fin n → ℝ)), x ∈ closure (Ω : Set (Fin n → ℝ)) → fold i x = x)
    (hcont : ∀ i, ContinuousOn (fold i) (T i))
    (hnull : ∀ i S, volume S = 0 → volume ((T i : Set (Fin n → ℝ)) ∩ fold i ⁻¹' S) = 0)
    (hfr : volume (frontier (Ω : Set (Fin n → ℝ))) = 0) :
  ∃ (ζ : ι → (Fin n → ℝ) → ℝ) (N : Opens (Fin n → ℝ))
    (E : SobolevSpace Ω p →L[ℝ] SobolevSpace (⊤ : Opens (Fin n → ℝ)) p),
    (∀ i, ContDiff ℝ ∞ (ζ i) ∧ HasCompactSupport (ζ i) ∧ tsupport (ζ i) ⊆ (T i : Set (Fin n → ℝ)) ∧
      ∀ x, 0 ≤ ζ i x) ∧
    (∀ x, ∑ i, ζ i x ≤ 1) ∧ closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧
    (∀ x ∈ N, ∑ i, ζ i x = 1) ∧
    ∀ w : SobolevSpace Ω p,
      (∀ f : (Fin n → ℝ) → ℝ, w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f →
        ∀ᵐ x ∂volume, (E w).value x = ∑ i, ζ i x * f (fold i x)) ∧
      (E w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value ∧
      (∀ f : (Fin n → ℝ) → ℝ, ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) →
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f →
        ∃ F : (Fin n → ℝ) → ℝ, ContinuousOn F N ∧
          F =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (E w).value ∧ Set.EqOn F f (closure (Ω :
              Set (Fin n → ℝ)))) ∧
      ∀ a b : ℝ, (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a ≤ w.value x ∧ w.value x ≤ b) →
        (∀ᵐ x ∂volume.restrict (N : Set (Fin n → ℝ)), a ≤ (E w).value x ∧ (E w).value x ≤ b) ∧
        (∀ᵐ x ∂volume, min a 0 ≤ (E w).value x ∧ (E w).value x ≤ max b 0) := by
  obtain ⟨ζ, δ, hδ, hζsmooth, hζc, hζT, hζnn, hsle, hsum⟩ :=
    X8_weights hC (fun i => (T i : Set (Fin n → ℝ))) (fun i => (T i).isOpen) hcoverT
  let N : Opens (Fin n → ℝ) :=
    ⟨Metric.thickening δ (closure (Ω : Set (Fin n → ℝ))), Metric.isOpen_thickening⟩
  have hN : closure (Ω : Set (Fin n → ℝ)) ⊆ N := Metric.self_subset_thickening hδ _
  obtain ⟨E, hE⟩ := X8_operator Ω p T fold P hP ζ hζsmooth hζc hζT
  have hzero : ∀ i x, x ∉ (T i : Set (Fin n → ℝ)) → ζ i x = 0 :=
    fun i x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hζT i h))
  have hformula (w : SobolevSpace Ω p) (f : (Fin n → ℝ) → ℝ)
      (hf : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f) :
      ∀ᵐ x ∂volume, (E w).value x = ∑ i, ζ i x * f (fold i x) := by
    have ht : ∀ᵐ x ∂volume, ∀ i, x ∈ (T i : Set (Fin n → ℝ)) → w.value (fold i x) = f (fold i x) :=
      ae_all_iff.2 fun i => X8_transfer Ω.isOpen (hmaps i) (hnull i) hfr hf
    filter_upwards [hE w, ht] with x hx htx
    rw [hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x ∈ (T i : Set (Fin n → ℝ))
    · rw [htx i hi]
    · rw [hzero i x hi, zero_mul, zero_mul]
  have hfixsum (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
      (hx : x ∈ closure (Ω : Set (Fin n → ℝ))) : (∑ i, ζ i x * f (fold i x)) = f x := by
    rw [← one_mul (f x), ← hsum x (hN hx), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x ∈ (T i : Set (Fin n → ℝ))
    · rw [hfix i x hi hx]
    · rw [hzero i x hi, zero_mul, zero_mul]
  refine ⟨ζ, N, E, fun i => ⟨hζsmooth i, hζc i, hζT i, hζnn i⟩, hsle, hN, hsum, fun w => ?_⟩
  refine ⟨hformula w, ?_, ?_, ?_⟩
  · rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hE w] with x hx hxΩ
    exact hx.trans (hfixsum w.value x (subset_closure hxΩ))
  · intro f hf hwf
    refine ⟨fun x => ∑ i, ζ i x * f (fold i x), ?_, ae_restrict_of_ae ((hformula w f hwf).mono
        fun _ hx => hx.symm),
      fun x hx => hfixsum f x hx⟩
    refine (continuous_finsetSum _ fun i _ => ?_).continuousOn
    refine continuous_of_tsupport fun x hx => ?_
    have hxT : x ∈ (T i : Set (Fin n → ℝ)) := hζT i (tsupport_mul_subset_left hx)
    exact (hζsmooth i).continuous.continuousAt.mul
      ((hf.comp (hcont i) (hmaps i)).continuousAt ((T i).isOpen.mem_nhds hxT))
  · intro a b hab
    have ht : ∀ᵐ x ∂volume, ∀ i, x ∈ (T i : Set (Fin n → ℝ)) → a ≤ w.value (fold i x) ∧
        w.value (fold i x) ≤ b :=
      ae_all_iff.2 fun i => X8_transfer Ω.isOpen (hmaps i) (hnull i) hfr hab
    have hbounds : ∀ᵐ x ∂volume,
        (∑ i, ζ i x) * a ≤ (E w).value x ∧ (E w).value x ≤ (∑ i, ζ i x) * b := by
      filter_upwards [hE w, ht] with x hx htx
      rw [hx]
      exact weighted_sum_bounds (fun i => hζnn i x)
        (fun i hi => htx i (by by_contra hout; exact hi (hzero i x hout)))
    constructor
    · rw [ae_restrict_iff' N.isOpen.measurableSet]
      filter_upwards [hbounds] with x hx hxN
      simpa only [hsum x hxN, one_mul] using hx
    · filter_upwards [hbounds] with x hx
      have hnonneg : 0 ≤ ∑ i, ζ i x := Finset.sum_nonneg fun i _ => hζnn i x
      constructor
      · calc
          min a 0 ≤ (∑ i, ζ i x) * min a 0 := by
            nlinarith [mul_nonneg (sub_nonneg.2 (hsle x)) (neg_nonneg.2 (min_le_right a 0))]
          _ ≤ (∑ i, ζ i x) * a := mul_le_mul_of_nonneg_left (min_le_left a 0) hnonneg
          _ ≤ (E w).value x := hx.1
      · calc
          (E w).value x ≤ (∑ i, ζ i x) * b := hx.2
          _ ≤ (∑ i, ζ i x) * max b 0 := mul_le_mul_of_nonneg_left (le_max_left b 0) hnonneg
          _ ≤ max b 0 := mul_le_of_le_one_left (le_max_right b 0) (hsle x)

private theorem lipPair_common_bound {n : ℕ}
    {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {L₁ L₂ : ℝ≥0} (h : LipPair Ψ L₁ L₂) : LipPair Ψ (max L₁ L₂) (max L₁ L₂) := by
  constructor
  · intro x hx y hy
    refine le_trans (h.1 x hx y hy) (mul_le_mul_of_nonneg_right ?_ (len_nonneg _))
    exact NNReal.coe_le_coe.mpr (le_max_left L₁ L₂)
  · intro x hx y hy
    refine le_trans (h.2 x hx y hy) (mul_le_mul_of_nonneg_right ?_ (len_nonneg _))
    exact NNReal.coe_le_coe.mpr (le_max_right L₁ L₂)

/-- The chart maps supply bounded local operators and folds that transport a.e. properties. -/
private theorem extension_chart_pieces {k m : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (Ω : Opens (Fin (k + 1) → ℝ))
    (Ψ : Fin m → OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (hcov : frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ j, (Ψ j).target)
    (hsource : ∀ j, (Ψ j).source = (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
      Set (Fin (k + 1) → ℝ)))
    (hlips : ∀ j, ∃ L₁ L₂ : ℝ≥0, LipPair (Ψ j) L₁ L₂)
    (hplus : ∀ j, ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
      Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) = (Ψ j).target ∩ Ω)
    (hzero : ∀ j, ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
      Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) =
        (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) :
    let T (j : Fin m) : Opens (Fin (k + 1) → ℝ) := ⟨(Ψ j).target, (Ψ j).open_target⟩
    let ψ (j : Fin m) (x : Fin (k + 1) → ℝ) := Ψ j (X8_absLast ((Ψ j).symm x))
    ∃ P : ∀ j, SobolevSpace Ω p →L[ℝ] SobolevSpace (T j) p,
      (∀ j w, (P j w).value =ᵐ[volume.restrict (T j : Set (Fin (k + 1) → ℝ))]
        fun x => w.value (ψ j x)) ∧
      (∀ j, Set.MapsTo (ψ j) (T j : Set (Fin (k + 1) → ℝ)) (closure (Ω : Set (Fin (k + 1) → ℝ)))) ∧
      (∀ j, ∀ x ∈ (T j : Set (Fin (k + 1) → ℝ)), x ∈ closure (Ω : Set (Fin (k + 1) → ℝ)) →
        ψ j x = x) ∧
      (∀ j, ContinuousOn (ψ j) (T j)) ∧
      (∀ j S, volume S = 0 → volume ((T j : Set (Fin (k + 1) → ℝ)) ∩ ψ j ⁻¹' S) = 0) ∧
      volume (frontier (Ω : Set (Fin (k + 1) → ℝ))) = 0 := by
  have hlip : ∀ j, ∃ A : ℝ≥0, LipPair (Ψ j) A A := by
    intro j
    obtain ⟨L₁, L₂, h⟩ := hlips j
    exact ⟨max L₁ L₂, lipPair_common_bound h⟩
  choose A hA using hlip
  have hup (j : Fin m) : ⇑(Ψ j) '' ((Ψ j).source ∩ {y | 0 < y (Fin.last k)}) =
      (Ψ j).target ∩ Ω :=
    (congrArg (fun S : Set (Fin (k + 1) → ℝ) => ⇑(Ψ j) '' (S ∩ {y | 0 < y (Fin.last k)}))
      (hsource j)).trans (hplus j)
  have hface (j : Fin m) : ⇑(Ψ j) '' ((Ψ j).source ∩ {y | y (Fin.last k) = 0}) =
      (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) :=
    (congrArg (fun S : Set (Fin (k + 1) → ℝ) => ⇑(Ψ j) '' (S ∩ {y | y (Fin.last k) = 0}))
      (hsource j)).trans (hzero j)
  have habs (j : Fin m) (y : Fin (k + 1) → ℝ) (hy : y ∈ (Ψ j).source) :
      X8_absLast y ∈ (Ψ j).source :=
    (congrArg (fun S => X8_absLast y ∈ S) (hsource j)).mpr
      (X8_absLast_box ((congrArg (fun S => y ∈ S) (hsource j)).mp hy))
  have hR (j : Fin m) : reflectLast ⁻¹' (Ψ j).source = (Ψ j).source :=
    (congrArg (fun S => reflectLast ⁻¹' S) (hsource j)).trans
      (X8_reflect_box.trans (hsource j).symm)
  have hfr : volume (frontier (Ω : Set (Fin (k + 1) → ℝ))) = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      (measure_iUnion_null fun j => X8_geom_frontier (hA j) (hface j))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov hx)
    exact Set.mem_iUnion.2 ⟨j, hj, hx⟩
  choose P hP using fun j : Fin m => X8_chart_piece (k := k) Ω p (Ψ j) (A j) (hA j) (hR j) (hup j)
  exact ⟨P, hP, fun j => X8_geom_maps (habs j) (hup j) (hface j),
    fun j => X8_geom_fix (hup j) (hface j), fun j => X8_geom_cont (habs j),
    fun j => X8_geom_null (hA j) (habs j), hfr⟩

/-- Add one interior restriction to the chart operators before applying the partition. -/
private theorem extension_add_interior {n m : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (Ω U₀ : Opens (Fin n → ℝ)) (hC : IsCompact (closure (Ω : Set (Fin n → ℝ))))
    (hU₀ : closure (U₀ : Set (Fin n → ℝ)) ⊆ Ω)
    (U : Fin m → Opens (Fin n → ℝ)) (ψ : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (hcover : closure (Ω : Set (Fin n → ℝ)) ⊆
      ⋃ i : Option (Fin m), ((i.elim U₀ U : Opens (Fin n → ℝ)) : Set (Fin n → ℝ)))
    (Pchart : ∀ j, SobolevSpace Ω p →L[ℝ] SobolevSpace (U j) p)
    (hPchart : ∀ j w, (Pchart j w).value =ᵐ[volume.restrict (U j : Set (Fin n → ℝ))]
      fun x => w.value (ψ j x))
    (hmapsChart : ∀ j, Set.MapsTo (ψ j) (U j : Set (Fin n → ℝ)) (closure (Ω : Set (Fin n → ℝ))))
    (hfixChart : ∀ j, ∀ x ∈ (U j : Set (Fin n → ℝ)), x ∈ closure (Ω : Set (Fin n → ℝ)) → ψ j x = x)
    (hcontChart : ∀ j, ContinuousOn (ψ j) (U j))
    (hnullChart : ∀ j S, volume S = 0 → volume ((U j : Set (Fin n → ℝ)) ∩ ψ j ⁻¹' S) = 0)
    (hfr : volume (frontier (Ω : Set (Fin n → ℝ))) = 0) :
    let T : Option (Fin m) → Opens (Fin n → ℝ) := fun i => i.elim U₀ U
    let fold : Option (Fin m) → (Fin n → ℝ) → (Fin n → ℝ) := fun i => i.elim id ψ
    ∃ (ζ : Option (Fin m) → (Fin n → ℝ) → ℝ) (N : Opens (Fin n → ℝ))
      (E : SobolevSpace Ω p →L[ℝ] SobolevSpace (⊤ : Opens (Fin n → ℝ)) p),
      (∀ i, ContDiff ℝ ∞ (ζ i) ∧ HasCompactSupport (ζ i) ∧ tsupport (ζ i) ⊆ (T i : Set (Fin n →
          ℝ)) ∧
        ∀ x, 0 ≤ ζ i x) ∧
      (∀ x, ∑ i, ζ i x ≤ 1) ∧ closure (Ω : Set (Fin n → ℝ)) ⊆ N ∧
      (∀ x ∈ N, ∑ i, ζ i x = 1) ∧
      ∀ w : SobolevSpace Ω p,
        (∀ f : (Fin n → ℝ) → ℝ, w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f →
          ∀ᵐ x ∂volume, (E w).value x = ∑ i, ζ i x * f (fold i x)) ∧
        (E w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value ∧
        (∀ f : (Fin n → ℝ) → ℝ, ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) →
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f →
          ∃ F : (Fin n → ℝ) → ℝ, ContinuousOn F N ∧
            F =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (E w).value ∧ Set.EqOn F f (closure (Ω :
                Set (Fin n → ℝ)))) ∧
        ∀ a b : ℝ, (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a ≤ w.value x ∧ w.value x ≤ b) →
          (∀ᵐ x ∂volume.restrict (N : Set (Fin n → ℝ)), a ≤ (E w).value x ∧ (E w).value x ≤ b) ∧
          (∀ᵐ x ∂volume, min a 0 ≤ (E w).value x ∧ (E w).value x ≤ max b 0) := by
  let T (i : Option (Fin m)) := i.elim U₀ U
  let fold (i : Option (Fin m)) := i.elim id ψ
  have hU₀sub : (U₀ : Set (Fin n → ℝ)) ⊆ Ω := subset_closure.trans hU₀
  obtain ⟨ρ, hρ⟩ := exists_sobolev_restrict (U := Ω) (V := U₀) hU₀sub p
  let P (i : Option (Fin m)) : SobolevSpace Ω p →L[ℝ] SobolevSpace (T i) p :=
    match i with
    | none => ρ
    | some j => Pchart j
  refine @extension_on_cover n p ‹Fact (1 ≤ p)› (Option (Fin m)) inferInstance Ω hC T fold
      hcover P ?_ ?_ ?_ ?_ ?_ hfr
  · rintro (_ | j) w
    · exact hρ w
    · exact hPchart j w
  · rintro (_ | j)
    · exact hU₀sub.trans subset_closure
    · exact hmapsChart j
  · rintro (_ | j)
    · exact fun _ _ _ => rfl
    · exact hfixChart j
  · rintro (_ | j)
    · exact continuousOn_id
    · exact hcontChart j
  · rintro (_ | j) S hS
    · exact measure_mono_null Set.inter_subset_right hS
    · exact hnullChart j S hS

/-- Add the restriction to the relatively compact interior patch to the reflected chart pieces. -/
private theorem extension_with_interior {k m : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (Ω U₀ : Opens (Fin (k + 1) → ℝ))
    (Ψ : Fin m → OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (hC : IsCompact (closure (Ω : Set (Fin (k + 1) → ℝ))))
    (hU₀ : closure (U₀ : Set (Fin (k + 1) → ℝ)) ⊆ Ω)
    (hcov : frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ j, (Ψ j).target)
    (hsource : ∀ j, (Ψ j).source = (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
      Set (Fin (k + 1) → ℝ)))
    (hlips : ∀ j, ∃ L₁ L₂ : ℝ≥0, LipPair (Ψ j) L₁ L₂)
    (hplus : ∀ j, ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
      Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) = (Ψ j).target ∩ Ω)
    (hzero : ∀ j, ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
      Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) =
        (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)))
    (hcover : closure (Ω : Set (Fin (k + 1) → ℝ)) ⊆
      ⋃ i : Option (Fin m), ((i.elim U₀ (fun j => ⟨(Ψ j).target, (Ψ j).open_target⟩) :
        Opens (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ))) :
    let U : Option (Fin m) → Opens (Fin (k + 1) → ℝ) :=
      fun i => i.elim U₀ (fun j => ⟨(Ψ j).target, (Ψ j).open_target⟩)
    let fold : Option (Fin m) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
      fun i => i.elim id (fun j x => Ψ j (X8_absLast ((Ψ j).symm x)))
    ∃ (ζ : Option (Fin m) → (Fin (k + 1) → ℝ) → ℝ) (N : Opens (Fin (k + 1) → ℝ))
      (E : SobolevSpace Ω p →L[ℝ] SobolevSpace (⊤ : Opens (Fin (k + 1) → ℝ)) p),
      (∀ i, ContDiff ℝ ∞ (ζ i) ∧ HasCompactSupport (ζ i) ∧ tsupport (ζ i) ⊆ U i ∧
        ∀ x, 0 ≤ ζ i x) ∧
      (∀ x, ∑ i, ζ i x ≤ 1) ∧ closure (Ω : Set (Fin (k + 1) → ℝ)) ⊆ N ∧
      (∀ x ∈ N, ∑ i, ζ i x = 1) ∧
      ∀ w : SobolevSpace Ω p,
        (∀ f : (Fin (k + 1) → ℝ) → ℝ, w.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] f →
          ∀ᵐ x ∂volume, (E w).value x = ∑ i, ζ i x * f (fold i x)) ∧
        (E w).value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] w.value ∧
        (∀ f : (Fin (k + 1) → ℝ) → ℝ, ContinuousOn f (closure (Ω : Set (Fin (k + 1) → ℝ))) →
          w.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] f →
          ∃ F : (Fin (k + 1) → ℝ) → ℝ, ContinuousOn F N ∧
            F =ᵐ[volume.restrict (N : Set (Fin (k + 1) → ℝ))] (E w).value ∧ Set.EqOn F f
                (closure (Ω : Set (Fin (k + 1) → ℝ)))) ∧
        ∀ a b : ℝ, (∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)), a ≤ w.value x ∧ w.value x
            ≤ b) →
          (∀ᵐ x ∂volume.restrict (N : Set (Fin (k + 1) → ℝ)), a ≤ (E w).value x ∧ (E w).value x
              ≤ b) ∧
          (∀ᵐ x ∂volume, min a 0 ≤ (E w).value x ∧ (E w).value x ≤ max b 0) := by
  let U (j : Fin m) : Opens (Fin (k + 1) → ℝ) := ⟨(Ψ j).target, (Ψ j).open_target⟩
  let ψ (j : Fin m) (x : Fin (k + 1) → ℝ) := Ψ j (X8_absLast ((Ψ j).symm x))
  have hpieces := @extension_chart_pieces k m p ‹Fact (1 ≤ p)› Ω Ψ hcov hsource hlips hplus hzero
  rcases hpieces with ⟨Pchart, hPchart, hmapsChart, hfixChart, hcontChart, hnullChart, hfr⟩
  exact @extension_add_interior (k + 1) m p ‹Fact (1 ≤ p)› Ω U₀ hC hU₀ U ψ hcover
    Pchart hPchart hmapsChart hfixChart hcontChart hnullChart hfr

/-- `eq:extension`. The same reflected, weighted extension serves all
Sobolev inputs. The boundary charts are given, as in the manuscript; `eq_charts` provides them.
The index `none` is the interior patch. In each boundary chart, `X8_absLast` leaves
the upper half and the face fixed and uses `reflectLast` on the lower half. The a.e. formula is
independent of the representative used on the domain. -/
theorem eq_extension {k : ℕ} {p : ℝ} (Ω : Opens (Fin (k + 1) → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (_hc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (_hL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (hp : 2 < p) (_hpn : p < ((k + 1 : ℕ) : ℝ)) {m : ℕ}
    (Ψ : Fin m → OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (hcov : frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ j, (Ψ j).target)
    (hchart : ∀ j,
      let Q : Set (Fin (k + 1) → ℝ) := openBox (n := k + 1) (fun _ => -1) (fun _ => 1)
      (Ψ j).source = Q ∧ (∃ L₁ L₂ : ℝ≥0, LipPair (Ψ j) L₁ L₂) ∧
        ⇑(Ψ j) '' (Q ∩ {y | 0 < y (Fin.last k)}) = (Ψ j).target ∩ Ω ∧
        ⇑(Ψ j) '' (Q ∩ {y | y (Fin.last k) = 0}) =
          (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) ∧
        ⇑(Ψ j) '' (Q ∩ {y | y (Fin.last k) < 0}) =
          (Ψ j).target \ closure (Ω : Set (Fin (k + 1) → ℝ))) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    ∃ U₀ : Opens (Fin (k + 1) → ℝ),
      closure (U₀ : Set (Fin (k + 1) → ℝ)) ⊆ Ω ∧ IsCompact (closure (U₀ : Set (Fin (k + 1) → ℝ))) ∧
      let U : Option (Fin m) → Opens (Fin (k + 1) → ℝ) :=
        fun i => i.elim U₀ (fun j => ⟨(Ψ j).target, (Ψ j).open_target⟩)
      let fold : Option (Fin m) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
        fun i => i.elim id (fun j x => Ψ j (X8_absLast ((Ψ j).symm x)))
      closure (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ i, (U i : Set (Fin (k + 1) → ℝ)) ∧
      ∃ (ζ : Option (Fin m) → (Fin (k + 1) → ℝ) → ℝ) (N : Opens (Fin (k + 1) → ℝ))
        (E : SobolevSpace Ω p →L[ℝ] SobolevSpace (⊤ : Opens (Fin (k + 1) → ℝ)) p),
        (∀ i, ContDiff ℝ ∞ (ζ i) ∧ HasCompactSupport (ζ i) ∧ tsupport (ζ i) ⊆ U i ∧
          ∀ x, 0 ≤ ζ i x) ∧
        (∀ x, ∑ i, ζ i x ≤ 1) ∧ closure (Ω : Set (Fin (k + 1) → ℝ)) ⊆ N ∧
        (∀ x ∈ N, ∑ i, ζ i x = 1) ∧
        ∀ w : SobolevSpace Ω p,
          (∀ f : (Fin (k + 1) → ℝ) → ℝ, w.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] f →
            ∀ᵐ x ∂volume, (E w).value x = ∑ i, ζ i x * f (fold i x)) ∧
          (E w).value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] w.value ∧
          (∀ f : (Fin (k + 1) → ℝ) → ℝ, ContinuousOn f (closure (Ω : Set (Fin (k + 1) → ℝ))) →
            w.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] f →
            ∃ F : (Fin (k + 1) → ℝ) → ℝ, ContinuousOn F N ∧
              F =ᵐ[volume.restrict (N : Set (Fin (k + 1) → ℝ))] (E w).value ∧ Set.EqOn F f
                  (closure (Ω : Set (Fin (k + 1) → ℝ)))) ∧
          ∀ a b : ℝ, (∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)), a ≤ w.value x ∧ w.value
              x ≤ b) →
            (∀ᵐ x ∂volume.restrict (N : Set (Fin (k + 1) → ℝ)), a ≤ (E w).value x ∧ (E w).value
                x ≤ b) ∧
            (∀ᵐ x ∂volume, min a 0 ≤ (E w).value x ∧ (E w).value x ≤ max b 0) := by
  let hpFact : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  have hC : IsCompact (closure (Ω : Set (Fin (k + 1) → ℝ))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  let targets (j : Fin m) : Opens (Fin (k + 1) → ℝ) := ⟨(Ψ j).target, (Ψ j).open_target⟩
  have hinterior := @exists_extension_interior (k + 1) m Ω hC targets hcov
  rcases hinterior with ⟨U₀, hU₀, hU₀c, hcover⟩
  refine ⟨U₀, hU₀, hU₀c, hcover, ?_⟩
  have hfinish := @extension_with_interior k m p hpFact Ω U₀ Ψ hC hU₀ hcov
  specialize hfinish (fun j => (hchart j).1)
  specialize hfinish (fun j => (hchart j).2.1)
  specialize hfinish (fun j => (hchart j).2.2.1)
  specialize hfinish (fun j => (hchart j).2.2.2.1)
  exact hfinish hcover

end PLaplace.Paper

end
