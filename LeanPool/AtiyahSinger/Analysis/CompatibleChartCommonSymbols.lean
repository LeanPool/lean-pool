/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CompatibleChartLocalizedSymbol

import LeanPool.AtiyahSinger.Geometry.AtlasSectionMaps
import LeanPool.AtiyahSinger.Geometry.ChartLocalization

/-!
# Common full symbols for compatible chart operators

Public module ID: M0367.

A finite family of complete Fourier actions in compatible charts admits one
common raw-chart localization. All members keep the same scalar cutoff,
original input and output frames and full quantization. Their lower-order
remainders compare with the specified intrinsic fiber symbols. This supplies
the common witnesses needed for principal-class uniqueness on the original
atlas. Source: SG III.3.18--3.19 and finite smooth localization.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Filter IsManifold MeasureTheory Set
open scoped Manifold ContDiff SchwartzMap

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)]
  {F : M → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)]
  (A : SmoothComplexBundleAtlas (n := n) E)
  (B : SmoothComplexBundleAtlas (n := n) F)

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]


omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
private theorem localizedFunction_mul_cutoff
    (d : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (C : AtlasChartCutoff A d)
    (χ : ContMDiffMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) M ℝ ∞)
    (hd : d ∈ maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M)
    (u : A.smoothSections) (y : EuclideanSpace ℝ (Fin n)) :
    let input : AtlasChartCutoff A d :=
      { C with
        cutoff := fun z ↦ C.cutoff z * χ (d.symm z)
        smooth_cutoff := contDiff_mul_chartCutoff χ d hd _ C.smooth_cutoff
          (fun _ hy ↦ (C.support_subset hy).1)
        compact_support := C.compact_support.of_isClosed_subset isClosed_closure
          tsupport_mul_subset_left
        support_subset := tsupport_mul_subset_left.trans C.support_subset }
    C.localizedFunction (atlasSectionMul A (fun y ↦ (χ y : ℂ))
      (Complex.ofRealCLM.contMDiff.comp χ.contMDiff) u) y = input.localizedFunction u y := by
  dsimp only
  by_cases hy : y ∈ tsupport C.cutoff
  · have hyc := (C.support_subset hy).1
    have hyf := (C.support_subset hy).2
    simp only [AtlasChartCutoff.localizedFunction, ite_eq_left hyc]
    change (C.cutoff y : ℂ) •
      (EuclideanSpace.equiv (Fin (A.rank C.frameIndex)) ℂ).symm
        ((A.frameLinearEquiv C.frameIndex (d.symm y) hyf)
          ((χ (d.symm y) : ℂ) • u.val (d.symm y))) =
      ((C.cutoff y * χ (d.symm y) : ℝ) : ℂ) •
        (EuclideanSpace.equiv (Fin (A.rank C.frameIndex)) ℂ).symm
          ((A.frameLinearEquiv C.frameIndex (d.symm y) hyf)
            (u.val (d.symm y)))
    rw [map_smul, map_smul, Complex.ofReal_mul, smul_smul]
  · simp [AtlasChartCutoff.localizedFunction, image_eq_zero_of_notMem_tsupport hy]

open scoped Classical in
/-- A common cutoff plateau retains the local actions of every compatible chart member. -/
private theorem exists_common_local_symbols_with_plateau {m : ℝ} {ι : Type*} [Finite ι]
    (d : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hd : ∀ j, d j ∈ maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M)
    (Din : ∀ j, AtlasChartCutoff A (d j)) (Dout : ∀ j, AtlasChartCutoff B (d j))
    (hio : ∀ j, tsupport (Din j).cutoff ⊆ (d j).symm ⁻¹' (B.chart (Dout j).frameIndex).baseSet)
    (hoi : ∀ j, tsupport (Dout j).cutoff ⊆ (d j).symm ⁻¹' (A.chart (Din j).frameIndex).baseSet)
    (T : ∀ j, 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (A.rank (Din j).frameIndex)))
      →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (B.rank (Dout j).frameIndex))))
    (a : ∀ j, SymbolFunction n (A.rank (Din j).frameIndex) (B.rank (Dout j).frameIndex))
    (ha : ∀ j, IsSymbol univ m (a j)) (hT : ∀ j u x, T j u x = quantize (a j) u x)
    (Lin : ∀ j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (A.rank (Din j).frameIndex))))
    (Lout : ∀ j,
      𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (B.rank (Dout j).frameIndex)))
        →ₗ[ℂ] B.smoothSections)
    (hLin : ∀ j u z, Lin j u z = (Din j).localizedFunction u z)
    (hLout : ∀ j v x, (Lout j v).val x = (Dout j).extendedFunction v x)
    (g : ι → AtlasSymbolFunction (n := n) E F)
    (hg : ∀ j x ξ, g j x ξ =
      if h : x ∈ (d j).source ∩ (A.chart (Din j).frameIndex).baseSet ∩
          (B.chart (Dout j).frameIndex).baseSet then
        (((Dout j).cutoff (d j x) * (Din j).cutoff (d j x) : ℝ) : ℂ) •
          ((B.frameLinearEquiv (Dout j).frameIndex x h.2).symm.toLinearMap.comp
            (EuclideanSpace.equiv (Fin (B.rank (Dout j).frameIndex)) ℂ).toLinearMap).comp
            ((a j (d j x) (covectorInChart (d j) x ξ)).toLinearMap.comp
              (((EuclideanSpace.equiv (Fin (A.rank (Din j).frameIndex)) ℂ).symm.toLinearMap).comp
                (A.frameLinearEquiv (Din j).frameIndex x h.1.2).toLinearMap))
      else 0)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (e : A.Index) (f : B.Index)
    (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ atlasSymbolChartDomain A B c e f) :
    let Jmap (j : ι) := (Lout j).comp ((T j).toLinearMap.comp (Lin j))
    ∃ (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ χ)
      (D₀ : AtlasChartCutoff A c) (K₀ : AtlasChartCutoff B c),
      D₀.frameIndex = e ∧ K₀.frameIndex = f ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ c.source ∩ (A.chart e).baseSet ∩ (B.chart f).baseSet ∧
      D₀.cutoff = K₀.cutoff ∧ (∀ y ∈ c '' tsupport χ, D₀.cutoff y = 1) ∧
      ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
        (p : ι → SymbolFunction n (A.rank D₀.frameIndex) (B.rank K₀.frameIndex)),
        IsOpen V ∧ z ∈ V ∧ V ⊆ atlasSymbolChartDomain A B c D₀.frameIndex K₀.frameIndex ∧
          (∀ y ∈ V, χ (c.symm y) = 1) ∧
          (∀ j, IsSymbol Set.univ m (p j)) ∧
          (∀ j, IsSymbol V (m - 1) (p j - atlasGlobalSymbolInChart A B
            (g j) c D₀.frameIndex K₀.frameIndex)) ∧
          ∀ j (u : 𝓢(EuclideanSpace ℝ (Fin n),
              EuclideanSpace ℂ (Fin (A.rank D₀.frameIndex)))) y,
            quantize (p j) u y = K₀.localize hc
              (atlasSectionMul B (fun x ↦ (χ x : ℂ)) (Complex.ofRealCLM.contMDiff.comp hχ)
                ((Jmap j)
                  (atlasSectionMul A (fun x ↦ (χ x : ℂ))
                    (Complex.ofRealCLM.contMDiff.comp hχ) (D₀.extend hc u)))) y := by
  classical
  intro Jmap
  let X := EuclideanSpace ℝ (Fin n)
  let x := c.symm z
  let D := c.source ∩ (A.chart e).baseSet ∩ (B.chart f).baseSet
  let D' (j : ι) := (d j).source ∩ (A.chart (Din j).frameIndex).baseSet ∩
    (B.chart (Dout j).frameIndex).baseSet
  let K (j : ι) := (d j).symm ''
    (tsupport (Dout j).cutoff ∪ tsupport (Din j).cutoff)
  have hK (j : ι) : IsCompact (K j) :=
    ((Dout j).compact_support.union (Din j).compact_support).image_of_continuousOn
      ((d j).continuousOn_symm.mono (by
        intro y hy
        rcases hy with hy | hy
        · exact ((Dout j).support_subset hy).1
        · exact ((Din j).support_subset hy).1))
  have hKD (j : ι) : K j ⊆ D' j := by
    rintro y ⟨w, hw, rfl⟩
    rcases hw with hw | hw
    · exact ⟨⟨(d j).map_target ((Dout j).support_subset hw).1,
        (hoi j) hw⟩, ((Dout j).support_subset hw).2⟩
    · exact ⟨⟨(d j).map_target ((Din j).support_subset hw).1,
        ((Din j).support_subset hw).2⟩, (hio j) hw⟩
  -- One finite intersection handles every active piece and removes every inactive piece.
  let W' (j : ι) := if x ∈ K j then D' j else (K j)ᶜ
  have hW' (j : ι) : IsOpen (W' j) := by
    by_cases hj : x ∈ K j
    · simpa only [W', ite_eq_left hj] using
        (((d j).open_source.inter (A.chart (Din j).frameIndex).open_baseSet).inter
          (B.chart (Dout j).frameIndex).open_baseSet)
    · simpa only [W', ite_eq_right hj] using (hK j).isClosed.isOpen_compl
  have hxW' (j : ι) : x ∈ W' j := by
    by_cases hj : x ∈ K j
    · simpa only [W', ite_eq_left hj] using hKD j hj
    · simpa only [W', ite_eq_right hj, mem_compl_iff] using hj
  let W := D ∩ ⋂ j, W' j
  have hW : IsOpen W :=
    ((c.open_source.inter (A.chart e).open_baseSet).inter (B.chart f).open_baseSet).inter
    (isOpen_iInter_of_finite hW')
  have hxW : x ∈ W := ⟨⟨⟨c.map_target hz.1.1, hz.1.2⟩, hz.2⟩, mem_iInter.mpr hxW'⟩
  obtain ⟨χ, ρ, hcχ, hχW, hxOne, hρ, hcρ, hρT, hρone⟩ :=
    exists_chart_plateau c W hW (fun _ hy ↦ hy.1.1.1) hxW
  have hχD : tsupport χ ⊆ D := hχW.trans inter_subset_left
  let D₀ : AtlasChartCutoff A c :=
    { frameIndex := e
      cutoff := ρ
      smooth_cutoff := hρ
      compact_support := hcρ
      support_subset := fun y hy ↦ ⟨(hρT hy).1, (hρT hy).2.1.1.2⟩ }
  let K₀ : AtlasChartCutoff B c :=
    { frameIndex := f
      cutoff := ρ
      smooth_cutoff := hρ
      compact_support := hcρ
      support_subset := fun y hy ↦ ⟨(hρT hy).1, (hρT hy).2.1.2⟩ }
  let V := c.target ∩ c.symm ⁻¹' (W ∩ interior {y | χ y = 1})
  have hV : IsOpen V := c.isOpen_inter_preimage_symm (hW.inter isOpen_interior)
  have hzV : z ∈ V := ⟨hz.1.1, hxW, hxOne⟩
  have hVU : V ⊆ atlasSymbolChartDomain A B c e f :=
    fun y hy ↦ ⟨⟨hy.1, hy.2.1.1.1.2⟩, hy.2.1.1.2⟩
  let Tin := atlasSectionMul A (fun y ↦ (χ y : ℂ))
    (Complex.ofRealCLM.contMDiff.comp χ.contMDiff)
  let Tout := atlasSectionMul B (fun y ↦ (χ y : ℂ))
    (Complex.ofRealCLM.contMDiff.comp χ.contMDiff)
  let input (j : ι) : AtlasChartCutoff A (d j) :=
    { (Din j) with
      cutoff := fun y ↦ (Din j).cutoff y * χ ((d j).symm y)
      smooth_cutoff := contDiff_mul_chartCutoff χ _ (hd j) _ (Din j).smooth_cutoff
        (fun y hy ↦ ((Din j).support_subset hy).1)
      compact_support := (Din j).compact_support.of_isClosed_subset isClosed_closure
        tsupport_mul_subset_left
      support_subset := tsupport_mul_subset_left.trans (Din j).support_subset }
  let output (j : ι) : AtlasChartCutoff B (d j) :=
    { (Dout j) with
      cutoff := fun y ↦ (Dout j).cutoff y * χ ((d j).symm y)
      smooth_cutoff := contDiff_mul_chartCutoff χ _ (hd j) _ (Dout j).smooth_cutoff
        (fun y hy ↦ ((Dout j).support_subset hy).1)
      compact_support := (Dout j).compact_support.of_isClosed_subset isClosed_closure
        tsupport_mul_subset_left
      support_subset := tsupport_mul_subset_left.trans (Dout j).support_subset }
  let Rmap (j : ι) := Tout.comp ((Jmap j).comp Tin)
  have hinput (j : ι) (u : A.smoothSections) (y : X) :
      ((Lin j).comp Tin) u y = (input j).localizedFunction u y := by
    rw [LinearMap.comp_apply, hLin]
    exact localizedFunction_mul_cutoff A (d j) (Din j) χ (hd j) u y
  have houtput (j : ι)
      (v : 𝓢(X, EuclideanSpace ℂ (Fin (B.rank (Dout j).frameIndex)))) (y : M) :
      (Tout.comp (Lout j) v).val y = (output j).extendedFunction v y := by
    change (χ y : ℂ) • (Lout j v).val y = _
    rw [hLout]
    by_cases hy : y ∈ (d j).source ∩ (B.chart (Dout j).frameIndex).baseSet
    · simp only [AtlasChartCutoff.extendedFunction, output, dite_eq_left hy]
      rw [(d j).left_inv hy.1, Complex.ofReal_mul, smul_smul, mul_comm]
    · simp [AtlasChartCutoff.extendedFunction, output, hy]
  let gR (j : ι) : AtlasSymbolFunction (n := n) E F := fun y ξ ↦
    if h : y ∈ (d j).source ∩ (A.chart (input j).frameIndex).baseSet ∩
        (B.chart (output j).frameIndex).baseSet then
      (((output j).cutoff (d j y) * (input j).cutoff (d j y) : ℝ) : ℂ) •
        ((B.frameLinearEquiv (output j).frameIndex y h.2).symm.toLinearMap.comp
          (EuclideanSpace.equiv (Fin (B.rank (output j).frameIndex)) ℂ).toLinearMap).comp
          ((a j (d j y) (covectorInChart (d j) y ξ)).toLinearMap.comp
            (((EuclideanSpace.equiv (Fin (A.rank (input j).frameIndex)) ℂ).symm.toLinearMap).comp
              (A.frameLinearEquiv (input j).frameIndex y h.1.2).toLinearMap))
    else 0
  have hRsupp (j : ι) : (d j).symm ''
      (tsupport (output j).cutoff ∪ tsupport (input j).cutoff) ⊆ tsupport χ := by
    rw [image_union]
    apply union_subset
    · exact image_tsupport_mul_chartCutoff χ _ _ (fun y hy ↦ ((Dout j).support_subset hy).1)
    · exact image_tsupport_mul_chartCutoff χ _ _ (fun y hy ↦ ((Din j).support_subset hy).1)
  have hglobal (j : ι) (y : M) (hy : χ y = 1) (ξ) :
      (gR j) y ξ = (g j) y ξ := by
    rw [hg]
    dsimp only [gR, input, output]
    split_ifs with hdomain
    · rw [(d j).left_inv hdomain.1.1, hy]
      simp
    · rfl
  have hsymbols (j : ι) : ∃ p : SymbolFunction n (A.rank e) (B.rank f), IsSymbol Set.univ m p ∧
      IsSymbol V (m - 1) (p - atlasGlobalSymbolInChart A B (g j) c e f) ∧
      ∀ (u : 𝓢(X, EuclideanSpace ℂ (Fin (A.rank e)))) y,
        quantize p u y = K₀.localize hc (Tout ((Jmap j) (Tin (D₀.extend hc u)))) y := by
    by_cases hj : x ∈ K j
    · have hactive : W ⊆ D' j := by
        intro y hy
        simpa only [W', ite_eq_left hj] using mem_iInter.mp hy.2 j
      obtain ⟨p, hp, hpaction, hplower⟩ := exists_localized_symbol_of_mem_maximalAtlas
        A B (d j) (hd j) (input j) (output j)
        (tsupport_mul_subset_left.trans (hio j)) (tsupport_mul_subset_left.trans (hoi j))
        (T j) (a j) (ha j) (hT j) ((Lin j).comp Tin) (Tout.comp (Lout j))
        (hinput j) (houtput j) (gR j) (fun _ _ ↦ rfl) c hc D₀ K₀ rfl
        ((hRsupp j).trans hχD)
        ((image_mono (hRsupp j)).trans hρone)
        (fun y hy ↦ hactive (hρT hy).2)
      refine ⟨p, hp, ?_, ?_⟩
      · apply IsSymbol.congr_on hV (hplower.restrict (fun y hy ↦ ⟨hVU hy, hactive hy.2.1⟩))
        intro y hy
        funext η
        have hχy : χ (c.symm y) = 1 := by
          have hmem : c.symm y ∈ {w | χ w = 1} := interior_subset hy.2.2
          exact hmem
        simp only [Pi.sub_apply, atlasGlobalSymbolInChart, hglobal j _ hχy]
        rfl
      · intro u y
        rw [hpaction]
        rfl
    · have hzeroInput : (input j).cutoff = 0 := by
        funext y
        by_cases hy : (Din j).cutoff y = 0
        · simp [input, hy]
        · have hyK : (d j).symm y ∈ K j :=
            ⟨y, Or.inr (subset_tsupport _ hy), rfl⟩
          have hχy : χ ((d j).symm y) = 0 :=
            image_eq_zero_of_notMem_tsupport (by
              intro hyχ
              have hnot := mem_iInter.mp (hχW hyχ).2 j
              exact (show (d j).symm y ∉ K j by
                simpa only [W', ite_eq_right hj, mem_compl_iff] using hnot) hyK)
          simp [input, hχy]
      have hRzero : Rmap j = 0 := by
        apply LinearMap.ext
        intro u
        have hin : (Lin j) (Tin u) = 0 := by
          apply SchwartzMap.ext
          intro y
          rw [show (Lin j) (Tin u) y = (input j).localizedFunction u y from hinput j u y]
          simp [AtlasChartCutoff.localizedFunction, hzeroInput]
        change Tout ((Lout j) ((T j) ((Lin j) (Tin u)))) = 0
        rw [hin, map_zero, map_zero, map_zero]
      refine ⟨0, isSymbol_zero _ _, ?_, ?_⟩
      · apply IsSymbol.congr_on hV (isSymbol_zero _ _)
        intro y hy
        funext η
        have hyK : c.symm y ∉ K j := by
          simpa only [W', ite_eq_right hj, mem_compl_iff] using mem_iInter.mp hy.2.1.2 j
        have hzero (ξ) : (g j) (c.symm y) ξ = 0 := by
          by_cases hvalid : c.symm y ∈ D' j
          · have hcut : (d j) (c.symm y) ∉ tsupport (Dout j).cutoff := by
              intro hmem
              exact hyK ⟨(d j) (c.symm y), Or.inl hmem,
                (d j).left_inv hvalid.1.1⟩
            rw [hg]
            simp [D', hvalid, image_eq_zero_of_notMem_tsupport hcut]
          · rw [hg]
            simp [D', hvalid]
        simp [atlasGlobalSymbolInChart, hzero]
      · intro u y
        change quantize 0 u y = K₀.localize hc
          ((Tout.comp ((Jmap j).comp Tin)) (D₀.extend hc u)) y
        change quantize 0 u y = K₀.localize hc ((Rmap j) (D₀.extend hc u)) y
        rw [hRzero]
        change quantize 0 u y = (K₀.localizeLinearMap hc) 0 y
        simp [quantize]
  choose p hp hplower hpaction using hsymbols
  refine ⟨χ, χ.contMDiff, D₀, K₀, rfl, rfl, hcχ, hχD, rfl, ?_,
    V, p, hV, hzV, hVU, ?_, hp, hplower, hpaction⟩
  · intro y hy
    exact (interior_subset (s := {y | ρ y = 1})) (hρone hy)
  · intro y hy
    exact (interior_subset (s := {y | χ y = 1})) hy.2.2

open scoped Classical in
/-- One original chart and one pair of cutoffs localize a finite compatible-chart family. -/
theorem exists_common_local_symbols_of_mem_maximalAtlas {m : ℝ} {ι : Type*} [Finite ι]
    (d : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hd : ∀ j, d j ∈ maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M)
    (Din : ∀ j, AtlasChartCutoff A (d j)) (Dout : ∀ j, AtlasChartCutoff B (d j))
    (hio : ∀ j, tsupport (Din j).cutoff ⊆ (d j).symm ⁻¹' (B.chart (Dout j).frameIndex).baseSet)
    (hoi : ∀ j, tsupport (Dout j).cutoff ⊆ (d j).symm ⁻¹' (A.chart (Din j).frameIndex).baseSet)
    (T : ∀ j, 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (A.rank (Din j).frameIndex)))
      →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (B.rank (Dout j).frameIndex))))
    (a : ∀ j, SymbolFunction n (A.rank (Din j).frameIndex) (B.rank (Dout j).frameIndex))
    (ha : ∀ j, IsSymbol univ m (a j)) (hT : ∀ j u x, T j u x = quantize (a j) u x)
    (Lin : ∀ j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (A.rank (Din j).frameIndex))))
    (Lout : ∀ j,
      𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (B.rank (Dout j).frameIndex)))
        →ₗ[ℂ] B.smoothSections)
    (hLin : ∀ j u z, Lin j u z = (Din j).localizedFunction u z)
    (hLout : ∀ j v x, (Lout j v).val x = (Dout j).extendedFunction v x)
    (g : ι → AtlasSymbolFunction (n := n) E F)
    (hg : ∀ j x ξ, g j x ξ =
      if h : x ∈ (d j).source ∩ (A.chart (Din j).frameIndex).baseSet ∩
          (B.chart (Dout j).frameIndex).baseSet then
        (((Dout j).cutoff (d j x) * (Din j).cutoff (d j x) : ℝ) : ℂ) •
          ((B.frameLinearEquiv (Dout j).frameIndex x h.2).symm.toLinearMap.comp
            (EuclideanSpace.equiv (Fin (B.rank (Dout j).frameIndex)) ℂ).toLinearMap).comp
            ((a j (d j x) (covectorInChart (d j) x ξ)).toLinearMap.comp
              (((EuclideanSpace.equiv (Fin (A.rank (Din j).frameIndex)) ℂ).symm.toLinearMap).comp
                (A.frameLinearEquiv (Din j).frameIndex x h.1.2).toLinearMap))
      else 0)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (e : A.Index) (f : B.Index)
    (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ atlasSymbolChartDomain A B c e f) :
    ∃ (D₀ : AtlasChartCutoff A c) (K₀ : AtlasChartCutoff B c),
      D₀.frameIndex = e ∧ K₀.frameIndex = f ∧
      ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
        (p : ι → SymbolFunction n (A.rank D₀.frameIndex) (B.rank K₀.frameIndex)),
        IsOpen V ∧ z ∈ V ∧ V ⊆ atlasSymbolChartDomain A B c D₀.frameIndex K₀.frameIndex ∧
          (∀ j, IsSymbol Set.univ m (p j)) ∧
          (∀ j, IsSymbol V (m - 1) (p j - atlasGlobalSymbolInChart A B
            (g j) c D₀.frameIndex K₀.frameIndex)) ∧
          ∀ j (u : 𝓢(EuclideanSpace ℝ (Fin n),
              EuclideanSpace ℂ (Fin (A.rank D₀.frameIndex)))) y,
            quantize (p j) u y = K₀.localize hc
              (((Lout j).comp ((T j).toLinearMap.comp (Lin j))) (D₀.extend hc u)) y := by
  classical
  let Jmap (j : ι) := (Lout j).comp ((T j).toLinearMap.comp (Lin j))
  have common := exists_common_local_symbols_with_plateau A B d hd Din Dout hio hoi
    T a ha hT Lin Lout hLin hLout g hg c hc e f z hz
  obtain ⟨χ, hχ, D₀, K₀, he, hf, _, _, _, _, V, p, hV, hzV, hVU,
    _, hp, hplower, hpaction⟩ := common
  let X := EuclideanSpace ℝ (Fin n)
  let I := 𝓘(ℝ, X)
  let Tin := atlasSectionMul A (fun y ↦ (χ y : ℂ)) (Complex.ofRealCLM.contMDiff.comp hχ)
  let Tout := atlasSectionMul B (fun y ↦ (χ y : ℂ)) (Complex.ofRealCLM.contMDiff.comp hχ)
  -- Absorb the same scalar χ into the returned two atlas cutoffs. Their frame
  -- indices are exactly e and f, so the original local symbol has these ranks.
  let Dχ : AtlasChartCutoff A c :=
    { D₀ with
      cutoff := fun y ↦ D₀.cutoff y * χ (c.symm y)
      smooth_cutoff := contDiff_mul_chartCutoff ⟨χ, hχ⟩ c (subset_maximalAtlas (n := ∞) hc)
        _ D₀.smooth_cutoff (fun y hy ↦ (D₀.support_subset hy).1)
      compact_support := D₀.compact_support.of_isClosed_subset isClosed_closure
        tsupport_mul_subset_left
      support_subset := tsupport_mul_subset_left.trans D₀.support_subset }
  let Kχ : AtlasChartCutoff B c :=
    { K₀ with
      cutoff := fun y ↦ K₀.cutoff y * χ (c.symm y)
      smooth_cutoff := contDiff_mul_chartCutoff ⟨χ, hχ⟩ c (subset_maximalAtlas (n := ∞) hc)
        _ K₀.smooth_cutoff (fun y hy ↦ (K₀.support_subset hy).1)
      compact_support := K₀.compact_support.of_isClosed_subset isClosed_closure
        tsupport_mul_subset_left
      support_subset := tsupport_mul_subset_left.trans K₀.support_subset }
  have hDχ (u : 𝓢(X, EuclideanSpace ℂ (Fin (A.rank D₀.frameIndex)))) :
      Dχ.extend hc u = Tin (D₀.extend hc u) := by
    apply Subtype.ext
    funext x
    change Dχ.extendedFunction u x = (χ x : ℂ) • D₀.extendedFunction u x
    by_cases hx : x ∈ c.source ∩ (A.chart D₀.frameIndex).baseSet
    · simp only [AtlasChartCutoff.extendedFunction, Dχ, dite_eq_left hx]
      rw [c.left_inv hx.1, Complex.ofReal_mul, smul_smul, mul_comm]
    · simp [AtlasChartCutoff.extendedFunction, Dχ, hx]
  have hKχ (v : B.smoothSections) : Kχ.localize hc v = K₀.localize hc (Tout v) := by
    apply SchwartzMap.ext
    intro y
    by_cases hy : y ∈ tsupport K₀.cutoff
    · have hyc := (K₀.support_subset hy).1
      have hyf := (K₀.support_subset hy).2
      change Kχ.localizedFunction v y = K₀.localizedFunction (Tout v) y
      simp only [AtlasChartCutoff.localizedFunction, ite_eq_left hyc, atlasSectionInChart]
      dsimp only [Kχ]
      change _ = (K₀.cutoff y : ℂ) •
        (EuclideanSpace.equiv (Fin (B.rank K₀.frameIndex)) ℂ).symm
          ((B.frameLinearEquiv K₀.frameIndex (c.symm y) hyf)
            ((χ (c.symm y) : ℂ) • v.val (c.symm y)))
      rw [map_smul, map_smul, Complex.ofReal_mul, smul_smul]
      rfl
    · simp [AtlasChartCutoff.localize, AtlasChartCutoff.localizedFunction,
        Kχ, image_eq_zero_of_notMem_tsupport hy]
  refine ⟨Dχ, Kχ, he, hf, V, p, hV, hzV, hVU, hp, hplower, ?_⟩
  intro j u y
  rw [hDχ, hKχ]
  exact hpaction j u y


end AtiyahSinger
