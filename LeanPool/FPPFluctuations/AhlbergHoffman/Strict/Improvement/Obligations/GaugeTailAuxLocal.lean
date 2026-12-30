/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LocalMajorantAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving

/-!
# The family of window quantities and its local majorant for `gaugeTail`

The gauges `|gaugeAt π c x u|` and the signed excesses `|signedExcess … u u'|` at the occurrences
`u, u'` of a copy `c ∈ S`
whose levels lie in `[lo c, hi c]` are indexed index-free by the offsets `v = u - copyCut π c x ⌊lo
c⌋` from the first cut
(`zFam`): the entry is `0` unless the occurrence lies in the window. The window quantities are
almost surely
unchanged when the inputs outside a region are resampled, in the sense that an entry that is nonzero
for `x` has the same
value for the resampled world (`zFam_le_merge`). One-sided locality suffices for the conditional
mean to majorize the family
(`localMajorant_of_le`, the proof of `localMajorant` with the inequality `z i x ≤ z i (mergeWorld R
x y)` in place of the
equality).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.GaugeTailAux

/-- The conditional mean of a measurable majorant majorizes a family that is almost surely
nondecreasing under resampling
outside a region; it is measurable, exactly local, and has the same mean as the majorant. -/
theorem localMajorant_of_le
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (R : Set Plane) {ι : Type}
    (A : World U Λ → ℝ≥0∞) (hA : letI := worldMeasurableSpace U Λ; Measurable A)
    (z : ι → World U Λ → ℝ≥0∞)
    (hloc : letI := worldMeasurableSpace U Λ
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), ∀ i, z i x ≤ z i (mergeWorld R x y))
    (hle : letI := worldMeasurableSpace U Λ
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ i, z i x ≤ A x) :
    letI := worldMeasurableSpace U Λ
    ∃ V : World U Λ → ℝ≥0∞, Measurable V ∧ (∀ x y, V (mergeWorld R x y) = V x) ∧
      ∫⁻ x, V x ∂(worldLaw P U Λ) = ∫⁻ x, A x ∂(worldLaw P U Λ) ∧
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ i, z i x ≤ V x := by
  let := worldMeasurableSpace U Λ
  have hprob : IsProbabilityMeasure (worldLaw P U Λ) := by
    let := U.sampleMeasurable
    let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
    unfold worldLaw
    infer_instance
  have hmp := mergeWorld_measurePreserving P F hPF U (Λ := Λ) R
  have hmeas : Measurable (fun w : World U Λ × World U Λ => mergeWorld R w.1 w.2) := hmp.measurable
  refine ⟨fun x => ∫⁻ y, A (mergeWorld R x y) ∂(worldLaw P U Λ), ?_, ?_, ?_, ?_⟩
  · exact (hA.comp hmeas).lintegral_prod_right'
  · intro x y
    simp only [mergeWorld_mergeWorld_right]
  · calc ∫⁻ x, (∫⁻ y, A (mergeWorld R x y) ∂(worldLaw P U Λ)) ∂(worldLaw P U Λ)
        = ∫⁻ w, A (mergeWorld R w.1 w.2) ∂((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
          (lintegral_prod (fun w => A (mergeWorld R w.1 w.2)) (hA.comp hmeas).aemeasurable).symm
      _ = ∫⁻ x, A x ∂(worldLaw P U Λ) := hmp.lintegral_comp hA
  · have h1 : ∀ᵐ w ∂((worldLaw P U Λ).prod (worldLaw P U Λ)),
        ∀ i, z i (mergeWorld R w.1 w.2) ≤ A (mergeWorld R w.1 w.2) :=
      hmp.quasiMeasurePreserving.ae hle
    have h2 := Measure.ae_ae_of_ae_prod h1
    filter_upwards [hloc, h2] with x hx1 hx2 i
    calc z i x = ∫⁻ _y, z i x ∂(worldLaw P U Λ) := by simp
      _ ≤ ∫⁻ y, A (mergeWorld R x y) ∂(worldLaw P U Λ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hx1, hx2] with y hy1 hy2
        exact (hy1 i).trans (hy2 i)

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The level of the occurrence at offset `v` from the first cut at `⌊lo⌋`. -/
noncomputable def lvl (π : RoadPair P g n) (c : RoadCopy Λ) (lo : ℝ) (w : World π.U Λ) (v : ℝ) : ℝ
:=
  (copyWalk π c w).val.2 (copyCut π c w (⌊lo⌋ : ℝ) + v)

/-- The occurrence at offset `v` from the first cut at `⌊lo⌋` has its level in `[lo, hi]`. -/
def InWindow (π : RoadPair P g n) (c : RoadCopy Λ) (lo hi : ℝ) (w : World π.U Λ) (v : ℝ) : Prop :=
  lo ≤ lvl π c lo w v ∧ lvl π c lo w v ≤ hi

/-- The absolute gauge at the occurrence at offset `v`, or `0` if it is not in the window of a copy
of `S`.
-/
noncomputable def zGauge (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (c : RoadCopy Λ) (v : ℝ) (x : World π.U Λ) : ℝ≥0∞ :=
  open scoped Classical in
  if c ∈ S ∧ InWindow π c (lo c) (hi c) x v then
    ENNReal.ofReal |gaugeAt π c x (copyCut π c x (⌊lo c⌋ : ℝ) + v)|
  else 0

/-- The absolute signed excess between the occurrences at offsets `v, v'`, or `0` if one is not in
the window of a copy
of `S`. -/
noncomputable def zExcess (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (c : RoadCopy Λ) (v v' : ℝ) (x : World π.U Λ) : ℝ≥0∞ :=
  open scoped Classical in
  if c ∈ S ∧ InWindow π c (lo c) (hi c) x v ∧ InWindow π c (lo c) (hi c) x v' then
    ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x)
      (copyCut π c x (⌊lo c⌋ : ℝ) + v) (copyCut π c x (⌊lo c⌋ : ℝ) + v')|
  else 0

/-- The index-free family of the window quantities. -/
noncomputable def zFam (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ) :
    (RoadCopy Λ × ℝ) ⊕ (RoadCopy Λ × ℝ × ℝ) → World π.U Λ → ℝ≥0∞ :=
  Sum.elim (fun p => zGauge π S lo hi p.1 p.2) (fun p => zExcess π S lo hi p.1 p.2.1 p.2.2)

/-- The conclusion of `windowQuantities_local` for one copy and one region. -/
def LocalAt (π : RoadPair P g n) (c : RoadCopy Λ) (lo hi : ℝ) (I : Set Plane) (x y : World π.U Λ) :
Prop :=
  (∀ v : ℝ, lo ≤ lvl π c lo x v → lvl π c lo x v ≤ hi →
    lvl π c lo (mergeWorld I x y) v = lvl π c lo x v ∧
    walkPoint (copyWalk π c (mergeWorld I x y)) (copyCut π c (mergeWorld I x y) (⌊lo⌋ : ℝ) + v) =
      walkPoint (copyWalk π c x) (copyCut π c x (⌊lo⌋ : ℝ) + v) ∧
    gaugeAt π c (mergeWorld I x y) (copyCut π c (mergeWorld I x y) (⌊lo⌋ : ℝ) + v) =
      gaugeAt π c x (copyCut π c x (⌊lo⌋ : ℝ) + v)) ∧
  (∀ v v' : ℝ, lo ≤ lvl π c lo x v → lvl π c lo x v ≤ hi → lo ≤ lvl π c lo x v' → lvl π c lo x v' ≤
  hi →
    signedExcess f.h n (mergeWorld I x y).1 (copyWalk π c (mergeWorld I x y))
        (copyCut π c (mergeWorld I x y) (⌊lo⌋ : ℝ) + v) (copyCut π c (mergeWorld I x y) (⌊lo⌋ : ℝ) +
        v') =
      signedExcess f.h n x.1 (copyWalk π c x) (copyCut π c x (⌊lo⌋ : ℝ) + v)
        (copyCut π c x (⌊lo⌋ : ℝ) + v'))

/-- Under resampling outside `I`, an entry of the family that is nonzero keeps its value. -/
theorem zFam_le_merge (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (I : Set Plane) (x y : World π.U Λ) (h : ∀ c ∈ S, LocalAt π c (lo c) (hi c) I x y) :
    ∀ i, zFam π S lo hi i x ≤ zFam π S lo hi i (mergeWorld I x y) := by
  classical
  rintro (⟨c, v⟩ | ⟨c, v, v'⟩)
  · simp only [zFam, Sum.elim_inl, zGauge]
    by_cases hc : c ∈ S ∧ InWindow π c (lo c) (hi c) x v
    · obtain ⟨hcS, hv1, hv2⟩ := hc
      obtain ⟨hl1, -⟩ := h c hcS
      obtain ⟨he1, -, he3⟩ := hl1 v hv1 hv2
      have hw : InWindow π c (lo c) (hi c) (mergeWorld I x y) v := by
        unfold InWindow
        rw [he1]
        exact ⟨hv1, hv2⟩
      have hw0 : InWindow π c (lo c) (hi c) x v := ⟨hv1, hv2⟩
      simp only [hcS, hw0, hw, and_self, ↓reduceIte]
      exact le_of_eq (by rw [he3])
    · simp only [hc, ↓reduceIte]
      exact zero_le
  · simp only [zFam, Sum.elim_inr, zExcess]
    by_cases hc : c ∈ S ∧ InWindow π c (lo c) (hi c) x v ∧ InWindow π c (lo c) (hi c) x v'
    · obtain ⟨hcS, ⟨hv1, hv2⟩, ⟨hv1', hv2'⟩⟩ := hc
      obtain ⟨hl1, hl2⟩ := h c hcS
      obtain ⟨he1, -, -⟩ := hl1 v hv1 hv2
      obtain ⟨he1', -, -⟩ := hl1 v' hv1' hv2'
      have hw : InWindow π c (lo c) (hi c) (mergeWorld I x y) v := by
        unfold InWindow
        rw [he1]
        exact ⟨hv1, hv2⟩
      have hw' : InWindow π c (lo c) (hi c) (mergeWorld I x y) v' := by
        unfold InWindow
        rw [he1']
        exact ⟨hv1', hv2'⟩
      have hw0 : InWindow π c (lo c) (hi c) x v := ⟨hv1, hv2⟩
      have hw0' : InWindow π c (lo c) (hi c) x v' := ⟨hv1', hv2'⟩
      simp only [hcS, hw0, hw0', hw, hw', and_self, ↓reduceIte]
      exact le_of_eq (by rw [hl2 v v' hv1 hv2 hv1' hv2'])
    · simp only [hc, ↓reduceIte]
      exact zero_le

/-- A bound of the gauges and signed excesses of the occurrences in the windows is a bound of the
whole family.
-/
theorem zFam_le_of_bounds (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (x : World π.U Λ) (B : ℝ≥0∞)
    (hG : ∀ c ∈ S, ∀ u : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      ENNReal.ofReal |gaugeAt π c x u| ≤ B)
    (hE : ∀ c ∈ S, ∀ u u' : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
      ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x) u u'| ≤ B) :
    ∀ i, zFam π S lo hi i x ≤ B := by
  classical
  rintro (⟨c, v⟩ | ⟨c, v, v'⟩)
  · simp only [zFam, Sum.elim_inl, zGauge]
    by_cases hc : c ∈ S ∧ InWindow π c (lo c) (hi c) x v
    · obtain ⟨hcS, hv1, hv2⟩ := hc
      have hw0 : InWindow π c (lo c) (hi c) x v := ⟨hv1, hv2⟩
      simp only [hcS, hw0, and_self, ↓reduceIte]
      exact hG c hcS _ hv1 hv2
    · simp only [hc, ↓reduceIte]
      exact zero_le
  · simp only [zFam, Sum.elim_inr, zExcess]
    by_cases hc : c ∈ S ∧ InWindow π c (lo c) (hi c) x v ∧ InWindow π c (lo c) (hi c) x v'
    · obtain ⟨hcS, ⟨hv1, hv2⟩, ⟨hv1', hv2'⟩⟩ := hc
      have hw0 : InWindow π c (lo c) (hi c) x v := ⟨hv1, hv2⟩
      have hw0' : InWindow π c (lo c) (hi c) x v' := ⟨hv1', hv2'⟩
      simp only [hcS, hw0, hw0', and_self, ↓reduceIte]
      exact hE c hcS _ _ hv1 hv2 hv1' hv2'
    · simp only [hc, ↓reduceIte]
      exact zero_le

/-- A bound of the whole family bounds the gauges and signed excesses of the occurrences in the
windows.
-/
theorem bounds_of_zFam_le (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (x : World π.U Λ) (B : ℝ≥0∞) (h : ∀ i, zFam π S lo hi i x ≤ B) :
    (∀ c ∈ S, ∀ u : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      ENNReal.ofReal |gaugeAt π c x u| ≤ B) ∧
    (∀ c ∈ S, ∀ u u' : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
      ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x) u u'| ≤ B) := by
  classical
  have hlvl : ∀ (c : RoadCopy Λ) (u : ℝ), lvl π c (lo c) x (u - copyCut π c x (⌊lo c⌋ : ℝ)) =
      (copyWalk π c x).val.2 u := by
    intro c u
    unfold lvl
    rw [add_sub_cancel]
  refine ⟨fun c hc u h1 h2 => ?_, fun c hc u u' h1 h2 h1' h2' => ?_⟩
  · have hw : InWindow π c (lo c) (hi c) x (u - copyCut π c x (⌊lo c⌋ : ℝ)) := by
      unfold InWindow
      rw [hlvl]
      exact ⟨h1, h2⟩
    have := h (Sum.inl (c, u - copyCut π c x (⌊lo c⌋ : ℝ)))
    simp only [zFam, Sum.elim_inl, zGauge] at this
    simp only [hc, hw, and_self, ↓reduceIte, add_sub_cancel] at this
    exact this
  · have hw : InWindow π c (lo c) (hi c) x (u - copyCut π c x (⌊lo c⌋ : ℝ)) := by
      unfold InWindow
      rw [hlvl]
      exact ⟨h1, h2⟩
    have hw' : InWindow π c (lo c) (hi c) x (u' - copyCut π c x (⌊lo c⌋ : ℝ)) := by
      unfold InWindow
      rw [hlvl]
      exact ⟨h1', h2'⟩
    have := h (Sum.inr (c, u - copyCut π c x (⌊lo c⌋ : ℝ), u' - copyCut π c x (⌊lo c⌋ : ℝ)))
    simp only [zFam, Sum.elim_inr, zExcess] at this
    simp only [hc, hw, hw', and_self, ↓reduceIte, add_sub_cancel] at this
    exact this

end AhlbergHoffman.Strict.Improvement.GaugeTailAux
