/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.MixedFubini
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! Labelled rank-one families and the part of the tuple measure with a perturbation label. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

variable {X Θ Ψ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Ψ]

private theorem rankOne_embedding_inl : MeasurableEmbedding (@Sum.inl Θ Ψ) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩

private theorem rankOne_embedding_inr : MeasurableEmbedding (@Sum.inr Θ Ψ) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩

/-- The rank-one family on a disjoint union whose kernel is the sum of the two kernels. -/
noncomputable def rankOneSumFamily (f : RankOneFamily X Θ) (d : RankOneFamily X Ψ) :
    RankOneFamily X (Θ ⊕ Ψ) where
  law := f.law.map Sum.inl + d.law.map Sum.inr
  left := Sum.elim f.left d.left
  right := Sum.elim f.right d.right

/-- The left summand of the disjoint-union family, with its measure supported on the left. -/
noncomputable def rankOneLeftFamily (f : RankOneFamily X Θ) (d : RankOneFamily X Ψ) :
    RankOneFamily X (Θ ⊕ Ψ) :=
  { rankOneSumFamily f d with law := f.law.map Sum.inl }

private theorem rankOne_label_measurable {a : Θ → X → ℝ} {b : Ψ → X → ℝ}
    (ha : StronglyMeasurable (Function.uncurry a))
    (hb : StronglyMeasurable (Function.uncurry b)) :
    StronglyMeasurable (Function.uncurry (Sum.elim a b)) := by
  convert ((ha.measurable.sumElim hb.measurable).comp
    (MeasurableEquiv.sumProdDistrib Θ Ψ X).measurable).stronglyMeasurable using 1
  funext p
  rcases p with ⟨θ | ψ, x⟩ <;> rfl

omit [MeasurableSpace X] in
private theorem rankOne_sum_integrable_map {f : RankOneFamily X Θ} {d : RankOneFamily X Ψ}
    {g : Θ ⊕ Ψ → ℝ} (hl : Integrable (fun θ => g (.inl θ)) f.law)
    (hr : Integrable (fun ψ => g (.inr ψ)) d.law) :
    Integrable g (rankOneSumFamily f d).law :=
  (rankOne_embedding_inl.integrable_map_iff.2 hl).add_measure
    (rankOne_embedding_inr.integrable_map_iff.2 hr)

theorem rankOneSumFamily_integrable {μ : Measure X} {f : RankOneFamily X Θ}
    {d : RankOneFamily X Ψ} (hf : RankOneIntegrable μ f) (hd : RankOneIntegrable μ d) :
    RankOneIntegrable μ (rankOneSumFamily f d) := by
  let := hf.sigmaFinite_law
  let := hd.sigmaFinite_law
  let : SigmaFinite (f.law.map (@Sum.inl Θ Ψ)) := rankOne_embedding_inl.sigmaFinite_map
  let : SigmaFinite (d.law.map (@Sum.inr Θ Ψ)) := rankOne_embedding_inr.sigmaFinite_map
  have hs : SigmaFinite (rankOneSumFamily f d).law := by
    change SigmaFinite (f.law.map (@Sum.inl Θ Ψ) + d.law.map (@Sum.inr Θ Ψ))
    infer_instance
  refine ⟨hs, rankOne_label_measurable hf.measurable_left hd.measurable_left,
    rankOne_label_measurable hf.measurable_right hd.measurable_right, ?_, ?_, ?_, ?_⟩
  · exact ae_add_measure_iff.2 ⟨rankOne_embedding_inl.ae_map_iff.2 hf.square_left,
      rankOne_embedding_inr.ae_map_iff.2 hd.square_left⟩
  · exact ae_add_measure_iff.2 ⟨rankOne_embedding_inl.ae_map_iff.2 hf.square_right,
      rankOne_embedding_inr.ae_map_iff.2 hd.square_right⟩
  · exact fun x y => rankOne_sum_integrable_map (hf.eval_integrable x y) (hd.eval_integrable x y)
  · exact rankOne_sum_integrable_map hf.mass_integrable hd.mass_integrable

theorem rankOneLeftFamily_integrable {μ : Measure X} {f : RankOneFamily X Θ}
    {d : RankOneFamily X Ψ} (hf : RankOneIntegrable μ f) (hd : RankOneIntegrable μ d) :
    RankOneIntegrable μ (rankOneLeftFamily f d) := by
  have h := rankOneSumFamily_integrable hf hd
  let := hf.sigmaFinite_law
  have hle : (rankOneLeftFamily f d).law ≤ (rankOneSumFamily f d).law :=
    Measure.le_add_right le_rfl
  exact ⟨rankOne_embedding_inl.sigmaFinite_map, h.measurable_left, h.measurable_right,
    ae_mono hle h.square_left, ae_mono hle h.square_right,
    fun x y => (h.eval_integrable x y).mono_measure hle, h.mass_integrable.mono_measure hle⟩

theorem rankOneSumFamily_kernel {μ : Measure X} {f : RankOneFamily X Θ}
    {d : RankOneFamily X Ψ} (hf : RankOneIntegrable μ f) (hd : RankOneIntegrable μ d) :
    rankOneKernel (rankOneSumFamily f d) = rankOneKernel f + rankOneKernel d := by
  funext x y
  let g (s : Θ ⊕ Ψ) := (rankOneSumFamily f d).left s x * (rankOneSumFamily f d).right s y
  change (∫ s, g s ∂(f.law.map Sum.inl + d.law.map Sum.inr)) =
    rankOneKernel f x y + rankOneKernel d x y
  rw [integral_add_measure (rankOne_embedding_inl.integrable_map_iff.2 (hf.eval_integrable x y))
    (rankOne_embedding_inr.integrable_map_iff.2 (hd.eval_integrable x y)),
    rankOne_embedding_inl.integral_map, rankOne_embedding_inr.integral_map]
  rfl

omit [MeasurableSpace X] in
theorem rankOneLeftFamily_kernel (f : RankOneFamily X Θ) (d : RankOneFamily X Ψ) :
    rankOneKernel (rankOneLeftFamily f d) = rankOneKernel f := by
  funext x y
  rw [rankOneKernel, rankOneLeftFamily, rankOne_embedding_inl.integral_map]
  rfl

theorem rankOneSumFamily_mass {μ : Measure X} {f : RankOneFamily X Θ}
    {d : RankOneFamily X Ψ} (hf : RankOneIntegrable μ f) (hd : RankOneIntegrable μ d) :
    rankOneMass μ (rankOneSumFamily f d) = rankOneMass μ f + rankOneMass μ d := by
  change (∫ s, rankOneWeight μ (rankOneSumFamily f d) s ∂(f.law.map Sum.inl + d.law.map Sum.inr)) =
    rankOneMass μ f + rankOneMass μ d
  rw [integral_add_measure (rankOne_embedding_inl.integrable_map_iff.2 hf.mass_integrable)
    (rankOne_embedding_inr.integrable_map_iff.2 hd.mass_integrable),
    rankOne_embedding_inl.integral_map, rankOne_embedding_inr.integral_map]
  rfl

theorem rankOneLeftFamily_mass (μ : Measure X) (f : RankOneFamily X Θ) (d : RankOneFamily X Ψ) :
    rankOneMass μ (rankOneLeftFamily f d) = rankOneMass μ f := by
  rw [rankOneMass, rankOneLeftFamily, rankOne_embedding_inl.integral_map]
  rfl

/-- Tuples whose labels all come from the original kernel. -/
def rankOneLeftTuples (Θ Ψ : Type*) (k : ℕ) : Set (Fin k → Θ ⊕ Ψ) :=
  univ.pi (fun _ => range Sum.inl)

theorem rankOneLeftTuples_measurable (k : ℕ) :
    MeasurableSet (rankOneLeftTuples Θ Ψ k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_range_inl

theorem rankOneLeftTuples_restrict {k : ℕ} (f : RankOneFamily X Θ) (d : RankOneFamily X Ψ)
    {μ : Measure X} (hf : RankOneIntegrable μ f) (hd : RankOneIntegrable μ d) :
    (Fredholm.tupleMeasure (rankOneSumFamily f d).law k).restrict (rankOneLeftTuples Θ Ψ k) =
      Fredholm.tupleMeasure (rankOneLeftFamily f d).law k := by
  let := (rankOneSumFamily_integrable hf hd).sigmaFinite_law
  rw [Fredholm.tupleMeasure, rankOneLeftTuples, Measure.restrict_pi_pi]
  congr 1
  funext i
  change (f.law.map Sum.inl + d.law.map Sum.inr).restrict (range Sum.inl) = f.law.map Sum.inl
  rw [Measure.restrict_add, rankOne_embedding_inl.restrict_map, rankOne_embedding_inr.restrict_map]
  have hl : (@Sum.inl Θ Ψ) ⁻¹' range Sum.inl = univ := eq_univ_of_forall (mem_range_self)
  have hr : (@Sum.inr Θ Ψ) ⁻¹' range Sum.inl = ∅ := by
    ext x; simp
  rw [hl, hr, Measure.restrict_univ, Measure.restrict_empty, Measure.map_zero, add_zero]

/-- Group the nonempty perturbation selections, with `i` original labels and `k - i`
perturbation labels. -/
theorem rankOne_mixed_powers (a b : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, a ^ i * b ^ (k - i) * (k.choose i : ℝ)) =
      (a + b) ^ k - a ^ k := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]

theorem rankOne_mixed_mass {μ : Measure X} {f : RankOneFamily X Θ}
    {d : RankOneFamily X Ψ} (hf : RankOneIntegrable μ f) (hd : RankOneIntegrable μ d) (k : ℕ) :
    (∫ t in (rankOneLeftTuples Θ Ψ k)ᶜ,
      (∏ i, rankOneWeight μ (rankOneSumFamily f d) (t i))
        ∂Fredholm.tupleMeasure (rankOneSumFamily f d).law k) =
      ∑ i ∈ Finset.range k,
        rankOneMass μ f ^ i * rankOneMass μ d ^ (k - i) * (k.choose i : ℝ) := by
  let s := rankOneSumFamily f d
  let l := rankOneLeftFamily f d
  let hs := rankOneSumFamily_integrable hf hd
  let hl := rankOneLeftFamily_integrable hf hd
  let := hs.sigmaFinite_law
  let := hl.sigmaFinite_law
  let w (t : Fin k → Θ ⊕ Ψ) := ∏ i, rankOneWeight μ s (t i)
  have hw : Integrable w (Fredholm.tupleMeasure s.law k) :=
    Integrable.fintype_prod (fun _ : Fin k => hs.mass_integrable)
  have hfull : (∫ t, w t ∂Fredholm.tupleMeasure s.law k) = rankOneMass μ s ^ k := by
    simpa only [w, Fredholm.tupleMeasure, Fintype.card_fin, rankOneWeight, rankOneMass] using
      (integral_fintype_prod_eq_pow (ι := Fin k) (μ := s.law) (rankOneWeight μ s))
  have hleft : (∫ t, w t ∂Fredholm.tupleMeasure l.law k) = rankOneMass μ l ^ k := by
    simpa only [w, l, s, rankOneLeftFamily, Fredholm.tupleMeasure, Fintype.card_fin,
      rankOneWeight, rankOneMass] using
      (integral_fintype_prod_eq_pow (ι := Fin k) (μ := l.law) (rankOneWeight μ l))
  have h := integral_add_compl (rankOneLeftTuples_measurable (Θ := Θ) (Ψ := Ψ) k) hw
  change (∫ t, w t ∂(Fredholm.tupleMeasure s.law k).restrict (rankOneLeftTuples Θ Ψ k)) +
    (∫ t, w t ∂(Fredholm.tupleMeasure s.law k).restrict (rankOneLeftTuples Θ Ψ k)ᶜ) = _ at h
  have hr : (Fredholm.tupleMeasure s.law k).restrict (rankOneLeftTuples Θ Ψ k) =
      Fredholm.tupleMeasure l.law k := rankOneLeftTuples_restrict f d hf hd
  rw [hr, hleft, hfull] at h
  change (∫ t, w t ∂(Fredholm.tupleMeasure s.law k).restrict (rankOneLeftTuples Θ Ψ k)ᶜ) = _
  rw [eq_sub_of_add_eq' h, rankOneSumFamily_mass hf hd, rankOneLeftFamily_mass,
    rankOne_mixed_powers]

end KPZDirectedLandscape.KPZFixedPoint

end
