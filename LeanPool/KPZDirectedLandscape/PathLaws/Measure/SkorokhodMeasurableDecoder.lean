/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Map

/-! # Skorokhod measurable decoder -/

@[expose] public section
open MeasureTheory Set
namespace PathLaws

/-- A measurable injection on a conull Borel set admits a measurable decoder, transferring
laws and recovering codes almost everywhere. This is the decoding ingredient for the
Skorokhod representation cited in DOV Lemma L:Sn-tight; the measurable embedding is
`Measurable.measurableEmbedding`. -/
theorem exists_measurable_code_decoder
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {A : Set X} (hA : MeasurableSet A) (hAn : A.Nonempty)
    {encode : X → Y} (he : Measurable encode) (hi : InjOn encode A) :
    ∃ decode : Y → X, Measurable decode ∧
      (∀ x ∈ A, decode (encode x) = x) ∧
      ∀ (μ : Measure X), (∀ᵐ x ∂μ, x ∈ A) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
          (sample : Ω → Y), Measurable sample → ρ.map sample = μ.map encode →
          ρ.map (decode ∘ sample) = μ ∧
            ∀ᵐ u ∂ρ, decode (sample u) ∈ A ∧ encode (decode (sample u)) = sample u := by
  classical
  let : StandardBorelSpace A := hA.standardBorel
  let : Nonempty A := hAn.to_subtype
  let f : A → Y := fun x => encode x
  have hf : Measurable f := he.comp measurable_subtype_coe
  have hfi : Function.Injective f := fun x y h => Subtype.ext (hi x.property y.property h)
  have emb : MeasurableEmbedding f := hf.measurableEmbedding hfi
  let decode : Y → X := fun y => (emb.invFun y : A)
  have hd : Measurable decode := measurable_subtype_coe.comp emb.measurable_invFun
  have left : ∀ x ∈ A, decode (encode x) = x := by
    intro x hx
    exact congrArg Subtype.val (emb.leftInverse_invFun ⟨x, hx⟩)
  refine ⟨decode, hd, left, ?_⟩
  intro μ hμ Ω _ ρ sample hs hlaw
  constructor
  · -- Compose the laws and use the inverse on the conull set.
    rw [← Measure.map_map hd hs, hlaw, Measure.map_map hd he]
    calc
      μ.map (decode ∘ encode) = μ.map id := Measure.map_congr (hμ.mono fun x hx => left x hx)
      _ = μ := Measure.map_id
  · -- The code law is carried by the measurable range of the restricted encoder.
    have hr : ∀ᵐ y ∂μ.map encode, y ∈ range f := by
      apply (ae_map_iff he.aemeasurable emb.measurableSet_range).2
      exact hμ.mono fun x hx => ⟨⟨x, hx⟩, rfl⟩
    have hrs : ∀ᵐ u ∂ρ, sample u ∈ range f := by
      apply (ae_map_iff hs.aemeasurable emb.measurableSet_range).1
      rw [hlaw]
      exact hr
    filter_upwards [hrs] with u hu
    obtain ⟨x, hx⟩ := hu
    rw [← hx]
    have hinv := emb.leftInverse_invFun x
    constructor
    · exact (emb.invFun (f x)).property
    · change encode ((emb.invFun (f x) : A) : X) = f x
      rw [hinv]

end PathLaws
