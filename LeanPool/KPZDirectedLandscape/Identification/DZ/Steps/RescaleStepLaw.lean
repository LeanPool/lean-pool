/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.RescaleStepField
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.SepEvent

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Profiles
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Transfer

/-!
# Time shift and 1:2:3 rescaling preserve `IsDLLaw`

For `IsDLLaw μ` and the rescaling `Φ = rescaleStepField s q`, the image `μ.map Φ` satisfies
`IsDLLaw`:
* increments: the slab of `Φ K` on `[a, b]` is a fixed dilation of the slab of `K` on
  `[s + q³ a, s + q³ b]`, and the affine time change keeps closed intervals disjoint;
* metric composition: a positive multiple and a reparametrization `z ↦ q² z` of a least upper
  bound is a least upper bound;
* marginals: the preimage under `Φ` of a finite-wedge marginal event is a finite sum-separable
  event (`sepEvent`), which has the same probability under every `IsDLLaw` law. Comparing with a
  second `IsDLLaw` law `ν` invariant under `Φ` (the transported DOV law) identifies it with
  `mqrCdf`. This is the KPZ fixed point's 1:2:3 invariance, read off the DOV landscape.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.LandscapeFacts

/-- The image of a law under the rescaling, as a probability measure. -/
@[expose] noncomputable def rescaleStepLaw (s q : ℝ) (hq : 0 < q) (μ : FieldLaw) : FieldLaw :=
  μ.map (rescaleStepField s q hq)

theorem toMeasure_rescaleStepLaw (s q : ℝ) (hq : 0 < q) (μ : FieldLaw) :
    (rescaleStepLaw s q hq μ : Measure Field) =
      (μ : Measure Field).map (rescaleStepField s q hq) :=
  ProbabilityMeasure.toMeasure_map _

/-- The sheet dilation `f ↦ q⁻¹ f(q² x, q² y)`. -/
@[expose] noncomputable def rescaleStepSheet (q : ℝ) (f : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  q⁻¹ • f.comp ⟨fun z => (q ^ 2 * z.1, q ^ 2 * z.2), by fun_prop⟩

theorem increment_independent_rescaleStepLaw (s q : ℝ) (hq : 0 < q) {μ : FieldLaw}
    (hμ : increment_independent μ) : increment_independent (rescaleStepLaw s q hq μ) := by
  intro k a b hab hdisj
  rw [toMeasure_rescaleStepLaw]
  refine landscape_iIndepFun_map_of_comp (measurable_rescaleStepField s q hq)
    (fun i => (ContinuousMap.continuous_precomp _).measurable) ?_
  have hq3 : 0 < q ^ 3 := pow_pos hq 3
  have hdisj' : Pairwise fun i j => Disjoint (Icc (s + q ^ 3 * a i) (s + q ^ 3 * b i))
      (Icc (s + q ^ 3 * a j) (s + q ^ 3 * b j)) := by
    intro i j hij
    have h : Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)) := hdisj hij
    rw [Set.disjoint_left] at h ⊢
    intro x hx1 hx2
    have key : ∀ l, x ∈ Icc (s + q ^ 3 * a l) (s + q ^ 3 * b l) →
        (x - s) / q ^ 3 ∈ Icc (a l) (b l) := by
      intro l hl
      constructor
      · rw [le_div_iff₀ hq3]; linarith [hl.1]
      · rw [div_le_iff₀ hq3]; linarith [hl.2]
    exact h (key i hx1) (key j hx2)
  have hind := (hμ k (fun i => s + q ^ 3 * a i) (fun i => s + q ^ 3 * b i)
    (fun i => rescaleStep_time_lt s q hq (hab i)) hdisj').comp
    (fun _ => rescaleStepSheet q) (fun _ => ((continuous_const_smul _).comp
      (ContinuousMap.continuous_precomp _)).measurable)
  convert hind using 1
  funext i K
  ext z
  rfl

/-- A positive multiple of a reparametrized least upper bound. -/
theorem isLUB_range_rescaleStep {q : ℝ} (hq : 0 < q) {F : ℝ → ℝ} {v : ℝ}
    (h : IsLUB (range F) v) : IsLUB (range fun z => q⁻¹ * F (q ^ 2 * z)) (q⁻¹ * v) := by
  have hq2 : q ^ 2 ≠ 0 := by positivity
  have hr : (range fun z => q⁻¹ * F (q ^ 2 * z)) =
      (OrderIso.mulLeft₀ q⁻¹ (inv_pos.mpr hq)) '' range F := by
    ext v'
    simp only [mem_range, mem_image, OrderIso.mulLeft₀_apply, exists_exists_eq_and]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨q ^ 2 * z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z / q ^ 2, by rw [mul_div_cancel₀ z hq2]⟩
  rw [hr]
  exact (OrderIso.mulLeft₀ q⁻¹ (inv_pos.mpr hq)).isLUB_image'.mpr h

theorem metric_composition_rescaleStepLaw (s q : ℝ) (hq : 0 < q) {μ : FieldLaw}
    (hμ : metric_composition μ) : metric_composition (rescaleStepLaw s q hq μ) := by
  change ∀ᵐ K ∂(rescaleStepLaw s q hq μ : Measure Field), _
  rw [toMeasure_rescaleStepLaw, (measurableEmbedding_rescaleStepField s q hq).ae_map_iff]
  filter_upwards [hμ] with K hK
  intro a u c x y hau huc
  simp only [fieldAt_rescaleStepField, ← mul_add]
  have h := hK (s + q ^ 3 * a) (s + q ^ 3 * u) (s + q ^ 3 * c) (q ^ 2 * x) (q ^ 2 * y)
    (rescaleStep_time_lt s q hq hau) (rescaleStep_time_lt s q hq huc)
  exact isLUB_range_rescaleStep hq h

/-- The preimage of a finite-wedge marginal event under the rescaling is a finite
sum-separable event. -/
theorem preimage_rescaleStep_marginal (s q : ℝ) (hq : 0 < q) {a b : ℝ} (hab : a < b)
    (h : FiniteWedge) {m : ℕ} (ξ : Fin m → ℝ) (c : Fin m → ℝ) :
    rescaleStepField s q hq ⁻¹' {K | ∀ i, evolveWedge K h a b hab (ξ i) ≤ c i} =
      sepEvent (s + q ^ 3 * a) (s + q ^ 3 * b) (rescaleStep_time_lt s q hq hab)
        ((fun x => q ^ 2 * x) '' (h.sites : Set ℝ)) ((fun y => q ^ 2 * y) '' range ξ)
        (fun x => q * wedgeHeight h (x / q ^ 2)) (fun y => q * fiberMin ξ c (y / q ^ 2)) := by
  have hq2 : q ^ 2 ≠ 0 := by positivity
  set F : ℝ → ℝ → Field → ℝ := fun x y K => fieldAt K (s + q ^ 3 * a) (s + q ^ 3 * b)
    (rescaleStep_time_lt s q hq hab) (q ^ 2 * x) (q ^ 2 * y)
  let P : Field → ℝ → ℝ → Prop := fun K y v => ∀ x : h.sites, q * h.height x + F x y K ≤ q * v
  ext K
  simp only [mem_preimage, mem_ofPred_eq, evolveWedge_le_iff, fieldAt_rescaleStepField]
  have hstep : (∀ i, ∀ x : h.sites, h.height x + q⁻¹ * F x (ξ i) K ≤ c i) ↔
      ∀ i, P K (ξ i) (c i) := by
    refine forall_congr' fun i => forall_congr' fun x => ?_
    rw [← mul_le_mul_iff_of_pos_left hq, mul_add, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  change (∀ i, ∀ x : h.sites, h.height x + q⁻¹ * F x (ξ i) K ≤ c i) ↔ _
  rw [hstep, forall_iff_fiberMin ξ c (P K) (fun y v v' hvv' hP x =>
    (hP x).trans (mul_le_mul_of_nonneg_left hvv' hq.le))]
  simp only [sepEvent, mem_ofPred_eq, forall_mem_image, forall_mem_range, mul_div_cancel_left₀ _
    hq2]
  constructor
  · intro H x hx i
    have hx' : x ∈ h.sites := hx
    have := H i ⟨x, hx⟩
    simpa [F, wedgeHeight, hx'] using this
  · intro H i x
    obtain ⟨x, hx⟩ := x
    have := H hx i
    simpa [F, wedgeHeight, hx] using this

/-- **The marginal clause of the rescaled law**, from a second `IsDLLaw` law invariant under the
rescaling. -/
theorem marginal_rescaleStepLaw (s q : ℝ) (hq : 0 < q) {μ ν : FieldLaw} (hμ : IsDLLaw μ)
    (hν : IsDLLaw ν) (hνΦ : (ν : Measure Field).map (rescaleStepField s q hq) = ν)
    (a b : ℝ) (hab : a < b) (h : FiniteWedge) (m : ℕ+) (ξ : Fin (m : ℕ) → ℝ)
    (hξ : StrictMono ξ) (c : Fin (m : ℕ) → ℝ) :
    (rescaleStepLaw s q hq μ : Measure Field).real
        {K | ∀ i, evolveWedge K h a b hab (ξ i) ≤ c i} =
      mqrCdf h ⟨b - a, sub_pos.mpr hab⟩ ξ hξ c := by
  have hemb := measurableEmbedding_rescaleStepField s q hq
  rw [← hν.2.2 a b hab h m ξ hξ c, toMeasure_rescaleStepLaw, ← hνΦ, measureReal_def,
    measureReal_def, hemb.map_apply, hemb.map_apply, preimage_rescaleStep_marginal]
  have := measureReal_sepEvent_eq hμ hν (rescaleStep_time_lt s q hq hab)
    ((h.sites.finite_toSet.image (fun x => q ^ 2 * x)).countable)
    ((finite_range ξ).image (fun y => q ^ 2 * y)).countable
    (fun x => q * wedgeHeight h (x / q ^ 2)) (fun y => q * fiberMin ξ c (y / q ^ 2))
  simpa only [measureReal_def] using this

/-- **Time shift and 1:2:3 rescaling preserve `IsDLLaw`**, given one `IsDLLaw` law invariant
under the rescaling. -/
theorem isDLLaw_rescaleStepLaw (s q : ℝ) (hq : 0 < q) {μ ν : FieldLaw} (hμ : IsDLLaw μ)
    (hν : IsDLLaw ν) (hνΦ : (ν : Measure Field).map (rescaleStepField s q hq) = ν) :
    IsDLLaw (rescaleStepLaw s q hq μ) :=
  ⟨increment_independent_rescaleStepLaw s q hq hμ.1,
    metric_composition_rescaleStepLaw s q hq hμ.2.1,
    marginal_rescaleStepLaw s q hq hμ hν hνΦ⟩

end KPZIdentification.DZ

end
