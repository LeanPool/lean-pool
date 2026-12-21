/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import LeanPool.KPZDirectedLandscape.Fredholm.Envelope.Admissible

/-!
# Fredholm series on a conull domain

The Fredholm series of a kernel against a measure `μ` only sees the kernel on tuples of points
of a set `D` that carries `μ` (here `{u ≤ a}` or `{u ≤ −a}`, carried by the restricted measures of
NQR). The cut-off kernel `1_D(x) K(x, y) 1_D(y)` has the same minors almost everywhere, so an
envelope bound on `D × D` certifies admissibility (`isAdmissible_of_bound_on`), and the two
series agree. This is the repair of the global envelope of `IsNqrFredholmLimit` (PK5 audit): for
the RBM kernels a product bound holds only on the domain.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace KPZIdentification.RBM.TasepLimit

open KPZDirectedLandscape

variable {X 𝕜 : Type*} [RCLike 𝕜]

/-- The kernel cut off outside `D × D`. -/
@[expose] noncomputable def tlCutKernel (D : Set X) (K : X → X → 𝕜) (x y : X) : 𝕜 := by
  classical
  exact if x ∈ D ∧ y ∈ D then K x y else 0

theorem tlCutKernel_of_mem {D : Set X} (K : X → X → 𝕜) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    tlCutKernel D K x y = K x y := by
  simp only [tlCutKernel, hx, hy, and_self, ite_true]

variable [MeasurableSpace X]

theorem stronglyMeasurable_tlCutKernel {D : Set X} (hD : MeasurableSet D) {K : X → X → 𝕜}
    (hK : StronglyMeasurable (Function.uncurry K)) :
    StronglyMeasurable (Function.uncurry (tlCutKernel D K)) := by
  classical
  have hDD : MeasurableSet {p : X × X | p.1 ∈ D ∧ p.2 ∈ D} :=
    (measurable_fst hD).inter (measurable_snd hD)
  have : Function.uncurry (tlCutKernel D K) =
      {p : X × X | p.1 ∈ D ∧ p.2 ∈ D}.indicator (Function.uncurry K) := by
    funext p
    by_cases h : p.1 ∈ D ∧ p.2 ∈ D
    · rw [Set.indicator_of_mem (show p ∈ {p : X × X | p.1 ∈ D ∧ p.2 ∈ D} from h)]
      exact tlCutKernel_of_mem K h.1 h.2
    · rw [Set.indicator_of_notMem (show p ∉ {p : X × X | p.1 ∈ D ∧ p.2 ∈ D} from h)]
      simp only [Function.uncurry, tlCutKernel, h, ite_false]
  rw [this]
  exact hK.indicator hDD

variable {μ : Measure X} [SigmaFinite μ]

theorem tl_ae_forall_mem {D : Set X} (hD : ∀ᵐ x ∂μ, x ∈ D) (k : ℕ) :
    ∀ᵐ z ∂Fredholm.tupleMeasure μ k, ∀ i, z i ∈ D := by
  rw [ae_all_iff]
  intro i
  exact Measure.tendsto_eval_ae_ae hD

theorem minor_tlCutKernel_ae {D : Set X} (hD : ∀ᵐ x ∂μ, x ∈ D) (K : X → X → 𝕜) (k : ℕ) :
    Fredholm.minor (k := k) (tlCutKernel D K) =ᵐ[Fredholm.tupleMeasure μ k]
      Fredholm.minor K := by
  filter_upwards [tl_ae_forall_mem hD k] with z hz
  unfold Fredholm.minor
  congr 1
  ext i j
  simp only [Matrix.of_apply, tlCutKernel_of_mem K (hz i) (hz j)]

theorem isAdmissible_tlCutKernel_iff {D : Set X} (hD : ∀ᵐ x ∂μ, x ∈ D) (K : X → X → 𝕜) :
    Fredholm.IsAdmissible μ (tlCutKernel D K) ↔ Fredholm.IsAdmissible μ K := by
  have hint (k : ℕ) : (∫ z, ‖Fredholm.minor (tlCutKernel D K) z‖ ∂Fredholm.tupleMeasure μ k) =
      ∫ z, ‖Fredholm.minor K z‖ ∂Fredholm.tupleMeasure μ k :=
    integral_congr_ae ((minor_tlCutKernel_ae hD K k).mono fun z hz => by simp only [hz])
  constructor <;> intro h <;> constructor
  · exact fun k => (h.integrable_minor k).congr (minor_tlCutKernel_ae hD K k)
  · simpa only [hint] using h.summable_abs_integrals
  · exact fun k => (h.integrable_minor k).congr (minor_tlCutKernel_ae hD K k).symm
  · simpa only [hint] using h.summable_abs_integrals

theorem integral_minor_tlCutKernel {D : Set X} (hD : ∀ᵐ x ∂μ, x ∈ D) (K : X → X → 𝕜) (k : ℕ) :
    (∫ z, Fredholm.minor (tlCutKernel D K) z ∂Fredholm.tupleMeasure μ k) =
      ∫ z, Fredholm.minor K z ∂Fredholm.tupleMeasure μ k :=
  integral_congr_ae (minor_tlCutKernel_ae hD K k)

/-- An envelope bound on `D × D` with `D` carrying `μ` certifies admissibility. -/
theorem isAdmissible_of_bound_on {D : Set X} (hDm : MeasurableSet D) (hD : ∀ᵐ x ∂μ, x ∈ D)
    {K : X → X → 𝕜} {a b : X → ℝ} (hK : StronglyMeasurable (Function.uncurry K))
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hab : Integrable (fun x => a x * b x) μ)
    (hbound : ∀ x ∈ D, ∀ y ∈ D, ‖K x y‖ ≤ a x * b y) :
    Fredholm.IsAdmissible μ K := by
  classical
  refine (isAdmissible_tlCutKernel_iff hD K).1
    (Fredholm.isAdmissible_of_bound (stronglyMeasurable_tlCutKernel hDm hK) ha hb hab ?_)
  intro x y
  by_cases hxy : x ∈ D ∧ y ∈ D
  · rw [tlCutKernel_of_mem K hxy.1 hxy.2]
    exact hbound x hxy.1 y hxy.2
  · simp only [tlCutKernel, hxy, ite_false, norm_zero]
    exact mul_nonneg (ha x) (hb y)

/-- The Fredholm determinants of a kernel and of its cut-off agree. -/
theorem detOneSub_tlCutKernel {D : Set X} (hD : ∀ᵐ x ∂μ, x ∈ D) (K : Fredholm.Kernel 𝕜 μ) :
    Fredholm.detOneSub (⟨tlCutKernel D K.val, (isAdmissible_tlCutKernel_iff hD K.val).2
      K.property⟩ : Fredholm.Kernel 𝕜 μ) = Fredholm.detOneSub K := by
  unfold Fredholm.detOneSub Fredholm.term
  simp only [integral_minor_tlCutKernel hD]

end KPZIdentification.RBM.TasepLimit

end
