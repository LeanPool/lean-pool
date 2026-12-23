/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Positive
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Signed Riesz representation on `C₀`

On a locally compact, second-countable metric space `X` with its Borel σ-algebra, this file proves
`PLaplace.Radon.c0Action_bijective`: integration against a finite signed measure is a continuous
functional on `C₀(X, ℝ)`, and every continuous functional on `C₀(X, ℝ)` is integration against
exactly one finite signed measure.

The route:

* a finite signed measure acts through its Jordan parts, `∫ f ∂s = ∫ f ∂s⁺ - ∫ f ∂s⁻`
  (`PLaplace.Radon.R3_vint_sub`), which is continuous on `C₀`;
* for a continuous functional `L`, the positive part `L⁺ f = sup {L g | 0 ≤ g ≤ f}` on
  nonnegative compactly supported functions is additive and positively homogeneous
  (`PLaplace.Radon.R3_posVal_add`, `PLaplace.Radon.R3_posVal_smul`); `L⁺` and `L⁺ - L` are
  positive functionals on `C_c(X, ℝ)`, represented by Riesz–Markov–Kakutani measures of finite
  mass (`PLaplace.Radon.R3_isFiniteMeasure_riesz`);
* the difference of the two Riesz measures represents `L` on `C_c`, hence on `C₀` since `C_c` is
  dense in `C₀` (`PLaplace.Radon.R3_denseRange_incl`, by compact cutoffs);
* uniqueness: finite measures on `X` are regular, so `PLaplace.Radon.pos_ext_cc` identifies the
  Jordan parts up to the obvious rearrangement (`PLaplace.Radon.R3_ext`).
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ZeroAtInfty

namespace PLaplace.Radon

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-! ### `C_c` inside `C₀` -/

section Incl

omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The inclusion of `C_c(X, ℝ)` into `C₀(X, ℝ)`, as a linear map. -/
@[expose] noncomputable def R3_incl : C_c(X, ℝ) →ₗ[ℝ] C₀(X, ℝ) where
  toFun g := ⟨g.toContinuousMap, g.hasCompactSupport.is_zero_at_infty⟩
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

@[simp] lemma R3_incl_apply (g : C_c(X, ℝ)) (x : X) : R3_incl g x = g x := rfl

lemma R3_abs_le_norm (f : C₀(X, ℝ)) (x : X) : |f x| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

lemma R3_norm_le {f : C₀(X, ℝ)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |f x| ≤ c) : ‖f‖ ≤ c := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hc).2 fun x => by simpa [Real.norm_eq_abs] using h x

/-- Compact cutoffs: `C_c(X, ℝ)` is dense in `C₀(X, ℝ)`. -/
lemma R3_denseRange_incl : DenseRange (R3_incl (X := X)) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ := ε / 2 with hδ
  have hδpos : 0 < δ := half_pos hε
  let h : X → ℝ := fun x => f x - max (-δ) (min δ (f x))
  have hcont : Continuous h := by
    have := f.continuous
    fun_prop
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 <|
    (Metric.tendsto_nhds.1 (zero_at_infty f)) δ hδpos
  have hsupp : HasCompactSupport h := by
    refine HasCompactSupport.intro ht fun x hx => ?_
    have hx' : dist (f x) 0 < δ := hts hx
    rw [Real.dist_eq, sub_zero, abs_lt] at hx'
    simp only [h, min_eq_right hx'.2.le, max_eq_right hx'.1.le, sub_self]
  refine ⟨R3_incl ⟨⟨h, hcont⟩, hsupp⟩, ⟨_, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (R3_norm_le hδpos.le fun x => ?_) (half_lt_self hε)
  change |f x - (f x - max (-δ) (min δ (f x)))| ≤ δ
  rw [sub_sub_cancel, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

end Incl

/-! ### Integration against finite measures and signed measures -/

section Integral

omit [LocallyCompactSpace X] [SecondCountableTopology X]

/-- Integration against a finite measure, as a continuous functional on `C₀(X, ℝ)`. -/
@[expose] noncomputable def R3_intCLM (μ : Measure X) [IsFiniteMeasure μ] : StrongDual ℝ C₀(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun f := ∫ x, f x ∂μ
      map_add' f g := by
        simp only [FunLike.coe_add, Pi.add_apply]
        exact integral_add (f.toBCF.integrable μ) (g.toBCF.integrable μ)
      map_smul' c f := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        exact integral_const_mul c _ }
    (μ.real Set.univ)
    (fun f => by
      simpa using f.toBCF.norm_integral_le_mul_norm μ)

lemma R3_intCLM_apply (μ : Measure X) [IsFiniteMeasure μ] (f : C₀(X, ℝ)) :
    R3_intCLM μ f = ∫ x, f x ∂μ := rfl

/-- The integral against the difference of two finite measures. -/
lemma R3_vint_sub (P N : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure N] (f : C₀(X, ℝ)) :
    ∫ᵛ x, f x ∂<•(P.toSignedMeasure - N.toSignedMeasure) = ∫ x, f x ∂P - ∫ x, f x ∂N := by
  rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  · change Integrable _ P.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact f.toBCF.integrable P
  · change Integrable _ N.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact f.toBCF.integrable N

/-- The integral against a signed measure, through its Jordan decomposition. -/
lemma R3_vint_eq (s : SignedMeasure X) (f : C₀(X, ℝ)) :
    ∫ᵛ x, f x ∂<•s = ∫ x, f x ∂s.toJordanDecomposition.posPart -
      ∫ x, f x ∂s.toJordanDecomposition.negPart := by
  have hs : s = s.toJordanDecomposition.posPart.toSignedMeasure -
      s.toJordanDecomposition.negPart.toSignedMeasure :=
    (s.toSignedMeasure_toJordanDecomposition).symm
  conv_lhs => rw [hs]
  exact R3_vint_sub _ _ f

end Integral

/-! ### Uniqueness -/

/-- Two signed measures with the same integrals against `C₀(X, ℝ)` are equal. -/
lemma R3_ext {s₁ s₂ : SignedMeasure X} (h : ∀ f : C₀(X, ℝ), ∫ᵛ x, f x ∂<•s₁ = ∫ᵛ x, f x ∂<•s₂) :
    s₁ = s₂ := by
  set P₁ := s₁.toJordanDecomposition.posPart
  set N₁ := s₁.toJordanDecomposition.negPart
  set P₂ := s₂.toJordanDecomposition.posPart
  set N₂ := s₂.toJordanDecomposition.negPart
  have hmeas : P₁ + N₂ = P₂ + N₁ := by
    refine pos_ext_cc fun φ => ?_
    have hφ := h (R3_incl φ)
    rw [R3_vint_eq, R3_vint_eq] at hφ
    simp only [R3_incl_apply] at hφ
    have hint : ∀ μ : Measure X, IsFiniteMeasure μ → Integrable (fun x => φ x) μ :=
      fun μ _ => (R3_incl φ).toBCF.integrable μ
    rw [integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
      integral_add_measure (hint _ inferInstance) (hint _ inferInstance)]
    linarith
  have h₁ : s₁ = P₁.toSignedMeasure - N₁.toSignedMeasure :=
    (s₁.toSignedMeasure_toJordanDecomposition).symm
  have h₂ : s₂ = P₂.toSignedMeasure - N₂.toSignedMeasure :=
    (s₂.toSignedMeasure_toJordanDecomposition).symm
  rw [h₁, h₂, sub_eq_sub_iff_add_eq_add, ← Measure.toSignedMeasure_add,
    ← Measure.toSignedMeasure_add]
  exact Measure.toSignedMeasure_congr hmeas

/-! ### The positive part of a functional -/

section PosPart

open CompactlySupportedContinuousMap NNReal

omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

variable (L : StrongDual ℝ C₀(X, ℝ))

/-- The values of `L` on the nonnegative compactly supported functions below `f`. -/
@[expose] def R3_below (f : C_c(X, ℝ≥0)) : Set ℝ :=
  {r | ∃ g : C_c(X, ℝ≥0), g ≤ f ∧ L (R3_incl g.toReal) = r}

/-- The positive part of `L` at a nonnegative `f`: `sup {L g | 0 ≤ g ≤ f}`. -/
@[expose] noncomputable def R3_posVal (f : C_c(X, ℝ≥0)) : ℝ := sSup (R3_below L f)

lemma R3_ell_zero : L (R3_incl (0 : C_c(X, ℝ≥0)).toReal) = 0 := by
  have : (0 : C_c(X, ℝ≥0)).toReal = 0 := by ext x; simp
  rw [this, map_zero, map_zero]

lemma R3_ell_add (g h : C_c(X, ℝ≥0)) :
    L (R3_incl (g + h).toReal) = L (R3_incl g.toReal) + L (R3_incl h.toReal) := by
  rw [toReal_add, map_add, map_add]

lemma R3_ell_smul (c : ℝ≥0) (g : C_c(X, ℝ≥0)) :
    L (R3_incl (c • g).toReal) = c * L (R3_incl g.toReal) := by
  rw [toReal_smul, NNReal.smul_def, map_smul, map_smul, smul_eq_mul]

lemma R3_norm_incl_le {g f : C_c(X, ℝ≥0)} (h : g ≤ f) :
    ‖R3_incl g.toReal‖ ≤ ‖R3_incl f.toReal‖ :=
  R3_norm_le (norm_nonneg _) fun x => by
    have h1 := R3_abs_le_norm (R3_incl f.toReal) x
    simp only [R3_incl_apply, toReal_apply, NNReal.abs_eq] at h1 ⊢
    exact le_trans (NNReal.coe_le_coe.2 (le_def.1 h x)) h1

lemma R3_below_le {f : C_c(X, ℝ≥0)} {r : ℝ} (hr : r ∈ R3_below L f) :
    r ≤ ‖L‖ * ‖R3_incl f.toReal‖ := by
  obtain ⟨g, hg, rfl⟩ := hr
  calc L (R3_incl g.toReal) ≤ ‖L (R3_incl g.toReal)‖ := Real.le_norm_self _
    _ ≤ ‖L‖ * ‖R3_incl g.toReal‖ := L.le_opNorm _
    _ ≤ ‖L‖ * ‖R3_incl f.toReal‖ := by gcongr; exact R3_norm_incl_le hg

lemma R3_bdd (f : C_c(X, ℝ≥0)) : BddAbove (R3_below L f) :=
  ⟨_, fun _ hr => R3_below_le L hr⟩

lemma R3_zero_mem (f : C_c(X, ℝ≥0)) : (0 : ℝ) ∈ R3_below L f :=
  ⟨0, le_def.2 fun _ => by simp, R3_ell_zero L⟩

lemma R3_le_posVal {f g : C_c(X, ℝ≥0)} (hg : g ≤ f) :
    L (R3_incl g.toReal) ≤ R3_posVal L f :=
  le_csSup (R3_bdd L f) ⟨g, hg, rfl⟩

lemma R3_posVal_le {f : C_c(X, ℝ≥0)} {c : ℝ}
    (h : ∀ g : C_c(X, ℝ≥0), g ≤ f → L (R3_incl g.toReal) ≤ c) : R3_posVal L f ≤ c :=
  csSup_le ⟨0, R3_zero_mem L f⟩ (by rintro _ ⟨g, hg, rfl⟩; exact h g hg)

lemma R3_posVal_nonneg (f : C_c(X, ℝ≥0)) : 0 ≤ R3_posVal L f :=
  le_csSup (R3_bdd L f) (R3_zero_mem L f)

lemma R3_posVal_bound (f : C_c(X, ℝ≥0)) : R3_posVal L f ≤ ‖L‖ * ‖R3_incl f.toReal‖ :=
  R3_posVal_le L fun g hg => R3_below_le L ⟨g, hg, rfl⟩

lemma R3_posVal_add (f₁ f₂ : C_c(X, ℝ≥0)) :
    R3_posVal L (f₁ + f₂) = R3_posVal L f₁ + R3_posVal L f₂ := by
  apply le_antisymm
  · refine R3_posVal_le L fun g hg => ?_
    obtain ⟨g₂, hg₂⟩ :=
      CompactlySupportedContinuousMap.exists_add_of_le (inf_le_left : g ⊓ f₁ ≤ g)
    have h₂ : g₂ ≤ f₂ := by
      refine le_def.2 fun x => ?_
      have hx : g x ≤ f₁ x + f₂ x := le_def.1 hg x
      have hx2 : min (g x) (f₁ x) + g₂ x = g x := by
        simpa using congrArg (fun k : C_c(X, ℝ≥0) => k x) hg₂
      rcases le_total (g x) (f₁ x) with hle | hle
      · rw [min_eq_left hle] at hx2
        have : g₂ x = 0 := by simpa using hx2
        simp [this]
      · rw [min_eq_right hle] at hx2
        rw [← hx2] at hx
        exact le_of_add_le_add_left hx
    rw [← hg₂, R3_ell_add]
    exact add_le_add (R3_le_posVal L inf_le_right) (R3_le_posVal L h₂)
  · have key : ∀ g₁ : C_c(X, ℝ≥0), g₁ ≤ f₁ → ∀ g₂ : C_c(X, ℝ≥0), g₂ ≤ f₂ →
        L (R3_incl g₁.toReal) + L (R3_incl g₂.toReal) ≤ R3_posVal L (f₁ + f₂) := by
      intro g₁ h₁ g₂ h₂
      rw [← R3_ell_add]
      exact R3_le_posVal L (add_le_add h₁ h₂)
    have h1 : R3_posVal L f₁ ≤ R3_posVal L (f₁ + f₂) - R3_posVal L f₂ := by
      refine R3_posVal_le L fun g₁ h₁ => ?_
      have : R3_posVal L f₂ ≤ R3_posVal L (f₁ + f₂) - L (R3_incl g₁.toReal) := by
        refine R3_posVal_le L fun g₂ h₂ => ?_
        linarith [key g₁ h₁ g₂ h₂]
      linarith
    linarith

lemma R3_posVal_smul (c : ℝ≥0) (f : C_c(X, ℝ≥0)) :
    R3_posVal L (c • f) = c * R3_posVal L f := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, NNReal.coe_zero, zero_mul]
    refine le_antisymm (R3_posVal_le L fun g hg => ?_) (R3_posVal_nonneg L 0)
    have : g = 0 := le_antisymm hg (le_def.2 fun _ => by simp)
    rw [this, R3_ell_zero]
  · have hcpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    apply le_antisymm
    · refine R3_posVal_le L fun g hg => ?_
      have hg' : c⁻¹ • g ≤ f := by
        refine le_def.2 fun x => ?_
        have := le_def.1 hg x
        simp only [coe_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc)]
        exact this
      have : g = c • (c⁻¹ • g) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [this, R3_ell_smul]
      exact mul_le_mul_of_nonneg_left (R3_le_posVal L hg') c.2
    · rw [← le_div_iff₀' hcpos]
      refine R3_posVal_le L fun g hg => ?_
      rw [le_div_iff₀' hcpos, ← R3_ell_smul]
      refine R3_le_posVal L (le_def.2 fun x => ?_)
      have := le_def.1 hg x
      simp only [coe_smul, Pi.smul_apply, smul_eq_mul]
      gcongr

/-- The positive part of `L`, as an `ℝ≥0`-linear functional on `C_c(X, ℝ≥0)`. -/
@[expose] noncomputable def R3_posNN : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := ⟨R3_posVal L f, R3_posVal_nonneg L f⟩
  map_add' f g := NNReal.eq (R3_posVal_add L f g)
  map_smul' c f := NNReal.eq (R3_posVal_smul L c f)

/-- The positive part `L⁺` of `L`, as a positive functional on `C_c(X, ℝ)`. -/
@[expose] noncomputable def R3_posT : C_c(X, ℝ) →ₚ[ℝ] ℝ := toRealPositiveLinear (R3_posNN L)

lemma R3_toReal_nnrealPart {φ : C_c(X, ℝ)} (hφ : 0 ≤ φ) : φ.nnrealPart.toReal = φ := by
  ext x
  simp only [toReal_apply, nnrealPart_apply, Real.coe_toNNReal _ (le_def.1 hφ x)]

lemma R3_posT_apply_of_nonneg {φ : C_c(X, ℝ)} (hφ : 0 ≤ φ) :
    R3_posT L φ = R3_posVal L φ.nnrealPart := by
  rw [R3_posT, toRealPositiveLinear_apply, nnrealPart_neg_eq_zero_of_nonneg hφ, map_zero,
    NNReal.coe_zero, sub_zero]
  rfl

lemma R3_ell_le_posT {φ : C_c(X, ℝ)} (hφ : 0 ≤ φ) : L (R3_incl φ) ≤ R3_posT L φ := by
  rw [R3_posT_apply_of_nonneg L hφ]
  have := R3_le_posVal L (le_refl φ.nnrealPart)
  rwa [R3_toReal_nnrealPart hφ] at this

lemma R3_norm_incl_le_one {φ : C_c(X, ℝ)} (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    ‖R3_incl φ‖ ≤ 1 :=
  R3_norm_le zero_le_one fun x => by
    rw [R3_incl_apply, abs_of_nonneg (h01 x).1]
    exact (h01 x).2

lemma R3_posT_le {φ : C_c(X, ℝ)} (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) : R3_posT L φ ≤ ‖L‖ := by
  have hφ : 0 ≤ φ := le_def.2 fun x => (h01 x).1
  rw [R3_posT_apply_of_nonneg L hφ]
  refine (R3_posVal_bound L _).trans ?_
  rw [R3_toReal_nnrealPart hφ]
  calc ‖L‖ * ‖R3_incl φ‖ ≤ ‖L‖ * 1 := by gcongr; exact R3_norm_incl_le_one h01
    _ = ‖L‖ := mul_one _

/-- The negative part `L⁻ = L⁺ - L`, as a positive functional on `C_c(X, ℝ)`. -/
@[expose] noncomputable def R3_negT : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ ((R3_posT L).toLinearMap - (L.toLinearMap ∘ₗ R3_incl)) fun φ hφ => by
    change 0 ≤ R3_posT L φ - L (R3_incl φ)
    exact sub_nonneg.2 (R3_ell_le_posT L hφ)

lemma R3_negT_apply (φ : C_c(X, ℝ)) : R3_negT L φ = R3_posT L φ - L (R3_incl φ) := rfl

lemma R3_negT_le {φ : C_c(X, ℝ)} (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    R3_negT L φ ≤ 2 * ‖L‖ := by
  rw [R3_negT_apply]
  have h1 := R3_posT_le L h01
  have h2 : -L (R3_incl φ) ≤ ‖L‖ :=
    calc -L (R3_incl φ) ≤ ‖L (R3_incl φ)‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
      _ ≤ ‖L‖ * ‖R3_incl φ‖ := L.le_opNorm _
      _ ≤ ‖L‖ * 1 := by gcongr; exact R3_norm_incl_le_one h01
      _ = ‖L‖ := mul_one _
  linarith

end PosPart

/-! ### Finite mass of the Riesz measures -/

omit [SecondCountableTopology X] in
/-- A positive functional bounded on the tests with values in `[0, 1]` has a Riesz measure of
finite mass. -/
lemma R3_isFiniteMeasure_riesz (T : C_c(X, ℝ) →ₚ[ℝ] ℝ) (M : ℝ)
    (hT : ∀ φ : C_c(X, ℝ), (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → T φ ≤ M) :
    IsFiniteMeasure (RealRMK.rieszMeasure T) := by
  refine ⟨lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))⟩
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K _ => iSup_le fun hK => ?_
  obtain ⟨f, hf1, -, hfc, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  let φ : C_c(X, ℝ) := ⟨f, hfc⟩
  calc RealRMK.rieszMeasure T K ≤ ENNReal.ofReal (T φ) :=
        RealRMK.rieszMeasure_le_of_eq_one T (fun x => (hf01 x).1) hK (fun x hx => hf1 hx)
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hT φ fun x => hf01 x)

/-! ### Existence -/

lemma R3_exists (L : StrongDual ℝ C₀(X, ℝ)) :
    ∃ s : SignedMeasure X, ∀ f : C₀(X, ℝ), ∫ᵛ x, f x ∂<•s = L f := by
  have := R3_isFiniteMeasure_riesz (R3_posT L) ‖L‖ (fun _ h => R3_posT_le L h)
  have := R3_isFiniteMeasure_riesz (R3_negT L) (2 * ‖L‖) (fun _ h => R3_negT_le L h)
  refine ⟨(RealRMK.rieszMeasure (R3_posT L)).toSignedMeasure -
    (RealRMK.rieszMeasure (R3_negT L)).toSignedMeasure, fun f => ?_⟩
  rw [R3_vint_sub]
  have hEq : ⇑(R3_intCLM (RealRMK.rieszMeasure (R3_posT L)) -
      R3_intCLM (RealRMK.rieszMeasure (R3_negT L))) = ⇑L := by
    refine R3_denseRange_incl.equalizer (map_continuous _) (map_continuous _) (funext fun φ => ?_)
    simp only [Function.comp_apply, _root_.sub_apply, R3_intCLM_apply,
      R3_incl_apply]
    rw [riesz_integral, riesz_integral, R3_negT_apply]
    ring
  have := congrFun hEq f
  simpa only [_root_.sub_apply, R3_intCLM_apply] using this

/-- Signed Riesz representation on `C₀(X, ℝ)`: the integral against each finite signed measure is
a continuous functional, and each continuous functional is the integral against exactly one
finite signed measure. -/
theorem c0Action_bijective :
    (∀ s : SignedMeasure X, ∃ L : StrongDual ℝ C₀(X, ℝ),
      ∀ f : C₀(X, ℝ), L f = ∫ᵛ x, f x ∂<•s) ∧
    ∀ L : StrongDual ℝ C₀(X, ℝ), ∃! s : SignedMeasure X,
      ∀ f : C₀(X, ℝ), ∫ᵛ x, f x ∂<•s = L f := by
  refine ⟨fun s => ⟨R3_intCLM s.toJordanDecomposition.posPart -
    R3_intCLM s.toJordanDecomposition.negPart, fun f => ?_⟩, fun L => ?_⟩
  · rw [R3_vint_eq, _root_.sub_apply, R3_intCLM_apply, R3_intCLM_apply]
  · obtain ⟨s, hs⟩ := R3_exists L
    exact ⟨s, hs, fun s' hs' => R3_ext fun f => by rw [hs, hs']⟩

end PLaplace.Radon

end
