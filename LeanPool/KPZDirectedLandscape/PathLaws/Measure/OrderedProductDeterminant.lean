/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-! # Ordered product determinant -/

@[expose] public section

open MeasureTheory Set Filter
open BoundedContinuousFunction
open scoped Topology

namespace PathLaws

private theorem integrable_ordered_det {n : ℕ} (k : Fin n → ℝ → ℝ)
    (hk : ∀ i, Integrable (k i) volume) :
    Integrable (fun w : Fin n → ℝ => Matrix.det (fun i j => k i (w j))) volume := by
  -- Each term of the Leibniz expansion is a product of one-coordinate integrable functions.
  have hdet : (fun w : Fin n → ℝ => Matrix.det (fun i j => k i (w j))) =
      fun w => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i, k (σ i) (w i) :=
    funext fun w => Matrix.det_apply' _
  rw [hdet]
  exact integrable_finsetSum _ fun σ _ =>
    (Integrable.fintype_prod (fun i => hk (σ i))).const_mul _

private theorem measure_eq_of_tensor_integrals {n : ℕ}
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : Fin n → ℝ →ᵇ ℝ,
      (∫ w, ∏ i, f i (w i) ∂μ) = ∫ w, ∏ i, f i (w i) ∂ν) : μ = ν := by
  -- The product-test uniqueness theorem uses regularity and the finite-measure monotone class.
  let e := (MeasurableEquiv.prodPUnit (α := Fin n → ℝ)).symm
  apply e.map_measurableEquiv_injective
  apply Measure.ext_of_integral_prod_mul_boundedContinuousFunction
  intro f g
  rw [integral_map e.measurable.aemeasurable (by fun_prop),
    integral_map e.measurable.aemeasurable (by fun_prop)]
  change (∫ w, (∏ i, f i (w i)) * g PUnit.unit ∂μ) =
    ∫ w, (∏ i, f i (w i)) * g PUnit.unit ∂ν
  rw [integral_mul_const, integral_mul_const, h f]

private theorem exists_ordered_margin {n : ℕ} (a b : Fin n → ℝ)
    (hab : ∀ i j, i < j → b i < a j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i < j → b i + ε < a j - ε := by
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i j, i < j → b i + ε < a j - ε := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i < j
    · have hh := (isOpen_lt
          (show Continuous (fun ε : ℝ => b i + ε) from continuous_const.add continuous_id)
          (show Continuous (fun ε : ℝ => a j - ε) from continuous_const.sub continuous_id)
          ).mem_nhds (x := 0) (by
            simpa only [mem_ofPred_eq, add_zero, sub_zero] using (hab i j hij))
      exact Filter.Eventually.mono hh fun ε hε _ => hε
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨ε, hε, hεnear⟩ := (hnear.and_frequently (frequently_gt_nhds (0 : ℝ))).exists
  exact ⟨ε, hεnear, hε⟩

private theorem exists_ordered_cutoffs {n : ℕ} (a b : Fin n → ℝ)
    (hab : ∀ i j, i < j → b i < a j) :
    ∃ θ : Fin n → C(ℝ, ℝ),
      (∀ i, EqOn (θ i) 1 (Icc (a i) (b i)) ∧ HasCompactSupport (θ i) ∧
        ∀ x, θ i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i j, i < j → ∀ x ∈ tsupport (θ i), ∀ y ∈ tsupport (θ j), x < y) := by
  obtain ⟨ε, hε, hgap⟩ := exists_ordered_margin a b hab
  have hcut (i : Fin n) := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_Icc : IsCompact (Icc (a i) (b i)))
    (isOpen_Ioo : IsOpen (Ioo (a i - ε) (b i + ε)))
    (show Icc (a i) (b i) ⊆ Ioo (a i - ε) (b i + ε) by
      intro x hx
      constructor <;> linarith only [hx.1, hx.2, hε])
  choose θ hone hcompact hsupp hbound using hcut
  refine ⟨θ, fun i => ⟨hone i, hcompact i, hbound i⟩, ?_⟩
  intro i j hij x hx y hy
  exact ((hsupp i hx).2.trans (hgap i j hij)).trans (hsupp j hy).1

private theorem integral_withDensity_ofReal_bounded {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] (μ : Measure X) (q : X →ᵇ ℝ)
    (hq : ∀ x, 0 ≤ q x) (f : X → ℝ) :
    (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (q x))) =
      ∫ x, q x * f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul q.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hq _), smul_eq_mul]

private theorem restrict_withDensity_of_eq_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q : X → ℝ) (A : Set X) (hA : MeasurableSet A)
    (hq : EqOn q 1 A) :
    (μ.withDensity (fun x => ENNReal.ofReal (q x))).restrict A = μ.restrict A := by
  rw [restrict_withDensity hA]
  have heq : (fun x => ENNReal.ofReal (q x)) =ᵐ[μ.restrict A] 1 := by
    filter_upwards [ae_restrict_mem hA] with x hx
    simp only [hq hx, Pi.one_apply, ENNReal.ofReal_one]
  rw [withDensity_congr_ae heq, withDensity_one]

private theorem restrict_box_eq_of_ordered_test_integrals {n : ℕ}
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (htest : ∀ φ : Fin n → ℝ → ℝ,
      (∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i)) →
      (∀ i j, i < j → ∀ x ∈ tsupport (φ i), ∀ y ∈ tsupport (φ j), x < y) →
      (∫ w, ∏ i, φ i (w i) ∂μ) = ∫ w, ∏ i, φ i (w i) ∂ν)
    (a b : Fin n → ℝ) (hab : ∀ i j, i < j → b i < a j) :
    μ.restrict (univ.pi fun i => Icc (a i) (b i)) =
      ν.restrict (univ.pi fun i => Icc (a i) (b i)) := by
  classical
  obtain ⟨θ, hθ, horder⟩ := exists_ordered_cutoffs a b hab
  let Θ : (Fin n → ℝ) →ᵇ ℝ := ∏ i,
    (ofCompactSupport (θ i) (θ i).continuous (hθ i).2.1).compContinuous
      ⟨fun w => w i, continuous_apply i⟩
  have hΘ (w : Fin n → ℝ) : Θ w = ∏ i, θ i (w i) := by
    simp only [Θ, FunLike.coe_prod, Finset.prod_apply, compContinuous_apply, ofCompactSupport]
    rfl
  have hΘnonneg (w : Fin n → ℝ) : 0 ≤ Θ w := by
    rw [hΘ]
    exact Finset.prod_nonneg fun i _ => ((hθ i).2.2 _).1
  let μθ := μ.withDensity (fun w => ENNReal.ofReal (Θ w))
  let νθ := ν.withDensity (fun w => ENNReal.ofReal (Θ w))
  have : IsFiniteMeasure μθ := isFiniteMeasure_withDensity_ofReal (Θ.integrable μ).2
  have : IsFiniteMeasure νθ := isFiniteMeasure_withDensity_ofReal (Θ.integrable ν).2
  -- Multiplying arbitrary bounded continuous tests by the cutoffs preserves ordered supports.
  have heq : μθ = νθ := by
    apply measure_eq_of_tensor_integrals
    intro f
    rw [integral_withDensity_ofReal_bounded μ Θ hΘnonneg,
      integral_withDensity_ofReal_bounded ν Θ hΘnonneg]
    have hprod (w : Fin n → ℝ) :
        Θ w * ∏ i, f i (w i) = ∏ i, (θ i (w i) * f i (w i)) := by
      rw [hΘ, Finset.prod_mul_distrib]
    simp_rw [hprod]
    apply htest (fun i x => θ i x * f i x)
    · intro i
      exact ⟨(θ i).continuous.mul (f i).continuous, (hθ i).2.1.mul_right⟩
    · intro i j hij x hx y hy
      exact horder i j hij x (tsupport_mul_subset_left hx) y
        (tsupport_mul_subset_left hy)
  let A := univ.pi fun i => Icc (a i) (b i)
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hone : EqOn Θ 1 A := by
    intro w hw
    rw [hΘ]
    exact Finset.prod_eq_one fun i _ => (hθ i).1 (hw i (mem_univ i))
  -- On the compact box the weight is one, so weighted equality is ordinary equality.
  calc
    μ.restrict A = μθ.restrict A := (restrict_withDensity_of_eq_one μ Θ A hA hone).symm
    _ = νθ.restrict A := congrArg (fun ξ : Measure (Fin n → ℝ) => ξ.restrict A) heq
    _ = ν.restrict A := restrict_withDensity_of_eq_one ν Θ A hA hone

private theorem restrict_chamber_eq_of_ordered_test_integrals {n : ℕ}
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (htest : ∀ φ : Fin n → ℝ → ℝ,
      (∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i)) →
      (∀ i j, i < j → ∀ x ∈ tsupport (φ i), ∀ y ∈ tsupport (φ j), x < y) →
      (∫ w, ∏ i, φ i (w i) ∂μ) = ∫ w, ∏ i, φ i (w i) ∂ν) :
    μ.restrict {w | StrictMono w} = ν.restrict {w | StrictMono w} := by
  classical
  let Q := {q : (Fin n → ℚ) × (Fin n → ℚ) //
    ∀ i j, i < j → (q.2 i : ℝ) < (q.1 j : ℝ)}
  let K (q : Q) : Set (Fin n → ℝ) :=
    univ.pi fun i => Icc (q.val.1 i : ℝ) (q.val.2 i : ℝ)
  -- Strict configurations are covered by the countably many separated rational compact boxes.
  have hcover : {w : Fin n → ℝ | StrictMono w} = ⋃ q : Q, K q := by
    ext w
    constructor
    · intro hw
      obtain ⟨ε, hε, hgap⟩ := exists_ordered_margin w w hw
      have hleft (i : Fin n) := exists_rat_btwn (show w i - ε < w i by linarith only [hε])
      have hright (i : Fin n) := exists_rat_btwn (show w i < w i + ε by linarith only [hε])
      choose a ha using hleft
      choose b hb using hright
      have hq : ∀ i j, i < j → (b i : ℝ) < (a j : ℝ) := by
        intro i j hij
        exact ((hb i).2.trans (hgap i j hij)).trans (ha j).1
      refine mem_iUnion.mpr ⟨⟨(a, b), hq⟩, ?_⟩
      intro i _
      exact ⟨(ha i).2.le, (hb i).1.le⟩
    · intro hw
      obtain ⟨q, hq⟩ := mem_iUnion.mp hw
      intro i j hij
      exact ((hq i (mem_univ i)).2.trans_lt (q.property i j hij)).trans_le (hq j (mem_univ j)).1
  rw [hcover, Measure.restrict_iUnion_congr]
  intro q
  exact restrict_box_eq_of_ordered_test_integrals μ ν htest _ _ q.property

private theorem integral_density_parts {n : ℕ} (d : (Fin n → ℝ) → ℝ)
    (hd : Integrable d volume) (f : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ w, f w ∂volume.withDensity (fun w => ENNReal.ofReal (d w))) -
        (∫ w, f w ∂volume.withDensity (fun w => ENNReal.ofReal (-d w))) =
      ∫ w, f w * d w := by
  have hneg : Integrable (fun w => -d w) volume := hd.neg
  rw [integral_withDensity_eq_integral_toReal_smul₀
      hd.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀
      hneg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  rw [← integral_sub
    (hd.pos_part.mul_bdd f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun w => f.norm_coe_le_norm w))
    (hd.neg_part.mul_bdd f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun w => f.norm_coe_le_norm w))]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    change max (d w) 0 * f w - max (-d w) 0 * f w = f w * d w
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self, mul_comm]

/-- The ordered compact tests in `prop:KMG` determine the determinant integral on every
measurable ordered product. This is the finite-measure extension step of part (i). -/
theorem measure_ordered_product_eq_integral_det {n : ℕ} (N : Measure (Fin n → ℝ))
    [IsFiniteMeasure N] (k : Fin n → ℝ → ℝ) (hk : ∀ i, Integrable (k i) volume)
    (htest : ∀ φ : Fin n → ℝ → ℝ,
      (∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i)) →
      (∀ i j, i < j → ∀ x ∈ tsupport (φ i), ∀ y ∈ tsupport (φ j), x < y) →
      let f := fun w => ∏ i, φ i (w i)
      let d := fun w => Matrix.det (fun i j => k i (w j))
      Integrable f N ∧ Integrable (fun w => f w * d w) volume ∧
      (∫ w, f w ∂N) = ∫ w, f w * d w) :
    ∀ B : Fin n → Set ℝ, MeasurableSet (univ.pi B) →
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) →
      let d := fun w => Matrix.det (fun i j => k i (w j))
      IntegrableOn d (univ.pi B) volume ∧
        (N (univ.pi B)).toReal = ∫ w in univ.pi B, d w := by
  classical
  let d := fun w : Fin n → ℝ => Matrix.det (fun i j => k i (w j))
  have hd : Integrable d volume := integrable_ordered_det k hk
  -- Move the negative part to the measure side so that both sides are finite positive measures.
  let P : Measure (Fin n → ℝ) := volume.withDensity (fun w => ENNReal.ofReal (d w))
  let M : Measure (Fin n → ℝ) := volume.withDensity (fun w => ENNReal.ofReal (-d w))
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hd.2
  have : IsFiniteMeasure M := isFiniteMeasure_withDensity_ofReal hd.neg.2
  have hchamber : (N + M).restrict {w | StrictMono w} = P.restrict {w | StrictMono w} := by
    apply restrict_chamber_eq_of_ordered_test_integrals
    intro φ hφ horder
    let f : (Fin n → ℝ) →ᵇ ℝ := ∏ i,
      (ofCompactSupport (φ i) (hφ i).1 (hφ i).2).compContinuous
        ⟨fun w => w i, continuous_apply i⟩
    have hf (w : Fin n → ℝ) : f w = ∏ i, φ i (w i) := by
      simp only [f, FunLike.coe_prod, Finset.prod_apply, compContinuous_apply, ofCompactSupport]
      rfl
    have hidentity := (htest φ hφ horder).2.2
    have hparts := integral_density_parts d hd f
    simp_rw [hf] at hparts
    have hsum := integral_add_measure (f.integrable N) (f.integrable M)
    simp_rw [hf] at hsum
    change (∫ w, ∏ i, φ i (w i) ∂(N + M)) = ∫ w, ∏ i, φ i (w i) ∂P
    rw [hsum, hidentity]
    exact (eq_add_of_sub_eq hparts).symm
  intro B hB horder
  refine ⟨hd.integrableOn, ?_⟩
  -- Ordered products lie in the chamber; only the product itself needs to be measurable.
  have hsub : univ.pi B ⊆ {w | StrictMono w} := by
    intro w hw i j hij
    exact horder i j hij _ (hw i (mem_univ i)) _ (hw j (mem_univ j))
  have hrestrict := Measure.restrict_congr_mono hsub hchamber
  have hmass := congrArg (fun ξ : Measure (Fin n → ℝ) => ξ univ) hrestrict
  simp only [Measure.restrict_apply_univ, add_apply] at hmass
  have hreal := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add (measure_ne_top N _) (measure_ne_top M _)] at hreal
  have hint := integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (hd.integrableOn (s := univ.pi B))
  change (N (univ.pi B)).toReal = ∫ w in univ.pi B, d w
  rw [hint]
  change (N (univ.pi B)).toReal =
    (∫⁻ w in univ.pi B, ENNReal.ofReal (d w)).toReal -
      (∫⁻ w in univ.pi B, ENNReal.ofReal (-d w)).toReal
  rw [← withDensity_apply _ hB, ← withDensity_apply _ hB]
  exact eq_sub_of_add_eq hreal

end PathLaws
