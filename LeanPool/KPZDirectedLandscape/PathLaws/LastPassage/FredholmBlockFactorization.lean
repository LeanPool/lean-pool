/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFredholmConvergence
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Cast

/-! # Fredholm block factorization -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PathLaws

/-- Every literal determinant coefficient is integrable and the coefficients
are absolutely summable under the separable envelope, by
`abs_fredholm_coefficient_le` and `summable_fredholm_hadamard`. -/
theorem summable_abs_fredholm_coefficients {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ)
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (w : X → ℝ) (hwpos : ∀ x, 0 < w x)
    (hw : Integrable (fun x => w x ^ 2) μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x y, |K x y| ≤ C * w x * w y) :
    (∀ m : ℕ, Integrable (fun x : Fin m → X =>
      (Matrix.of fun i j => K (x i) (x j)).det) (Measure.pi (fun _ => μ))) ∧
      Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det
        ∂(Measure.pi (fun _ => μ))|) := by
  -- Integrate the nonnegative square weight to form the Hadamard constant.
  have hW : 0 ≤ ∫ x, w x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hs := summable_fredholm_hadamard (C * ∫ x, w x ^ 2 ∂μ) (mul_nonneg hC hW)
  -- Bound each absolute coefficient by that summable sequence.
  refine ⟨?_, ?_⟩
  · intro m
    exact (abs_fredholm_coefficient_le μ K hK w hwpos hw C hC hbound m).1
  · apply hs.of_norm_bounded
    intro m
    simpa only [Real.norm_eq_abs, abs_abs] using
      (abs_fredholm_coefficient_le μ K hK w hwpos hw C hC hbound m).2

end PathLaws

namespace PathLaws

/-- The determinant of the direct-sum kernel on an already separated tuple
factors into its diagonal determinants, by `Matrix.det_fromBlocks_zero₂₁`. -/
theorem direct_sum_kernel_det {X Y : Type*} (K : X → X → ℝ) (L : Y → Y → ℝ)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (x : ι → X) (y : κ → Y) :
    (Matrix.of fun i j : ι ⊕ κ =>
      match i, j with
      | .inl i, .inl j => K (x i) (x j)
      | .inr i, .inr j => L (y i) (y j)
      | _, _ => 0).det =
      (Matrix.of fun i j => K (x i) (x j)).det *
        (Matrix.of fun i j => L (y i) (y j)).det := by
  -- Identify the sampled matrix with its two diagonal blocks.
  have h : (Matrix.of fun i j : ι ⊕ κ =>
      match i, j with
      | .inl i, .inl j => K (x i) (x j)
      | .inr i, .inr j => L (y i) (y j)
      | _, _ => 0) =
      Matrix.fromBlocks (Matrix.of fun i j => K (x i) (x j)) 0 0
        (Matrix.of fun i j => L (y i) (y j)) := by
    ext i j
    cases i <;> cases j <;> rfl
  -- The determinant of a block triangular matrix is the product of its diagonal determinants.
  exact (congrArg Matrix.det h).trans (Matrix.det_fromBlocks_zero₂₁ _ _ _)

end PathLaws

namespace PathLaws

/-- Simultaneously reordering the rows and columns of a sampled direct-sum
kernel preserves its determinant; the separated blocks then factor by
`Matrix.det_submatrix_equiv_self` and `direct_sum_kernel_det`. -/
theorem direct_sum_kernel_det_reindex {X Y : Type*} (K : X → X → ℝ) (L : Y → Y → ℝ)
    {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] (e : ι ⊕ κ ≃ τ) (x : ι → X) (y : κ → Y) :
    (Matrix.of fun i j : τ =>
      match e.symm i, e.symm j with
      | .inl i, .inl j => K (x i) (x j)
      | .inr i, .inr j => L (y i) (y j)
      | _, _ => 0).det =
      (Matrix.of fun i j => K (x i) (x j)).det *
        (Matrix.of fun i j => L (y i) (y j)).det := by
  -- Reindex rows and columns together by the canonical split of the positions.
  have h := Matrix.det_submatrix_equiv_self e (Matrix.of fun i j : τ =>
      match e.symm i, e.symm j with
      | .inl i, .inl j => K (x i) (x j)
      | .inr i, .inr j => L (y i) (y j)
      | _, _ => 0)
  -- The reordered matrix has two diagonal blocks.
  change (Matrix.of fun i j : ι ⊕ κ =>
    match e.symm (e i), e.symm (e j) with
    | .inl i, .inl j => K (x i) (x j)
    | .inr i, .inr j => L (y i) (y j)
    | _, _ => 0).det = _ at h
  simp only [Equiv.symm_apply_apply] at h
  exact
    h.symm.trans (direct_sum_kernel_det K L x y)

end PathLaws

namespace PathLaws

/-- A finite product of sum measures expands over all choices of summand,
by `Measure.pi_eq` and `Fintype.prod_sum`. Each Boolean function records the
positions assigned to the first measure. -/
theorem pi_add_eq_sum_choices {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    Measure.pi (fun _ : ι => μ + ν) =
      ∑ b : ι → Bool, Measure.pi (fun i => if b i then μ else ν) := by
  classical
  -- It suffices to compare the two measures on measurable rectangles.
  apply Measure.pi_eq
  intro s hs
  have hsf (b : ι → Bool) : ∀ i, SigmaFinite (if b i then μ else ν) := by
    intro i
    split <;> infer_instance
  -- Evaluate the product measures and expand the finite product of sums.
  simp only [FunLike.coe_sum, Finset.sum_apply, Measure.pi_pi, add_apply]
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => if b then μ (s i) else ν (s i))
  have hi (b : ι → Bool) (i : ι) : (if b i then μ else ν) (s i) =
      (if b i then μ (s i) else ν (s i)) := by
    cases b i <;> rfl
  simp_rw [hi]
  simpa using h.symm

end PathLaws

namespace PathLaws

private def sumKernel {X Y : Type*} (K : X → X → ℝ) (L : Y → Y → ℝ) :
    X ⊕ Y → X ⊕ Y → ℝ
  | .inl x, .inl y => K x y
  | .inr x, .inr y => L x y
  | _, _ => 0

private theorem measurable_sumKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {K : X → X → ℝ} {L : Y → Y → ℝ}
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hL : Measurable (fun p : Y × Y => L p.1 p.2)) :
    Measurable (fun p : (X ⊕ Y) × (X ⊕ Y) => sumKernel K L p.1 p.2) := by
  -- Distribute the two sum coordinates into four measurable rectangles.
  let e := MeasurableEquiv.sumProdSum X Y X Y
  have h : Measurable (Sum.elim (Sum.elim (fun p : X × X => K p.1 p.2)
      (fun _ : X × Y => (0 : ℝ))) (Sum.elim (fun _ : Y × X => (0 : ℝ))
      (fun p : Y × Y => L p.1 p.2))) :=
    measurable_fun_sum (measurable_fun_sum hK measurable_const)
      (measurable_fun_sum measurable_const hL)
  convert h.comp e.measurable using 1
  funext ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem sigmaFinite_map_inl {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] : SigmaFinite (μ.map (Sum.inl : X → X ⊕ Y)) :=
  (show MeasurableEmbedding (Sum.inl : X → X ⊕ Y) from
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩).sigmaFinite_map

private theorem sigmaFinite_map_inr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] : SigmaFinite (ν.map (Sum.inr : Y → X ⊕ Y)) :=
  (show MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) from
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩).sigmaFinite_map

private theorem split_determinant_integral {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X → X → ℝ) (L : Y → Y → ℝ)
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hL : Measurable (fun p : Y × Y => L p.1 p.2))
    {k l : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ] (e : Fin k ⊕ Fin l ≃ τ)
    (hKi : Integrable (fun x : Fin k → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi (fun _ => μ)))
    (hLi : Integrable (fun y : Fin l → Y => (Matrix.of fun i j => L (y i) (y j)).det)
      (Measure.pi (fun _ => ν))) :
    let ρ : τ → Measure (X ⊕ Y) := fun i => Sum.elim
      (fun _ => μ.map Sum.inl) (fun _ => ν.map Sum.inr) (e.symm i)
    Integrable (fun z : τ → X ⊕ Y => (Matrix.of fun i j => sumKernel K L (z i) (z j)).det)
      (Measure.pi ρ) ∧
    (∫ z : τ → X ⊕ Y, (Matrix.of fun i j => sumKernel K L (z i) (z j)).det ∂(Measure.pi ρ)) =
      (∫ x : Fin k → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi (fun _ => μ))) *
      (∫ y : Fin l → Y, (Matrix.of fun i j => L (y i) (y j)).det ∂(Measure.pi (fun _ => ν))) := by
  dsimp only
  let ρ : τ → Measure (X ⊕ Y) := fun i => Sum.elim
    (fun _ => μ.map Sum.inl) (fun _ => ν.map Sum.inr) (e.symm i)
  let hμ := sigmaFinite_map_inl (Y := Y) μ
  let hν := sigmaFinite_map_inr (X := X) ν
  let hρ (i : τ) : SigmaFinite (ρ i) := by
    dsimp [ρ]
    cases e.symm i
    · exact hμ
    · exact hν
  -- Embed each block into the sum space, glue its coordinates, and reindex.
  have hleft : MeasurePreserving (fun (x : Fin k → X) i => Sum.inl (x i))
      (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ.map (Sum.inl : X → X ⊕ Y))) :=
    measurePreserving_pi _ _ (fun _ => ⟨measurable_inl, rfl⟩)
  have hright : MeasurePreserving (fun (y : Fin l → Y) i => Sum.inr (y i))
      (Measure.pi (fun _ => ν)) (Measure.pi (fun _ => ν.map (Sum.inr : Y → X ⊕ Y))) :=
    measurePreserving_pi _ _ (fun _ => ⟨measurable_inr, rfl⟩)
  let E := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => X ⊕ Y)).symm
  have hp₀ := measurePreserving_sumPiEquivProdPi_symm (fun i => ρ (e i))
  have hp₁ := measurePreserving_piCongrLeft ρ e
  have he : (fun i => ρ (e i)) = Sum.elim (fun _ => μ.map Sum.inl)
      (fun _ => ν.map Sum.inr) := by
    funext i
    simp only [ρ, Equiv.symm_apply_apply]
  have hp₀' : MeasurePreserving E
      ((Measure.pi (fun _ : Fin k => μ.map Sum.inl)).prod
        (Measure.pi (fun _ : Fin l => ν.map Sum.inr)))
      (Measure.pi (fun i => ρ (e i))) := by
    simpa only [ρ, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using hp₀
  have hp₂ := hp₀'.comp (hleft.prod hright)
  rw [he] at hp₂
  rw [he] at hp₁
  let g (p : (Fin k → X) × (Fin l → Y)) (i : τ) :=
    Sum.elim (fun j => Sum.inl (p.1 j)) (fun j => Sum.inr (p.2 j)) (e.symm i)
  have hp : MeasurePreserving g ((Measure.pi (fun _ : Fin k => μ)).prod
      (Measure.pi (fun _ : Fin l => ν))) (Measure.pi ρ) := by
    convert hp₁.comp hp₂ using 1
    funext p i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply,
      g, Equiv.symm_apply_apply]
    cases j <;> rfl
  let D (z : τ → X ⊕ Y) := (Matrix.of fun i j => sumKernel K L (z i) (z j)).det
  have hD : Measurable D := by
    apply (continuous_id.matrix_det.measurable).comp
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable (fun z : τ → X ⊕ Y => sumKernel K L (z i) (z j))
    exact (measurable_sumKernel hK hL).comp
      (show Measurable (fun z : τ → X ⊕ Y => (z i, z j)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  -- Apply the same permutation to both matrix axes and factor the diagonal blocks.
  have hfactor : D ∘ g = fun p : (Fin k → X) × (Fin l → Y) =>
      (Matrix.of fun i j => K (p.1 i) (p.1 j)).det *
      (Matrix.of fun i j => L (p.2 i) (p.2 j)).det := by
    funext p
    refine Eq.trans (congrArg Matrix.det ?_) (direct_sum_kernel_det_reindex K L e p.1 p.2)
    ext i j
    simp only [Matrix.of_apply]
    dsimp only [g]
    cases e.symm i <;> cases e.symm j <;> rfl
  -- Transfer integrability and the integral through the map, then use product integration.
  have hi := hKi.mul_prod hLi
  have hm := hp.map_eq
  have hint := integrable_map_measure (μ := (Measure.pi (fun _ : Fin k => μ)).prod
    (Measure.pi (fun _ : Fin l => ν))) (g := D) hD.aestronglyMeasurable hp.aemeasurable
  change Integrable D (Measure.pi ρ) ∧ _
  refine ⟨?_, ?_⟩
  · rw [hm, hfactor] at hint
    exact hint.mpr hi
  · change (∫ z, D z ∂(Measure.pi ρ)) = _
    rw [← hm, integral_map hp.aemeasurable hD.aestronglyMeasurable]
    change (∫ p, (D ∘ g) p ∂_) = _
    rw [hfactor]
    exact integral_prod_mul (fun x : Fin k → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (fun y : Fin l → Y => (Matrix.of fun i j => L (y i) (y j)).det)

end PathLaws

namespace PathLaws

/-- The signed Fredholm coefficient of a literal direct sum is the finite
Cauchy product of its block coefficients. This uses the determinant
integrability in `integrable_fredholm_determinant` and the two-fiber
decomposition in `pi_add_eq_sum_choices`. -/
theorem fredholm_direct_sum_coefficient {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X → X → ℝ) (L : Y → Y → ℝ)
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hL : Measurable (fun p : Y × Y => L p.1 p.2))
    (w : X → ℝ) (v : Y → ℝ) (hwpos : ∀ x, 0 < w x) (hvpos : ∀ y, 0 < v y)
    (hw : Integrable (fun x => w x ^ 2) μ) (hv : Integrable (fun y => v y ^ 2) ν)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hKw : ∀ x y, |K x y| ≤ C * w x * w y)
    (hLv : ∀ x y, |L x y| ≤ D * v x * v y) (m : ℕ) :
    let S : (X ⊕ Y) → (X ⊕ Y) → ℝ := fun a b =>
      match a, b with
      | .inl x, .inl y => K x y
      | .inr x, .inr y => L x y
      | _, _ => 0
    let ρ := μ.map (Sum.inl : X → X ⊕ Y) + ν.map (Sum.inr : Y → X ⊕ Y)
    (∀ k, Integrable (fun x : Fin k → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi (fun _ => μ))) ∧
    (∀ l, Integrable (fun y : Fin l → Y => (Matrix.of fun i j => L (y i) (y j)).det)
      (Measure.pi (fun _ => ν))) ∧
    Integrable (fun z : Fin m → X ⊕ Y => (Matrix.of fun i j => S (z i) (z j)).det)
      (Measure.pi (fun _ => ρ)) ∧
    (-1 : ℝ)^m / m.factorial * (∫ z : Fin m → X ⊕ Y,
      (Matrix.of fun i j => S (z i) (z j)).det ∂(Measure.pi (fun _ => ρ))) =
      ∑ p ∈ Finset.antidiagonal m,
        ((-1 : ℝ)^p.1 / p.1.factorial * (∫ x : Fin p.1 → X,
          (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi (fun _ => μ)))) *
        ((-1 : ℝ)^p.2 / p.2.factorial * (∫ y : Fin p.2 → Y,
          (Matrix.of fun i j => L (y i) (y j)).det ∂(Measure.pi (fun _ => ν)))) := by
  classical
  dsimp only
  -- The separate envelopes make the determinant integrable for every block size.
  have hKi := integrable_fredholm_determinant μ K hK w hwpos hw C hC hKw
  have hLi := integrable_fredholm_determinant ν L hL v hvpos hv D hD hLv
  refine ⟨hKi, hLi, ?_⟩
  let A (k : ℕ) := ∫ x : Fin k → X,
    (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi (fun _ => μ))
  let B (l : ℕ) := ∫ y : Fin l → Y,
    (Matrix.of fun i j => L (y i) (y j)).det ∂(Measure.pi (fun _ => ν))
  let F (z : Fin m → X ⊕ Y) := (Matrix.of fun i j => sumKernel K L (z i) (z j)).det
  let μ' := μ.map (Sum.inl : X → X ⊕ Y)
  let ν' := ν.map (Sum.inr : Y → X ⊕ Y)
  let hμ : SigmaFinite μ' := sigmaFinite_map_inl μ
  let hν : SigmaFinite ν' := sigmaFinite_map_inr ν
  let P (b : Fin m → Bool) := Measure.pi (fun i => if b i then μ' else ν')
  let t (b : Fin m → Bool) : Finset (Fin m) := Finset.univ.filter (fun i => b i)
  change Integrable F (Measure.pi (fun _ => μ' + ν')) ∧
    (-1 : ℝ)^m / m.factorial * (∫ z, F z ∂(Measure.pi (fun _ => μ' + ν'))) =
      ∑ p ∈ Finset.antidiagonal m, ((-1 : ℝ)^p.1 / p.1.factorial * A p.1) *
        ((-1 : ℝ)^p.2 / p.2.factorial * B p.2)
  -- Split each pattern into its two fibers, numbered by their finite cardinalities.
  have hpattern (b : Fin m → Bool) :
      Integrable F (P b) ∧ (∫ z, F z ∂(P b)) = A (t b).card * B (m - (t b).card) := by
    let q : Fin m → Prop := fun i => b i
    have hk : Fintype.card {i // q i} = (t b).card := Fintype.card_subtype q
    have hl : Fintype.card {i // ¬q i} = m - (t b).card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, hk]
    let e := ((Fintype.equivFinOfCardEq hk).symm.sumCongr
      (Fintype.equivFinOfCardEq hl).symm).trans (Equiv.sumCompl q)
    have hρ (i : Fin m) : Sum.elim (fun _ => μ') (fun _ => ν') (e.symm i) =
        if b i then μ' else ν' := by
      change Sum.elim (fun _ => μ') (fun _ => ν')
        (((Fintype.equivFinOfCardEq hk).symm.sumCongr
          (Fintype.equivFinOfCardEq hl).symm).symm ((Equiv.sumCompl q).symm i)) = _
      by_cases h : q i
      · rw [Equiv.sumCompl_symm_apply_of_pos h, ite_eq_left h]
        rfl
      · rw [Equiv.sumCompl_symm_apply_of_neg h, ite_eq_right h]
        rfl
    have hs := split_determinant_integral μ ν K L hK hL e (hKi _) (hLi _)
    let R (i : Fin m) := Sum.elim (fun _ => μ') (fun _ => ν') (e.symm i)
    change Integrable F (Measure.pi R) ∧ (∫ z, F z ∂(Measure.pi R)) = _ at hs
    rw [show Measure.pi R = P b from congrArg Measure.pi (funext hρ)] at hs
    exact hs
  -- Expand the product of sum measures and integrate each pattern.
  rw [pi_add_eq_sum_choices μ' ν']
  refine ⟨integrable_finsetSum_measure.2 (fun b _ => (hpattern b).1), ?_⟩
  rw [integral_finsetSum_measure (fun b _ => (hpattern b).1)]
  simp_rw [(hpattern _).2]
  -- Identify Boolean choices with subsets and count subsets of each size.
  let choice : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := t
      invFun := fun s i => decide (i ∈ s)
      left_inv := by
        intro b
        funext i
        simp [t]
      right_inv := by
        intro s
        ext i
        simp [t] }
  have hcount :
      (∑ b : Fin m → Bool, A (t b).card * B (m - (t b).card)) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (A k * B (m - k)) := by
    rw [Fintype.sum_equiv choice (fun b => A (t b).card * B (m - (t b).card))
      (fun s => A s.card * B (m - s.card)) (fun _ => rfl),
      ← Finset.powerset_univ, Finset.sum_powerset]
    simp only [Finset.card_univ, Fintype.card_fin]
    apply Finset.sum_congr rfl
    intro k _
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_powersetCard k (Finset.univ : Finset (Fin m)) (fun j => A j * B (m - j))
  -- Cancel the binomial count against the factorial and split the sign.
  rw [hcount, Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsign : (-1 : ℝ)^m = (-1 : ℝ)^k * (-1 : ℝ)^(m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [Nat.cast_choose ℝ hkm, hsign]
  field_simp

end PathLaws

namespace PathLaws

/-- The literal direct-sum Fredholm series factors into its two block series,
by `fredholm_direct_sum_coefficient` and
`Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal`. -/
theorem fredholm_direct_sum_series {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X → X → ℝ) (L : Y → Y → ℝ)
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hL : Measurable (fun p : Y × Y => L p.1 p.2))
    (w : X → ℝ) (v : Y → ℝ) (hwpos : ∀ x, 0 < w x) (hvpos : ∀ y, 0 < v y)
    (hw : Integrable (fun x => w x ^ 2) μ) (hv : Integrable (fun y => v y ^ 2) ν)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hKw : ∀ x y, |K x y| ≤ C * w x * w y)
    (hLv : ∀ x y, |L x y| ≤ D * v x * v y) :
    let S : (X ⊕ Y) → (X ⊕ Y) → ℝ := fun a b =>
      match a, b with
      | .inl x, .inl y => K x y
      | .inr x, .inr y => L x y
      | _, _ => 0
    let ρ := μ.map (Sum.inl : X → X ⊕ Y) + ν.map (Sum.inr : Y → X ⊕ Y)
    (∀ k, Integrable (fun x : Fin k → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi (fun _ => μ))) ∧
    (∀ l, Integrable (fun y : Fin l → Y => (Matrix.of fun i j => L (y i) (y j)).det)
      (Measure.pi (fun _ => ν))) ∧
    (∀ m, Integrable (fun z : Fin m → X ⊕ Y => (Matrix.of fun i j => S (z i) (z j)).det)
      (Measure.pi (fun _ => ρ))) ∧
    (∑' m : ℕ, (-1 : ℝ)^m / m.factorial * (∫ z : Fin m → X ⊕ Y,
      (Matrix.of fun i j => S (z i) (z j)).det ∂(Measure.pi (fun _ => ρ)))) =
      (∑' k : ℕ, (-1 : ℝ)^k / k.factorial * (∫ x : Fin k → X,
        (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi (fun _ => μ)))) *
      (∑' l : ℕ, (-1 : ℝ)^l / l.factorial * (∫ y : Fin l → Y,
        (Matrix.of fun i j => L (y i) (y j)).det ∂(Measure.pi (fun _ => ν)))) := by
  -- The finite identity supplies the integrability of every determinant.
  have hfinite := fredholm_direct_sum_coefficient μ ν K L hK hL w v hwpos hvpos hw hv
    C D hC hD hKw hLv
  refine ⟨(hfinite 0).1, (hfinite 0).2.1, (fun m => (hfinite m).2.2.1), ?_⟩
  -- The separate Hadamard bounds give absolute summability of the two series.
  have hKs := (summable_abs_fredholm_coefficients μ K hK w hwpos hw C hC hKw).2
  have hLs := (summable_abs_fredholm_coefficients ν L hL v hvpos hv D hD hLv).2
  simp only [← Real.norm_eq_abs] at hKs hLs
  -- Sum the finite convolutions using the absolutely summable Cauchy product.
  refine (tsum_congr (fun m => (hfinite m).2.2.2)).trans ?_
  exact (hKs.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hLs.of_norm
    (summable_mul_of_summable_norm hKs hLs)).symm

end PathLaws
