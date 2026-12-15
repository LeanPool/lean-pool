/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalTensor

/-! Completeness of products of real L² bases by Fubini on the original measures. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace C187

private theorem integral_sq_eq_norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_real]
  simp_rw [pow_two]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem memLp_product_mul {f : α → ℝ} {g : β → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun z : α × β ↦ f z.1 * g z.2) 2 (μ.prod ν) := by
  have hs := hf.integrable_sq.mul_prod hg.integrable_sq
  apply (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).2
  simpa only [Pi.mul_apply, mul_pow] using hs

private theorem memLp_sections (u : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y ↦ u (x, y)) 2 ν := by
  have hs := (Lp.memLp u).integrable_sq.prod_right_ae
  have hm := (Lp.aestronglyMeasurable u).prodMk_left
  filter_upwards [hs, hm] with x hx hm'
  exact (memLp_two_iff_integrable_sq hm').2 hx

private theorem memLp_partialInner (u : Lp ℝ 2 (μ.prod ν))
    {g : β → ℝ} (hg : MemLp g 2 ν) :
    MemLp (fun x ↦ ∫ y, u (x, y) * g y ∂ν) 2 μ := by
  let s (x : α) := ∫ y, u (x, y) ^ 2 ∂ν
  let q (x : α) := ∫ y, u (x, y) * g y ∂ν
  have hsm : Integrable s μ := (Lp.memLp u).integrable_sq.integral_prod_left
  have hqm : AEStronglyMeasurable q μ :=
    ((Lp.aestronglyMeasurable u).mul hg.aestronglyMeasurable.comp_snd).integral_prod_right'
  apply (memLp_two_iff_integrable_sq hqm).2
  refine (hsm.mul_const (‖hg.toLp g‖ ^ 2)).mono (hqm.pow 2) ?_
  filter_upwards [memLp_sections u] with x hx
  have hc : |q x| ≤ ‖hx.toLp (fun y ↦ u (x, y))‖ * ‖hg.toLp g‖ := by
    change ‖∫ y, u (x, y) * g y ∂ν‖ ≤ _
    rw [← inner_toLp_real hx hg]
    exact norm_inner_le_norm _ _
  have hc' := pow_le_pow_left₀ (abs_nonneg (q x)) hc 2
  rw [mul_pow, ← integral_sq_eq_norm_toLp_sq hx, sq_abs] at hc'
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hc'.trans (le_abs_self _)

private theorem inner_partialInner (u : Lp ℝ 2 (μ.prod ν))
    {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    ⟪(memLp_partialInner u hg).toLp _, hf.toLp f⟫_ℝ =
      ⟪u, (memLp_product_mul hf hg).toLp _⟫_ℝ := by
  rw [inner_toLp_real, L2.inner_def]
  let Q (z : α × β) := u z * (f z.1 * g z.2)
  have hQ : Integrable Q (μ.prod ν) := (Lp.memLp u).integrable_mul (memLp_product_mul hf hg)
  have hI : (∫ z, ⟪u z, (memLp_product_mul hf hg).toLp _ z⟫_ℝ ∂(μ.prod ν)) =
      ∫ z, Q z ∂(μ.prod ν) := by
    apply integral_congr_ae
    filter_upwards [(memLp_product_mul hf hg).coeFn_toLp] with z hz
    simp [Q, hz, mul_comm]
  rw [hI, integral_prod Q hQ]
  congr 1
  funext x
  simp only [Q, show (fun y ↦ u (x, y) * (f x * g y)) =
      (fun y ↦ (u (x, y) * g y) * f x) by funext y; ring, integral_mul_const]

/-- Total scalar families tensorize in the original product measure. -/
theorem product_total_of_total {ι κ : Type*} [Countable κ]
    {f : ι → α → ℝ} {g : κ → β → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ j, MemLp (g j) 2 ν)
    (hft : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪u, (hf i).toLp (f i)⟫_ℝ = 0) → u = 0)
    (hgt : ∀ u : Lp ℝ 2 ν, (∀ j, ⟪u, (hg j).toLp (g j)⟫_ℝ = 0) → u = 0)
    (u : Lp ℝ 2 (μ.prod ν))
    (hu : ∀ i j, ⟪u, (memLp_product_mul (hf i) (hg j)).toLp _⟫_ℝ = 0) :
    u = 0 := by
  have hq (j : κ) : (memLp_partialInner u (hg j)).toLp _ = 0 := by
    apply hft
    intro i
    rw [inner_partialInner u (hf i) (hg j)]
    exact hu i j
  have hqae (j : κ) : ∀ᵐ x ∂μ, (∫ y, u (x, y) * g j y ∂ν) = 0 := by
    have he := (memLp_partialInner u (hg j)).coeFn_toLp
    rw [hq j] at he
    filter_upwards [he, Lp.coeFn_zero ℝ 2 μ] with x hx hx'
    exact hx.symm.trans hx'
  have hz : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, u (x, y) = 0 := by
    filter_upwards [memLp_sections u, ae_all_iff.2 hqae] with x hx hxa
    have hstate : hx.toLp (fun y ↦ u (x, y)) = 0 := by
      apply hgt
      intro j
      rw [inner_toLp_real]
      exact hxa j
    have he := hx.coeFn_toLp
    rw [hstate] at he
    filter_upwards [he, Lp.coeFn_zero ℝ 2 ν] with y hy hy'
    exact hy.symm.trans hy'
  have hu0 : (⇑u) =ᵐ[μ.prod ν] (fun _ ↦ 0) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable
      measurable_const)).2 hz
  exact Lp.ext (hu0.trans (Lp.coeFn_zero ℝ 2 (μ.prod ν)).symm)

open MeasureTheory.Measure

private theorem inner_compMeasurePreserving_toLp
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y}
    {e : X → Y} (he : MeasurePreserving e μX μY)
    (u : Lp ℝ 2 μY) {f : Y → ℝ} (hf : MemLp f 2 μY) :
    ⟪Lp.compMeasurePreserving e he u, (hf.comp_measurePreserving he).toLp (f ∘ e)⟫_ℝ =
      ⟪u, hf.toLp f⟫_ℝ := by
  rw [← Lp.toLp_compMeasurePreserving hf he]
  let T : Lp ℝ 2 μY →ₗᵢ[ℝ] Lp ℝ 2 μX := Lp.compMeasurePreservingₗᵢ ℝ e he
  exact T.inner_map_map _ _

private theorem eq_zero_of_compMeasurePreserving_eq_zero
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} {e : X → Y}
    (he : MeasurePreserving e μX μY) {u : Lp ℝ 2 μY}
    (hu : Lp.compMeasurePreserving e he u = 0) : u = 0 := by
  apply (Lp.isometry_compMeasurePreserving he).injective
  simpa only [map_zero] using hu

private theorem memLp_piProduct {J : Type*} [Fintype J] {f : J → ℝ → ℝ}
    (hc : ∀ j, Continuous (f j)) (hf : ∀ j, MemLp (f j) 2 volume) :
    MemLp (fun x : J → ℝ ↦ ∏ j, f j (x j)) 2 volume :=
  (memLp_coordinateProduct hc hf).comp_measurePreserving (PiLp.volume_preserving_toLp J)

private theorem piFin_total {κ : Type*} [Countable κ] (n : ℕ)
    (f : Fin n → κ → ℝ → ℝ) (hc : ∀ i a, Continuous (f i a))
    (hf : ∀ i a, MemLp (f i a) 2 volume)
    (ht : ∀ i (u : Lp ℝ 2 (volume : Measure ℝ)),
      (∀ a, ⟪u, (hf i a).toLp (f i a)⟫_ℝ = 0) → u = 0)
    (u : Lp ℝ 2 (volume : Measure (Fin n → ℝ)))
    (hu : ∀ a : Fin n → κ, ⟪u, (memLp_piProduct (fun i ↦ hc i (a i))
        (fun i ↦ hf i (a i))).toLp (fun x ↦ ∏ i, f i (a i) (x i))⟫_ℝ = 0) : u = 0 := by
  induction n with
  | zero =>
      let a : Fin 0 → κ := isEmptyElim
      let x : Fin 0 → ℝ := isEmptyElim
      have hz := hu a
      have hU := Lp.toLp_coeFn u (Lp.memLp u)
      rw [← hU, inner_toLp_real] at hz
      have hx : u x = 0 := by
        simpa only [Fintype.prod_empty, mul_one, volume_pi_eq_dirac x, integral_dirac] using hz
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Fin 0 → ℝ))] with y hy
      rw [hy, Subsingleton.elim y x]
      exact hx
  | succ n ih =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
      have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0
      have hi := he.symm e
      apply eq_zero_of_compMeasurePreserving_eq_zero hi
      let g (b : Fin n → κ) (y : Fin n → ℝ) := ∏ i, f i.succ (b i) (y i)
      have hg (b : Fin n → κ) : MemLp (g b) 2 volume :=
        memLp_piProduct (fun i ↦ hc i.succ (b i)) (fun i ↦ hf i.succ (b i))
      have hgt (v : Lp ℝ 2 (volume : Measure (Fin n → ℝ)))
          (hv : ∀ b, ⟪v, (hg b).toLp (g b)⟫_ℝ = 0) : v = 0 :=
        ih (fun i ↦ f i.succ) (fun i ↦ hc i.succ) (fun i ↦ hf i.succ) (fun i ↦ ht i.succ) v hv
      apply product_total_of_total (hf 0) hg (ht 0) hgt
      intro a b
      let c : Fin (n + 1) → κ := Fin.cons a b
      let h (x : Fin (n + 1) → ℝ) := ∏ i, f i (c i) (x i)
      have hh : MemLp h 2 volume :=
        memLp_piProduct (fun i ↦ hc i (c i)) (fun i ↦ hf i (c i))
      have hcomp : h ∘ e.symm = fun z : ℝ × (Fin n → ℝ) ↦ f 0 a z.1 * g b z.2 := by
        funext z
        simp_rw [h, e, g, c, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Fin.prod_univ_succ, Fin.insertNth_zero]
        simp
      rw [← (hh.comp_measurePreserving hi).toLp_congr (memLp_product_mul (hf 0 a) (hg b))
        (Filter.EventuallyEq.of_eq hcomp), inner_compMeasurePreserving_toLp hi u hh]
      exact hu c

/-- Completeness on the full native Euclidean configuration, one scalar basis per axis. -/
theorem coordinateProduct_total_of_total {J κ : Type*} [Fintype J] [Countable κ]
    (f : J → κ → ℝ → ℝ) (hc : ∀ i a, Continuous (f i a))
    (hf : ∀ i a, MemLp (f i a) 2 volume)
    (ht : ∀ i (u : Lp ℝ 2 (volume : Measure ℝ)),
      (∀ a, ⟪u, (hf i a).toLp (f i a)⟫_ℝ = 0) → u = 0)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ J)))
    (hu : ∀ a : J → κ, ⟪u, (memLp_coordinateProduct (fun i ↦ hc i (a i))
        (fun i ↦ hf i (a i))).toLp (coordinateProduct (fun i ↦ f i (a i)))⟫_ℝ = 0) :
    u = 0 := by
  let p := (Fintype.equivFin J).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) p
  let E := e.trans (MeasurableEquiv.toLp 2 (J → ℝ))
  have hE : MeasurePreserving E :=
    (PiLp.volume_preserving_toLp J).comp (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) p)
  apply eq_zero_of_compMeasurePreserving_eq_zero hE
  apply piFin_total (Fintype.card J) (fun i ↦ f (p i)) (fun i ↦ hc (p i))
    (fun i ↦ hf (p i)) (fun i ↦ ht (p i))
  intro b
  let a := b ∘ p.symm
  have hp : coordinateProduct (fun i ↦ f i (a i)) ∘ E =
      (fun x ↦ ∏ j, f (p j) (b j) (x j)) := by
    funext x
    change (∏ i, f i (a i) (e x i)) = _
    rw [← p.prod_comp]
    apply Finset.prod_congr rfl
    intro j _
    simp only [a, Function.comp_apply, Equiv.symm_apply_apply]
    rw [show e x (p j) = x j from MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ : J ↦
        ℝ) x j]
  let hF := memLp_coordinateProduct (fun i ↦ hc i (a i)) (fun i ↦ hf i (a i))
  rw [← (hF.comp_measurePreserving hE).toLp_congr
    (memLp_piProduct (fun i ↦ hc (p i) (b i)) (fun i ↦ hf (p i) (b i)))
    (Filter.EventuallyEq.of_eq hp), inner_compMeasurePreserving_toLp hE u hF]
  exact hu a

end C187
