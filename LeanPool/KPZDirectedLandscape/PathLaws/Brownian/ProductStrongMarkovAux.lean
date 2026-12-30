/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.VectorFiltration
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Data.Finset.Max

/-! # Finite-dimensional law reconstruction for [BI-4.1] -/
@[expose] public section
namespace PathLaws.ProductStrongMarkovAux
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Equal increment laws and independence of the specified past determine all
finite-dimensional laws of processes starting at zero; used in [BI-4.1]. -/
theorem identDistrib_finite {Ω J E : Type*} [mΩ : MeasurableSpace Ω]
    [LinearOrder J] [OrderBot J] [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd₂ E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : Filtration J mΩ) (X Y : J → Ω → E)
    (hmX : ∀ t, Measurable[F t] (X t)) (hmY : ∀ t, Measurable[G t] (Y t))
    (hzX : X ⊥ =ᵐ[P] 0) (hzY : Y ⊥ =ᵐ[P] 0)
    (hiX : ∀ s t, s ≤ t → Indep (.comap (fun ω => X t ω - X s ω) inferInstance) (F s) P)
    (hiY : ∀ s t, s ≤ t → Indep (.comap (fun ω => Y t ω - Y s ω) inferInstance) (G s) P)
    (hl : ∀ s t, s ≤ t → IdentDistrib (fun ω => X t ω - X s ω)
      (fun ω => Y t ω - Y s ω) P P)
    (I : Finset J) : IdentDistrib (fun ω (t : I) => X t ω) (fun ω (t : I) => Y t ω) P P := by
  classical
  induction I using Finset.induction_on_max with
  | empty =>
    have he : (fun ω (t : (∅ : Finset J)) => X t ω) = (fun ω (t : (∅ : Finset J)) => Y t ω) := by
      funext ω t
      exact False.elim (Finset.notMem_empty t.val t.property)
    rw [he]
    exact IdentDistrib.refl (Measurable.of_eval fun t : (∅ : Finset J) => (hmY t).mono (G.le t)
      le_rfl).aemeasurable
  | insert a I ha ih =>
    let s : J := I.sup id
    have hsa : s ≤ a := Finset.sup_le fun t ht => (ha t ht).le
    have hts (t : I) : t.val ≤ s := Finset.le_sup (f := id) t.property
    let eX : Ω → (Option I → E) := fun ω t => match t with
      | none => X s ω
      | some t => X t ω
    let eY : Ω → (Option I → E) := fun ω t => match t with
      | none => Y s ω
      | some t => Y t ω
    have hprefix : IdentDistrib eX eY P P := by
      by_cases hI : I.Nonempty
      · have hs : s ∈ I := by
          simpa only [Set.image_id, s, Finset.mem_coe] using (Finset.sup_mem_of_nonempty (f := id)
            hI)
        let e : (I → E) → (Option I → E) := fun z t => match t with
          | none => z ⟨s, hs⟩
          | some t => z t
        have he : Measurable e := Measurable.of_eval fun t => by
          cases t <;> exact measurable_pi_apply _
        exact ih.comp he
      · have hI' : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
        have hs : s = ⊥ := by simp only [s, hI', Finset.sup_empty]
        have heX : eX =ᵐ[P] (fun _ _ => (0 : E)) := by
          filter_upwards [hzX] with ω hω
          funext t
          cases t with
          | none => simpa only [eX, hs, Pi.zero_apply] using hω
          | some t => exact False.elim (Finset.notMem_empty t.val (hI' ▸ t.property))
        have heY : eY =ᵐ[P] (fun _ _ => (0 : E)) := by
          filter_upwards [hzY] with ω hω
          funext t
          cases t with
          | none => simpa only [eY, hs, Pi.zero_apply] using hω
          | some t => exact False.elim (Finset.notMem_empty t.val (hI' ▸ t.property))
        exact (IdentDistrib.of_ae_eq measurable_const.aemeasurable heX.symm).symm.trans
          (IdentDistrib.of_ae_eq measurable_const.aemeasurable heY.symm)
    have hmex : Measurable[F s] eX := by
      let : MeasurableSpace Ω := F s
      apply Measurable.of_eval
      intro t
      cases t with
      | none => exact hmX s
      | some t => exact (hmX t).mono (F.mono (hts t)) le_rfl
    have hmey : Measurable[G s] eY := by
      let : MeasurableSpace Ω := G s
      apply Measurable.of_eval
      intro t
      cases t with
      | none => exact hmY s
      | some t => exact (hmY t).mono (G.mono (hts t)) le_rfl
    have hx : IndepFun eX (fun ω => X a ω - X s ω) P :=
      (indep_of_indep_of_le_right (hiX s a hsa) hmex.comap_le).symm
    have hy : IndepFun eY (fun ω => Y a ω - Y s ω) P :=
      (indep_of_indep_of_le_right (hiY s a hsa) hmey.comap_le).symm
    -- Append the independent last increment, then reconstruct the last value.
    have hp := hprefix.prodMk (hl s a hsa) hx hy
    let e : (Option I → E) × E → (↑(insert a I) → E) := fun z t =>
      if h : t.val = a then z.1 none + z.2
      else z.1 (some ⟨t.val, (Finset.mem_insert.mp t.property).resolve_left h⟩)
    have he : Measurable e := Measurable.of_eval fun t => by
      dsimp only [e]
      split_ifs
      · exact ((measurable_pi_apply none).comp measurable_fst).add measurable_snd
      · exact (measurable_pi_apply _).comp measurable_fst
    convert hp.comp he using 1 <;> funext ω t <;> dsimp only [e, Function.comp_def] <;>
      split_ifs with ht
    · rw [ht]
      dsimp only [eX]
      abel
    · rfl
    · rw [ht]
      dsimp only [eY]
      abel
    · rfl

/-- Stationary vector increment laws extend to all future observations in
[BI-4.1], by adjoining ordered independent increments. -/
theorem identDistrib_shift {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    (ℱ : Filtration ℝ≥0 mΩ) (a : Matrix ι ι ℝ) (T L : ℝ≥0)
    (B : Set.Iic (T + L) → Ω → EuclideanSpace ℝ ι) (P : Measure Ω)
    (hB : IsBrownianVectorOn ℱ a (T + L) B P) (r : ℝ≥0) (hr : r ≤ T) :
    IdentDistrib
      (fun ω (u : Set.Iic L) => B ⟨r + u.val, add_le_add hr u.property⟩ ω - B ⟨r,
          hr.trans (le_self_add)⟩ ω)
      (fun ω (u : Set.Iic L) => B ⟨u.val,
          u.property.trans (show L ≤ T + L from le_add_self)⟩ ω) P P := by
  let : IsProbabilityMeasure P := hB.probability
  let F (q : ℝ≥0) : Filtration (Set.Iic L) mΩ :=
    ⟨fun u => ℱ (q + u.val),
        fun _ _ h => ℱ.mono (add_le_add (le_refl q) (show (_ : ℝ≥0) ≤ _ from h)),
      fun u => ℱ.le _⟩
  let Z (q : ℝ≥0) (hq : q ≤ T) (u : Set.Iic L) (ω : Ω) : EuclideanSpace ℝ ι :=
    B ⟨q + u.val, add_le_add hq u.property⟩ ω - B ⟨q, hq.trans le_self_add⟩ ω
  have hm (q : ℝ≥0) (hq : q ≤ T) (u : Set.Iic L) : Measurable[F q u] (Z q hq u) :=
    (hB.adapted _).sub ((hB.adapted _).mono (ℱ.mono le_self_add) le_rfl)
  have hz (q : ℝ≥0) (hq : q ≤ T) : Z q hq ⊥ =ᵐ[P] 0 := by
    apply Filter.Eventually.of_forall
    intro ω
    change B ⟨q + 0, _⟩ ω - B ⟨q, _⟩ ω = 0
    simp only [add_zero, sub_self]
  have he (q : ℝ≥0) (hq : q ≤ T) (s t : Set.Iic L) :
      (fun ω => Z q hq t ω - Z q hq s ω) =
        (fun ω => B ⟨q + t.val, add_le_add hq t.property⟩ ω - B ⟨q + s.val,
            add_le_add hq s.property⟩ ω) := by
    funext ω
    dsimp only [Z]
    abel
  have hi (q : ℝ≥0) (hq : q ≤ T) (s t : Set.Iic L) (hst : s ≤ t) :
      Indep (.comap (fun ω => Z q hq t ω - Z q hq s ω) inferInstance) (F q s) P := by
    rw [he q hq]
    exact hB.indep_past _ _ (add_le_add (le_refl q) (show s.val ≤ t.val from hst))
  have hl (s t : Set.Iic L) (hst : s ≤ t) :
      IdentDistrib (fun ω => Z r hr t ω - Z r hr s ω)
        (fun ω => Z 0 (show (0 : ℝ≥0) ≤ T from zero_le) t ω - Z 0 (show (0 : ℝ≥0) ≤ T from zero_le)
          s ω) P P := by
    rw [he r hr, he 0 (show (0 : ℝ≥0) ≤ T from zero_le)]
    have h₁ := hB.hasLaw_sub ⟨r + s.val, add_le_add hr s.property⟩ ⟨r + t.val,
        add_le_add hr t.property⟩ (add_le_add
      (le_refl r) (show s.val ≤ t.val from hst))
    have h₂ := hB.hasLaw_sub ⟨0 + s.val,
        add_le_add (show (0 : ℝ≥0) ≤ T from zero_le) s.property⟩ ⟨0 + t.val,
      add_le_add (show (0 : ℝ≥0) ≤ T from zero_le) t.property⟩ (add_le_add (le_refl (0 : ℝ≥0))
          (show s.val
      ≤ t.val from hst))
    have hv : ((r + t.val : ℝ≥0) : ℝ) - ((r + s.val : ℝ≥0) : ℝ) =
        ((0 + t.val : ℝ≥0) : ℝ) - ((0 + s.val : ℝ≥0) : ℝ) := by push_cast; ring
    exact ⟨h₁.aemeasurable, h₂.aemeasurable, h₁.map_eq.trans ((congrArg (fun v : ℝ
      => multivariateGaussian 0 (v • a)) hv).trans h₂.map_eq.symm)⟩
  have hid : IdentDistrib (fun ω u => Z r hr u ω) (fun ω u => Z 0 (show (0 : ℝ≥0) ≤ T from zero_le)
    u ω) P P := by
    apply (identDistrib_iff_forall_finset_identDistrib
      (Measurable.of_eval fun u => (hm r hr u).mono ((F r).le u) le_rfl).aemeasurable
      (Measurable.of_eval fun u => (hm 0 (show (0 : ℝ≥0) ≤ T from zero_le) u).mono ((F 0).le u)
        le_rfl).aemeasurable).mpr
    intro I
    exact identDistrib_finite P (F r) (F 0) (Z r hr) (Z 0 (show (0 : ℝ≥0) ≤ T from zero_le))
      (hm r hr) (hm 0 (show (0 : ℝ≥0) ≤ T from zero_le)) (hz r hr) (hz 0 (show (0 : ℝ≥0) ≤ T from
        zero_le)) (hi r hr) (hi 0 (show (0 : ℝ≥0) ≤ T from zero_le)) hl I
  have hezero : (fun ω u => Z 0 (show (0 : ℝ≥0) ≤ T from zero_le) u ω) =ᵐ[P]
      (fun ω (u : Set.Iic L) => B ⟨u.val, u.property.trans (show L ≤ T + L from le_add_self)⟩ ω) :=
          by
    filter_upwards [hB.zero] with ω hω
    funext u
    simp only [Z, zero_add, hω, sub_zero]
  exact hid.trans (IdentDistrib.of_ae_eq hid.aemeasurable_snd hezero)

end PathLaws.ProductStrongMarkovAux
end
