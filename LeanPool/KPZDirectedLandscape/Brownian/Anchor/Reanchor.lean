/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Anchor.HeightLaw
import LeanPool.KPZDirectedLandscape.Brownian.Grid.Restriction
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

/-! Reanchoring by expressing every law in terms of increasing grid gaps and a
Lebesgue height at the least observed site. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

/-- The endpoint of an adjacent gap farther from the anchor. -/
private def outwardSite {n : ℕ} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < k.val then i.castSucc else i.succ

private theorem outwardSite_injective {n : ℕ} (k : Fin (n + 1)) :
    Function.Injective (outwardSite k) := by
  intro i j h
  apply Fin.ext
  unfold outwardSite at h
  split_ifs at h <;> have he := congrArg Fin.val h <;> simp only [Fin.val_castSucc, Fin.val_succ] at
    he <;>
    omega

private theorem adjacent_sums {J : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o J)
    (k : Fin (n + 1)) (i : Fin n) {R : Type*} [AddCommMonoid R] (w : J → R) :
    let a : ℝ := e k
    let s : ℝ := e i.castSucc
    let t : ℝ := e i.succ
    (∑ x : J, if s < x ∧ (x : ℝ) ≤ t ∧ a < x then w x else 0) =
      (if i.val < k.val then 0 else w (e i.succ)) ∧
    (∑ x : J, if s ≤ x ∧ (x : ℝ) < t ∧ (x : ℝ) < a then w x else 0) =
      (if i.val < k.val then w (e i.castSucc) else 0) := by
  classical
  dsimp only
  have hr (x : J) :
      ((e i.castSucc : ℝ) < x ∧ (x : ℝ) ≤ e i.succ ∧ (e k : ℝ) < x) ↔
        x = e i.succ ∧ ¬ i.val < k.val := by
    obtain ⟨j, rfl⟩ := e.surjective x
    change (e i.castSucc < e j ∧ e j ≤ e i.succ ∧ e k < e j) ↔
      e j = e i.succ ∧ ¬ i.val < k.val
    simp only [e.lt_iff_lt, e.le_iff_le, e.injective.eq_iff, ← Fin.val_fin_lt, ← Fin.val_fin_le,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hl (x : J) :
      ((e i.castSucc : ℝ) ≤ x ∧ (x : ℝ) < e i.succ ∧ (x : ℝ) < e k) ↔
        x = e i.castSucc ∧ i.val < k.val := by
    obtain ⟨j, rfl⟩ := e.surjective x
    change (e i.castSucc ≤ e j ∧ e j < e i.succ ∧ e j < e k) ↔
      e j = e i.castSucc ∧ i.val < k.val
    simp only [e.lt_iff_lt, e.le_iff_le, e.injective.eq_iff, ← Fin.val_fin_lt, ← Fin.val_fin_le,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  constructor
  · simp_rw [hr]
    by_cases h : i.val < k.val <;> simp [h]
  · simp_rw [hl]
    by_cases h : i.val < k.val <;> simp [h]

private noncomputable def increasingGaps {J : Finset ℝ} {n : ℕ}
    (e : Fin (n + 1) ≃o J) (k : Fin (n + 1)) (w : J → ℝ) (i : Fin n) : ℝ :=
  if i.val < k.val then -w (e i.castSucc) else w (e i.succ)

private theorem measurable_increasingGaps {J : Finset ℝ} {n : ℕ}
    (e : Fin (n + 1) ≃o J) (k : Fin (n + 1)) : Measurable (increasingGaps e k) := by
  apply Measurable.of_eval
  intro i
  unfold increasingGaps
  split_ifs
  · exact (measurable_pi_apply _).neg
  · exact measurable_pi_apply _

private theorem height_adjacent_sub {J : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o J)
    (k : Fin (n + 1)) (z : ℝ) (w : J → ℝ) (i : Fin n) :
    gridHeights (e k) 0 z J w (e i.succ) - gridHeights (e k) 0 z J w (e i.castSucc) =
      increasingGaps e k w i := by
  have hst : (e i.castSucc : ℝ) ≤ e i.succ := e.monotone (by
    change i.val ≤ i.val + 1
    omega)
  simp only [gridHeights, zero_mul, add_zero, add_sub_add_left_eq_sub]
  rw [gridBrownian_sub_eq_sum_gridCells _ _ _ _ _ hst]
  obtain ⟨hr, hl⟩ := adjacent_sums e k i w
  rw [hr, hl]
  by_cases h : i.val < k.val <;> simp [increasingGaps, h]

private theorem outward_variance {J : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o J)
    (k : Fin (n + 1)) (i : Fin n) :
    gridIncrementVariance 2 (e k) J (e (outwardSite k i)) =
      2 * Real.toNNReal ((e i.succ : ℝ) - e i.castSucc) := by
  have hst : (e i.castSucc : ℝ) ≤ e i.succ := e.monotone (by
    change i.val ≤ i.val + 1
    omega)
  have he := sum_gridIncrementVariance_cells 2 (e k) J (e i.castSucc) (e i.succ) hst
  obtain ⟨hr, hl⟩ := adjacent_sums e k i (gridIncrementVariance 2 (e k) J)
  rw [hr, hl] at he
  by_cases h : i.val < k.val <;> simpa [outwardSite, h] using he

/-- Independent increasing gaps on the ordered sites. -/
private noncomputable def increasingGapLaw {J : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o J) :
    Measure (Fin n → ℝ) :=
  Measure.pi (fun i => gaussianReal 0 (2 * Real.toNNReal ((e i.succ : ℝ) - e i.castSucc)))

private theorem map_increasingGaps {J : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o J)
    (k : Fin (n + 1)) : (gridGaussian 2 (e k) J).map (increasingGaps e k) =
      increasingGapLaw e := by
  let v := gridIncrementVariance 2 (e k) J
  let μ := gridGaussian 2 (e k) J
  let ν (i : Fin n) := gaussianReal 0 (v (e (outwardSite k i)))
  let proj (w : J → ℝ) (i : Fin n) := w (e (outwardSite k i))
  have hm : Measurable proj := .of_eval fun _ => measurable_pi_apply _
  have hind : iIndepFun (fun (x : J) (w : J → ℝ) => w x) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp : μ.map proj = Measure.pi ν := by
    have hi : iIndepFun (fun (i : Fin n) (w : J → ℝ) => w (e (outwardSite k i))) μ :=
      hind.precomp (e.injective.comp (outwardSite_injective k))
    change μ.map (fun w i => w (e (outwardSite k i))) = _
    rw [hi.map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)]
    exact congrArg Measure.pi (funext fun i =>
      (measurePreserving_eval (fun x => gaussianReal 0 (v x)) (e (outwardSite k i))).map_eq)
  let sign (i : Fin n) : ℝ → ℝ := if i.val < k.val then fun z => -z else id
  have hs (i : Fin n) : Measurable (sign i) := by
    unfold sign
    split_ifs
    · exact measurable_neg
    · exact measurable_id
  have hsign (i : Fin n) : (ν i).map (sign i) = ν i := by
    by_cases h : i.val < k.val
    · simpa only [sign, ite_eq_left h, ν, neg_zero] using
        (gaussianReal_map_neg (μ := 0) (v := v (e (outwardSite k i))))
    · simp [sign, h]
  have (i : Fin n) : SigmaFinite ((ν i).map (sign i)) := by
    rw [hsign]
    exact inferInstanceAs (SigmaFinite (gaussianReal _ _))
  have he : increasingGaps e k = (fun w i => sign i (w i)) ∘ proj := by
    funext w i
    by_cases h : i.val < k.val <;> simp [increasingGaps, sign, proj, outwardSite, h]
  change μ.map (increasingGaps e k) = _
  have hvec : Measurable (fun (w : Fin n → ℝ) i => sign i (w i)) :=
    .of_eval fun i => (hs i).comp (measurable_pi_apply i)
  rw [he, ← Measure.map_map hvec hm, hp, Measure.pi_map_pi (fun i => (hs i).aemeasurable)]
  simp_rw [hsign, ν, v, outward_variance, increasingGapLaw]

private theorem map_anchor_translate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] {c : Ω → ℝ} (hc : Measurable c) :
    ((volume : Measure ℝ).prod μ).map (fun p : ℝ × Ω => (p.1 + c p.2, p.2)) =
      volume.prod μ := by
  let T (p : ℝ × Ω) := (p.1 + c p.2, p.2)
  have hT : Measurable T := (measurable_fst.add (hc.comp measurable_snd)).prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hT]
  calc
    (∫⁻ p, f (T p) ∂((volume : Measure ℝ).prod μ)) =
        ∫⁻ w, ∫⁻ z, f (T (z, w)) ∂volume ∂μ :=
      lintegral_prod_symm' (f ∘ T) (hf.comp hT)
    _ = ∫⁻ w, ∫⁻ z, f (z, w) ∂volume ∂μ := by
      congr 1
      funext w
      exact (measurePreserving_add_right volume (c w)).lintegral_comp
        (hf.comp measurable_prodMk_right)
    _ = ∫⁻ p, f p ∂((volume : Measure ℝ).prod μ) := (lintegral_prod_symm' f hf).symm

private noncomputable def accumulateGaps {n : ℕ} (g : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  ∑ i : Fin n, if i.val < j.val then g i else 0

private theorem eq_initial_add_accumulateGaps {n : ℕ} (h : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    h j = h 0 + accumulateGaps (fun i => h i.succ - h i.castSucc) j := by
  induction j using Fin.induction with
  | zero => simp [accumulateGaps]
  | succ i ih =>
    let g (l : Fin n) := h l.succ - h l.castSucc
    have hg : accumulateGaps g i.succ - accumulateGaps g i.castSucc = g i := by
      unfold accumulateGaps
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        have hn : l.val ≠ i.val := fun he => hl (Fin.ext he)
        simp only [Fin.val_succ, Fin.val_castSucc]
        have he : l.val < i.val + 1 ↔ l.val < i.val := by omega
        simp only [he, sub_self]
      · simp
    change h i.castSucc = h 0 + accumulateGaps g i.castSucc at ih
    change h i.succ = h 0 + accumulateGaps g i.succ
    dsimp only [g] at hg
    linarith only [ih, hg]

private noncomputable def heightsFromGaps {J : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o J)
    (p : ℝ × (Fin n → ℝ)) (x : J) : ℝ :=
  p.1 + accumulateGaps p.2 (e.symm x)

private theorem measurable_heightsFromGaps {J : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o J) :
    Measurable (heightsFromGaps e) := by
  refine Measurable.of_eval fun x => measurable_fst.add ?_
  unfold accumulateGaps
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact (measurable_pi_apply i).comp measurable_snd
  · exact measurable_const

private theorem gridLebesgue_eq_map_increasingGaps {J : Finset ℝ} {n : ℕ}
    (e : Fin (n + 1) ≃o J) (k : Fin (n + 1)) :
    gridLebesgue (e k) J = (volume.prod (increasingGapLaw e)).map (heightsFromGaps e) := by
  let a : ℝ := e k
  let μ := gridGaussian 2 a J
  let c (w : J → ℝ) := gridBrownian a J w (e 0)
  let T (p : ℝ × (J → ℝ)) := (p.1 + c p.2, p.2)
  let G := Prod.map (id : ℝ → ℝ) (increasingGaps e k)
  have : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j : J =>
      gaussianReal 0 (gridIncrementVariance 2 a J j)))
  have hc : Measurable c := by
    have hm : Measurable (fun w => gridHeights a 0 0 J w (e 0)) :=
      (measurable_pi_apply (e 0)).comp (measurable_gridHeights a 0 0 J)
    simpa only [gridHeights, zero_add, zero_mul, add_zero] using hm
  have hT : Measurable T := (measurable_fst.add (hc.comp measurable_snd)).prodMk measurable_snd
  have hG : Measurable G := measurable_id.prodMap (measurable_increasingGaps e k)
  have he : (fun p : ℝ × (J → ℝ) => gridHeights a 0 p.1 J p.2) =
      (heightsFromGaps e ∘ G) ∘ T := by
    funext p x
    have hs := eq_initial_add_accumulateGaps (fun i => gridHeights a 0 p.1 J p.2 (e i)) (e.symm x)
    have hgap : (fun i => gridHeights a 0 p.1 J p.2 (e i.succ) -
        gridHeights a 0 p.1 J p.2 (e i.castSucc)) = increasingGaps e k p.2 :=
      funext (height_adjacent_sub e k p.1 p.2)
    rw [hgap, e.apply_symm_apply] at hs
    simpa only [Function.comp_apply, heightsFromGaps, G, T, Prod.map_apply, id_eq, c,
      gridHeights, zero_mul, add_zero] using hs
  unfold gridLebesgue
  change ((volume : Measure ℝ).prod μ).map (fun p => gridHeights a 0 p.1 J p.2) = _
  rw [he, ← Measure.map_map ((measurable_heightsFromGaps e).comp hG) hT,
    map_anchor_translate μ hc, ← Measure.map_map (measurable_heightsFromGaps e) hG]
  have hp := Measure.map_prod_map (volume : Measure ℝ) μ measurable_id (measurable_increasingGaps e
    k)
  rw [Measure.map_id, map_increasingGaps e k] at hp
  rw [← hp]

private theorem gridLebesgue_eq_map_gridLaw (a : ℝ) (J : Finset ℝ) :
    gridLebesgue a J = (volume.prod (gridLaw 2 a 0 J)).map
      (fun p : ℝ × (J → ℝ) => fun x => p.1 + p.2 x) := by
  let μ := gridGaussian 2 a J
  let H := gridHeights a 0 0 J
  let addHeight (p : ℝ × (J → ℝ)) (x : J) := p.1 + p.2 x
  have : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j : J =>
      gaussianReal 0 (gridIncrementVariance 2 a J j)))
  have hH : Measurable H := measurable_gridHeights a 0 0 J
  have hAdd : Measurable addHeight :=
    .of_eval fun x => measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
  have hp := Measure.map_prod_map (volume : Measure ℝ) μ measurable_id hH
  rw [Measure.map_id] at hp
  change ((volume : Measure ℝ).prod μ).map _ =
    (volume.prod (μ.map H)).map addHeight
  rw [hp, Measure.map_map hAdd (measurable_id.prodMap hH)]
  congr 1
  funext p x
  change gridHeights a 0 p.1 J p.2 x = p.1 + gridHeights a 0 0 J p.2 x
  simp only [gridHeights, zero_mul, add_zero, zero_add]

private theorem gridLebesgue_restrict (a : ℝ) {I J : Finset ℝ} (h : I ⊆ J) :
    (gridLebesgue a J).map (fun b (x : I) => b ⟨x, h x.property⟩) = gridLebesgue a I := by
  let restrict (b : J → ℝ) (x : I) := b ⟨x, h x.property⟩
  let A (K : Finset ℝ) (p : ℝ × (K → ℝ)) (x : K) := p.1 + p.2 x
  have hmA (K : Finset ℝ) : Measurable (A K) :=
    .of_eval fun x => measurable_fst.add ((measurable_pi_apply x).comp measurable_snd)
  have hr : Measurable restrict := .of_eval fun _ => measurable_pi_apply _
  have : IsProbabilityMeasure (gridGaussian 2 a J) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j : J =>
      gaussianReal 0 (gridIncrementVariance 2 a J j)))
  have : IsProbabilityMeasure (gridLaw 2 a 0 J) :=
    inferInstanceAs (IsProbabilityMeasure ((gridGaussian 2 a J).map (gridHeights a 0 0 J)))
  have hp := Measure.map_prod_map (volume : Measure ℝ) (gridLaw 2 a 0 J) measurable_id hr
  rw [Measure.map_id, gridLaw_restrict 2 a 0 h] at hp
  rw [gridLebesgue_eq_map_gridLaw, gridLebesgue_eq_map_gridLaw]
  change ((volume.prod (gridLaw 2 a 0 J)).map (A J)).map restrict =
    (volume.prod (gridLaw 2 a 0 I)).map (A I)
  rw [hp, Measure.map_map (hmA I) (measurable_id.prodMap hr), Measure.map_map hr (hmA J)]
  rfl

theorem gridLebesgue_reanchor (J : Finset ℝ) (a b : ℝ) :
    gridLebesgue a J = gridLebesgue b J := by
  classical
  by_cases hab : a = b
  · rw [hab]
  let K := insert a (insert b J)
  have ha : a ∈ K := Finset.mem_insert_self _ _
  have hb : b ∈ K := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hsub : J ⊆ K := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨a, ha⟩)
  let e := K.orderIsoOfFin hn
  obtain ⟨i, hi⟩ := e.surjective (⟨a, ha⟩ : K)
  obtain ⟨j, hj⟩ := e.surjective (⟨b, hb⟩ : K)
  have hK : gridLebesgue a K = gridLebesgue b K := by
    have hai : (e i : ℝ) = a := congrArg Subtype.val hi
    have hbj : (e j : ℝ) = b := congrArg Subtype.val hj
    rw [← hai, ← hbj, gridLebesgue_eq_map_increasingGaps e i,
      gridLebesgue_eq_map_increasingGaps e j]
  rw [← gridLebesgue_restrict a hsub, ← gridLebesgue_restrict b hsub, hK]

end KPZDirectedLandscape.Brownian
