/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Boxes
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Interval
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Order.Filter.AtTopBot.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.CoordinateBoxes

/-!
# Null preimages for local Sobolev jets

For a local `W^{1,r}` jet `(u, G)` on an open `Ω` and an arbitrary Lebesgue-null set `Z` of
values, `G = 0` a.e. on `u⁻¹(Z)` (`grad_zero_on_null_preimage`).

* Lines. Moving the `i`-th coordinate of a point of a box `B` along the normalized side
  `boxSideMeasure` preserves the restricted Lebesgue measure (`measurePreserving_update_on_box`).
  Hence an
  a.e. property of `B` holds on a.e. line (`ae_on_box_lines`), and conversely a property with a
  measurable set of points that holds at a.e. parameter of a.e. line holds a.e. on `B`
  (`T2_ae_of_ae_line`).
* One line. A function absolutely continuous on every compact subinterval of `(α, β)` has
  `deriv = 0` a.e. on the preimage of a null set (`T2_line_null`), from the interval lemma
  `ae_deriv_zero_on_null_preimage` on countably many subintervals.
* One box (`T2_box`). Replace `Z` by a null Borel hull and `u`, `G` by measurable versions; the
  bad set is then measurable, and on a.e. line the ACL representative given by
  `locJet_iff_acl_on_boxes` has derivative `G · i`, which vanishes a.e. on the preimage.
* `Ω` is a countable union of boxes with closure in `Ω` (second countability), and `n = 0` is
  trivial.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section T2Helpers

open Set

variable {n : ℕ}

/-- Conversely, a property with a measurable set of points that holds at a.e. parameter of a.e.
line in direction `i` holds a.e. on the box. -/
theorem T2_ae_of_ae_line {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (i : Fin n)
    {P : (Fin n → ℝ) → Prop} (hP : MeasurableSet {y | P y})
    (h : ∀ᵐ x ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
      ∀ᵐ t ∂volume.restrict (Ioo (a i) (b i)), P (Function.update x i t)) :
    ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)), P y := by
  have hΦ := measurePreserving_update_on_box a b hab i
  rw [← hΦ.map_eq, ae_map_iff hΦ.measurable.aemeasurable hP]
  refine (Measure.ae_prod_iff_ae_ae
    (p := fun z : (Fin n → ℝ) × ℝ => P (Function.update z.1 i z.2)) (measurable_update' hP)).2 ?_
  have hc0 : (volume (Ioo (a i) (b i)))⁻¹ ≠ 0 := by simp [Real.volume_Ioo]
  filter_upwards [h] with x hx
  simpa [boxSideMeasure, Measure.ae_ennreal_smul_measure_iff hc0] using hx

/-- A function absolutely continuous on every compact subinterval of `(α, β)` has vanishing
derivative a.e. on the preimage of a null set. -/
theorem T2_line_null {α β : ℝ} (l : ℝ → ℝ)
    (hl : ∀ c d : ℝ, α < c → c ≤ d → d < β → AbsolutelyContinuousOnInterval l c d)
    {Z : Set ℝ} (hZ : volume Z = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo α β), l t ∈ Z → deriv l t = 0 := by
  rcases le_or_gt β α with hβα | hαβ
  · simp [Set.Ioo_eq_empty (not_lt.2 hβα)]
  set δ : ℕ → ℝ := fun k => (β - α) / (k + 2) with hδ
  have hcov : Ioo α β ⊆ ⋃ k, Ioo (α + δ k) (β - δ k) := by
    intro t ht
    have hm : 0 < min (t - α) (β - t) := lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((β - α) / min (t - α) (β - t))
    have hk2 : (β - α) / ((k : ℝ) + 2) < min (t - α) (β - t) := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hm] at hk
      nlinarith
    refine Set.mem_iUnion.2 ⟨k, ?_, ?_⟩
    · have := min_le_left (t - α) (β - t)
      simp only [hδ]
      linarith
    · have := min_le_right (t - α) (β - t)
      simp only [hδ]
      linarith
  refine ae_restrict_of_ae_restrict_of_subset hcov ((ae_restrict_iUnion_iff _ _).2 fun k => ?_)
  have hδpos : 0 < δ k := by simp only [hδ]; exact div_pos (by linarith) (by positivity)
  have h2δ : 2 * δ k ≤ β - α := by
    simp only [hδ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcd : α + δ k ≤ β - δ k := by linarith
  exact ae_deriv_zero_on_null_preimage _ _ hcd l
    (hl _ _ (by linarith) hcd (by linarith)) hZ

/-- The closure of an open box is compact. -/
theorem T2_isCompact_closure (a b : Fin n → ℝ) :
    IsCompact (closure (openBox a b : Set (Fin n → ℝ))) := by
  have hsub : closure (openBox a b : Set (Fin n → ℝ)) ⊆
      Set.univ.pi fun i => Icc (a i) (b i) :=
    closure_minimal (Set.pi_mono fun i _ => Ioo_subset_Icc_self)
      (isClosed_set_pi fun i _ => isClosed_Icc)
  exact (isCompact_univ_pi fun i => isCompact_Icc).of_isClosed_subset isClosed_closure hsub

/-- The null-preimage property on one box, from an ACL representative. -/
theorem T2_box {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {u v : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : AEMeasurable u (volume.restrict (openBox a b : Set (Fin n → ℝ))))
    (hG : AEMeasurable G (volume.restrict (openBox a b : Set (Fin n → ℝ))))
    (hvu : v =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] u)
    (hv : IsACLRepOnBox a b v G) {Z : Set ℝ} (hZ : volume Z = 0) :
    ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)), u y ∈ Z → G y = 0 := by
  set Z' : Set ℝ := toMeasurable volume Z with hZ'
  have hZ'm : MeasurableSet Z' := measurableSet_toMeasurable _ _
  have hZ'0 : volume Z' = 0 := by rw [hZ', measure_toMeasurable]; exact hZ
  have hi : ∀ i, ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
      hu.mk u y ∈ Z' → hG.mk G y i = 0 := by
    intro i
    refine T2_ae_of_ae_line hab i ?_ ?_
    · have hset : {y | hu.mk u y ∈ Z' → hG.mk G y i = 0} =
          (hu.mk u ⁻¹' Z')ᶜ ∪ {y | hG.mk G y i = 0} := by
        ext y
        simp [imp_iff_not_or]
      rw [hset]
      exact (hu.measurable_mk hZ'm).compl.union
        (measurableSet_eq_fun ((measurable_pi_apply i).comp hG.measurable_mk) measurable_const)
    · have hQ : ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
          hu.mk u y = v y ∧ hG.mk G y = G y := by
        filter_upwards [hu.ae_eq_mk, hG.ae_eq_mk, hvu] with y h1 h2 h3
        exact ⟨h1.symm.trans h3.symm, h2.symm⟩
      filter_upwards [ae_on_box_lines hab i hQ, hv i] with x hx hacl
      obtain ⟨hAC, hder⟩ := hacl
      filter_upwards [hx, hder, T2_line_null (fun t => v (Function.update x i t)) hAC hZ'0]
        with t h1 h2 h3 hmem
      rw [h1.2, ← h2.deriv]
      exact h3 (by rw [← h1.1]; exact hmem)
  have hall := ae_all_iff.2 hi
  filter_upwards [hall, hu.ae_eq_mk, hG.ae_eq_mk] with y h1 h2 h3 hy
  rw [h3]
  funext i
  exact h1 i (by rw [← h2]; exact subset_toMeasurable _ _ hy)

end T2Helpers

/-- For a local `W^{1,r}` jet `(u, G)` and an arbitrary Lebesgue-null set `Z` of values, `G`
vanishes a.e. on `u⁻¹(Z)`. -/
theorem grad_zero_on_null_preimage {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Ω r hr u G) {Z : Set ℝ} (hZ : volume Z = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), u x ∈ Z → G x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall fun x _ => funext fun i => i.elim0
  obtain ⟨hu, hG, hacl⟩ := (locJet_iff_acl_on_boxes hn r hr Ω u G).1 h
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : {p : (Fin n → ℝ) × (Fin n → ℝ) // (∀ i, p.1 i < p.2 i) ∧
        closure (openBox p.1 p.2 : Set (Fin n → ℝ)) ⊆ Ω} =>
      (openBox p.1.1 p.1.2 : Set (Fin n → ℝ)))
    (fun p => (openBox p.1.1 p.1.2).isOpen)
  have hcov : (Ω : Set (Fin n → ℝ)) ⊆ ⋃ p ∈ T, (openBox p.1.1 p.1.2 : Set (Fin n → ℝ)) := by
    rw [hTU]
    intro x hx
    obtain ⟨a, b, hab, hcl, hxB⟩ := exists_openBox_closure_subset hx
    exact Set.mem_iUnion.2 ⟨⟨(a, b), hab, hcl⟩, hxB⟩
  refine ae_restrict_of_ae_restrict_of_subset hcov
    ((ae_restrict_biUnion_iff _ hT _).2 fun p _ => ?_)
  obtain ⟨⟨a, b⟩, hab, hcl⟩ := p
  obtain ⟨v, hvu, hv⟩ := hacl a b hab hcl
  have hc := T2_isCompact_closure a b
  exact T2_box hab (hu _ hc hcl).aestronglyMeasurable.aemeasurable
    (hG _ hc hcl).aestronglyMeasurable.aemeasurable hvu hv hZ

end PLaplace

end
