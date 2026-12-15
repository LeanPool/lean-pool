/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

public import LeanPool.ExactVolumeBinPacking.OAI.Computability.BinPacking.Results.StructuralGap

/-!
# Packing Source
-/

@[expose] public section

open scoped BigOperators

namespace PackingSource

open OAI.BinPackingGap

noncomputable section

private def allocate {I : Instance} {T S : Type*}
    [Fintype T] [DecidableEq S] (species : T → S) (pool : S → Finset I.Item)
    (h : ∀ s, (Finset.univ.filter (fun t => species t = s)).card = 2 * (pool s).card)
    (s : S) : {t // species t = s} ≃ ({i // i ∈ pool s} × Bool) := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, h,
    Nat.mul_comm]

private def allocated {I : Instance} {T S : Type*}
    [Fintype T] [DecidableEq S] (species : T → S) (pool : S → Finset I.Item)
    (h : ∀ s, (Finset.univ.filter (fun t => species t = s)).card = 2 * (pool s).card)
    (t : T) : {i // i ∈ pool (species t)} :=
  (allocate species pool h (species t) ⟨t, rfl⟩).1

private theorem allocated_count {I : Instance} {T S : Type*}
    [Fintype T] [Fintype S] [DecidableEq S] (species : T → S) (pool : S → Finset I.Item)
    (h : ∀ s, (Finset.univ.filter (fun t => species t = s)).card = 2 * (pool s).card)
    (i : I.Item) :
    (∑ t, if i = (allocated species pool h t).val then (1 : ℝ) else 0) =
      2 * ∑ s, if i ∈ pool s then (1 : ℝ) else 0 := by
  classical
  let e : T ≃ Σ s : S, ({j // j ∈ pool s} × Bool) :=
    (Equiv.sigmaFiberEquiv species).symm.trans (Equiv.sigmaCongrRight
      (fun s => allocate species pool h s))
  have he (t : T) : (e t).2.1.val = (allocated species pool h t).val := rfl
  calc
    _ = ∑ w : (Σ s : S, ({j // j ∈ pool s} × Bool)),
        if i = w.2.1.val then (1 : ℝ) else 0 := by
      apply Fintype.sum_equiv e
      intro t
      rw [he]
    _ = 2 * ∑ s, if i ∈ pool s then (1 : ℝ) else 0 := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      change (∑ x : {j // j ∈ pool s}, ∑ _b : Bool,
        if i = x.val then (1 : ℝ) else 0) = _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
        Nat.cast_ofNat, ← Finset.mul_sum]
      rw [PoolTemplates.sum_pool_eq (pool s) i 1]

private theorem exact_two
    {I : Instance} {T U F : Type*} [Fintype T] [Fintype U] [Fintype F]
    [DecidableEq U] [DecidableEq F]
    (P : PoolTemplates I T U F) (labeled : Finset I.Item)
    (hbase : ∀ i, (Finset.univ.filter (fun t => i ∈ P.base t)).card =
      if i ∈ labeled then 2 else 0)
    (hglobal : ∀ u, (Finset.univ.filter (fun t => P.globalSpecies t = u)).card =
      2 * (P.globalPool u).card)
    (hflag : ∀ f, (Finset.univ.filter (fun t => P.flagSpecies t = f)).card =
      2 * (P.flagPool f).card)
    (hpartition : ∀ i,
      (if i ∈ labeled then (1 : ℝ) else 0) +
      (∑ u, if i ∈ P.globalPool u then (1 : ℝ) else 0) +
      (∑ f, if i ∈ P.flagPool f then (1 : ℝ) else 0) = 1) :
    ∃ bins : T → Finset I.Item, (∀ t, (∑ i ∈ bins t, I.size i) ≤ 1) ∧
      ∀ i, (Finset.univ.filter (fun t => i ∈ bins t)).card = 2 := by
  classical
  let g := allocated P.globalSpecies P.globalPool hglobal
  let f := allocated P.flagSpecies P.flagPool hflag
  let bins : T → Finset I.Item := fun t => P.base t ∪ {(g t).val, (f t).val}
  refine ⟨bins, (fun t => P.capacity t (g t) (f t)), ?_⟩
  intro i
  have hind (t : T) :
      (if i ∈ bins t then (1 : ℝ) else 0) =
        (if i ∈ P.base t then (1 : ℝ) else 0) +
          (if i = (g t).val then (1 : ℝ) else 0) +
          (if i = (f t).val then (1 : ℝ) else 0) := by
    by_cases hb : i ∈ P.base t
    · have hg : i ≠ (g t).val := fun e =>
        Finset.disjoint_left.mp (P.base_global t) hb (e.symm ▸ (g t).property)
      have hf : i ≠ (f t).val := fun e =>
        Finset.disjoint_left.mp (P.base_flag t) hb (e.symm ▸ (f t).property)
      have hm : i ∈ bins t := Finset.mem_union_left _ hb
      rw [ite_eq_left hm, ite_eq_left hb, ite_eq_right hg, ite_eq_right hf, add_zero, add_zero]
    · by_cases hg : i = (g t).val
      · have hf : i ≠ (f t).val := fun e =>
          Finset.disjoint_left.mp (P.global_flag t)
            (hg.symm ▸ (g t).property) (e.symm ▸ (f t).property)
        have hm : i ∈ bins t := Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hg))
        rw [ite_eq_left hm, ite_eq_right hb, ite_eq_left hg, ite_eq_right hf, zero_add, add_zero]
      · simp [bins, hb, hg]
  have hb : (∑ t, if i ∈ P.base t then (1 : ℝ) else 0) =
      2 * (if i ∈ labeled then (1 : ℝ) else 0) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hbase]
    split_ifs <;> norm_num
  have hs : (∑ t, if i ∈ bins t then (1 : ℝ) else 0) = 2 := by
    simp_rw [hind, Finset.sum_add_distrib]
    rw [hb, allocated_count P.globalSpecies P.globalPool hglobal,
      allocated_count P.flagSpecies P.flagPool hflag]
    linarith [hpartition i]
  rw [← Finset.sum_filter] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  exact_mod_cast hs

theorem exists_source (c : ℕ) :
    ∃ (I : Instance) (B : ℕ) (bins : Fin (2 * B) → Finset I.Item),
      I.n = 5 * B ∧ (∀ i, (1 / 6 : ℚ) < I.size i ∧ I.size i < 1) ∧
      B + c < opt I ∧
      (∀ t, (∑ i ∈ bins t, I.size i) ≤ 1) ∧
      ∀ i, (Finset.univ.filter (fun t => i ∈ bins t)).card = 2 := by
  classical
  let D := reductionInventory c (1 / 8) completeFourGraph 2
  have hn : D.graph.n = 2 * D.k := by
    change completeFourGraph.n = 2 * 2
    decide
  let S : ∀ v s, D.LocalState v s := InventoryData.constructedLocalState
    completeFourGraph (reductionTrees c (1 / 8)) (depthDemand_pos c (1 / 8)) _ 2
  let P := D.statePoolTemplates hn S
  have hglobal (u) : (Finset.univ.filter (fun t => P.globalSpecies t = u)).card =
      2 * (P.globalPool u).card := by
    change (Finset.univ.filter (fun t : D.Template => D.templateGlobalSpecies t = u)).card =
      2 * (D.physicalGlobalPool u).card
    rw [D.card_physicalGlobalPool]
    exact D.doubled_stateGlobalSpecies_count hn u
  have hflag (f) : (Finset.univ.filter (fun t => P.flagSpecies t = f)).card =
      2 * (P.flagPool f).card := by
    change (Finset.univ.filter (fun t : D.Template => D.templateFlagSpecies t = f)).card =
      2 * (D.physicalFlagPool f).card
    rw [D.card_physicalFlagPool]
    exact D.doubled_stateFlagSpecies_count f
  obtain ⟨bins, hcap, htwo⟩ := exact_two P D.labeledItems
    (D.templateBase_appearance_count S) hglobal hflag D.physicalInventory_indicator_partition
  let e : Fin (2 * D.B) ≃ D.Template :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, D.card_template])
  refine ⟨D.packingInstance, D.B, bins ∘ e, ?_, ?_, ?_, (fun t => hcap (e t)), ?_⟩
  · exact reductionInstance_count c (1 / 8) completeFourGraph 2 (by decide)
  · exact reductionInstance_size_bounds c (1 / 8) completeFourGraph 2
  · exact completeFourGraph_reduction_opt_gap c
  · intro i
    calc
      (Finset.univ.filter (fun t => i ∈ (bins ∘ e) t)).card =
          (Finset.univ.filter (fun t => i ∈ bins t)).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
      _ = 2 := htwo i

theorem exists_indexed (c : ℕ) :
    ∃ (I : Instance) (B : ℕ) (lengths : Fin B × Bool → ℕ)
      (item : (r : Fin B × Bool) → Fin (lengths r) → I.Item),
      I.n = 5 * B ∧ (∀ i, (1 / 6 : ℚ) < I.size i ∧ I.size i < 1) ∧
      B + c < opt I ∧
      (∀ r, (∑ p, I.size (item r p)) ≤ 1) ∧
      ∀ i, Nat.card {o : (Σ r, Fin (lengths r)) // item o.1 o.2 = i} = 2 := by
  classical
  obtain ⟨I, B, bins, hn, hsize, hgap, hcap, htwo⟩ := exists_source c
  let rows : (Fin B × Bool) ≃ Fin (2 * B) := Fintype.equivOfCardEq (by
    simp [Fintype.card_prod, Nat.mul_comm])
  let lengths (r : Fin B × Bool) := (bins (rows r)).card
  let positions (r : Fin B × Bool) : Fin (lengths r) ≃ ↥(bins (rows r)) :=
    Fintype.equivOfCardEq (by simp [lengths])
  let item (r : Fin B × Bool) (p : Fin (lengths r)) : I.Item := (positions r p).val
  refine ⟨I, B, lengths, item, hn, hsize, hgap, ?_, ?_⟩
  · intro r
    change (∑ p, I.size ((positions r) p).val) ≤ 1
    rw [Equiv.sum_comp (positions r) (fun i : ↥(bins (rows r)) => I.size i.val),
      Finset.sum_coe_sort]
    exact hcap (rows r)
  · intro i
    let proj : {o : (Σ r, Fin (lengths r)) // item o.1 o.2 = i} →
        {r : Fin (2 * B) // i ∈ bins r} := fun o =>
      ⟨rows o.val.1, by
        have he : (positions o.val.1 o.val.2).val = i := o.property
        exact Eq.mp (congrArg (fun j => j ∈ bins (rows o.val.1)) he)
          (positions o.val.1 o.val.2).property⟩
    have hb : Function.Bijective proj := by
      constructor
      · rintro ⟨⟨r, p⟩, hp⟩ ⟨⟨s, q⟩, hq⟩ he
        have hrs : r = s := rows.injective (congrArg Subtype.val he)
        subst s
        have hpq : p = q := (positions r).injective (Subtype.ext (hp.trans hq.symm))
        subst q
        rfl
      · rintro ⟨s, hs⟩
        let r := rows.symm s
        have hr : rows r = s := rows.apply_symm_apply s
        let p := (positions r).symm ⟨i, hr.symm ▸ hs⟩
        have hp : item r p = i := congrArg Subtype.val ((positions r).apply_symm_apply _)
        exact ⟨⟨⟨r, p⟩, hp⟩, Subtype.ext hr⟩
    rw [Nat.card_congr (Equiv.ofBijective proj hb), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact htwo i

end

end PackingSource
