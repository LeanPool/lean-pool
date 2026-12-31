/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVComponentRigidityWindow
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGraph

/-! The two-clock deterministic count in DV (69). -/

@[expose] public section

open Set
open PathLaws.LastPassage
open PathLaws.LastPassage.AiryBridgeGraph

namespace PathLaws.DL

/-- The full graph incidence count is bounded by the two interval jammed counts,
as in the deterministic counting step of DV (69). The interval hypothesis
is imposed only on edges incident to the selected ranks and only at clocks
where the edge is short. This uses `AiryBridgeGraph.incident`,
`intervalRankEquiv`, and `coordinateJammed_eq_finset_card`. -/
theorem airy_window_incident_le_two_jammed {n ℓ : ℕ} {δ : ℝ}
    (x : Fin n → Fin (ℓ + 1) → ℝ) (cell : Fin ℓ) (S : Finset (Fin n))
    (clock : Fin 2 → ℝ) (shift : Fin 2 → ℝ)
    (lo hi : Fin 2 → ℝ) (hinterval : ∀ t, lo t ≤ hi t)
    (L : (t : Fin 2) → AiryIntervalSource (clock t))
    (hread : ∀ t (i : Fin n), (L t).val i.val (clock t) =
      x i (if t = 0 then ⟨cell.val, by omega⟩ else ⟨cell.val + 1, by omega⟩) + shift t)
    (hfit : ∀ (i j : Fin n), i ∈ S → adjacency δ x (i, cell) (j, cell) = true →
      ∃ t : Fin 2, |x i (if t = 0 then ⟨cell.val, by omega⟩ else
        ⟨cell.val + 1, by omega⟩) - x j (if t = 0 then ⟨cell.val, by omega⟩ else
        ⟨cell.val + 1, by omega⟩)| ≤ δ ∧
      (L t).val i.val (clock t) ∈ Icc (lo t) (hi t) ∧
      (L t).val j.val (clock t) ∈ Icc (lo t) (hi t)) :
    (S.filter (fun i => incident δ x (i, cell) = true)).card ≤
      coordinateJammed (intervalConfiguration (clock 0) (lo 0) (hi 0)
        (hinterval 0) (L 0)).2.val δ +
      coordinateJammed (intervalConfiguration (clock 1) (lo 1) (hi 1)
        (hinterval 1) (L 1)).2.val δ := by
  classical
  let C (t : Fin 2) := intervalConfiguration (clock t) (lo t) (hi t) (hinterval t) (L t)
  let J (t : Fin 2) := jammedPoints (Finset.univ.image (C t).2.val) δ
  -- Each incident vertex has a full-graph neighbor and a short endpoint gap.
  have witness (i : Fin n) (hiS : i ∈ S)
      (hinc : incident δ x (i, cell) = true) :
      ∃ t : Fin 2, (L t).val i.val (clock t) ∈ J t := by
    obtain ⟨⟨j, r⟩, hedge⟩ := of_decide_eq_true hinc
    have hr : r = cell := (adjacency_same_cell δ x (i, cell) (j, r) hedge).symm
    subst r
    have hne : j ≠ i := by
      intro h
      subst j
      simp [adjacency] at hedge
    obtain ⟨t, hgap, hm⟩ := hfit i j hiS hedge
    let E := intervalRankEquiv (clock t) (lo t) (hi t) (hinterval t) (L t)
    let a := E.symm ⟨i.val, hm.1⟩
    let b := E.symm ⟨j.val, hm.2⟩
    have hh (k : Fin (C t).1) : (C t).2.val k = (L t).val (E k).val (clock t) := by
      rfl
    have hia : (C t).2.val a = (L t).val i.val (clock t) := by
      exact (hh a).trans (congrArg (fun z => (L t).val z.val (clock t)) (E.apply_symm_apply _))
    have hjb : (C t).2.val b = (L t).val j.val (clock t) := by
      exact (hh b).trans (congrArg (fun z => (L t).val z.val (clock t)) (E.apply_symm_apply _))
    have hpoints : (L t).val i.val (clock t) ∈ Finset.univ.image (C t).2.val :=
      Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hia⟩
    have hpoints' : (L t).val j.val (clock t) ∈ Finset.univ.image (C t).2.val :=
      Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hjb⟩
    have hdistinct : (L t).val j.val (clock t) ≠ (L t).val i.val (clock t) := by
      intro h
      exact hne (Fin.ext ((L t).property.1.injective h))
    refine ⟨t, Finset.mem_filter.mpr ⟨hpoints, _, hpoints', hdistinct, ?_⟩⟩
    rw [hread, hread, add_sub_add_right_eq_sub]
    exact hgap
  -- Choose a witnessing clock and inject by the strictly ordered height there.
  let A := ↥(S.filter (fun i => incident δ x (i, cell) = true))
  let pick (i : A) := Classical.choose (witness i.val (Finset.mem_filter.mp i.property).1
    (Finset.mem_filter.mp i.property).2)
  let f (i : A) : (↥(J 0)) ⊕ (↥(J 1)) :=
    if h : pick i = 0 then
      Sum.inl ⟨(L 0).val i.val.val (clock 0), by
        have hs := Classical.choose_spec (witness i.val (Finset.mem_filter.mp i.property).1
          (Finset.mem_filter.mp i.property).2)
        change (L (pick i)).val i.val.val (clock (pick i)) ∈ J (pick i) at hs
        rwa [h] at hs⟩
    else Sum.inr ⟨(L 1).val i.val.val (clock 1), by
      have hp : pick i = 1 := Fin.eq_one_of_ne_zero _ h
      have hs := Classical.choose_spec (witness i.val (Finset.mem_filter.mp i.property).1
        (Finset.mem_filter.mp i.property).2)
      change (L (pick i)).val i.val.val (clock (pick i)) ∈ J (pick i) at hs
      rwa [hp] at hs⟩
  have hf : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    split at h <;> split at h
    · apply Subtype.ext; apply Fin.ext
      exact (L 0).property.1.injective (congrArg Subtype.val (Sum.inl.inj h))
    · contradiction
    · contradiction
    · apply Subtype.ext; apply Fin.ext
      exact (L 1).property.1.injective (congrArg Subtype.val (Sum.inr.inj h))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hc
  rw [coordinateJammed_eq_finset_card (C 0).2.val (C 0).2.property.1.injective,
    coordinateJammed_eq_finset_card (C 1).2.val (C 1).2.property.1.injective]
  exact hc

end PathLaws.DL
