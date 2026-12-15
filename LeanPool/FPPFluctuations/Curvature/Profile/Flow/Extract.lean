/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Flow.WalkSequence
public import Mathlib.Data.Fintype.Sum
import LeanPool.FPPFluctuations.Curvature.Profile.Flow.Orbit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-! Extraction of a vertex-disjoint family of walks from a permutation assignment. -/

@[expose] public section

open Finset Function SimpleGraph
open scoped BigOperators

namespace FPPCurvature

/-- Admissible links between ordinary and distinguished vertices. Fixed ordinary vertices are
unused. A distinguished vertex must reach an allowed start and be entered from an allowed end. -/
def flowLinkAllowed {α β : Type*} (G : SimpleGraph α) (R : α → α → Prop)
    (start finish : α → Prop) : α ⊕ β → α ⊕ β → Prop
  | .inl x, .inl y => x = y ∨ G.Adj x y ∧ R x y
  | .inr _, .inl x => start x
  | .inl x, .inr _ => finish x
  | .inr _, .inr _ => False

/-- Costs of internal steps and of the two links that delimit a crossing. -/
def flowLinkCost {α β : Type*} (cost : α → α → ℝ) (enter leave : α → ℝ) :
    α ⊕ β → α ⊕ β → ℝ
  | .inl x, .inl y => cost x y
  | .inr _, .inl x => enter x
  | .inl x, .inr _ => leave x
  | .inr _, .inr _ => 0

/-- Follow the permutation from each distinguished vertex to the next. The segments yield
vertex-disjoint paths, and all unused links have nonnegative cost. -/
theorem flow_extract_walks {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (R : α → α → Prop) (start finish : α → Prop)
    (cost : α → α → ℝ) (enter leave : α → ℝ)
    (hcost : ∀ x y, 0 ≤ cost x y) (σ : Equiv.Perm (α ⊕ β))
    (hσ : ∀ v, flowLinkAllowed G R start finish v (σ v)) :
    ∃ (x y : β → α) (p : ∀ i, G.Walk (x i) (y i)),
      (∀ i, (p i).IsPath ∧ start (x i) ∧ finish (y i) ∧ ∀ d ∈ (p i).darts, R d.fst d.snd) ∧
      Pairwise (fun i j => ∀ v ∈ (p i).support, v ∉ (p j).support) ∧
      (∑ i, (enter (x i) + ((p i).darts.map (fun d => cost d.fst d.snd)).sum + leave (y i))) ≤
        ∑ v, flowLinkCost cost enter leave v (σ v) := by
  classical
  obtain ⟨n, hn, hend, hmid, hinj⟩ := flow_perm_return σ
  let visit (i : β) (t : ℕ) := (σ^[t]) (Sum.inr i)
  have hstep (i : β) (t : ℕ) : σ (visit i t) = visit i (t + 1) :=
    (iterate_succ_apply' (⇑σ) t (Sum.inr i)).symm
  have htwo (i : β) : 2 ≤ n i := by
    by_contra! h
    have he : n i = 1 := by have := hn i; omega
    obtain ⟨j, hj⟩ := hend i
    rw [he, iterate_one] at hj
    have hd := hσ (Sum.inr i)
    rw [hj] at hd
    exact hd
  let m (i : β) := n i - 2
  have hm (i : β) : n i = m i + 2 := by have := htwo i; dsimp [m]; omega
  have hreal (i : β) (t : ℕ) (ht : t ≤ m i) : ∃ v, visit i (t + 1) = Sum.inl v :=
    hmid i (t + 1) (by omega) (by rw [hm]; omega)
  let z (i : β) (t : ℕ) : α :=
    if ht : t ≤ m i then (hreal i t ht).choose else (hreal i 0 (Nat.zero_le _)).choose
  have hz (i : β) (t : ℕ) (ht : t ≤ m i) : visit i (t + 1) = Sum.inl (z i t) := by
    rw [show z i t = (hreal i t ht).choose by simp [z, ht]]
    exact (hreal i t ht).choose_spec
  choose j hj using hend
  have hlast (i : β) : σ (Sum.inl (z i (m i))) = Sum.inr (j i) := by
    rw [← hz i _ le_rfl, hstep, ← hm]
    exact hj i
  have hfirst (i : β) : σ (Sum.inr i) = Sum.inl (z i 0) := by
    simpa [visit] using hz i 0 (Nat.zero_le _)
  have hnext (i : β) (t : ℕ) (ht : t < m i) :
      σ (Sum.inl (z i t)) = Sum.inl (z i (t + 1)) := by
    rw [← hz i t ht.le, hstep, hz i (t + 1) ht]
  have hdistinct {i j : β} {t u : ℕ} (ht : t ≤ m i) (hu : u ≤ m j) (he : z i t = z j u) :
      i = j ∧ t = u := by
    have ht' : t + 1 < n i := by rw [hm]; omega
    have hu' : u + 1 < n j := by rw [hm]; omega
    have hedge := hinj
      (a₁ := ⟨i, ⟨t + 1, ht'⟩⟩) (a₂ := ⟨j, ⟨u + 1, hu'⟩⟩)
      ((hz i t ht).trans (congrArg Sum.inl he |>.trans (hz j u hu).symm))
    exact ⟨congrArg Sigma.fst hedge, by
      have hh := congrArg (fun p : Σ i, Fin (n i) => p.2.val) hedge
      dsimp at hh
      omega⟩
  have hadj (i : β) (t : ℕ) (ht : t < m i) :
      G.Adj (z i t) (z i (t + 1)) ∧ R (z i t) (z i (t + 1)) := by
    have hh := hσ (Sum.inl (z i t))
    rw [hnext i t ht] at hh
    rcases hh with he | harc
    · have h := (hdistinct ht.le ht he).2
      omega
    · exact harc
  choose p hp hpd hpc using fun i => flow_exists_walk_sequence G R cost (m i) (z i) (hadj i)
  refine ⟨fun i => z i 0, fun i => z i (m i), p, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_, hpd i⟩
    · apply (p i).isPath_def.mpr
      rw [hp, List.nodup_ofFn]
      intro t u he
      exact Fin.ext (hdistinct (by omega) (by omega) he).2
    · have h := hσ (Sum.inr i)
      rwa [hfirst] at h
    · have h := hσ (Sum.inl (z i (m i)))
      rwa [hlast] at h
  · intro i j hij v hv hv'
    rw [hp, List.mem_ofFn] at hv hv'
    obtain ⟨t, rfl⟩ := hv
    obtain ⟨u, hu⟩ := hv'
    exact hij (hdistinct (by omega) (by omega) hu.symm).1
  let e : (Σ i, Fin (n i)) ↪ α ⊕ β := ⟨fun q => visit q.1 q.2, hinj⟩
  let W (v : α ⊕ β) := flowLinkCost cost enter leave v (σ v)
  have he (i : β) (t : Fin (n i)) : e ⟨i, t⟩ = visit i t := rfl
  have hsegment (i : β) :
      (∑ t : Fin (n i), W (visit i t)) =
        enter (z i 0) + (∑ t : Fin (m i), cost (z i t) (z i (t + 1))) + leave (z i (m i)) := by
    conv_lhs => rw [hm i]
    rw [Fin.sum_univ_succ]
    have hzero : W (visit i 0) = enter (z i 0) := by
      change flowLinkCost cost enter leave (Sum.inr i) (σ (Sum.inr i)) = _
      rw [hfirst]
      rfl
    simp only [Fin.val_zero, Fin.val_succ, hzero]
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    congr 1
    · congr 1
      refine sum_congr rfl fun t _ => ?_
      have ht : (t : ℕ) < m i := t.isLt
      simp only [Fin.val_castSucc]
      rw [hz i t ht.le]
      change flowLinkCost cost enter leave _ (σ (Sum.inl (z i t))) = _
      rw [hnext i t ht]
      rfl
    · simp only [Fin.val_last]
      rw [hz i (m i) le_rfl]
      change flowLinkCost cost enter leave _ (σ (Sum.inl (z i (m i)))) = _
      rw [hlast]
      rfl
  have hjinj : Injective j := by
    intro i i' h
    have hh := σ.injective ((hlast i).trans ((congrArg Sum.inr h).trans (hlast i').symm))
    have hz' := Sum.inl.inj hh
    exact (hdistinct le_rfl le_rfl hz').1
  have hjsurj : Surjective j := Finite.injective_iff_surjective.mp hjinj
  have hremain (v : α ⊕ β) (_ : v ∈ (univ : Finset (α ⊕ β)))
      (hv : v ∉ univ.map e) : 0 ≤ W v := by
    cases v with
    | inr i =>
      exact (hv (mem_map.mpr ⟨⟨i, ⟨0, hn i⟩⟩, mem_univ _, rfl⟩)).elim
    | inl v =>
      cases hh : σ (Sum.inl v) with
      | inl w => simpa [W, hh, flowLinkCost] using hcost v w
      | inr b =>
        obtain ⟨i, hi⟩ := hjsurj b
        have hpre : Sum.inl (z i (m i)) = Sum.inl v :=
          σ.injective (by rw [hlast, hi, hh])
        have ht : m i + 1 < n i := by rw [hm]; omega
        exact (hv (mem_map.mpr ⟨⟨i, ⟨m i + 1, ht⟩⟩, mem_univ _,
          (he i _).trans ((hz i (m i) le_rfl).trans hpre)⟩)).elim
  calc
    _ = ∑ i, ∑ t : Fin (n i), W (visit i t) := sum_congr rfl fun i _ => by rw [hpc, hsegment]
    _ = ∑ v ∈ univ.map e, W v := by
      rw [sum_map, Fintype.sum_sigma]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) hremain

end FPPCurvature
