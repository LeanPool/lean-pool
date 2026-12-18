/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.MarkedOps

/-! Conjugating a realized word by one signed variable. The only input
from permutation topology is the Euler equality for the new band. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
open Monoid Equiv

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

section
variable [DecidableEq D]

/-- Insert `false` after the marker and `true` just before it. This is the
permutation in OpenAI's Kervaire/Splicing.lean, specialized to our notation. -/
def addEnds (σ : Perm D) (o : D) : Perm (D ⊕ Bool) :=
  swap (Sum.inl o) (Sum.inr true) *
    (swap (Sum.inl (σ o)) (Sum.inr false) * σ.sumCongr 1)

theorem addEnds_old (σ : Perm D) (o d : D) (hd : d ≠ o) :
    addEnds σ o (Sum.inl d) = if σ d = o then Sum.inr true else Sum.inl (σ d) := by
  have h : σ d ≠ σ o := fun e => hd (σ.injective e)
  simp [addEnds, swap_apply_def, h]

private theorem chain_ends (σ : Perm D) (o a : D) (l : List D)
    (ha : a ≠ o) (hn : o ∉ l) (hc : (a :: (l ++ [o])).IsChain (fun d e => σ d = e)) :
    (Sum.inl a :: (l.map Sum.inl ++ [Sum.inr true, Sum.inl o])).IsChain
      (fun d e => addEnds σ o d = e) := by
  induction l generalizing a with
  | nil =>
    have h : σ a = o := by simpa using hc
    have ht : addEnds σ o (Sum.inr true) = Sum.inl o := by simp [addEnds, swap_apply_def]
    simp [addEnds_old σ o a ha, h, ht]
  | cons d l ih =>
    obtain ⟨had, ht⟩ := List.isChain_cons_cons.mp hc
    have hd : d ≠ o := fun e => hn (by simp [e])
    refine List.isChain_cons_cons.mpr ⟨?_, ih d hd (fun h => hn (by simp [h])) ht⟩
    simp [addEnds_old σ o a ha, had, hd]

/-- The outer boundary list with the two darts of the new whisker. -/
def MarkedDiagram.extendedList (M : MarkedDiagram rows D V) : List (D ⊕ Bool) :=
  Sum.inr false :: (M.outer.map Sum.inl ++ [Sum.inr true])

theorem MarkedDiagram.extendedCircle (M : MarkedDiagram rows D V) :
    (Sum.inl M.marker :: (M.extendedList ++ [Sum.inl M.marker])).IsChain
      (fun d e => addEnds M.ribbon.σ M.marker d = e) := by
  have hn := (List.nodup_cons.mp M.nodup).1
  have h := M.circle
  unfold extendedList
  cases he : M.outer with
  | nil =>
    have hσ : M.ribbon.σ M.marker = M.marker := by simpa [he] using h
    simp [addEnds, swap_apply_def, hσ]
  | cons d l =>
    rw [he] at h hn
    obtain ⟨hd, ht⟩ := List.isChain_cons_cons.mp h
    have hne : d ≠ M.marker := fun e => hn (by simp [e])
    have hc := chain_ends M.ribbon.σ M.marker d l hne (fun he' => hn (by simp [he'])) ht
    apply List.isChain_cons_cons.mpr
    refine ⟨by simp [addEnds, swap_apply_def], ?_⟩
    apply List.isChain_cons_cons.mpr
    refine ⟨by simp [addEnds, swap_apply_def, hd, hne], ?_⟩
    simpa using hc

/-- Extend the coefficient potential to the whisker darts. -/
def MarkedDiagram.extendedPotential (M : MarkedDiagram rows D V) : (D ⊕ Bool) → G :=
  Sum.elim M.potential (fun _ => M.potential M.marker)

/-- Attach the two whisker darts with the specified variable and signed exponent. -/
def MarkedDiagram.whiskerRibbon (M : MarkedDiagram rows D V) (j : Fin m) (n : ℤ) :
    Ribbon G m (D ⊕ Bool) where
  σ := addEnds M.ribbon.σ M.marker
  θ := M.ribbon.θ.sumCongr (swap false true)
  color := Sum.elim M.ribbon.color (fun _ => j)
  sign := Sum.elim M.ribbon.sign (fun b => if b then -n else n)
  coeff := fun d => M.extendedPotential (M.ribbon.θ.sumCongr (swap false true) d) *
    (M.extendedPotential (addEnds M.ribbon.σ M.marker d))⁻¹
  involutive := by
    rintro (d | d)
    · exact congrArg Sum.inl (M.ribbon.involutive d)
    · simp
  sameColor := by
    rintro (d | d)
    · exact M.ribbon.sameColor d
    · rfl
  opposite := by
    rintro (d | d)
    · exact M.ribbon.opposite d
    · cases d <;> simp

/-- Attach a whisker representing conjugation by a signed variable. -/
def MarkedDiagram.whisker (M : MarkedDiagram rows D V) (j : Fin m) (n : ℤ)
    (hn : n = 1 ∨ n = -1) (hp : (M.whiskerRibbon j n).Planar) :
    MarkedDiagram rows (D ⊕ Bool) V := by
  let r := M.whiskerRibbon j n
  have hd (p) : M.atlas.disk p ≠ M.marker :=
    fun e => M.disjoint p (List.mem_cons.mpr (Or.inl e))
  have step (v) (i) : r.σ (Sum.inl (M.atlas.disk ⟨v,i⟩)) =
      Sum.inl (M.ribbon.σ (M.atlas.disk ⟨v,i⟩)) := by
    have hs : M.ribbon.σ (M.atlas.disk ⟨v,i⟩) ≠ M.marker := by
      rw [M.atlas.next]
      exact hd _
    exact (addEnds_old _ _ _ (hd _)).trans (ite_eq_right hs)
  let A : DiskAtlas rows V r :=
    { row := M.atlas.row
      orient := M.atlas.orient
      polarity := M.atlas.polarity
      disk := M.atlas.disk.trans ⟨Sum.inl, Sum.inl_injective⟩
      next := fun v i => (step v i).trans (congrArg Sum.inl (M.atlas.next v i))
      color := M.atlas.color
      sign := M.atlas.sign
      corner := by
        intro v i
        rw [← M.atlas.corner, M.corners]
        change M.extendedPotential (Sum.inl _) *
          (M.extendedPotential (r.σ (Sum.inl (M.atlas.disk ⟨v,i⟩))))⁻¹ = _
        rw [step]
        rfl }
  refine { ribbon := r, atlas := A, marker := Sum.inl M.marker, outer := M.extendedList
           fixed := congrArg Sum.inl M.fixed, nodup := ?_, circle := M.extendedCircle
           unit := ?_, disjoint := ?_, cover := ?_, planar := hp
           potential := M.extendedPotential, corners := fun _ => rfl }
  · have hl : (M.outer.map (Sum.inl : D → D ⊕ Bool) ++ [Sum.inr true]).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨M.nodup.of_cons.map Sum.inl_injective, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp ha
      exact fun he => Sum.inl_ne_inr (he.trans (List.mem_singleton.mp hb))
    have ho := (List.nodup_cons.mp M.nodup).1
    exact List.nodup_cons.mpr ⟨by simp [extendedList, List.mem_map, ho],
      List.nodup_cons.mpr ⟨by simp [List.mem_map], hl⟩⟩
  · intro d h
    simp only [extendedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · exact hn
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp h
      exact M.unit d hd'
    · change -n = 1 ∨ -n = -1
      omega
  · intro p h
    change (Sum.inl (M.atlas.disk p) : D ⊕ Bool) ∈ Sum.inl M.marker :: M.extendedList at h
    exact M.disjoint p (by simpa [extendedList, List.mem_map] using h)
  · rintro (d | d)
    · obtain ⟨p, he⟩ | he | ⟨hs, ht⟩ := M.cover d
      · exact Or.inl ⟨p, congrArg Sum.inl he⟩
      · exact Or.inr (Or.inl (by simpa [extendedList, List.mem_map] using he))
      · by_cases he : d = M.marker
        · exact Or.inr (Or.inl (by simp [he]))
        · refine Or.inr (Or.inr ⟨?_, congrArg Sum.inl ht⟩)
          change addEnds M.ribbon.σ M.marker (Sum.inl d) = Sum.inl d
          rw [addEnds_old _ _ _ he, hs, ite_eq_right he]
    · cases d <;> exact Or.inr (Or.inl (by simp [extendedList]))

theorem MarkedDiagram.value_whisker (M : MarkedDiagram rows D V) (j : Fin m) (n : ℤ)
    (hn : n = 1 ∨ n = -1) (hp : (M.whiskerRibbon j n).Planar) :
    (M.whisker j n hn hp).value = (Coprod.inr (FreeGroup.of j) : Word G m) ^ n *
      M.value * ((Coprod.inr (FreeGroup.of j) : Word G m) ^ n)⁻¹ := by
  rw [value_transport, value_transport]
  change Coprod.inl (M.potential M.marker) *
    (M.whiskerRibbon j n).transport M.extendedPotential M.extendedList *
    (Coprod.inl (M.potential M.marker))⁻¹ = _
  simp only [Ribbon.transport, extendedList, List.map_cons, List.map_append,
    List.map_map, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil,
    whiskerRibbon, extendedPotential, Perm.sumCongr_apply, Sum.map_inr,
    swap_apply_left, swap_apply_right, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
    zpow_neg, mul_one, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
  rfl

end

/-- The planarity input is independent of every letter and coefficient. -/
def WhiskerRule (rows : Fin m → Row G m) : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] [DecidableEq D]
    (M : MarkedDiagram rows D V) (j : Fin m) (n : ℤ), (M.whiskerRibbon j n).Planar

theorem Realized.conjLetter {x : Word G m} (h : Realized rows x) (plan : WhiskerRule rows)
    (j : Fin m) (n : ℤ) (hn : n = 1 ∨ n = -1) :
    Realized rows ((Coprod.inr (FreeGroup.of j) : Word G m) ^ n * x *
      ((Coprod.inr (FreeGroup.of j) : Word G m) ^ n)⁻¹) := by
  classical
  obtain ⟨D, V, fD, fV, M, _, rfl⟩ := h
  have hp := plan D V M j n
  exact ⟨D ⊕ Bool, V, inferInstance, fV, M.whisker j n hn hp, List.cons_ne_nil _ _,
    M.value_whisker j n hn hp⟩

end IdentitySystem.Diagrams
