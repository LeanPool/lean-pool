/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapBoundary
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapDisjoint

/-!
# A simplicial realization of all the attached disks

Checking the radial seams gives a genuine CW attachment. Old vertices
on a disk already occur on the boundary loop. Every interior point has
at least one positive coordinate at a vertex private to this disk.
-/
@[expose] public section

open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

variable {K L F : Type u} {D : Simplices K L}

namespace CapPlan
variable {P : CapPlan D F}

private theorem separate (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (hr : (r : ℝ) < 1) : P.core j i r s ≠ P.band k l t w := by
  intro eq
  have h := P.core_center j i r s j
  rw [eq, P.band_center, ite_eq_left rfl] at h
  linarith

private theorem pieces (r : I) (hr : (r : ℝ) < 1) :
    (∃ t : I, (t : ℝ) < 1 ∧ inn t = r) ∨ ∃ t : I, (t : ℝ) < 1 ∧ out t = r := by
  rcases halves r with ⟨t, rfl⟩|⟨t, rfl⟩
  · rcases t.property.2.lt_or_eq with h|h
    · exact .inl ⟨t, h, rfl⟩
    have e : t = 1 := Subtype.ext h
    exact .inr ⟨0, zero_lt_one, by rw [e, join_radius]⟩
  · dsimp [out] at hr
    exact .inr ⟨t, by linarith, rfl⟩

theorem Fill.disjoint (d : P.Fill) (j k : F) (z w : Disk 2) (hz : ‖z.val‖ < 1)
    (hw : ‖w.val‖ < 1) (eq : d.disk j z = d.disk k w) : j = k ∧ z = w := by
  obtain ⟨i, r, s, rfl⟩ := (P.grid j).hits z
  obtain ⟨l, t, v, rfl⟩ := (P.grid k).hits w
  rw [RimGrid.norm] at hz hw
  rcases pieces r hz with ⟨a, ha, rfl⟩|⟨a, ha, rfl⟩ <;>
    rcases pieces t hw with ⟨b, hb, rfl⟩|⟨b, hb, rfl⟩
  · rw [d.inner, d.inner] at eq
    obtain ⟨rfl, rfl, h⟩ := P.core_disj j k i l a s b v eq
    refine ⟨rfl, ?_⟩
    rcases h with rfl|e
    · rw [inn_zero]
      exact (P.grid j).apex i l s v
    exact Subtype.ext (congrArg (fun y : Period.S => (inn a : ℝ) • y.val) e)
  · rw [d.inner, d.outer] at eq
    exact (separate _ _ _ _ _ _ _ _ ha eq).elim
  · rw [d.outer, d.inner] at eq
    exact (separate _ _ _ _ _ _ _ _ hb eq.symm).elim
  · rw [d.outer, d.outer] at eq
    obtain ⟨rfl, rfl, e⟩ := P.band_disj j k i l a s b v ha hb eq
    exact ⟨rfl, Subtype.ext (congrArg (fun y : Period.S => (out a : ℝ) • y.val) e)⟩

theorem model (P : CapPlan D F) (s : F → C(Period.S, D.Space))
    (formula : ∀ j i t, (s j ((P.grid j).arc i t)).val = Tile.wt (P.p j i) (1 - (t : ℝ)) +
        Tile.wt (P.p j ((P.grid j).next i)) (t : ℝ)) :
    ∃ (b : Attachment P.shape.Space F 2) (e : D.Space ≃ₜ b.lower),
      (∀ j z, Cells.attach b j z = e (s j z)) ∧ (∀ x, (e x).val = P.base.map x) ∧
      (∀ j z i, b.chart j z ∈ P.shape.star i →
        (∃ k, i = P.old k ∧ ∃ t, s j t ∈ D.star k) ∨ i = P.center j ∨ ∃ l, i = P.ring j l) ∧
      ∀ j (z : Disk 2), ‖z.val‖ < 1 → (b.chart j z ∈ P.shape.star (P.center j) ∨
        ∃ l, b.chart j z ∈ P.shape.star (P.ring j l)) := by
  obtain ⟨d⟩ := P.fill
  obtain ⟨b, e, chart, rim, lower⟩ := P.attachment d.disk s (d.rim s formula)
    d.away d.disjoint d.cover
  refine ⟨b, e, rim, lower, ?_, ?_⟩
  · intro j z i
    rw [chart]
    exact d.support s formula j z i
  · intro j z
    rw [chart]
    exact d.positive j z

end CapPlan
end WhiteheadDirect
