/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-! # Finite meshes of compact real intervals -/

@[expose] public section

open Set

namespace Hilbert16

/-- A real compact interval has a finite strictly ordered mesh of any positive maximum
step, containing a prescribed point.

Source: the finite subdivision step in the compact-flow argument expanding
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274.
Cover the interval by open intervals of radius `r/2` centered at its points. Compactness
provides finitely many centers. Adjoin both endpoints and the prescribed point, and sort
this finite set. All mesh points lie in the original interval, so the first and last
are its endpoints. If two consecutive mesh points had gap at least `r`, a selected
covering center of their midpoint would lie strictly between them, a contradiction.
This argument includes a singleton interval without any positive-length assumption. -/
theorem finiteIntervalMesh (a b t₀ r : ℝ) (hab : a ≤ b)
    (ht₀ : t₀ ∈ Icc a b) (hr : 0 < r) :
    ∃ (N : ℕ) (τ : Fin (N + 1) → ℝ) (m : Fin (N + 1)),
      StrictMono τ ∧ τ 0 = a ∧ τ (Fin.last N) = b ∧ τ m = t₀ ∧
      (∀ i, τ i ∈ Icc a b) ∧
      (∀ i : Fin N, τ i.succ - τ i.castSucc < r) := by
  classical
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover
    (fun c : Icc a b ↦ Ioo (c.val - r / 2) (c.val + r / 2))
    (fun _ ↦ isOpen_Ioo) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by constructor <;> dsimp <;> linarith⟩)
  let T : Finset ℝ := insert a (insert b (insert t₀ (S.image Subtype.val)))
  have ha : a ∈ T := by simp [T]
  have hb : b ∈ T := by simp [T]
  have ht : t₀ ∈ T := by simp [T]
  have hT : ∀ x ∈ T, x ∈ Icc a b := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | rfl | rfl | ⟨c, _, rfl⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact ht₀
    · exact c.property
  have hcard : T.card = (T.card - 1) + 1 := by
    have := Finset.card_pos.mpr (show T.Nonempty from ⟨a, ha⟩)
    omega
  let N := T.card - 1
  let e : Fin (N + 1) ≃o T := T.orderIsoOfFin hcard
  let τ : Fin (N + 1) → ℝ := fun i ↦ (e i).val
  have hmono : StrictMono τ := fun i j hij ↦ e.strictMono hij
  have hmem (i) : τ i ∈ Icc a b := hT _ (e i).property
  have hinv (x) (hx : x ∈ T) : τ (e.symm ⟨x, hx⟩) = x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  refine ⟨N, τ, e.symm ⟨t₀, ht⟩, hmono, ?_, ?_, hinv t₀ ht, hmem, ?_⟩
  · apply le_antisymm _ (hmem 0).1
    simpa only [hinv a ha] using hmono.monotone (Fin.zero_le (e.symm ⟨a, ha⟩))
  · apply le_antisymm (hmem _).2
    simpa only [hinv b hb] using hmono.monotone (Fin.le_last (e.symm ⟨b, hb⟩))
  · intro i
    by_contra hgap
    have hgap' : r ≤ τ i.succ - τ i.castSucc := le_of_not_gt hgap
    have hmid : (τ i.castSucc + τ i.succ) / 2 ∈ Icc a b :=
      ⟨by linarith [(hmem i.castSucc).1, (hmem i.succ).1],
        by linarith [(hmem i.castSucc).2, (hmem i.succ).2]⟩
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hS hmid)
    obtain ⟨hcS, hdist⟩ := mem_iUnion.mp hc
    have hcT : c.val ∈ T := by
      simp only [T, Finset.mem_insert]
      exact Or.inr (Or.inr (Or.inr (Finset.mem_image.mpr ⟨c, hcS, rfl⟩)))
    have hleft : τ i.castSucc < τ (e.symm ⟨c.val, hcT⟩) := by
      rw [hinv]
      have := hdist.2
      linarith
    have hright : τ (e.symm ⟨c.val, hcT⟩) < τ i.succ := by
      rw [hinv]
      have := hdist.1
      linarith
    have hl := hmono.lt_iff_lt.mp hleft
    have hr' := hmono.lt_iff_lt.mp hright
    have : i.castSucc.val < (e.symm ⟨c.val, hcT⟩).val := hl
    have : (e.symm ⟨c.val, hcT⟩).val < i.succ.val := hr'
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega

end Hilbert16
