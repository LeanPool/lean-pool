/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapCyclic

/-! Commutator series in the ambient group. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {E H J K N : Subgroup G} {g : G}

/-- The product formula used here only needs invariance of the second input. -/
theorem comm_from_closure {S : Set G} (norm : closure S ≤ Subgroup.normalizer H)
    (test : ∀ s ∈ S, ∀ h ∈ H, ⁅s, h⁆ ∈ J) : ⁅closure S, H⁆ ≤ J := by
  apply commutator_le.mpr
  intro x hx
  refine closure_induction (p := fun g _ => ∀ h ∈ H, ⁅g, h⁆ ∈ J) test ?_ ?_ ?_ hx
  · simp
  · intro a b _ hb ha' hb' y hy
    have e : ⁅a * b, y⁆ = ⁅a, b * y * b⁻¹⁆*⁅b, y⁆ := by simp only [commutatorElement_def]; group
    rw [e]
    exact J.mul_mem (ha' _ (conjugate_mem (norm hb) hy)) (hb' _ hy)
  intro a ha h y hy
  have t := h _ (conjugate_mem ((Subgroup.normalizer (H : Set G)).inv_mem (norm ha)) hy)
  rw [show ⁅a⁻¹, y⁆ = ⁅a, a⁻¹ * y * (a⁻¹)⁻¹⁆⁻¹ by simp only [commutatorElement_def]; group]
  exact J.inv_mem t

theorem comm_extended (norm : extendBy N g ≤ Subgroup.normalizer H)
    (base : ⁅N, H⁆ ≤ J) (test : ∀ x ∈ H, ⁅g, x⁆ ∈ J) :
    ⁅extendBy N g, H⁆ ≤ J := by
  have eq : extendBy N g = closure (insert g (N : Set G)) := by
    apply le_antisymm (extend_le (fun _ hx => subset_closure (Set.mem_insert_of_mem _ hx))
      (subset_closure (Set.mem_insert _ _)))
    rw [closure_le]
    exact Set.insert_subset (extension_mem _ _) (base_le _ _)
  rw [eq] at norm ⊢
  apply comm_from_closure norm
  intro x hx
  rcases hx with rfl|e
  · exact test
  exact commutator_le.mp base _ e

theorem comm_closed (norm : E ≤ Subgroup.normalizer H) : ⁅E, H⁆ ≤ H :=
  commutator_le.mpr fun _ hg _ hh => by
    rw [commutatorElement_def]
    exact H.mul_mem (conjugate_mem (norm hg) hh) (H.inv_mem hh)

theorem normalizes_bracket (a : E ≤ Subgroup.normalizer H) (b : E ≤ Subgroup.normalizer K) :
    E ≤ Subgroup.normalizer (⁅H, K⁆ : Subgroup G) := by
  have step {s : G} (hs : s ∈ E) {x : G} (hx : x ∈ ⁅H, K⁆) : s * x * s⁻¹ ∈ ⁅H, K⁆ := by
    have le : ⁅H, K⁆ ≤ (⁅H, K⁆).comap (MulAut.conj s).toMonoidHom := by
      apply commutator_le.mpr
      intro y hy z hz
      change s*⁅y, z⁆*s⁻¹ ∈ ⁅H, K⁆
      rw [conjugate_commutatorElement]
      exact commutator_mem_commutator (conjugate_mem (a hs) hy) (conjugate_mem (b hs) hz)
    exact le hx
  intro s hs
  apply mem_normalizer_iff.mpr
  intro x
  exact ⟨step hs, fun e => by simpa [mul_assoc] using step (E.inv_mem hs) e⟩

theorem extend_normalizes (norm : g ∈ Subgroup.normalizer N) : extendBy N g ≤ Subgroup.normalizer
    N :=
  extend_le N.le_normalizer norm

theorem extend_derived (norm : g ∈ Subgroup.normalizer N) :
    ⁅extendBy N g, extendBy N g⁆ ≤ N := by
  apply comm_extended (extendBy N g).le_normalizer
  · rw [commutator_comm]
    exact comm_closed (extend_normalizes norm)
  intro x hx
  obtain ⟨z, y, hy, rfl⟩ := extend_form norm hx
  have old := commutator_le.mp (comm_closed (extend_normalizes norm)) _ (extension_mem _ _) _ hy
  have e : ⁅g, g ^ z * y⁆ = g ^ z*⁅g, y⁆*(g ^ z)⁻¹ := by simp only [commutatorElement_def]; group
  rw [e]
  exact conjugate_mem ((Subgroup.normalizer (N : Set G)).zpow_mem norm z) old

/-- The relative lower central series obtained by successively commuting with `E`. -/
def down (E H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅down E H n, E⁆

theorem down_add (E H : Subgroup G) (m n : ℕ) :
    down E H (m + n) = down E (down E H m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, down, ih]; rfl

theorem down_first (E H : Subgroup G) (n : ℕ) :
    down E H (n + 1) = down E ⁅H, E⁆ n := by rw [Nat.add_comm, down_add]; rfl

theorem down_mono (e : E ≤ J) (h : H ≤ K) (n : ℕ) :
    down E H n ≤ down J K n := by
  induction n with
  | zero => exact h
  | succ n ih => exact commutator_mono ih e

theorem normalizes_down (norm : E ≤ Subgroup.normalizer N) (n : ℕ) : E ≤ Subgroup.normalizer (down
    E N n) := by
  induction n with
  | zero => exact norm
  | succ n ih => exact normalizes_bracket ih E.le_normalizer

theorem down_le (norm : E ≤ Subgroup.normalizer N) (n : ℕ) : down E N n ≤ N := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [down, commutator_comm]
    exact (comm_closed (normalizes_down norm n)).trans ih

theorem down_map {G' : Type} [Group G'] (E H : Subgroup G) (f : G →* G') (n : ℕ) :
    (down E H n).map f = down (E.map f) (H.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [down, map_commutator, ih]; rfl

theorem down_top (G : Type) [Group G] (n : ℕ) :
    down (⊤ : Subgroup G) ⊤ n = (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [down, ih]; rfl

theorem nil_iff (H : Subgroup G) : Group.IsNilpotent H ↔ ∃ n, down H H n = ⊥ := by
  have eq (n : ℕ) : down H H n = ((⊤ : Subgroup H).lowerCentralSeries n).map H.subtype := by
    rw [← down_top, down_map, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  simp only [eq, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype, le_bot_iff]

end BGT.Gap
