/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.GlobalContacts

/-! # No extra or missing physical moves in the pixel-for-pixel sparse clock -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array

private theorem first_entry (N j : ℕ) (h : j < N) : triple N j ⟨j, h⟩ = 2 := by
  simp [triple, trip, delta]
private theorem earlier_entry (N j k : ℕ) (h : j < N) (before : j < k) :
    triple N k ⟨j, h⟩ = 0 := by simp [triple, trip, delta]; split_ifs <;> omega
private theorem triple_separates {N j k : ℕ} (hj : j < N) (hk : k < N)
    (e : triple N j = triple N k) : j = k :=
  by
  rcases lt_trichotomy j k with lt | eq | gt
  · have z := congrFun e ⟨j, hj⟩; rw [first_entry, earlier_entry N _ _ hj lt] at z; omega
  · exact eq
  · have z := congrFun e ⟨k, hk⟩; rw [first_entry, earlier_entry N _ _ hk gt] at z; omega
private theorem unit_separates {N j k : ℕ} (hj : j < N) (e : unit N j = unit N k) : j = k :=
  by have z := congrFun e ⟨j, hj⟩; simp only [unit, delta] at z; split_ifs at z <;> omega
private theorem not_unit {N j k : ℕ} (hj : j < N) : triple N j ≠ unit N k := by
  intro e
  have z := congrFun e ⟨j, hj⟩; rw [first_entry] at z; simp only [unit, delta] at z;
  split_ifs at z <;> omega

/-- The physical move alphabet listed in the usual paper order: each start of a legal
triple and each actual contacted site, with no added or missing increments. -/
abbrev PhysicalLabels (d m : ℕ) :=
  Fin d ⊕ Contact (design d m)
/-- Actual raw triple or physical unit column for an original physical generator. -/
def physicalCol (d m : ℕ) : PhysicalLabels d m → Fin (lengthSum (design d m)) → ℤ :=
  Sum.elim (fun i => triple _ i.val) (fun c => unit _ (site _ c))

/-- The patch ordering merely permutes the physical proposal alphabet of exactly d
distinct nearest triples and the selected contacts. Every raw entry of every column agrees.
No duplicate label can change the physical attempt law. -/
theorem bank_exact {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) :
    ∃ e : PhysicalLabels d m ≃ Bank d m, ∀ i, bankCol d m (e i) = physicalCol d m i := by
  classical
  have len : lengthSum (design d m) = d + 2 := (design_size hm hd).2.2.2.1
  have get (i : PhysicalLabels d m) : ∃ j : Bank d m, bankCol d m j = physicalCol d m i := by
    cases i with
    | inl i => exact all_triples _ i.val (by rw [len]; omega)
    | inr c => obtain ⟨j, h⟩ := all_contacts (design d m) c; exact ⟨.inl j, h⟩
  choose φ h using get
  have inj : Function.Injective (physicalCol d m) :=
    by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact
          congrArg Sum.inl
            (Fin.ext (triple_separates (by rw [len]; omega) (by rw [len]; omega) e))
      | inr c => exact (not_unit (by rw [len]; omega) e).elim
    | inr c =>
      cases j with
      | inl i => exact (not_unit (by rw [len]; omega) e.symm).elim
      | inr b => exact congrArg Sum.inr (site_injective _ (unit_separates (site_bound _ c) e))
  have inj' : Function.Injective φ := by intro i j hj; apply inj; rw [← h i, ← h j, hj]
  have cb : Fintype.card (PhysicalLabels d m) = Fintype.card (Bank d m) :=
    by
    change Fintype.card (Fin d ⊕ Contact (design d m)) = _
    rw [Fintype.card_sum, Fintype.card_fin, contact_card, (bank_card hm hd).1]
  exact ⟨Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj', cb⟩), h⟩
end C200.Physical.Patch.Array
