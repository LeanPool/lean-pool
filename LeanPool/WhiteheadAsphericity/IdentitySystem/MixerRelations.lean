/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.MixerEntries
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Shift

/-!
# Transporting entries along a row

The two disks for a row run in opposite directions. A positive successor
and a negative predecessor therefore single out the same matrix entry.
The two corners occurring at that entry are mutual inverses.
-/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

omit [Group G] in
private theorem prev_next (r : Row G m) (p : r.Pos) : r.prev (r.next p) = p := by
  induction p using Fin.lastCases <;> simp [Row.next, Row.prev]

omit [Group G] in
private theorem next_prev (r : Row G m) (p : r.Pos) : r.next (r.prev p) = p := by
  induction p using Fin.cases <;> simp [Row.next, Row.prev]

variable (C : ClosedDiagram rows D V) [Fintype V] [Fintype D]
  (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
  (X : unitary (Fixed.Inputs C.Copies))

private theorem mixer_transport (x y : D) :
    C.dartMixer hw X (C.ribbon.σ x) y = C.dartMixer hw X x (C.ribbon.σ y) ∧
    (C.dartMixer hw X (C.ribbon.σ x) y ≠ 0 → C.ribbon.coeff x = (C.ribbon.coeff y)⁻¹) := by
  obtain ⟨a, rfl⟩ := (C.addressEquiv hw).surjective x
  obtain ⟨b, rfl⟩ := (C.addressEquiv hw).surjective y
  rcases a with ⟨i, k, p⟩ | ⟨i, k, p⟩ <;> rcases b with ⟨j, l, q⟩ | ⟨j, l, q⟩
  · rw [(C.address_pos hw i k p).2.2.2, (C.address_pos hw j l q).2.2.2]
    simp [C.mixer_pp]
  · rw [(C.address_pos hw i k p).2.2.2, (C.address_neg hw j l q).2.2.2]
    by_cases h : i = j
    · subst j
      rw [C.mixer_pn, C.mixer_pn, (C.address_pos hw i k p).2.2.1,
        (C.address_neg hw i l q).2.2.1, inv_inv]
      have he : (rows i).next p = q ↔ p = (rows i).prev q := by
        constructor
        · intro e; rw [← e, prev_next]
        · intro e; rw [e, next_prev]
      simp only [he]
      refine ⟨trivial, ?_⟩
      intro hne
      by_cases hp : p = (rows i).prev q
      · rw [hp]
      · exact (hne (ite_eq_right hp)).elim
    · rw [C.mixer_pn_ne hw X _ _ h, C.mixer_pn_ne hw X _ _ h]
      exact ⟨rfl, fun hn => (hn rfl).elim⟩
  · rw [(C.address_neg hw i k p).2.2.2, (C.address_pos hw j l q).2.2.2]
    by_cases h : i = j
    · subst j
      rw [C.mixer_np, C.mixer_np, (C.address_neg hw i k p).2.2.1,
        (C.address_pos hw i l q).2.2.1]
      have he : p = (rows i).next q ↔ (rows i).prev p = q := by
        constructor
        · intro e; rw [e, prev_next]
        · intro e; rw [← e, next_prev]
      simp only [he]
      refine ⟨trivial, ?_⟩
      intro hne
      by_cases hp : (rows i).prev p = q
      · rw [hp]
      · exact (hne (ite_eq_right hp)).elim
    · rw [C.mixer_np_ne hw X _ _ h, C.mixer_np_ne hw X _ _ h]
      exact ⟨rfl, fun hn => (hn rfl).elim⟩
  · rw [(C.address_neg hw i k p).2.2.2, (C.address_neg hw j l q).2.2.2]
    simp [C.mixer_nn]

theorem mixer_shift (x y : D) :
    C.dartMixer hw X (C.ribbon.σ x) y = C.dartMixer hw X x (C.ribbon.σ y) :=
  (C.mixer_transport hw X x y).1

theorem mixer_corner (x y : D) :
    C.dartMixer hw X (C.ribbon.σ x) y ≠ 0 → C.ribbon.coeff x = (C.ribbon.coeff y)⁻¹ :=
  (C.mixer_transport hw X x y).2

theorem mixer_diag (x : D) : C.dartMixer hw X x (C.ribbon.σ x) = 0 := by
  obtain ⟨a, rfl⟩ := (C.addressEquiv hw).surjective x
  rcases a with ⟨i, k, p⟩ | ⟨i, k, p⟩
  · rw [(C.address_pos hw i k p).2.2.2, C.mixer_pp]
  · rw [(C.address_neg hw i k p).2.2.2, C.mixer_nn]

/-- The factorization also works directly over the complex group algebra. -/
theorem shift_mixer [DecidableEq D] {A : Type*} [Semiring A] [Algebra ℂ A] (ρ : G →* A) :
    let S := shift C.ribbon.σ (fun x => ρ (C.ribbon.coeff x)⁻¹)
    let M := (algebraMap ℂ A).mapMatrix (C.dartMixer hw X)
    (S * M) ^ 2 = 1 ∧ Matrix.trace (S * M) = 0 :=
  scalar_shift_identities C.ribbon.σ ρ C.ribbon.coeff (C.dartMixer hw X)
    (C.mixer_shift hw X) (C.mixer_corner hw X)
    (C.dartMixer_sq hw X) (C.mixer_diag hw X)

end IdentitySystem.Diagrams.ClosedDiagram
