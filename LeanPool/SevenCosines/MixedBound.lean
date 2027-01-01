/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.HT

/-! # Cardinality bounds for mixed-axis configurations -/

@[expose] public section

namespace Sept.Binary
noncomputable section
open Finset
variable {E ι : Type} [Field E] [CharP E 2]
variable {x : ι → E} {r s l k p q : E}

/-- The set of indices satisfying the characteristic-two equations for the mixed-axis parameters. -/
def Z (x : ι → E) (I : Finset ι) (r s l u : E) :=
    ∀ i ∈ I, Mixed (x i) (r + l ^ 2 + l) (r + s + l) (s ^ 2 + s)
        u (r + 1 + l ^ 2) ((r + l ^ 2 + l) * s ^ 2 + (r + l) * s)

theorem ht_zero (I J : Finset ι) (hx : Function.Injective x) (r s l u : E) (hr : r ≠ 0)
    (h : Z x I r s l u) (h' : Z x J r s (l + 1) u) : I.card + J.card ≤ 5 := by
  obtain ⟨h1, h2⟩ := ht_card I hx _ _ _ _ _ _ h
  obtain ⟨h3, h4⟩ := ht_card J hx _ _ _ _ _ _ h'
  by_cases hc : 3 < I.card
  · have hh := fourTwo I J hx r s l u hr hc h h'
    omega
  by_cases hc' : 3 < J.card
  · have hh := fourTwo J I hx r s (l + 1) u hr hc' h'
      (by rw [show l + 1 + 1 = l by grind only]; exact h)
    omega
  by_contra! h6
  have H := mixed_zero r s l u (three I hx _ _ _ _ (by omega) h)
    (three J hx _ _ _ _ (by omega) h')
  subst u
  have hv := (quad I hx (r + 1 + l ^ 2) (r + s + l + 1) ((r + l ^ 2 + l) * s ^ 2 + (r + l) *
    s) (by omega)
    (fun i hi ↦ by simpa using (h i hi).2)).1
  have hv' := (quad J hx (r + 1 + (l + 1) ^ 2) (r + s + (l + 1) + 1) ((r + (l + 1) ^ 2 + (l +
    1)) * s ^ 2 + (r + (l + 1)) * s)
    (by omega) (fun i hi ↦ by simpa using (h' i hi).2)).1
  grind only

/-- The normalized mixed-axis conditions for all points of one sign group. -/
def MGroup (x : ι → E) (I : Finset ι) (r s k p l q : E) :=
  ∀ i ∈ I, ∃ g, Normalized (x i) k l p q r s g s r 0 ∧ g ^ 2 = (x i) ^ 2 * (g + r)

theorem mixed_bound (I J : Finset ι) (hx : Function.Injective x)
    (hr : r ≠ 0)
    (h : MGroup x I r s k p l q) (h' : MGroup x J r s k p (l + 1) (q + (l ^ 2 + l))) :
    I.card + J.card ≤ 6 ∧ (r = k ^ 2 + k → p = k ^ 2 * r → I.card + J.card ≤ 5) := by
  let y (i) := 1 + x i
  have hy : Function.Injective y := fun _ _ he ↦ hx (add_left_cancel he)
  have he : U k (l + 1) p (q + (l ^ 2 + l)) = U k l p q := by unfold U t; grind only
  have h0 {V : Finset ι} {l q : E} (g : MGroup x V r s k p l q) :
      ∀ i ∈ V, Mixed (y i) (t k l) (r + s + l) (k ^ 2 + k + r + s ^ 2 + s) (U k l p q)
          (a k l) (c r s k l p) := by
    intro i hi
    obtain ⟨g, hg, hg'⟩ := g i hi
    exact ht_norm hg hg'
  have H := h0 h
  have H' := h0 h'
  rw [he] at H'
  constructor
  · obtain ⟨h1, h2⟩ := ht_card I hy _ _ _ _ _ _ H
    obtain ⟨h3, h4⟩ := ht_card J hy _ _ _ _ _ _ H'
    by_contra! h7
    by_cases hc : 3 < I.card
    · obtain ⟨hu, ha, -⟩ := h2 hc
      have hv := (quad J hy (a k (l + 1)) (r + s + (l + 1) + 1) (c r s k (l + 1) p) (by omega)
        (fun i hi ↦ by simpa [hu] using (H' i hi).2)).1
      unfold a at ha hv; grind only
    · obtain ⟨hu, ha, -⟩ := h4 (by omega)
      have hv := (quad I hy (a k l) (r + s + l + 1) (c r s k l p) (by omega)
        (fun i hi ↦ by simpa [hu] using (H i hi).2)).1
      unfold a at ha hv; grind only
  · intro hK hp
    have hh (j : E) : t k j = r + j ^ 2 + j := by unfold t; rw [hK]
    have hh' (j : E) : c r s k j p = (r + j ^ 2 + j) * s ^ 2 + (r + j) * s := by
      unfold c
      rw [hp, hK]
      clear * -
      grind only
    have ha (j : E) : a k j = r + 1 + j ^ 2 := by unfold a; rw [hK, add_comm 1]
    have hC : k ^ 2 + k + r + s ^ 2 + s = s ^ 2 + s := by rw [hK]; grind only
    simp only [hh, ha, hh', hC] at H H'
    exact ht_zero I J hy r s l (U k l p q) hr H H'

end
end Sept.Binary
