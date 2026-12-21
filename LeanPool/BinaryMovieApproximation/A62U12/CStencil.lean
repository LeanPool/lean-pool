/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.APhase

/-! The leftmost and rightmost surviving bits in each stencil column have
distinct A *sites*, not just distinct (site,column) identities. -/

@[expose] public section
namespace A62U12
/-- Left site of row `r` at stencil offset `j`. -/
def leftSite {k : ℕ} (r : ℤ) (j : Fin k) : ℤ := r - j.val
/-- Right site of row `r` at stencil offset `j`, counted from the site after `r`. -/
def rightSite {k : ℕ} (r : ℤ) (j : Fin k) : ℤ := r + j.val + 1

/-- Rows of `R` whose left or right stencil site at offset `j` equals `a`. -/
def hitRows {k : ℕ} (R : Finset ℤ) (j : Fin k) (a : ℤ) : Finset ℤ :=
  R.filter fun r => leftSite r j = a ∨ rightSite r j = a

theorem reflected_stencil {k : ℕ} (r a : ℤ) (j : Fin k) :
    a = leftSite r j ∨ a = rightSite r j ↔
      1-a = leftSite (-r) j ∨ 1-a = rightSite (-r) j := by
  unfold leftSite rightSite; omega

theorem left_survives {k : ℕ} (R : Finset ℤ) (hR : R.Nonempty) (j : Fin k) :
    hitRows R j (leftSite (R.min' hR) j) = {R.min' hR} := by
  apply Finset.ext
  intro i
  unfold hitRows
  rw [Finset.mem_filter, Finset.mem_singleton]
  unfold leftSite rightSite
  constructor
  · rintro ⟨hi,ha⟩; have := R.min'_le i hi; omega
  · rintro rfl; exact ⟨R.min'_mem hR, Or.inl rfl⟩

theorem right_survives {k : ℕ} (R : Finset ℤ) (hR : R.Nonempty) (j : Fin k) :
    hitRows R j (rightSite (R.max' hR) j) = {R.max' hR} := by
  apply Finset.ext
  intro i
  unfold hitRows
  rw [Finset.mem_filter, Finset.mem_singleton]
  unfold leftSite rightSite
  constructor
  · rintro ⟨hi,ha⟩; have := R.le_max' i hi; omega
  · rintro rfl; exact ⟨R.max'_mem hR, Or.inr rfl⟩

theorem exposed_site_count {k : ℕ} (lo hi : ℤ) (ho : lo ≤ hi) :
    ((Finset.univ.image (leftSite (k:=k) lo)) ∪
    (Finset.univ.image (rightSite (k:=k) hi))).card = 2*k := by
  have hL : Function.Injective (leftSite (k:=k) lo) := by
    intro a b h; apply Fin.ext; unfold leftSite at h; omega
  have hR : Function.Injective (rightSite (k:=k) hi) := by
    intro a b h; apply Fin.ext; unfold rightSite at h; omega
  have hd : Disjoint (Finset.univ.image (leftSite (k:=k) lo))
      (Finset.univ.image (rightSite (k:=k) hi)) := by
    apply Finset.disjoint_left.mpr; intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hy
    unfold leftSite rightSite at h; omega
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hL,
    Finset.card_image_of_injective _ hR]; simp; omega

theorem unrevealed_singleton {k : ℕ} (R A : Finset ℤ) (hR : R.Nonempty)
    (hA : A.card < 2 * k) : ∃ a ∉ A, ∃ j : Fin k, (hitRows R j a).card = 1 := by
  let lo := R.min' hR
  let hi := R.max' hR
  let E := Finset.univ.image (leftSite (k:=k) lo) ∪ Finset.univ.image (rightSite (k:=k) hi)
  have hc : E.card = 2*k := exposed_site_count _ _ (R.min'_le _ (R.max'_mem hR))
  have hn : ¬E ⊆ A := fun h => by have := Finset.card_le_card h; omega
  obtain ⟨a,ha,hna⟩ := Finset.not_subset.mp hn
  refine ⟨a,hna,?_⟩
  rcases Finset.mem_union.mp ha with h|h
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨j,by rw [show lo = R.min' hR from rfl,left_survives]; simp⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨j,by rw [show hi = R.max' hR from rfl,right_survives]; simp⟩
end A62U12
