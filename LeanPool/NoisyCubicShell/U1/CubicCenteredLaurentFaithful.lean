/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeRestrictedBoundary

/-! # Cubic Centered Laurent Faithful -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A finite Laurent polynomial is supported in the centered signed cubic box. -/
def cubicLaurentShort (R : ℕ) (a : CubicLaurent) : Prop :=
  ∀ x ∈ a.coeff.support, cubicShort R x

theorem cubicLaurentShort_of_box (R : ℕ) (a : CubicLaurent)
    (h : cubicSupportBox a (-cubicBoxDiag R) (cubicBoxDiag R)) : cubicLaurentShort R a :=
  by
  intro x hx i
  simpa only [cubicAxis_neg, cubicBoxDiag_axis] using h x hx i

theorem cubicLaurentShort_to_box (R : ℕ) (a : CubicLaurent) (h : cubicLaurentShort R a) :
    cubicSupportBox a (-cubicBoxDiag R) (cubicBoxDiag R) :=
  by
  intro x hx i
  simpa only [cubicAxis_neg, cubicBoxDiag_axis] using h x hx i

theorem cubicLaurentShort_add (R : ℕ) {a b : CubicLaurent} (ha : cubicLaurentShort R a)
    (hb : cubicLaurentShort R b) : cubicLaurentShort R (a + b) :=
  by
  intro x hx
  have h := Finsupp.mem_support_iff.mp hx
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
  by_cases hx₁ : a.coeff x = 0
  · exact hb x (Finsupp.mem_support_iff.mpr (by rwa [hx₁, zero_add] at h))
  · exact ha x (Finsupp.mem_support_iff.mpr hx₁)

theorem cubicLaurentShort_shift {R S : ℕ} {d : Site} {a : CubicLaurent} (hd : cubicShort R d)
    (ha : cubicLaurentShort S a) : cubicLaurentShort (R + S) (cubicShift d * a) :=
  by
  intro x hx
  rw [cubicShift_support_exact] at hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact cubicShort_add hd (ha y hy)

theorem cubicLaurentShort_mono {R S : ℕ} {a : CubicLaurent} (hm : R ≤ S)
    (ha : cubicLaurentShort R a) : cubicLaurentShort S a := fun x hx =>
  cubicShort_mono hm (ha x hx)

theorem cubicLaurentShort_mul_F {R : ℕ} {a : CubicLaurent} (ha : cubicLaurentShort R a) :
    cubicLaurentShort (R + 1) (cubicLaurentF * a) :=
  by
  rw [cubicLaurent_symbols.1, add_mul, add_mul, one_mul]
  refine
    cubicLaurentShort_add _
      (cubicLaurentShort_add _ (cubicLaurentShort_mono (by omega) ha) ?_) ?_
  · rw [add_comm R 1]
    exact
      cubicLaurentShort_shift
        (show cubicShort 1 ((1 : ℤ), 0, 0) by intro i; cases i <;> norm_num [axisCoordinate])
        ha
  · rw [add_comm R 1]
    exact
      cubicLaurentShort_shift
        (show cubicShort 1 ((0 : ℤ), 1, 0) by intro i; cases i <;> norm_num [axisCoordinate])
        ha

theorem cubicLaurentShort_mul_G {R : ℕ} {a : CubicLaurent} (ha : cubicLaurentShort R a) :
    cubicLaurentShort (R + 1) (cubicLaurentG * a) :=
  by
  rw [cubicLaurent_symbols.2, add_mul, add_mul, one_mul]
  refine
    cubicLaurentShort_add _
      (cubicLaurentShort_add _ (cubicLaurentShort_mono (by omega) ha) ?_) ?_
  · rw [add_comm R 1]
    exact
      cubicLaurentShort_shift
        (show cubicShort 1 ((1 : ℤ), 1, 0) by intro i; cases i <;> norm_num [axisCoordinate])
        ha
  · rw [add_comm R 1]
    exact
      cubicLaurentShort_shift
        (show cubicShort 1 ((0 : ℤ), 0, 1) by intro i; cases i <;> norm_num [axisCoordinate])
        ha

/-- Inside a sufficiently small centered box, the torus projection reads back
each Laurent coefficient verbatim; cancellation across periodic copies is impossible. -/
theorem cubicLaurentProject_coeff_cubicShort (N R : ℕ) (hN : 2 * R < N) (a : CubicLaurent)
    (ha : cubicLaurentShort R a) (x : Site) (hx : cubicShort R x) :
    (cubicLaurentProject N a).coeff (torusProject N x) = a.coeff x :=
  by
  change Finsupp.mapDomain (torusProject N) a.coeff (torusProject N x) = _
  rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_eq_single x, Finsupp.single_eq_same]
  · intro y hy hne
    apply Finsupp.single_eq_of_ne'
    exact fun he => hne (torusShort_injective N R R (by omega) y x (ha y hy) hx he)
  · intro h
    rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp h]

theorem cubicLaurentProject_eq_zero_cubicShort (N R : ℕ) (hN : 2 * R < N) (a : CubicLaurent)
    (ha : cubicLaurentShort R a) (hz : cubicLaurentProject N a = 0) : a = 0 :=
  by
  apply AddMonoidAlgebra.coeff_injective
  ext x
  by_cases h : x ∈ a.coeff.support
  · rw [← cubicLaurentProject_coeff_cubicShort N R hN a ha x (ha x h), hz]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · exact Finsupp.notMem_support_iff.mp h

/-- Finite signed lattice sites in the centered cubic box. -/
def cubicSignedSites (R : ℕ) : Finset Site :=
  (univ : Finset (Fin (2 * R + 1) × Fin (2 * R + 1) × Fin (2 * R + 1))).image
    (cubicCenteredVector R)

theorem mem_cubicSignedSites (R : ℕ) (x : Site) : x ∈ cubicSignedSites R ↔ cubicShort R x :=
  by
  constructor
  · intro hx
    obtain ⟨⟨a, b, c⟩, _, rfl⟩ := mem_image.mp hx
    intro i
    cases i
    · change -(R : ℤ) ≤ (a : ℤ) - R ∧ (a : ℤ) - R ≤ R
      have h := a.isLt
      omega
    · change -(R : ℤ) ≤ (b : ℤ) - R ∧ (b : ℤ) - R ≤ R
      have h := b.isLt
      omega
    · change -(R : ℤ) ≤ (c : ℤ) - R ∧ (c : ℤ) - R ≤ R
      have h := c.isLt
      omega
  · intro hx
    obtain ⟨i, hi⟩ := cubicCenteredVector_covers R x hx
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩

theorem cubicBitmap_cubicShort (R : ℕ) (S : Finset Site) (hS : S ⊆ cubicSignedSites R) :
    cubicLaurentShort R (cubicBitmap S) :=
  by
  intro x hx
  have h := Finsupp.mem_support_iff.mp hx
  rw [cubicBitmap_coeff] at h
  have hm : x ∈ S := by by_contra hn; exact h (ite_eq_right hn)
  exact (mem_cubicSignedSites R x).mp (hS hm)

/-- A periodic spin is seated in the projected reflected radius-R box. -/
def torusSpinShort (N R : ℕ) (w : TorusSpin N) : Prop :=
  ∀ p, w p ≠ 0 → ∃ x ∈ cubicSignedSites R, torusProject N x = -p

/-- A seated periodic spin is the genuine projection of a finite signed spin word. -/
theorem torusSpinShort_laurent (N R : ℕ) (hN : 2 * R < N) (w : TorusSpin N)
    (hw : torusSpinShort N R w) : ∃ a, cubicLaurentShort R a ∧ cubicLaurentPhysical N a = w :=
  by
  let S := (cubicSignedSites R).filter (fun x => w (-torusProject N x) ≠ 0)
  let a := cubicBitmap S
  have ha : cubicLaurentShort R a := cubicBitmap_cubicShort R S (filter_subset _ _)
  refine ⟨a, ha, ?_⟩
  funext p
  by_cases hp : ∃ x ∈ cubicSignedSites R, torusProject N x = -p
  · obtain ⟨x, hx, he⟩ := hp
    have h : -torusProject N x = p := by rw [he, neg_neg]
    unfold cubicLaurentPhysical
    rw [← he,
      cubicLaurentProject_coeff_cubicShort N R hN a ha x ((mem_cubicSignedSites R x).mp hx)]
    rw [cubicBitmap_coeff]
    have hmem : x ∈ S ↔ w p ≠ 0 := by simp [S, hx, h]
    rcases (show ∀ c : F₂, c = 0 ∨ c = 1 by decide) (w p) with h₀ | h₁
    · exact (ite_eq_right (fun h => (hmem.mp h) h₀)).trans h₀.symm
    · exact (ite_eq_left (hmem.mpr (h₁ ▸ one_ne_zero))).trans h₁.symm
  · have hz : w p = 0 := Classical.not_not.mp (fun hh => hp (hw p hh))
    rw [hz]
    change Finsupp.mapDomain (torusProject N) a.coeff (-p) = 0
    apply Finsupp.mapDomain_of_notMem_image_support
    rintro ⟨x, hx, he⟩
    exact hp ⟨x, (mem_cubicSignedSites R x).mpr (ha x hx), he⟩

/-- No nonzero periodic ground spin is supported in a strictly nonwrapping
cubic box. The proof lifts to finite Laurent space and cancels the original F. -/
theorem torusSpinShort_ground_zero (N R : ℕ) (hN : 2 * (R + 1) < N) (w : TorusSpin N)
    (hw : torusSpinShort N R w) (hg : torusSyndrome N w = 0) : w = 0 :=
  by
  obtain ⟨a, ha, rfl⟩ := torusSpinShort_laurent N R (by omega) w hw
  rw [cubicLaurentPhysical_syndrome] at hg
  have hF : cubicLaurentPhysical N (cubicLaurentF * a) = 0 := congrArg Prod.fst hg
  have hP : cubicLaurentProject N (cubicLaurentF * a) = 0 :=
    by
    apply AddMonoidAlgebra.coeff_injective
    ext x
    have hh := congrFun hF (-x)
    simpa only [cubicLaurentPhysical, neg_neg, Pi.zero_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] using hh
  have hz :=
    cubicLaurentProject_eq_zero_cubicShort N (R + 1) hN (cubicLaurentF * a)
      (cubicLaurentShort_mul_F ha) hP
  have ha₀ : a = 0 := cubicLaurentF_mul_inj (hz.trans (mul_zero _).symm)
  ext p
  simp [ha₀, cubicLaurentPhysical]

end
end U1.Chi
