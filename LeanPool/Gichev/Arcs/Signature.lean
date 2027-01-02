/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Central

/-!
# Signature bounds from positive subspaces
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division

variable {A : Type} [AddCommGroup A] [Module ℝ A]
/-- A real bilinear form on the vector space `V`. -/
abbrev MatrixForm (V : Type) [AddCommGroup V] [Module ℝ V] := LinearMap.BilinForm ℝ V

/-- A `k`-dimensional test space on which the quadratic form associated to `q` is positive
definite. -/
def Positive (q : MatrixForm A) (k : ℕ) :=
  ∃ E : (Fin k → ℝ) →ₗ[ℝ] A, ∀ x, x ≠ 0 → 0 < q (E x) (E x)

/-- Positive and negative subspaces whose dimensions sum to the ambient dimension and differ by
`s`. -/
def HasSignature (q : MatrixForm A) (s : ℤ) :=
  ∃ r t : ℕ, r + t = finrank ℝ A ∧ s = (r : ℤ) - t ∧ Positive q r ∧ Positive (-q) t

theorem positive_basis {ι : Type} [Fintype ι] (q : MatrixForm A) (w : ι → A)
    (ho : q.IsOrthoᵢ w) (hp : ∀ i, 0 < q (w i) (w i)) :
    Positive q (Fintype.card ι) := by
  classical
  let e := LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin ι)
  let H : (ι → ℝ) →ₗ[ℝ] A := ∑ i, (LinearMap.proj i).smulRight (w i)
  have he (x : ι → ℝ) : H x = ∑ i, x i • w i := by
    simp [H, LinearMap.sum_apply]
  refine ⟨H.comp e.toLinearMap, fun z hz => ?_⟩
  let x := e z
  have hn : x ≠ 0 := (map_ne_zero_iff e e.injective).mpr hz
  change 0 < q (H x) (H x)
  rw [he, map_sum q, LinearMap.sum_apply]
  have hi (i : ι) : q (x i • w i) (∑ j, x j • w j) =
      (x i) ^ 2 * q (w i) (w i) := by
    rw [map_sum, sum_eq_single i]
    · simp [sq, mul_assoc]
    · intro j _ hj
      have hh : q (w i) (w j) = 0 := ho (Ne.symm hj)
      simp [hh]
    · simp
  simp_rw [hi]
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (sq_nonneg _) (hp i).le
  obtain ⟨i, hi'⟩ := Function.ne_iff.mp hn
  exact ⟨i, mem_univ _, mul_pos (sq_pos_of_ne_zero hi') (hp i)⟩

variable [FiniteDimensional ℝ A] {q : MatrixForm A}
theorem signature_exists (hs : LinearMap.IsSymm q) (hn : Function.Injective q) :
    ∃ s, HasSignature q s := by
  classical
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  have hh : q.SeparatingLeft := by
    intro x h
    apply hn
    ext1 y
    simpa using h y
  have hd := hw.not_isOrtho_basis_self_of_separatingLeft hh
  let I := Fin (finrank ℝ A)
  let P (i : I) := 0 < q (w i) (w i)
  let J := {i : I // P i}
  let K := {i : I // ¬P i}
  have hj : Positive q (Fintype.card J) := by
    apply positive_basis q (fun i : J => w i.val)
    · intro i j h; exact hw (show i.val ≠ j.val from fun he => h (Subtype.ext he))
    exact fun i => i.property
  have hk : Positive (-q) (Fintype.card K) := by
    apply positive_basis (-q) (fun i : K => w i.val)
    · intro i j h
      have h' : q (w i.val) (w j.val) = 0 :=
        hw (show i.val ≠ j.val from fun he => h (Subtype.ext he))
      change -(q (w i.val) (w j.val)) = 0
      rw [h', neg_zero]
    · intro i
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt i.property) (hd i.val))
  refine ⟨_, _, _, ?_, rfl, hj, hk⟩
  have he := Fintype.card_subtype_compl P
  have hi : Fintype.card J ≤ Fintype.card I := Fintype.card_le_of_injective
    (fun j : J => j.val) Subtype.val_injective
  change Fintype.card J + Fintype.card K = finrank ℝ A
  change Fintype.card K = Fintype.card I - Fintype.card J at he
  rw [he, Nat.add_sub_of_le hi, Fintype.card_fin]

theorem opposite_bounds {r t : ℕ} (u : Positive q r) (v : Positive (-q) t) :
    r + t ≤ finrank ℝ A := by
  obtain ⟨E, hE⟩ := u
  obtain ⟨F, hF⟩ := v
  have hi : Function.Injective (E.coprod F) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x, y⟩ he
    change E x + F y = 0 at he
    have hu : q (E x) (E x) = q (F y) (F y) := by
      rw [eq_neg_of_add_eq_zero_left he]; simp
    by_cases h : x = 0
    · subst x
      rw [map_zero, map_zero] at hu
      by_cases h : y = 0
      · subst y;rfl
      have hv : 0 < -q (F y) (F y) := hF y h
      linarith
    have hp := hE x h
    by_cases h' : y = 0
    · subst y
      rw [map_zero, map_zero] at hu
      linarith
    have hv : 0 < -q (F y) (F y) := hF y h'
    linarith
  simpa only [finrank_prod, finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi

theorem signature_lower {k : ℕ} {s : ℤ} (h : HasSignature q s) (hp : Positive q k) :
    2 * (k : ℤ) - finrank ℝ A ≤ s := by
  obtain ⟨r, t, h₁, h₂, _, ht⟩ := h
  have := opposite_bounds hp ht
  omega

end ForgetDB.Harmonics.Signed.Gichev.ELK
