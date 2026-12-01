/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryAssembly
public import LeanPool.BurnsideX.Proof.Rank.InverseSeamCuts
public import LeanPool.BurnsideX.Proof.Rank.ProtectedSeamFolds

/-! # Actual inverse-product cuts and protected residuals

These Higher ingredients locate literal folds. They never assume the desired
new side free: an ordinary residual is put inside an actual free seam, while
a protected residual is given as exactly one letter beside the old side.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
  (hnormal : RankNormalizationHypotheses m n (r + 1))

include hr hprev hnormal in
/-- Higher, inverse-product comparison and literal left folding, with the
equality/crossing safeguard and the skip for already aligned boundaries.
The remaining one-letter freeness is intentionally not part of this result. -/
theorem exists_rank_left_fold_comparison
    (hprepare : ∀ A ∈ canonicalWords (m := m) n (r + 1),
      ∀ B ∈ canonicalWords n (r + 1),
        let (p₀, q₀, X, _, _, _) := triangles r A B
        ∃ p q M₁ M₂ M₃ : FreeGroup (Fin m),
          RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃ ∧
          p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (p = p₀ → q = q₀ →
            rankCanonicalForm n (r + 1) (A * B) = rankCanonicalForm n r (A * B)))
    (A B p₀ q₀ X e₁ e₂ e₃ p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hselected : triangles r A B = (p₀, q₀, X, e₁, e₂, e₃))
    (hseam : RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃)
    (hp : p.toWord <+: p₀.toWord)
    (hpne : p ≠ p₀) :
    ∃ P d N : FreeGroup (Fin m),
      A.toWord = P.toWord ++ d.toWord ++ X.toWord ∧
      FreeGroup.IsReduced (P.toWord ++ d.toWord ++ M₂.toWord ++ q.toWord) ∧
      (rankCanonicalForm n (r + 1) (A * B)).toWord =
        P.toWord ++ N.toWord ++ q.toWord ∧
      N.toWord <:+: M₃.toWord ∧ P.toWord <+: p₀.toWord ∧ (P = p₀ → p = p₀) ∧
      (d.toWord <:+: M₃.toWord ∨
        (∃ I J Y F₁ F₂ F₃ : FreeGroup (Fin m),
          RankProductSeamHypotheses m n (r + 1) (rankCanonicalForm n (r + 1) (A * B))
            B⁻¹ I J Y F₁ F₂ F₃ ∧ d.toWord <:+: F₃.toWord) ∨
        ∃ x : Fin m × Bool, d.toWord = x :: e₁.toWord) := by
  classical
  let C := rankCanonicalForm n (r + 1) (A * B)
  have hCcan : C ∈ canonicalWords n (r + 1) := by
    rw [hnormal.image]
    exact ⟨A * B, rfl⟩
  have hBinv : B⁻¹ ∈ canonicalWords n (r + 1) := by
    rw [hnormal.image]
    refine ⟨B⁻¹, ?_⟩
    rw [hnormal.inv, hnormal.fixed B hB]
  have hprepareInv := hprepare C hCcan B⁻¹ hBinv
  rcases hInvSelected : triangles r C B⁻¹ with ⟨p₁, q₁, Y, g₁, g₂, g₃⟩
  rw [hInvSelected] at hprepareInv
  obtain ⟨I, J, F₁, F₂, F₃, hinverse, _, _, _⟩ := hprepareInv
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i))
  have hCq : f C = f (A * B) := hnormal.preserves_coset (A * B)
  have hreturn : rankCanonicalForm n (r + 1) (C * B⁻¹) = A := by
    have h := (hnormal.classify (C * B⁻¹) A).mpr (by
      change f (C * B⁻¹) = f A
      rw [map_mul, hCq, map_mul, map_inv, mul_assoc, mul_inv_cancel, mul_one])
    exact h.trans (hnormal.fixed A hA)
  have hfull := exists_left_fold_in_inverse_seam A B p q X M₁ M₂ M₃
    C I J Y F₁ F₂ F₃ hseam rfl hinverse hreturn
  have hAold : A ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hA
  have hBold : B ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hB
  have hold := (hprev r le_rfl).triangle A hAold B hBold
  rw [hselected] at hold
  have hleft := ((triangleRealizes_iff n r A B p₀ q₀ X e₁ e₂ e₃).mp hold.1).2.1
  obtain ⟨P, d, N, hraw, hred, hout, hN, hP, hreflect, hlocation⟩ :=
    exists_protected_left_seam_fold A B p q X M₁ M₂ M₃ p₀ e₁ F₃
      hseam hleft hp hpne hfull
  refine ⟨P, d, N, hraw, hred, hout, hN, hP, hreflect, ?_⟩
  rcases hlocation with hsub | hprotected
  · exact Or.inr (Or.inl ⟨I, J, Y, F₁, F₂, F₃, hinverse, hsub⟩)
  · exact Or.inr (Or.inr hprotected)

include hr hprev hnormal in
/-- Higher, the right inverse-product cut. Its ordinary residual comes from
the actual product A inverse times can(A*B), and its protected residual is
one final letter after the SAME old selected side. -/
theorem exists_rank_right_fold_comparison
    (hprepare : ∀ A ∈ canonicalWords (m := m) n (r + 1),
      ∀ B ∈ canonicalWords n (r + 1),
        let (p₀, q₀, X, _, _, _) := triangles r A B
        ∃ p q M₁ M₂ M₃ : FreeGroup (Fin m),
          RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃ ∧
          p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (p = p₀ → q = q₀ →
            rankCanonicalForm n (r + 1) (A * B) = rankCanonicalForm n r (A * B)))
    (A B p₀ q₀ X e₁ e₂ e₃ p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hselected : triangles r A B = (p₀, q₀, X, e₁, e₂, e₃))
    (hseam : RankProductSeamHypotheses m n (r + 1) A B p q X M₁ M₂ M₃)
    (hq : q.toWord <:+ q₀.toWord)
    (hqne : q ≠ q₀) :
    ∃ Q d N : FreeGroup (Fin m),
      B.toWord = X⁻¹.toWord ++ d.toWord ++ Q.toWord ∧
      FreeGroup.IsReduced (p.toWord ++ M₁.toWord ++ d.toWord ++ Q.toWord) ∧
      (rankCanonicalForm n (r + 1) (A * B)).toWord =
        p.toWord ++ N.toWord ++ Q.toWord ∧
      N.toWord <:+: M₃.toWord ∧ Q.toWord <:+ q₀.toWord ∧ (Q = q₀ → q = q₀) ∧
      (d.toWord <:+: M₃.toWord ∨
        (∃ I J Y F₁ F₂ F₃ : FreeGroup (Fin m),
          RankProductSeamHypotheses m n (r + 1) A⁻¹
            (rankCanonicalForm n (r + 1) (A * B)) I J Y F₁ F₂ F₃ ∧
              d.toWord <:+: F₃.toWord) ∨
        ∃ x : Fin m × Bool, d.toWord = e₂.toWord ++ [x]) := by
  classical
  let C := rankCanonicalForm n (r + 1) (A * B)
  have hCcan : C ∈ canonicalWords n (r + 1) := by
    rw [hnormal.image]
    exact ⟨A * B, rfl⟩
  have hAinv : A⁻¹ ∈ canonicalWords n (r + 1) := by
    rw [hnormal.image]
    refine ⟨A⁻¹, ?_⟩
    rw [hnormal.inv, hnormal.fixed A hA]
  have hprepareInv := hprepare A⁻¹ hAinv C hCcan
  rcases hInvSelected : triangles r A⁻¹ C with ⟨p₁, q₁, Y, g₁, g₂, g₃⟩
  rw [hInvSelected] at hprepareInv
  obtain ⟨I, J, F₁, F₂, F₃, hinverse, _, _, _⟩ := hprepareInv
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i))
  have hCq : f C = f (A * B) := hnormal.preserves_coset (A * B)
  have hreturn : rankCanonicalForm n (r + 1) (A⁻¹ * C) = B := by
    have h := (hnormal.classify (A⁻¹ * C) B).mpr (by
      change f (A⁻¹ * C) = f B
      rw [map_mul, map_inv, hCq, map_mul, inv_mul_cancel_left])
    exact h.trans (hnormal.fixed B hB)
  have hfull := exists_right_fold_in_inverse_seam A B p q X M₁ M₂ M₃
    C I J Y F₁ F₂ F₃ hseam rfl hinverse hreturn
  have hAold : A ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hA
  have hBold : B ∈ canonicalWords n r := by
    simpa only [Nat.add_sub_cancel] using hnormal.nested (by omega) hB
  have hold := (hprev r le_rfl).triangle A hAold B hBold
  rw [hselected] at hold
  have hright := ((triangleRealizes_iff n r A B p₀ q₀ X e₁ e₂ e₃).mp hold.1).2.2.1
  obtain ⟨Q, d, N, hraw, hred, hout, hN, hQ, hreflect, hlocation⟩ :=
    exists_protected_right_seam_fold A B p q X M₁ M₂ M₃ q₀ e₂ F₃
      hseam hright hq hqne hfull
  refine ⟨Q, d, N, hraw, hred, hout, hN, hQ, hreflect, ?_⟩
  rcases hlocation with hsub | hprotected
  · exact Or.inr (Or.inl ⟨I, J, Y, F₁, F₂, F₃, hinverse, hsub⟩)
  · exact Or.inr (Or.inr hprotected)

end BurnsideX.Proof
