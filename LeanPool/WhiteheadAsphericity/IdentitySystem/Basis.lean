/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Basic

/-! A product frame adapted to the bracket in each incidence factor. -/

@[expose] public section

noncomputable section
open OAI OAI.KervaireIncidenceCurrent Module
open scoped Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] [Nonempty ι]
  (K R : ι → Type) [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, Nonempty (K i)]

omit [Fintype ι] in
omit [Fintype ι] [∀ i, DecidableEq (K i)] in
/-- Frame vectors in distinct factors have zero bracket. In the same factor
the two structure coefficients vanish by orthogonality of the local basis. -/
theorem exists_frame_basis [Finite ι] :
    ∃ (n : ℕ) (b : Basis (Fin (n+1)) ℝ (Tangents K R)),
      ∀ (T : ∀ i, unitary (Mat (R i))) (i j : Fin (n+1)),
        let v : Tangents K R := fun k => effectiveBracket (T k) (b i k) (b j k)
        b.repr v i = 0 ∧ b.repr v j = 0 := by
  let := Fintype.ofFinite ι
  classical
  let := Fintype.ofFinite ι
  let J := fun i =>
    Fin (finrank ℝ (skewAdjoint.submodule ℝ (Mat (K i)))) ⊕
    Fin (finrank ℝ (skewAdjoint.submodule ℝ (Mat (R i)))) ⊕
    Fin (finrank ℝ (Matrix (R i) (K i) ℂ))
  have local_frame (i : ι) :
      ∃ c : Basis (J i) ℝ (Horizontal (K i) (R i)),
        ∀ (T : unitary (Mat (R i))) (a b : J i),
          c.repr (effectiveBracket T (c a) (c b)) a = 0 ∧
          c.repr (effectiveBracket T (c a) (c b)) b = 0 := by
    obtain ⟨bK, hK⟩ := KervaireSkewTrace.exists_orthogonal_basis (I := K i)
    obtain ⟨bR, hR⟩ := KervaireSkewTrace.exists_orthogonal_basis (I := R i)
    let bZ := finBasis ℝ (Matrix (R i) (K i) ℂ)
    exact ⟨horizontalBasis bK bR bZ, fun T a b =>
      ⟨effectiveBracket_repr_left bK bR bZ hK hR T a b,
       effectiveBracket_repr_right bK bR bZ hK hR T a b⟩⟩
  choose c hc using local_frame
  have product_frame (T : ∀ i, unitary (Mat (R i))) (i j : Σ k, J k) :
      let v : Tangents K R := fun k => effectiveBracket (T k) (Pi.basis c i k) (Pi.basis c j k)
      (Pi.basis c).repr v i = 0 ∧ (Pi.basis c).repr v j = 0 := by
    rcases i with ⟨k, a⟩
    rcases j with ⟨l, b⟩
    by_cases h : k = l
    · subst l
      simpa only [Pi.basis_repr, Pi.basis_apply, Pi.single_eq_same] using hc k (T k) a b
    · have h₁ (x : Horizontal (K k) (R k)) : effectiveBracket (T k) x 0 = 0 := by
        simp [effectiveBracket]
      have h₂ (x : Horizontal (K l) (R l)) : effectiveBracket (T l) 0 x = 0 := by
        simp [effectiveBracket]
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), h₁, h₂]
  let k := Classical.arbitrary ι
  have hp : 0 < Fintype.card (Σ i, J i) :=
    Fintype.card_pos_iff.mpr ⟨⟨k, Sum.inl ⟨0, skew_finrank_pos (K := K k)⟩⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let e : (Σ i, J i) ≃ Fin (n+1) := (Fintype.equivFin _).trans (finCongr hn)
  refine ⟨n, (Pi.basis c).reindex e, ?_⟩
  intro T i j
  simpa only [Basis.repr_reindex_apply, Basis.reindex_apply] using
    product_frame T (e.symm i) (e.symm j)

end IdentitySystem.Fixed
