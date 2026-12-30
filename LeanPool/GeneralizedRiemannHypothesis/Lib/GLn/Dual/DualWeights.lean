/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.CompactLift.RallisFormula
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Etale.TestRings

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Dual of a Weyl module by Jacobi's complementary minors; Cartan component (known result;
see Lib.GLn.Branching.Branching).

This file: Integral invariant pairing of opposite weights; it gives the values of `ofAlgForm`. -/

@[expose] public section

namespace GRH

open NumberField Matrix Finset Fintype

/-- For weights with parameters l and −l there is an invariant integer bilinear pairing A with:
F_η(x, g) = A(η(g), ρ(x)v⁺) for algebraic forms η of the second weight; CA = `hookNumber` κ'
for an integer matrix C; each A(·, v) = ⟨v', ·⟩ with ‖v'‖ = ‖v‖. -/
lemma exists_dual_pairing_of_isHCParam {E n : Type} [Field E] [CMType E] [Fintype n]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} [Nonempty n] (h : IsHCParam κ e l)
    (h' : IsHCParam κ' e' (-l)) : ∃ A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ,
    (∀ (R : Type) [Field R] [CharZero R] (g : InfinitePlace E → GL n R)
      (v' : WeylIndex n κ' → R) (v : WeylIndex n κ → R),
      weylRep κ' e' g *ᵥ v' ⬝ᵥ A.map (↑) *ᵥ weylRep κ e g *ᵥ v =
        v' ⬝ᵥ A.map (↑) *ᵥ v) ∧
    (∀ (s : n → ℤˣ) (η : AlgForm n κ' e') (x : GInf E s) (g : Gf E n),
      ofAlgForm (-l) s η (x, g) =
        (dotProductBilin ℂ ℂ).compl₂ (A.map (↑)).mulVecLin (η.val g)
          (conjWeylRep κ e x (highestVector κ l))) ∧
    (∃ C : Matrix (WeylIndex n κ) (WeylIndex n κ') ℤ, ∀ v : WeylIndex n κ → ℂ,
      C.map (↑) *ᵥ A.map (↑) *ᵥ v = (hookNumber κ' (rankAt n) : ℂ) • v) ∧
    ∀ v : WeylIndex n κ → ℂ, ∃ v' : WeylIndex n κ' → ℂ,
      weylNormSq v' = weylNormSq v ∧ ∀ u, u ⬝ᵥ A.map (↑) *ᵥ v = gramForm v' u := by
  choose p q using (exists_equiv_decrPosition <| h · |>.1)
  obtain ⟨N, Q⟩ := h.exists_decrPosition_eq, by simpa using h'.eq_hcParameter
  obtain ⟨J, K, -, b, hJ, H⟩ := exists_dual_isometry (κ := κ') (κ' := κ) p _ rfl fun w j _ ↦ by
    grind [hcParameter, @N w j (by grind), @N w (j - 1) (by grind)]
  let A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ := weylGram n κ' * J
  have L (R : Type) [Field R] [CharZero R] (g : InfinitePlace E → GL n R)
      (v' : WeylIndex n κ' → R) (v : WeylIndex n κ → R) :
      weylRep κ' e' g *ᵥ v' ⬝ᵥ A.map (↑) *ᵥ weylRep κ e g *ᵥ v =
        v' ⬝ᵥ A.map (↑) *ᵥ v := by
    simp [A, -smul_mulVec, ↓map_intCast_mul_mulVec, weylRep, weylGram_mul_schur, dotProduct_mulVec,
      vecMul_mulVec, ← transpose_mul, ← by simpa [weylRep, ← inv_smul_eq_iff, mul_smul,
      _root_.zpow_add] using (((H R).2 g).trans congr(_ * weylRep κ $(funext fun τ ↦ show _ =
      e' τ + e τ by grind [Ico_self, hcParameter, diagramWeight_apply,
      N τ (Nat.sub_one_lt card_ne_zero), _=_ Ico_add_one_left_eq_Ioo]) g)), ← Matrix.mul_assoc]
  have pairing (v : WeylIndex n κ → ℂ) (u : WeylIndex n κ' → ℂ) :
      u ⬝ᵥ A.map (↑) *ᵥ v = gramForm (star (J.map (↑) *ᵥ v)) u := by
    dsimp only [A]
    rw [map_intCast_mul_mulVec, gramForm_apply, star_star, ← dotProduct_transpose_mulVec,
      weylGram_isSymm.map]
  refine ⟨A, L, fun _ _ _ _ ↦ ?_, ?_, fun v ↦
    ⟨star (J.map (↑) *ᵥ v), ?_, pairing v⟩⟩
  · refine Eq.trans ?_ ((L ..).symm.trans
      congr($((conjWeylRep ..).self_inv_apply ..) ⬝ᵥ _))
    rw [algFormCoeff_apply, ← star_highestVector]
    simp [q, pairing, (H ℂ).1, highestVector]
  · let F : Matrix (WeylIndex n κ') (WeylIndex n κ') ℤ := of fun i j ↦
      fockPairing ℤ (nablaBasis ℤ (fun _ ↦ n) κ' i) (nablaBasis ℤ (fun _ ↦ n) κ' j)
    have inverse : Fᵀ * weylGram n κ' = hookNumber κ' (rankAt n) • 1 :=
      transpose_injective (by simp [F, weylGram_isSymm.eq, weylGram_mul_fockPairing])
    have leftInverse : (K * Fᵀ) * A = hookNumber κ' (rankAt n) • 1 := by
      dsimp only [A]
      rw [Matrix.mul_assoc, ← Fᵀ.mul_assoc, inverse, smul_mul, Matrix.one_mul, K.mul_smul, b]
    refine ⟨K * Fᵀ, fun v ↦ ?_⟩
    rw [← map_intCast_mul_mulVec, leftInverse]
    simp [← diagonal_intCast]
  · refine congrArg _ ((pairing ..).symm.trans ?_)
    simp [A, ← hJ, ↓map_intCast_mul_mulVec, star_mulVec_dotProduct, conjTranspose, transpose_map,
      Function.comp_def]

end GRH
