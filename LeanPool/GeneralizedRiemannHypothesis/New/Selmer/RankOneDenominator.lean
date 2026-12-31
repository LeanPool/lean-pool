/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.LevelPlacesChosen

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: general results applied to the objects of this proof.

Part of: A twist with few congruences for each prime (see New.Selmer.FitTwistsExist).

This file: Rank-one denominator bound for test forms by averaging over classes of U(1). -/

@[expose] public section

namespace GRH

variable {P} {D : Data P} {n} [Fintype n] (Y : LValueData D.E n) (z)

/-- The representation of the finite adelic group U(1) on the forms on V of the auxiliary pair
`LValueData.auxPair`, with z acting by right translation by the central scalar `scalarFin` z. -/
noncomputable def LValueData.centralRep : Representation ℂ (Gf D.E Unit) Y.auxPair.FormV :=
  algFormCentralRep.comp (U.det (by simp))

/-- The operator on forms on V equal to `LValueData.centralRep` z multiplied by the value of the
character `AuxPair.b` at det(1, z), for z in the finite adelic U(1). -/
noncomputable def LValueData.twistedCentralOp := (Y.auxPair.b.val (detFin 1 z)).val • Y.centralRep z

private lemma centralRep_pairing (z : Gf D.E Unit) (x y : Y.auxPair.FormV) :
    (Y.centralRep z (Y.centralRep z⁻¹ x)).innerAt 1 (Y.centralRep z y) =
      (Y.centralRep z⁻¹ x).innerAt 1 y := by
  with_unfolding_all exact
    (congr(_ * $(smoothPairing_formTranslation _ _ (Y.centralRep z⁻¹ x).toSmoothForm
      y.toSmoothForm)) : (Y.centralRep z (Y.centralRep z⁻¹ x)).innerAt 1
      (Y.centralRep z y) = (Y.centralRep z⁻¹ x).innerAt 1 y)

lemma LValueData.inner_twistedCentralOp x y : inner ℂ x (Y.twistedCentralOp z y) =
  inner ℂ (Y.twistedCentralOp z⁻¹ x) y := by
  simpa [inner, twistedCentralOp, inner_smul_right, inner_smul_left, ← Circle.coe_inv_eq_conj,
    ← MonoidHom.inr_apply, field] using
    (centralRep_pairing Y z x y)

/-- For a lift datum Y and z in U(1)(𝔸_f), the operator `LValueData.twistedCentralOp` at z⁻¹ carries
the kernel form `LValueData.kernelForm` at g to the kernel form at gz. -/
lemma LValueData.twistedCentralOp_kernelForm g : Y.twistedCentralOp z⁻¹ (Y.kernelForm g) =
  Y.kernelForm (g * z) := Subtype.ext
  (by ext k : 2; let ν := U.det (by simp) z⁻¹; simpa [kernelValue, ← mul_apply_eq_comp, ← map_mul,
  eq_inv_smul_iff₀, show scalarFin _ ν = z⁻¹ by ext; simp [ν, Gf.atPlace, scalarFin, U.det]] using!
  congr(Y.kernelValue 1 ($(pairWeilFinite_scalarFin Y.auxPair.a Y.auxPair.b ν ν) _).val (g * z) k))

lemma LValueData.twistedCentralOp_trivialLift : Y.twistedCentralOp z Y.trivialLift =
  Y.trivialLift := (map_classSum ..).trans (by simp [Y.trivialLift_eq_stdClassSum_translate z⁻¹,
  ← twistedCentralOp_kernelForm])

open LValueData

/-- Let the line spanned by the lift `Y.trivialLift` from U(1) have denominator ≤ β at ι, and U(1)
have trivial stabilisers and h' classes at principal level at the chosen places. Then test forms at
ℓ satisfy ‖ι(h'⟨Ξ, pr Ξ'⟩)‖ ≤ e^β, pr projecting orthogonally onto that line. -/
lemma DenominatorLe.rank_one_bound {l : PrimePadicIso} {β} (h :
  DenominatorLe l.2 Y.auxPair (tupleIdem _ fun _ ↦ .X - 1) (ℂ ∙ Y.trivialLift) β)
  (hA : ∀ g, classAut stdRatPoints Y.chosenLevel g = ⊥) {Ξ Ξ'} (hΞ :
  Y.auxPair.IsTestForm l.1 Ξ) (hΞ' : Y.auxPair.IsTestForm l.1 Ξ') : ‖l.2 (Nat.card
  (StdClasses Y.chosenLevel) * inner ℂ Ξ ((ℂ ∙ Y.trivialLift).starProjection Ξ'))‖ ≤ .exp β := by
  by_cases Y.trivialLift = 0
  · simp [*, Real.exp_nonneg]
  choose s hs _ using exists_reps_integralAbove (K := Y.chosenLevel) l.1
  simpa [inner_sum, inner_twistedCentralOp, twistedCentralOp_trivialLift, inner_smul_right,
    Submodule.starProjection_singleton ℂ, field] using h _ (finrank_span_singleton ‹_›) _ ![∑ i,
    Y.twistedCentralOp (s i)⁻¹ Ξ'] (fun _ ↦ hΞ.1) fun 0 ↦ ⟨sum_mem fun _ _ _ ↦ by
    erw [weylGauge_smul, Y.b_hasWeight.norm_padic_det, one_mul, ← weylGauge_mul] <;> try apply hΞ'.1
    all_goals simp_rw [mem_localLevel, mem_intGL, ← map_inv] at *
              simp_all [scalarFin, U.det, Matrix.diagonal, apply_ite, Gf.atPlace, -map_inv], fun _
    hw hS _ ⟨⟨E, hH⟩, m⟩ ↦ by
      simp only [Fin.isValue, Matrix.cons_val_fin_one, inner_sum, inner_twistedCentralOp,
        ← sum_inner]
      exact hΞ'.2 _ hw hS _ ⟨sum_mem fun _ _ ↦ Submodule.smul_mem _ _
          ⟨AuxPair.range_groupAlgAction_mem_invtSubmodule _ (fun _ _ ↦ (map_smul ..).trans congr(_ •
            $((commute_scalarFin _).map (algFormRep ..)) _)) E, Subtype.ext ((map_heckePolyOp
            (algFormRep _ _ _) _ fun _ _ ↦ by
              simpa using congr($((commute_scalarFin _).map (algFormRep ..)) _)).symm.trans
              congr((Y.centralRep _ $hH).val))⟩,
          funext fun ⟨_, g⟩ ↦ by
            simpa [hA, twistedCentralOp_kernelForm, mul_comm' g, theta_eq_inner_kernelForm,
              sum_inner, inner_sum, inner_twistedCentralOp, trivialLift, classSum,
              (hs · ▸ Y.kernelForm_invariant.elim apply_doubleCoset_out _), -MonoidHom.coe_range,
              Submodule.mem_orthogonal_singleton_iff_inner_right] using
              (Y.twistedCentralOp_trivialLift g⁻¹ ▸ m :)⟩⟩

end GRH
