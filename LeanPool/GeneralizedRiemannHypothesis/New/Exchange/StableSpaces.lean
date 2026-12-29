/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.PartnersMatch

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: A stable space containing a standard datum contains all partner data. -/

@[expose] public section

namespace GRH

open Matrix MeasureTheory SemilocalField schwartzBruhat IsIntMatrix Finset Function MatMul Fint
variable {F a b m n} [V : SemilocalField F] [Fintype a] [Fintype b] [Fintype m] [Fintype n]
  {χ P Φ Ψ} [hχ : TameLocalChar χ] {e : b ⊕ a ≃ n} {U : Set (Matrix n b F)} (hP : ∀ g : GL n F,
  ∀ f ∈ P, (f <| g.val * ·) ∈ P) (hS : P ≤ schwartzBruhat U) (hΨ : IsLocallyConstant Ψ) (Q :
  IsPartner V.O e χ Φ Ψ) (A : IntegralFrame F n m b)

lemma IntegralFrame.exists_stdRowDatum_eq_stdDatum σ : ∃ c, ‖c‖ = 1 ∧ stdRowDatum σ χ A.L' =
  A.stdDatum (c * invOnUnits χ ·.det) := by
  have blocks := A.blocks_spec
  let C := (A.L.fromCols (A.K.fromCols A.I)).submatrix id σ.symm
  let D := (A.L'.fromRows (A.K'.fromRows A.I')).submatrix σ.symm id
  have primitive : IsPrimitiveMatrix O C := by
    refine ⟨?_, D, ?_, ?_⟩ <;> simp_all [C, D, IsIntMatrix, reindex_equiv σ,
      ↓fromRows_mul_fromCols, ← submatrix_mul]
  have determinantUnit := (isPrimitiveMatrix_iff_isIntegralUnit_det.1 primitive).2
  refine ⟨_, hχ.norm_eq_one determinantUnit,
    funext fun x ↦ if_congr ?_ (invOnUnits_eq_mul_of_unit determinantUnit ▸ ?_) ?_⟩ <;>
    simp_all [C, IsIntMatrix, reindex_equiv σ, ↓fromRows_mul_fromCols, ← det_mul, ← submatrix_mul]

attribute [local simp] mul_add stdColDatum
include hS hP hΨ Q

omit [Fintype a] in
/-- Let χ be tame and P a GL_n(F)-stable space of Schwartz–Bruhat functions containing rΨ_s, Ψ_s
the standard datum of an integral s, r ℕ-valued, r(x) ≠ 0 at an integral x with sx = 1. Then
P contains every locally constant function having a partner. -/
lemma partner_mem_of_stdColDatum {p x s} (hp : p ∈ P) (hx : IsIntMatrix O x) (hs : IsIntMatrix O s)
  (e₁ : s * x = 1) (r : _ → ℕ) (H : ∀ y, p y = r y • stdColDatum χ s y) (h₁ : r x ≠ 0) : Ψ ∈ P := by
  let := Fintype.ofInjective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  obtain ⟨⟨c, hc⟩, _⟩ := ((V.unif_nilpotent.smul_const (.id _)).eventually
    (ContinuousMap.eventually_mapsTo isCompact_O.matrix
    ((isLocallyConstant_curry (Q.mem_matchingPairs hχ hΨ).1.2 (· + ·) (-· + ·)).isOpen_fiber Ψ)
    (by simp_intro _))).exists, (isCompact_intGL (n := n) V.isCompact_O).compactSpace
  let d : GL n F := V.ϖ⁻¹ ^ c • .mk'' (1 - x * (s - V.ϖ ^ c • s))
    (by simp [↓det_one_sub_mul_comm x, *])
  have continuousCoe : Continuous (fun k : intGL n V.O ↦ (k : GL n F)) :=
    continuous_subtypeVal
  have continuousInverse : Continuous (fun k : intGL n V.O ↦ (k.val.inv : Matrix n n F)) :=
    Units.continuous_val.comp continuousCoe.inv
  have L := isLocallyConstant_curry (Γ := intGL n O) (hS hp) (d.val * ·.val.val * ·)
    (·.val.inv * d.inv * ·) (hg :=
      ((continuousInverse.comp continuous_fst).matrix_mul continuous_const).matrix_mul
        continuous_snd)
  rw [← P.smul_mem_iff ((L.comp (‖· x‖)).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := .haar) (x := 1) (.of_compactSpace _) (by simp_intro _) (by simp [d, invOnUnits, *])).ne']
  convert ← integral_mem_of_isLocallyConstant .haar (L.comp (norm ∘ · • Ψ)) fun k ↦
    (funext fun y ↦ ?_).subst (P.smul_mem (Ψ (k.val.inv * x)) (hP (d * k) _ hp))
  · obtain ⟨_ | ⟨l, c, ⟨⟩⟩, j, a, ⟨⟩⟩ := not_or_of_imp (Q.supp_right ‹_›),
      (valPair.exists_firstCols_iff e).2 ⟨hx, by tauto⟩
    · simp_all
    rw [← integral_mul_right_eq_self _ ⟨_, div_mem a c⟩]
    simp [mul_firstCols, ← integral_smul_const]
  · simp only [Units.inv_eq_val_inv, coe_units_inv, Units.val_mul, Matrix.mul_assoc, H,
      stdColDatum, invOnUnits, IsIntegralUnit, smul_ite, nsmul_eq_mul, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_zero, Function.comp_apply, Pi.smul_apply', Complex.real_smul]
    split_ifs with i v
    · simp only [Complex.norm_mul, RCLike.norm_natCast, norm_inv, IsIntegralUnit, and_self,
        hχ.norm_eq_one, inv_one, mul_one, Complex.ofReal_natCast, v]
      have ⟨g, m, _⟩ :=
        isPrimitiveMatrix_iff.1 (isPrimitiveMatrix_iff_isIntegralUnit_det.2 ⟨hs.mul i, v⟩)
      have near := hc (k.property.isIntMatrix_inv.mul (i.sub (hx.mul m.isIntMatrix)))
      erw [← Q.right_mul _ m, ← congrFun near, (_ : V.ϖ ^ c • _ + _ = y)]
      · grind [hχ.norm_eq_one v, norm_zero]
      simp [d, *, smul_sub, ← Matrix.mul_assoc, sub_sub]
    all_goals simp only [norm_zero, Complex.ofReal_zero, zero_mul]

omit [Fintype a] in
/-- Let P be GL_n(F)-stable and M contain all S_z(y) = S₀(y + LzK'y), S₀ the standard datum of
K', with L, K' blocks of an `IntegralFrame`.
If P contains each element of M killed by all Λ with Λ(S_z) = ψ(tr Tz)Λ(S₀), and Λ(S₀) =
0 if T is unimodular, then P contains every locally constant function having a partner. -/
lemma IntegralFrame.partner_mem_of_unimodular_vanishing {ψ} {M : Submodule ℂ _} (hψ :
  HasIntegralConductor ψ) :
  let S (z : Matrix b b F) y := stdColDatum χ A.K' (y + A.L * z * (A.K' * y))
  (∀ z, S z ∈ M) →
    (∀ Ψ ∈ M, (∀ T (Λ : _ →ₗ[ℂ] ℂ), (∀ z, Λ (S z) = ψ (T * z).trace • Λ (stdColDatum χ
  A.K')) → (IsPrimitiveMatrix O T → Λ (stdColDatum χ A.K') = 0) → Λ Ψ = 0) → Ψ ∈ P) → Ψ ∈ P := by
  obtain ⟨R, π, η, κ, u, d⟩ := id hχ
  let l r := ite (r = 1) 1 (@map b b _ _ r (surjInv κ.1))
  intro S hM h₂
  obtain ⟨⟨c, _, aK, aL, aK', _⟩, ⟨φ, hφ, e⟩, hl⟩ := A.blocks_spec,
    exists_primitive_residue_addChar κ hψ.2, fun r ↦ congrFun₂ (by aesop : (l r).map π = r)
  let f (r : Matrix b b R) : Matrix n b F → ℂ := η r.det • S (V.ϖ.inv • (l r).map (↑))
  let g : GL n F := -V.ϖ⁻¹ • 1
  refine partner_mem_of_stdColDatum hP hS hΨ Q
    (hP g _ (h₂ (∑ r, f r) (sum_mem (by bound)) fun T Λ hZ zeroAtPrimitive ↦
      by_contra ?annihilated))
    (aL.sub (aK.smul ϖ_mem)) c (by simp [*]) (fun y ↦ #{r | f r (g.val * y) ≠ 0})
    ?values ?positive
  case positive =>
    exact card_ne_zero.2 ⟨1, by simp [f, g, l, ← Units.smul_def, S, invOnUnits, *]⟩
  case values =>
    intro y
    rw [Finset.sum_apply, ← sum_filter_ne_zero]
    apply sum_eq_card_nsmul
    simp_intro r hr [f, g]
    obtain ⟨_, g, i, k, _⟩ := d (l r).det, show IsIntMatrix O ((l r).map (·.val)) by
      simp [IsIntMatrix], isIntMatrix_of_stdColDatum_ne_zero aK' hr.2
    obtain := d (det (of (⟨_, g.mul k · ·⟩) - of (⟨_, ϖ_mem⟩ * ⟨_, mul c i · ·⟩))), d (det (of (⟨_,
      g.mul k · ·⟩))), (aL.mul (g.mul k)).sub (i.smul ϖ_mem), invOnUnits_mul (χ :=
      χ) g.det_mem k.det_mem
    simp_all [↓S, ↓← det_mul, det_apply, (κ.2 _).2, ← Matrix.mul_assoc, Units.smul_def,
      smul_smul, ← mul_assoc, -MulMemClass.mk_mul_mk]
  case annihilated =>
    simp_intro q [f, hZ, ← mul_assoc, ← sum_mul]
    have i a b := (hψ.2 _).1 fun s _ ↦ by
      simpa [trace_mul_single] using ((right_eq_mul₀ q.2).1
      (.trans
      (congrArg _ (by grind [stdColDatum, IsIntMatrix.add, mul, IsIntMatrix.sub,
        =_ Matrix.mul_assoc, add_sub_cancel_right, Matrix.mul_add, IsIntMatrix, zero_mem]))
      (hZ (.single b a s))))
    let lift : Matrix b b V.O := of fun a b ↦ ⟨T a b, i a b⟩
    have liftReduction (r : Matrix b b R) : (l r).map π = r := Matrix.ext (hl r)
    have liftValue : lift.map (Subring.subtype V.O) = T := rfl
    have vanishes : η (lift.map π).det = 0 := by
      have notPrimitive : ¬IsPrimitiveMatrix O T := fun h ↦ q.2 (zeroAtPrimitive h)
      have vanishesDatum : stdColDatum χ 1 T = 0 := by
        by_contra nonzero
        exact notPrimitive (isPrimitiveMatrix_of_stdColDatum_ne_zero .one T nonzero)
      have vanishesDet : invOnUnits χ T.det = 0 := by
        simpa [stdColDatum, IsIntMatrix, i] using vanishesDatum
      have determinantValue : (lift.det : F) = T.det := by
        exact (RingHom.map_det (Subring.subtype V.O) lift).trans (congrArg Matrix.det liftValue)
      have reduced : π lift.det = (lift.map π).det := RingHom.map_det π lift
      rw [← reduced]
      have valueZero : invOnUnits χ (lift.det : F) = 0 := by
        simpa only [determinantValue] using vanishesDet
      exact (d lift.det).symm.trans valueZero
    have liftPhase (r : Matrix b b R) : φ ((lift.map π * r).trace) =
        ψ (↑V.ϖ⁻¹ * (T * (l r).map Subtype.val).trace) := by
      have leftTrace : π (lift * l r).trace = (lift.map π * r).trace := by
        rw [AddMonoidHom.map_trace, Matrix.map_mul, liftReduction]
      have rightTrace : ((lift * l r).trace : F) = (T * (l r).map Subtype.val).trace := by
        change (Subring.subtype V.O) (lift * l r).trace = _
        rw [AddMonoidHom.map_trace, Matrix.map_mul, liftValue]
        rfl
      simpa only [leftTrace, rightTrace] using e ((lift * l r).trace : V.O)
    have fourier := (matrix_gauss_sum hφ u (η ·.det) (by simp)).1 (lift.map π)
    rw [η.inv_apply_eq_inv, vanishes, Ring.inverse_zero, zero_mul] at fourier
    exact q.1 (by simpa [matrixFourier, liftPhase, det_apply'] using fourier)

end GRH
