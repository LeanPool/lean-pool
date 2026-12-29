/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.Crystalline.RegularityFrobenius
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.WachKisin.PeriodMatrixFrame
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.PeriodRings.FundamentalKernel
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.BlochKato.CocycleContinuity

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Period matrix of a crystalline lattice with Frobenius matrix and Hodge basis. -/

@[expose] public section

namespace GRH

open RingHom Algebra BdRPlus Function Matrix algebraMap Module.Basis

seal Module.Basis.baseChange

attribute [local simp ←] IsScalarTower.algebraMap_apply

attribute [local simp] AlgHom.map_smul_of_tower comp_def dotProduct hodgeMatrix mul_assoc smul_smul

variable {p} [ThePrime p] {T Γ ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Group Γ] [Fintype ι]
  [𝒥 : OverGp Γ p] {ρ : Representation ℤ_[p] Γ T} (a b : ℕ) {c} (hc : Lift.Chart.IsChartOf c 𝒥.toGp)

include hc

lemma Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed {b : Bcris} (hb : ∀ g, 𝒥.toGp g • b =
  b) : ∃ s ∈ c.bicommutant, s = b := by
  obtain ⟨⟨u, h, f⟩, m, w, e⟩ := c.exists_bicommutant_mul_p_eq_one,
    exists_witt_coeff_of_isChartOf hc one_ne_zero (by simpa)
  exact ⟨_, mul_mem (pow_mem h m)
    (ainfToBPlus_mem_bicommutant w), by simpa [smul_def, mul_pow, e] using congr($f ^ m • b)⟩

/-- Let j(Γ) contain the fixer of Λ and θ(z), T be crystalline with basis e and jumps in [−a,
b]. There are an invertible M over B with invariant columns and a unit v of A_inf, Eτv = μ,
with U = (Eτ)^aM a period matrix over B^+ for (a + b, v^a). -/
lemma Lift.Chart.IsChartOf.exists_isPeriodMatrix (h : IsCrystalline ρ) e (hab : ∀ k,
  jump ρ (ofId ..) k ≠ 0 → -a ≤ k ∧ k ≤ b) : ∃ M : GL ι Bcris, ∃ U v,
  (∀ g, (repMatrix ρ e g).map (algebraMap _ _) * M.val.map (toGp g • ·) = M.val) ∧ c.E * tau *
      v.val =
  mu ∧ c.IsPeriodMatrix U (a + b) (v ^ a) ∧ U.map (algebraMap ..) = (c.E * tau) ^
  a • M.val := let A m := mapMatrix (MulSemiringAction.toRingHom FrobGal Bcris m)
  let P := {N : _ˣ // ∀ g, (repMatrix ρ e g).map (↑) * A (1, toGp g) N = N.val}
  let F := (ofId ..).mapMatrix
  have I : Injective F := map_injective injective_BPlus_Bcris
  have X {B m} (h : ∀ n i l, _) : ∃ C, F C = (_ * tau) ^ m • B := ⟨_, ext fun i l ↦
    invFun_eq (pow_smul_mem_range_BPlus _ m c.associated_E_mul_tau_mu.dvd' (h · i l))⟩
  (h.exists_basis le_top).rec fun _ ⟨u, hu⟩ ↦ by
  let M : P :=
    ⟨@unitOfInvertible _ _ _ (invertibleToMatrix ..), fun g ↦ ext_col ((equivFun_tensorAction
    ..).symm.trans <| congrArg _ <| u.reindex_apply (u.indexEquiv (e.baseChange _)) · ▸ hu ..)⟩
  let N n : P := ⟨M.val.map (A (.ofAdd n, 1)).toMonoidHom, (.trans (by
      simp [A]) congr(A _ $(M.property ·)))⟩
  choose Y hY W k h₄ h₅ _ using fun N :
    P ↦ by simpa [IsUnit, -hodgeMatrix] using (exists_hodge_frame Γ le_top
    (N.val.isUnit.map (mapMatrix _)) (.trans (by simp; rfl) congr($(N.property ·).map (ofId ..))))
  have J n i := hab (k n i)
    (by rw [(hasJumps_of_rows e (.map _ (W n))⁻¹ _
    (by exact .of_forall (inv_mul_apply_of_isHodgeTateFrame <| isHodgeTateFrame_of_hodgeMatrix <|
    h₅ n ·))).1]; simp)
  have T {B : Matrix ..} {k c P} (Q : GL ι BdRPlus) (h : ∀ i, _) (e : B * _ = hodgeMatrix P k) i l :
    B i l ∈ hodgeFil c := (Q.map (ofId ..).toRingHom).eq_mul_inv_iff_mul_eq.2 e ▸ sum_mem fun m _ ↦
    hodgeFil_anti (h m) (by simp [mem_hodgeFil, ← map_inv, field, ← map_mul])
  choose R hX eX using fun M N : P ↦ (hc.exists_mem_bicommutant_of_fixed fun g ↦ congrFun₂ (by
    simpa [← map_mul, N.property] using! congr(M.val⁻¹ * $(M.property g) * A (1, toGp g) (M.val⁻¹ *
        N.val)).symm) · ·)
  obtain ⟨eX, ⟨v, o⟩, ⟨w, _⟩, ⟨V, H⟩, Z, _⟩ := ((F (of _)).ext <| eX · ·),
    c.associated_E_mul_tau_mu, c.exists_bicommutant_mul_phi_E_eq_one, X (T (.map _ (Y _).toGL) (J _
    · |>.1) <| h₄ <| N ·), X fun n ↦ T (W (N n)) (neg_le_neg <|
    J (N n) · |>.2) (((N n).val.map (ofId
    ..).mapMatrix.toRingHom.toMonoidHom).inv_mul_eq_iff_eq_mul.2 (by
    erw [← mul_assoc, h₄]; simp [zpow_ne_zero]))
  have G m : F (m • V) = (_ * m • tau) ^ a • A m _ := ext (by
    simpa [F, smul_def] using! congr(m • $H · ·))
  refine ⟨_, V, v, M.property, o, ⟨⟨Z, I (by simp [*]; module)⟩,
    ⟨Chart.ainfToBPlus (c.φ c.E) ^ a • of (R M (N 1)), w ^ a • of (R (N 1) M), by simp [*, mul_mem,
    pow_mem], I (by simp [↓smul_mul_smul, *, ← mul_pow]), I ((G _).trans
    (by simp [Units.smul_def, H, eX, N, ← o, «φ», -smul_of, FrobGal.smul_def]; module))⟩, fun g h ↦
    (hc g h).choose_spec ▸ ((c.associated_smul_E _).symm.mul_mul associated_smul_tau).rec fun r h ↦
    ⟨r.val ^ a • (repMatrix ρ e _).map (↑), I (by erw [map_mul, G, H, map_smul
    (ofId Ainf _).mapMatrix, smul_mul_smul, ← mul_pow, mul_comm, h, M.property])⟩, fun f y ↦ ?_⟩, H⟩
  choose t ht using fun l ↦ hc.dvd_extendToBPlus _ (fun k ⟨_, g, rfl⟩ ↦
    congr($(((toGp g).toAlgHom.map_adjugate _).trans (congrArg _ (hY M g))) l k)) f y
  simp only [smul_def, map_pow, ← dvd_def, (c.associated_E_xi.map _).pow_pow.dvd_iff_dvd_left,
    pi_dvd_iff, Pi.pow_apply, Pi.algebraMap_apply, ← xi_pow_dvd_iff, comp_def]
  intro h i
  have period :
      V.map (algebraMap BPlus BdR) =
        (c.E * tau) ^ a • M.val.val.map (algebraMap Bcris BdR) := by
    simpa [F, ofId, Matrix.map_map] using congrArg (ofId Bcris BdR).mapMatrix H
  have frame :
      M.val.val.map (algebraMap Bcris BdR) =
        hodgeMatrix (W M).val (k M) *
          (Y M).val.adjugate.map (algebraMap (PadicAlgCl p) BdR) := by
    simpa [← map_inv, SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_inv]
      using ((Y M).toGL.map _).eq_mul_inv_iff_mul_eq.mpr (h₄ M)
  have rows :
      (Y M).val.adjugate.map (algebraMap (PadicAlgCl p) BdR) *ᵥ
          (fun j ↦ algebraMap BPlus BdR (c.extendToBPlus f (y j))) =
        (diagonal fun j ↦ algebraMap BdRPlus BdR (t j)) *ᵥ
          ((Y M).val.adjugate.map (algebraMap (PadicAlgCl p) BdR) *ᵥ
            fun j ↦ algebraMap BPlus BdR (y j)) := by
    ext j
    rw [mulVec_diagonal, mul_comm (algebraMap BdRPlus BdR (t j))]
    have row := congrArg (algebraMap BdRPlus BdR) (ht j)
    simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply] at row
    simpa only [mulVec, dotProduct, Matrix.map_apply] using row
  have mulVec_eq :
      (((W M).val * diagonal t * (W M).inv) *ᵥ (↑) ∘ (V *ᵥ y)) i =
        algebraMap BPlus BdRPlus ((V *ᵥ c.extendToBPlus f ∘ y) i) := by
    rw [← coe_inj BdRPlus BdR]
    simp only [Units.inv_eq_val_inv, coe_units_inv, mul_assoc, comp_def, map_mulVec, mulVec_mulVec,
      Matrix.map_mul, map_zero, diagonal_map, map_map, ← IsScalarTower.algebraMap_apply]
    simp only [period, Subalgebra.algebraMap_apply, frame, hodgeMatrix, Units.val_zpow_eq_zpow_val,
      Algebra.mul_smul_comm, ← mul_assoc, GeneralLinearGroup.coe_map_inv_mul_map, one_mul,
      diagonal_mul_diagonal, smul_mulVec, Pi.smul_apply]
    have diagonals :
        (diagonal fun j ↦ algebraMap BdRPlus BdR (t j) * (tUnit : BdR) ^ k M j) =
          (diagonal fun j ↦ (tUnit : BdR) ^ k M j) *
            diagonal fun j ↦ algebraMap BdRPlus BdR (t j) := by
      rw [diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun j ↦ mul_comm _ _)
    rw [diagonals]
    simp only [← mulVec_mulVec, rows]
  change _ ∣ algebraMap BPlus BdRPlus ((V *ᵥ c.extendToBPlus f ∘ y) i)
  rw [← mulVec_eq]
  exact Finset.dvd_sum fun _ _ ↦ (h _).mul_left _

end GRH
