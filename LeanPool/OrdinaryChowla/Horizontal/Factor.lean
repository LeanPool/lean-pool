/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Kernel
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.LinearBCHAbelian

/-! # Polynomial factorization into one common horizontal kernel

The period representative is already conjugated into the kernel orbit.
No change of lattice is made when passing between residue classes.
-/

@[expose] public noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct
namespace Chowla.Horizontal
open Subdirect (realForm realForm_tmul)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
  {χ : L →ₗ[ℚ] ℚ}

/-- The two outer logarithms need no adaptation hypotheses. -/
theorem sandwich (F : NilpotentLieFiltration L s) {f g r : Log L}
    (hf : Degree t f) (hg : Degree t g) (hr : Degree t r) :
    ∃ z : Log L, Degree (s * (t + 1)) z ∧ ∀ n,
      valAt z n = ((⟨valAt f n⟩ : F.Group)⁻¹ * ⟨valAt g n⟩ * ⟨valAt r n⟩).coord := by
  let φ := changeStep (slow F t).lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot
  let a := NilpotentLieFiltration.polynomialOrbitOfLog f (adapted_slow F hf)
  let b := NilpotentLieFiltration.polynomialOrbitOfLog g (adapted_slow F hg)
  let c := NilpotentLieFiltration.polynomialOrbitOfLog r (adapted_slow F hr)
  let v := a⁻¹ * b * c
  refine ⟨v.log, v.degreeLE, fun n => ?_⟩
  rw [← atN_coord]
  change (φ (atN v n)).coord = _
  dsimp only [v, atN]
  simp only [map_mul, map_inv]
  simp only [φ, coord_mul, coord_inv, changeStep_coord,
    NilpotentLieFiltration.polynomialOrbitEval_coord,
    a, b, c, NilpotentLieFiltration.polynomialOrbitOfLog_log, Int.cast_natCast, valAt]

/-- Real one-parameter subgroup in the rational direction `U`. -/
def line (F : NilpotentLieFiltration L s) (U : L) (r : ℝ) :
    F.realification.Group := ⟨r • (1 ⊗ₜ[ℚ] U)⟩

@[simp] theorem line_coord (F : NilpotentLieFiltration L s) (U : L) (r : ℝ) :
    (line F U r).coord = r • (1 ⊗ₜ[ℚ] U) := rfl

theorem form_line (F : NilpotentLieFiltration L s) {U : L} (hU : χ U = 1)
    (r : ℝ) : realForm χ (line F U r).coord = r := by
  simp [hU]

theorem form_mul (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (a b : F.realification.Group) :
    realForm χ (a * b).coord = realForm χ a.coord + realForm χ b.coord := by
  by_cases hs : 1 ≤ s
  · exact linearMap_lieBCH_eq_add ((realForm χ).restrictScalars ℚ)
      (Subdirect.realForm_lie h) hs a.coord b.coord
  · obtain rfl : s = 0 := by omega
    have hz (x : ℝ ⊗[ℚ] L) : x = 0 := by
      have he : x ∈ F.realification.layer 1 := by rw [F.realification.one_eq_top]; trivial
      rwa [F.realification.terminal, Submodule.mem_bot] at he
    rw [hz (a * b).coord, hz a.coord, hz b.coord, map_zero, zero_add]

/-- Homomorphism on real groups induced by the inclusion of filtrations. -/
abbrev inclusion (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) t) :
    E.realification.Group →* F.realification.Group :=
  realificationMap (hnil := E.lowerCentralSeries_eq_bot) (hM := F.lowerCentralSeries_eq_bot)
    (kernel h).incl

theorem restrict_log (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) s) {U : L} (hU : χ U = 1)
    {z : Log (ℝ ⊗[ℚ] L)} (hz : Degree t z)
    (he : ∀ n, realForm χ (valAt z n) = 0) :
    ∃ v : (slow E t).realification.PolynomialOrbit wt, ∀ n,
      (inclusion F h (slow E t) (atN v n)).coord = valAt z n := by
  let P := ((project h U hU).baseChange ℝ).restrictScalars ℚ
  let v := NilpotentLieFiltration.polynomialOrbitOfLog _ (adapted_real_slow E (hz.map P))
  refine ⟨v, fun n => ?_⟩
  rw [inclusion, realificationMap_coord, atN_coord]
  change realificationLieHom (kernel h).incl (valAt (VectorPolynomial.map P z) n) = _
  rw [valAt, VectorPolynomial.eval_map]
  change realificationLieHom (kernel h).incl
    ((project h U hU).baseChange ℝ (valAt z n)) = _
  rw [project_real, he, zero_smul, sub_zero]

theorem factor (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) s) {U : L} (hU : χ U = 1)
    (g : F.realification.PolynomialOrbit wt) (ht : s ≤ t)
    {r : Log (ℝ ⊗[ℚ] L)} (hr : Degree t r)
    {B : ℕ → ℝ} (hB : ∀ n, valAt r n = B n • (1 ⊗ₜ[ℚ] U)) :
    ∃ v : (slow E (s * (t + 1))).realification.PolynomialOrbit wt, ∀ n,
      line F U (realForm χ (atN g n).coord + B n) *
        inclusion F h (slow E (s * (t + 1))) (atN v n) = atN g n * line F U (B n) := by
  let Q := ((realForm χ).smulRight ((1 : ℝ) ⊗ₜ[ℚ] U)).restrictScalars ℚ
  have hg : Degree t g.log := degree_mono g.degreeLE ht
  have hf := degree_add (hg.map Q) hr
  obtain ⟨z, hz, he⟩ := sandwich F.realification hf hg hr
  have he' (n : ℕ) :
      valAt z n = ((line F U (realForm χ (atN g n).coord + B n))⁻¹ *
        atN g n * line F U (B n)).coord := by
    have hf' : valAt (VectorPolynomial.map Q g.log + r) n =
        (realForm χ (atN g n).coord + B n) • (1 ⊗ₜ[ℚ] U) := by
      rw [valAt, map_add, VectorPolynomial.eval_map, atN_coord, add_smul, ← hB]
      rfl
    rw [he, hf', hB]
    simp only [coord_mul, coord_inv, line_coord, atN_coord]
  have hzero (n : ℕ) : realForm χ (valAt z n) = 0 := by
    rw [he', form_mul F h, form_mul F h, coord_inv, map_neg, form_line F hU, form_line F hU]
    ring
  obtain ⟨v, hv⟩ := restrict_log F h E hU hz hzero
  refine ⟨v, fun n => ?_⟩
  rw [NilpotentLieBCHGroup.ext ((hv n).trans (he' n)), mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul]

end Chowla.Horizontal
