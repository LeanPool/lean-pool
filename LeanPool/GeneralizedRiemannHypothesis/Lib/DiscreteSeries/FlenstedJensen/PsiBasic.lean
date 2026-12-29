/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.FlenstedJensen.FlenstedJensenInvariance
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Holomorphic.HolomorphicExtension

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
(known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).

This file: Basic properties of the coefficient: polar formula, inversion, conjugation, values on
K. -/

@[expose] public section

namespace GRH

open Matrix MeasureTheory ComplexConjugate ComplexOrder U
variable {n} [Fintype n] {ε l h} (hg : @HasGap n _ ε l h) (g : USign ε)
attribute [local simp] flenstedJensen dsCoeff ne_of_gt
attribute [local simp↓ ←] maxCompactU.coe_inv principalMinor_coe_inv integral_conj

lemma weightMinors_unitary_inv w : weightMinors w g.val.val⁻¹ = conj (weightMinors w
  g) := by simp [↓conj_weightMinors, weightMinors, ← principalMinor_of_forall (p := ⊤)]

instance {J : Matrix n n ℂ} : SigmaCompactSpace (U J) := inferInstance

/-- The function ψ_λ takes the value 1 at the identity matrix. -/
@[simp] lemma dsCoeff_one : l.dsCoeff 1 = 1 := by simp [RCLike.mul_conj, field]; norm_cast

include hg

/-- For a parameter l = 2λ, p, q in K and z in U(diag ε) positive definite, ψ_λ(pzq⁻¹) = c_Λ⁻¹ ∫_K
m_Λ(pu) conj(m_Λ(qu)) / m_{−μ}(u*zu) du, c_Λ = ∫_K |m_Λ|², Haar probability on K. -/
lemma dsCoeff_polar (p q : maxCompactU ε) {z : USign ε} (hz : z.val.val.PosDef) :
  l.dsCoeff (p * z * q⁻¹ :) = (∫ u, weightMinors l.lowestKType (p * u.val) * conj (weightMinors
  l.lowestKType (q * u)) / weightMinors (-paramAddRho l) (u.val.val.valᴴ * z * u) ∂haarK ε) /
  l.lowestKType.kTypeNormSq := by
    rw [dsCoeff_eq_flenstedJensen hg (mem_maxCompactU.1 (p * q⁻¹).property),
      flenstedJensen, ← integral_mul_left_eq_self _ q]
    · simp [mul_assoc]
    simpa [mul_assoc] using hz.isAccretive.conjTranspose_mul_mul (k := ↑q⁻¹)

/-- For a parameter λ of gap h and g in U(diag ε), ψ_λ(g⁻¹) is the complex conjugate of ψ_λ(g). -/
lemma dsCoeff_inv : l.dsCoeff ↑g⁻¹ = conj (l.dsCoeff g) := by
  obtain ⟨k, z, ⟨hz⟩⟩ := exists_polar g
  obtain ⟨⟩ := dsCoeff_polar hg 1 k (z := z⁻¹) (by simpa), dsCoeff_polar hg k 1 hz,
    (weightMinors_unitary_inv <| ·⁻¹ * z * ·)
  simp_all [mul_assoc, mul_comm]

/-- For a parameter λ of gap h and g in U(diag ε), ψ_{−λ}(g) is the complex conjugate of ψ_λ(g). -/
@[simp] lemma dsCoeff_neg : (-l).dsCoeff g = conj (l.dsCoeff g) := by
  obtain ⟨k, z, ⟨b⟩⟩ := exists_polar g
  obtain ⟨⟩ := dsCoeff_polar hg k 1 b, dsCoeff_polar hg.neg k 1 b
  simp_all [kTypeNormSq, (by grind [two_mul_paramAddRho, hg.neg, twoRho_neg, Pi.neg_def] :
    paramAddRho (-l) = -paramAddRho l)]
  norm_cast; simp [↓weightMinors_neg, ↓weightMinors_unitary_inv]

/-- For a parameter λ of gap h and k in K = U(diag ε) ∩ U(n), ψ_λ(k) = m_Λ(k), the product of
principal minors of weight Λ = λ + ρ − 2ρ_c. -/
lemma dsCoeff_of_mem_maxCompactU {k} (hk : k ∈ maxCompactU ε) : l.dsCoeff k =
  weightMinors l.lowestKType k := by simp_all [mem_maxCompactU,
  by simpa using (isHolOfWeight_weightMinors hg.neg.injective k fun () ↦
  hg.isKDominant_lowestKType).integral_mul_conj_weightMinors hg.neg.injective
      hg.isKDominant_lowestKType]

end GRH
