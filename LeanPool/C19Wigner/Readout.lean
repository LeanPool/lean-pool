/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.Geometry

/-! # The periodic Wigner readout and its exact marginals -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex ComplexConjugate

namespace C19Wigner

noncomputable section

variable (L : ℕ) [NeZero L]

/-- Coherence of the two modes separated by twice the beat label, in one
native transverse component. -/
def coherence (a : PacketMode L → ℂ) (j : Fin 2) (k q : Site L) : ℂ :=
  a (k + q, j) * conj (a (k - q, j))

/-- Wigner readout in the Fourier normalization of C19 packet synthesis. -/
def wigner (a : PacketMode L → ℂ) (j : Fin 2) (x k : Site L) : ℂ :=
  ∑ q, torusChar L (q + q) x * coherence L a j k q

private theorem paired_character (k q x : Site L) :
    torusChar L (q + q) x =
      torusChar L (k + q) x * conj (torusChar L (k - q) x) := by
  rw [← character_sub_label, show (k + q) - (k - q) = q + q by abel]

/-- Summing over mean momentum recovers the literal site intensity. -/
theorem wigner_position_marginal (ho : Odd L) (a : PacketMode L → ℂ) (j : Fin 2)
    (x : Site L) :
    ∑ k, wigner L a j x k = (normSq (synthesis L a j x) : ℂ) := by
  rw [← Complex.mul_conj]
  unfold wigner coherence
  let g (p : Site L × Site L) :=
    torusChar L (p.2 + p.2) x * (a (p.1 + p.2, j) * conj (a (p.1 - p.2, j)))
  change (∑ k, ∑ q, g (k,q)) = _
  rw [← Fintype.sum_prod_type g]
  let f (p : Site L × Site L) :=
    (torusChar L p.1 x * a (p.1, j)) * conj (torusChar L p.2 x * a (p.2, j))
  have hsum : (∑ p, g p) = ∑ p, f p := by
    refine Fintype.sum_equiv (endpoints L ho) _ _ (fun p => ?_)
    unfold g
    change _ = (torusChar L (p.1 + p.2) x * a (p.1 + p.2, j)) *
      conj (torusChar L (p.1 - p.2) x * a (p.1 - p.2, j))
    rw [paired_character L p.1 p.2 x, map_mul]
    ring
  rw [hsum, Fintype.sum_prod_type]
  unfold f synthesis
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]

/-- Spatial averaging leaves exactly the power spectrum. The unnormalized
sum includes the volume factor inherited from the finite character basis. -/
theorem wigner_momentum_marginal (ho : Odd L) (a : PacketMode L → ℂ) (j : Fin 2)
    (k : Site L) :
    ∑ x, wigner L a j x k = (Fintype.card (Site L) : ℂ) * normSq (a (k, j)) := by
  classical
  unfold wigner
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, character_sum]
  have hd (q : Site L) : q + q = 0 ↔ q = 0 := by
    constructor
    · intro h
      have he := congrArg (halve L ho) h
      rw [halve_double] at he
      have hzero : halve L ho 0 = 0 := by funext i; simp [halve]
      exact he.trans hzero
    · rintro rfl
      simp
  simp_rw [hd, ite_mul, zero_mul]
  simp [coherence, Complex.mul_conj]

/-- Odd-torus Wigner values are real, even when the native amplitudes are complex. -/
theorem wigner_conj (a : PacketMode L → ℂ) (j : Fin 2) (x k : Site L) :
    conj (wigner L a j x k) = wigner L a j x k := by
  unfold wigner coherence
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg (Site L)) _ _ (fun q => ?_)
  change conj (torusChar L (q + q) x * (a (k + q, j) * conj (a (k - q, j)))) =
    torusChar L (-q + -q) x * (a (k + -q, j) * conj (a (k - -q, j)))
  rw [map_mul, map_mul, Complex.conj_conj, character_conj_label, neg_add]
  rw [sub_neg_eq_add, ← sub_eq_add_neg k q]
  ac_rfl

end
end C19Wigner
