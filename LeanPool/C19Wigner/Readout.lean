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

/-- Synthesize the site readout of a general array of spectral coherences. -/
def synthBeat (B : Site L → Site L → ℂ) (x k : Site L) : ℂ :=
  ∑ q, torusChar L (q + q) x * B k q

/-- Wigner readout in the Fourier normalization of C19 packet synthesis. -/
def wigner (a : PacketMode L → ℂ) (j : Fin 2) (x k : Site L) : ℂ :=
  synthBeat L (coherence L a j) x k

private theorem character_both_neg (k x : Site L) :
    torusChar L (-k) (-x) = torusChar L k x := by
  simp [torusChar]

private theorem kernel_character (k q x y : Site L) :
    torusChar L (k + k) y * torusChar L (q + q) x =
      torusChar L (k + q) (x + y) * conj (torusChar L (k - q) (x - y)) := by
  have ha : k + q + (k - q) = k + k := by abel
  have hb : k + q + -(k - q) = q + q := by abel
  calc
    _ = (torusChar L (k + q) y * torusChar L (k - q) y) *
        (torusChar L (k + q) x * torusChar L (-(k - q)) x) := by
      rw [← character_add_label, ← character_add_label, ha, hb]
    _ = _ := by
      rw [character_conj_label, sub_eq_add_neg x y, AddChar.map_add_eq_mul,
        AddChar.map_add_eq_mul, character_both_neg]
      ring

/-- The inverse momentum Fourier transform of Wigner data yields the literal
two-point matter kernel at the specified site midpoint. -/
theorem wigner_site_kernel (ho : Odd L) (a : PacketMode L → ℂ)
    (j : Fin 2) (x y : Site L) :
    ∑ k, torusChar L (k + k) y * wigner L a j x k =
      synthesis L a j (x + y) * conj (synthesis L a j (x - y)) := by
  unfold wigner synthBeat coherence
  simp_rw [Finset.mul_sum]
  let f (p : Site L × Site L) :=
    (torusChar L p.1 (x + y) * a (p.1,j)) * conj (torusChar L p.2 (x - y) * a (p.2,j))
  let g (p : Site L × Site L) := torusChar L (p.1 + p.1) y *
    (torusChar L (p.2 + p.2) x * (a (p.1 + p.2,j) * conj (a (p.1 - p.2,j))))
  change (∑ k, ∑ q, g (k,q)) = _
  rw [← Fintype.sum_prod_type g]
  have hh : (∑ p, g p) = ∑ p, f p := by
    refine Fintype.sum_equiv (endpoints L ho) _ _ (fun p => ?_)
    change g p = (torusChar L (p.1 + p.2) (x + y) * a (p.1 + p.2,j)) *
      conj (torusChar L (p.1 - p.2) (x - y) * a (p.1 - p.2,j))
    unfold g
    rw [← mul_assoc, kernel_character L, map_mul]
    ring
  rw [hh, Fintype.sum_prod_type]
  unfold f synthesis
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]


/-- Summing over mean momentum recovers the literal site intensity. -/
theorem wigner_position_marginal (ho : Odd L) (a : PacketMode L → ℂ) (j : Fin 2)
    (x : Site L) :
    ∑ k, wigner L a j x k = (normSq (synthesis L a j x) : ℂ) := by
  simpa only [AddChar.map_zero_eq_one, one_mul, add_zero, sub_zero, Complex.mul_conj]
    using wigner_site_kernel L ho a j x 0

/-- Spatial averaging leaves exactly the power spectrum. The unnormalized
sum includes the volume factor inherited from the finite character basis. -/
theorem wigner_momentum_marginal (ho : Odd L) (a : PacketMode L → ℂ) (j : Fin 2)
    (k : Site L) :
    ∑ x, wigner L a j x k = (Fintype.card (Site L) : ℂ) * normSq (a (k, j)) := by
  classical
  unfold wigner synthBeat
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, character_sum]
  have hd (q : Site L) : q + q = 0 ↔ q = 0 := by
    simpa only [add_zero] using
      (show q + q = 0 + 0 ↔ q = 0 from (doubling_injective L ho).eq_iff)
  simp_rw [hd, ite_mul, zero_mul]
  simp [coherence, Complex.mul_conj]

/-- Odd-torus Wigner values are real, even when the native amplitudes are complex. -/
theorem wigner_conj (a : PacketMode L → ℂ) (j : Fin 2) (x k : Site L) :
    conj (wigner L a j x k) = wigner L a j x k := by
  unfold wigner synthBeat coherence
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg (Site L)) _ _ (fun q => ?_)
  change conj (torusChar L (q + q) x * (a (k + q, j) * conj (a (k - q, j)))) =
    torusChar L (-q + -q) x * (a (k + -q, j) * conj (a (k - -q, j)))
  rw [map_mul, map_mul, Complex.conj_conj, character_conj_label, neg_add]
  rw [sub_neg_eq_add, ← sub_eq_add_neg k q]
  ac_rfl

end
end C19Wigner
