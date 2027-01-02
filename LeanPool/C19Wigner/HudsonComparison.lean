/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Wigner.Negativity
public import LeanPool.DiscreteHudson

/-!
# Native Wigner readout and the discrete Hudson theorem

The imported independent formalization by Zayn Blore (Apache-2.0),
upstream 4f57f08b9ccbf907e3cde2556a053440a00c07de, proves Gross's
discrete Hudson theorem. The native synthesis has its own Fourier
normalization. The following comparison uses the actual site kernel
and independent character orthogonality; it does not assume any
measurement or physical preparation.
-/

@[expose] public section

open LeanDirac C19SpeedLimit Complex ComplexConjugate
open scoped ComplexOrder

namespace C19Wigner

noncomputable section

variable (L : ℕ) [NeZero L]

omit [NeZero L] in
private theorem hudson_half_double (ho : Odd L) (ξ : Site L) :
    ((2 : ZMod L)⁻¹ • ξ) + ((2 : ZMod L)⁻¹ • ξ) = ξ := by
  funext i
  change (2 : ZMod L)⁻¹ * ξ i + (2 : ZMod L)⁻¹ * ξ i = ξ i
  rw [← two_mul, ← mul_assoc, DiscreteHudson.two_mul_inv_two ho, one_mul]

private theorem hudson_character_convolve (ho : Odd L) (k p ξ : Site L) :
    ZMod.stdAddChar (k ⬝ᵥ ξ) * torusChar L (p + p) (-((2 : ZMod L)⁻¹ • ξ)) =
      ZMod.stdAddChar ((k - p) ⬝ᵥ ξ) := by
  change ZMod.stdAddChar (k ⬝ᵥ ξ) *
      ZMod.stdAddChar (∑ i : Fin 3, (p + p) i * (-((2 : ZMod L)⁻¹ • ξ)) i) =
    ZMod.stdAddChar ((k - p) ⬝ᵥ ξ)
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := congrFun (hudson_half_double L ho ξ) i
  change (2 : ZMod L)⁻¹ * ξ i + (2 : ZMod L)⁻¹ * ξ i = ξ i at hi
  change k i * ξ i + (p i + p i) * (-((2 : ZMod L)⁻¹ * ξ i)) =
    (k i - p i) * ξ i
  linear_combination -(p i) * hi

private theorem hudson_site_kernel (ho : Odd L) (a : PacketMode L → ℂ)
    (j : Fin 2) (x ξ : Site L) :
    star (synthesis L a j (x + (2 : ZMod L)⁻¹ • ξ)) *
      synthesis L a j (x - (2 : ZMod L)⁻¹ • ξ) =
        ∑ p, torusChar L (p + p) (-((2 : ZMod L)⁻¹ • ξ)) * wigner L a j x p := by
  rw [wigner_site_kernel L ho]
  change conj (synthesis L a j (x + (2 : ZMod L)⁻¹ • ξ)) *
      synthesis L a j (x - (2 : ZMod L)⁻¹ • ξ) =
    synthesis L a j (x + -((2 : ZMod L)⁻¹ • ξ)) *
      conj (synthesis L a j (x - -((2 : ZMod L)⁻¹ • ξ)))
  rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- The independently defined discrete Wigner function of the synthesized
native component equals the native readout, with physical phase-space
labels ordered as momentum, position in Hudson's convention. -/
theorem native_wigner_eq_hudson (ho : Odd L) (a : PacketMode L → ℂ)
    (j : Fin 2) (x k : Site L) :
    DiscreteHudson.wigner (synthesis L a j) (k, x) = wigner L a j x k := by
  classical
  rw [DiscreteHudson.wigner_eq ho]
  calc
    _ = ((L : ℂ) ^ 3)⁻¹ *
        ∑ ξ : Site L, ∑ p : Site L,
          ZMod.stdAddChar ((k - p) ⬝ᵥ ξ) * wigner L a j x p := by
      congr 1
      apply Finset.sum_congr rfl
      intro ξ _
      rw [hudson_site_kernel L ho a j x ξ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [← mul_assoc, hudson_character_convolve L ho k p ξ]
    _ = ((L : ℂ) ^ 3)⁻¹ * ((L : ℂ) ^ 3 * wigner L a j x k) := by
      rw [Finset.sum_comm]
      congr 1
      calc
        _ = ∑ p : Site L, if p = k then (L : ℂ) ^ 3 * wigner L a j x p else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.sum_mul, DiscreteHudson.sum_char_dot']
          by_cases hp : p = k
          · subst p
            simp
          · have hne : k - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
            simp [hne, hp]
        _ = _ := by simp
    _ = _ := by
      have hz : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
      rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]

/-- The exact native readout is everywhere nonnegative iff the synthesized
component is a stabilizer state in the independent finite-dimensional model. -/
theorem native_wigner_nonneg_iff_stabilizer (ho : Odd L) (a : PacketMode L → ℂ)
    (j : Fin 2) :
    (∀ x k, 0 ≤ wigner L a j x k) ↔
      DiscreteHudson.IsStabilizerState (synthesis L a j) := by
  rw [← DiscreteHudson.discrete_hudson ho (synthesis L a j)]
  constructor
  · rintro h ⟨k,x⟩
    rw [native_wigner_eq_hudson L ho]
    exact h x k
  · intro h x k
    rw [← native_wigner_eq_hudson L ho]
    exact h (k,x)

/-- The already-proved negative native readout witness supplies one initial
period-three packet whose first synthesized component lies outside the
independent stabilizer class at every committed tick. -/
theorem period_three_nonstabilizer {h : ℝ} (hs : StableBand h) :
    ∃ a : PacketMode 3 → ℂ, ∀ n : ℕ,
      ¬ DiscreteHudson.IsStabilizerState
        (synthesis 3 (modeAt h (packetRates 3) a n) 0) := by
  obtain ⟨a, ha⟩ := period_three_negativity hs
  refine ⟨a, fun n hstab => ?_⟩
  obtain ⟨x,k,hneg⟩ := ha n
  have hp := (native_wigner_nonneg_iff_stabilizer 3 (by decide)
    (modeAt h (packetRates 3) a n) 0).2 hstab x k
  have hr := (Complex.nonneg_iff.mp hp).1
  linarith

end
end C19Wigner
