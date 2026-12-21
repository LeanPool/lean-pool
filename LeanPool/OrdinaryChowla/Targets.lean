/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Consequences

/-! # Passing from the shift statement to the comparison targets -/

public section
open Filter ArithmeticFunction
open scoped Topology
namespace Chowla.ShiftChowla

/-- Any pattern of signs at distinct shifts has the predicted natural density. -/
theorem target_patterns (h : Chowla.ShiftChowla) (s : Finset ℕ) (hs : s.Nonempty) (ε : ℕ → ℤ)
    (hε : ∀ h ∈ s, ε h = 1 ∨ ε h = -1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => ∀ h ∈ s, liouville (n + 1 + h) = ε h).card : ℝ) /
        (N : ℝ)) atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) := by
  have hv : ∀ i ∈ s, (ε i : ℝ) = 1 ∨ (ε i : ℝ) = -1 := by
    intro i hi
    rcases hε i hi with ht | ht <;> simp [ht]
  simpa only [patternDensity, L, Int.cast_inj] using
    h.patternChowla s hs (fun i => (ε i : ℝ)) hv

/-- The affine form, with a fixed periodic weight, optional odd Möbius powers in place
of Liouville factors and any number of additional positive even Möbius powers.
The k main forms have pairwise distinct rational roots. The extra m forms are unrestricted
apart from having positive leading coefficients. -/
theorem target_affine (h : Chowla.ShiftChowla) {k m : ℕ} (hk : 0 < k)
    (a : Fin k → ℕ) (b : Fin k → ℤ)
    (ha : ∀ i, 0 < a i)
    (hab : ∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i)
    (s : Finset (Fin k)) (r : Fin k → ℕ) (hr : ∀ i ∈ s, Odd (r i))
    (a' : Fin m → ℕ) (b' : Fin m → ℤ) (ha' : ∀ j, 0 < a' j)
    (e : Fin m → ℕ) (he : ∀ j, Even (e j)) (hepos : ∀ j, 0 < e j)
    (c : ℕ → ℂ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, c (n + 1) *
        (∏ i, if i ∈ s then
          (moebius (((a i : ℤ) * (n + 1 : ℕ) + b i).toNat) : ℂ) ^ r i
        else (liouville (((a i : ℤ) * (n + 1 : ℕ) + b i).toNat) : ℂ)) *
        ∏ j, (moebius (((a' j : ℤ) * (n + 1 : ℕ) + b' j).toNat) : ℂ) ^ e j) /
      (N : ℂ)) atTop (𝓝 0) := by
  let f (n : ℕ) :=
    (∏ i, if i ∈ s then Mobius (((a i : ℤ) * n + b i).toNat) ^ r i
    else L (((a i : ℤ) * n + b i).toNat)) *
      ∏ j, Mobius (((a' j : ℤ) * n + b' j).toNat) ^ e j
  have hf : PeriodicOrthogonal f := by
    intro u p hp hu
    simpa only [f, mul_assoc] using h.affine.mobius_int hk a b ha hab s r hr a' b' ha' e he hepos
      u p hp hu
  simpa only [f, Mobius, L, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
    Complex.ofReal_intCast, apply_ite Complex.ofReal, mul_assoc] using hf.complex c d hd hc

end Chowla.ShiftChowla
