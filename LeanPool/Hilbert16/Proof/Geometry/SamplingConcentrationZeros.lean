/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingData

/-! The exact real zero set of the source concentration polynomial, §2.3 lines 224–227.
DAG node `G04Z_ConcentrationZeros`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- The source polynomial is nonnegative everywhere and vanishes precisely at the prescribed
samples. Source: §2.3 lines 224–227. Proof: evaluation commutes with coordinate lifts and
finite products. Each of the three nonnegative square sums vanishes iff both of its
summands vanish. The height products vanish iff the height is a prescribed row, and the
last square sum vanishes iff x=0 and y=c₀. This proof includes all real points, not just
boundary points, and is valid also for empty A rows.
-/
theorem samplingConcentrationZeros (s : ℕ) (p : ℝ × ℝ) :
    0 ≤ MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2) (Z s) ∧
    (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2) (Z s) = 0 ↔
      p ∈ samples s) := by
  classical
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then p.1 else p.2
  have heval (P : Polynomial ℝ) (i : Fin 2) :
      MvPolynomial.eval v (P.eval₂ MvPolynomial.C (MvPolynomial.X i)) = P.eval (v i) := by
    have hc : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℝ := by
      ext a
      simp
    rw [Polynomial.hom_eval₂, hc, MvPolynomial.eval_X]
    rfl
  have hq : MvPolynomial.eval v (qPolynomial s) = q s p.1 := by
    simp [qPolynomial, heval, v, q, f, div_eq_mul_inv, mul_comm]
  have hA : MvPolynomial.eval v (APolynomial s) = A s p := by
    simp [APolynomial, hq, v, A]
  have hB : MvPolynomial.eval v (BPolynomial s) = B s p := by
    simp [BPolynomial, hq, heval, v, B, H]
  have hC : MvPolynomial.eval v CPolynomial = C p := by
    simp [CPolynomial, v, C]
  have hUA : MvPolynomial.eval v (heightProductA s) = 0 ↔ ∃ i, p.2 = d s i := by
    simp [heightProductA, v, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hUB : MvPolynomial.eval v (heightProductB s) = 0 ↔ ∃ i, p.2 = e s i := by
    simp [heightProductB, v, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hsq (x y : ℝ) : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩
      norm_num
  change 0 ≤ MvPolynomial.eval v (Z s) ∧
    (MvPolynomial.eval v (Z s) = 0 ↔ p ∈ samples s)
  simp only [Z, PerturbationFamily.concentrationPolynomial, map_mul, map_add, map_pow,
    MvPolynomial.eval_X, hA, hB, hC]
  constructor
  · positivity
  · simp only [mul_eq_zero, hsq, hUA, hUB, v, ↓reduceIte,
      samples, samplesA, samplesB, samplesC, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, C, sub_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl ⟨h.2, h.1⟩)
      · exact Or.inl (Or.inr ⟨h.2, h.1⟩)
      · exact Or.inr (Prod.ext h.2 h.1.symm)
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl ⟨h.2, h.1⟩)
      · exact Or.inl (Or.inr ⟨h.2, h.1⟩)
      · exact Or.inr ⟨(congrArg Prod.snd h).symm, congrArg Prod.fst h⟩

end Hilbert16.SamplingData
