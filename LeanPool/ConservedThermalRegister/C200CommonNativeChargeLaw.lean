/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ResidueLaw
public import LeanPool.ConservedThermalRegister.CarryEncoding
public import LeanPool.ConservedThermalRegister.GaussianLaw
public import LeanPool.ConservedThermalRegister.ThermalOrigin
public import LeanPool.ConservedThermalRegister.IntegerOriginBound

/-! # Exact equality of the two native C200 charge-law representations -/

@[expose] public section

noncomputable section
open Finset U3
open scoped ENNReal
namespace C200.NativeChargeJoin
open C200.Entropy.Pulse C200.Physical

/-- Exact product of fibers for the actual full integer site product. The
finite residue reduction is only a readback; no input is truncated. -/
theorem residue_product_push (w : ℤ → ℝ≥0∞) (d n : ℕ) (y : Fin n → G d) :
    epush (rawIntegerMass w) (fun x : Fin n → ℤ => fun i => (x i : G d)) y =
      ∏ i, epush w (fun z : ℤ => (z : G d)) (y i) :=
  by
  classical
    induction n with
  | zero =>
    let x₀ : Fin 0 → ℤ := fun i => i.elim0
    unfold epush
    rw [tsum_eq_single x₀]
    · have hy : (fun i : Fin 0 => (x₀ i : G d)) = y := Subsingleton.elim _ _
      simp [hy, rawIntegerMass]
    · intro x hx
      exact (hx (Subsingleton.elim _ _)).elim
  | succ n ih =>
    let tail : Fin n → G d := fun i => y i.succ
    have readback (z : ℤ) (x : Fin n → ℤ) :
      (fun i : Fin (n + 1) => ((Fin.cons (α := fun _ => ℤ) z x i : ℤ) : G d)) = y ↔
        (z : G d) = y 0 ∧ (fun i : Fin n => (x i : G d)) = tail :=
      by
      constructor
      · intro h
        exact
          ⟨by simpa using congrFun h 0,
            funext fun i => by simpa [tail] using congrFun h i.succ⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using h0
        · simpa [tail] using congrFun ht j
    have split (z : ℤ) (x : Fin n → ℤ) :
      rawIntegerMass w (Fin.cons (α := fun _ => ℤ) z x) = w z * rawIntegerMass w x := by
      simp [rawIntegerMass, Fin.prod_univ_succ]
    have hf (z : ℤ) (x : Fin n → ℤ) :
      (if (fun i : Fin (n + 1) => ((Fin.cons (α := fun _ => ℤ) z x i : ℤ) : G d)) = y then
          rawIntegerMass w (Fin.cons (α := fun _ => ℤ) z x)
        else 0) =
        (if (z : G d) = y 0 then w z else 0) *
          (if (fun i : Fin n => (x i : G d)) = tail then rawIntegerMass w x else 0) :=
      by
      by_cases hz : (z : G d) = y 0
      · by_cases ht : (fun i : Fin n => (x i : G d)) = tail
        · have he := (readback z x).mpr ⟨hz, ht⟩
          simp only [ite_eq_left he, ite_eq_left hz, ite_eq_left ht, split]
        · have he := fun h => ht ((readback z x).mp h).2
          simp only [ite_eq_right he, ite_eq_left hz, ite_eq_right ht, mul_zero]
      · by_cases ht : (fun i : Fin n => (x i : G d)) = tail
        · have he := fun h => hz ((readback z x).mp h).1
          simp only [ite_eq_right he, ite_eq_right hz, ite_eq_left ht, zero_mul]
        · have he := fun h => hz ((readback z x).mp h).1
          simp only [ite_eq_right he, ite_eq_right hz, ite_eq_right ht, mul_zero]
    rw [Fin.prod_univ_succ, ← ih tail]
    unfold epush
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).tsum_eq _, tsum_prod']
    simp only [Fin.consEquiv_apply]
    let a : ℤ → ℝ≥0∞ := fun z => if (z : G d) = y 0 then w z else 0
    let b : (Fin n → ℤ) → ℝ≥0∞ := fun x =>
      if (fun i : Fin n => (x i : G d)) = tail then rawIntegerMass w x else 0
    calc
      _ = ∑' z : ℤ, ∑' x : Fin n → ℤ, a z * b x :=
        by
        apply tsum_congr
        intro z
        apply tsum_congr
        intro x
        by_cases h :
          (fun i : Fin (n + 1) => ((Fin.cons (α := fun _ => ℤ) z x i : ℤ) : G d)) = y
        · simpa [a, b, h] using hf z x
        · simpa [a, b, h] using hf z x
      _ = ∑' z : ℤ, a z * (∑' x : Fin n → ℤ, b x) := by
        exact tsum_congr (fun _ => ENNReal.tsum_mul_left)
      _ = (∑' z : ℤ, a z) * (∑' x : Fin n → ℤ, b x) := ENNReal.tsum_mul_right
      _ = _ := by
        apply congrArg₂ (fun left right : ℝ≥0∞ => left * right)
        · apply tsum_congr
          intro z
          by_cases h : (z : G d) = y 0
          · simp [a, h]
          · simp [a, h]
        · apply tsum_congr
          intro x
          by_cases h : (fun i : Fin n => (x i : G d)) = (fun i => y i.succ)
          · simp [b, tail, h]
          · simp [b, tail, h]

/-- The printed address Q factors through independent site residue reduction
at the original depth, with the same U3 weights and native representatives. -/
private theorem residue_determines_Q {d : ℕ} (x : Fin d → ℤ) :
    Q x = Q (fun i => rep ((x i : ℤ) : G d)) :=
  by
  rw [← blockValue_Q, ← blockValue_Q]
  unfold blockValue
  apply Finset.sum_congr rfl
  intro i _
  simp [rep]

/-- P1's exact periodized real register law is P6's full countable charge
law read back into the reals, for the same normalized original site law. -/
theorem registerLaw_eq_chargeMass (w : ℤ → ℝ≥0∞) (hw : ∑' z, w z = 1) (d : ℕ) :
    registerLaw d (fun z => (w z).toReal) = chargeMass w d := by
  classical
  let f : ℤ → G d := fun z => (z : G d)
  let red : (Fin d → ℤ) → (Fin d → G d) := fun x i => f (x i)
  let read : (Fin d → G d) → G d := fun a => Q (fun i => rep (a i))
  let v : (Fin d → G d) → ℝ≥0∞ := epush (rawIntegerMass w) red
  have hQ : Q (d := d) = read ∘ red := funext (residue_determines_Q (d := d))
  have fin_w (z : ℤ) : w z ≠ ∞ :=
    by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← hw]
    exact le_tsum w z
  have fin_fiber (a : G d) : epush w f a ≠ ∞ :=
    by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← hw]
    unfold epush
    apply tsum_le_tsum
    intro z
    by_cases hz : f z = a <;> simp [hz]
  have hv (a : Fin d → G d) : v a = ∏ i, epush w f (a i) := residue_product_push w d d a
  have fin_v (a : Fin d → G d) : v a ≠ ∞ := by
    rw [hv]
    exact ENNReal.prod_ne_top fun i _ => fin_fiber (a i)
  have period (a : G d) : (epush w f a).toReal = periodMass d (fun z => (w z).toReal) a :=
    by
    unfold epush periodMass
    rw [ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro z
      by_cases hz : (z : G d) = a <;> simp [f, hz]
    · intro z
      split
      · exact fin_w z
      · exact ENNReal.zero_ne_top
  funext g
  have hp : integerCharge w d g = epush v read g :=
    by
    unfold integerCharge
    rw [hQ, ← epush_comp]
  rw [chargeMass, hp]
  unfold registerLaw iidCharge epush
  rw [tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases he : Q (fun i => rep (a i)) = g
    · simp only [read, ite_eq_left he, hv, ENNReal.toReal_prod, period]
    · simp [read, he]
  · intro a _
    split
    · exact fin_v a
    · exact ENNReal.zero_ne_top

/-- At the frozen positive physical temperature, GaussianLaw uses exactly
the positive normalized ThermalOrigin input law after reading the mass as
a real number. The result is pointwise on the whole integer lattice. -/
theorem thermal_toReal_eq_gLaw (u T : ℝ) (tp : 0 < T) :
    (fun z => (thermalSite u T z).toReal) = gLaw (1 / (2 * T)) u :=
  by
  have he : boltzmann u T = gWeight (1 / (2 * T)) u :=
    by
    funext z
    unfold boltzmann gWeight
    congr 1
    ring
  funext z
  unfold thermalSite
  have hq : 0 ≤ boltzmann u T z / ∑' j, boltzmann u T j :=
    by
    apply div_nonneg
    · unfold boltzmann
      exact (Real.exp_pos _).le
    · exact (partition_pos u tp).le
  rw [ENNReal.toReal_ofReal hq]
  unfold gLaw
  rw [he]

/-- Literal common native distribution used by the two results, on all
register depths and the unchanged Gaussian coefficients. -/
theorem thermal_registerLaw_eq_chargeMass (u T : ℝ) (tp : 0 < T) (d : ℕ) :
    registerLaw d (gLaw (1 / (2 * T)) u) = chargeMass (thermalSite u T) d :=
  by
  rw [← thermal_toReal_eq_gLaw u T tp]
  exact registerLaw_eq_chargeMass (thermalSite u T) (thermalSite_norm u tp) d

end C200.NativeChargeJoin
