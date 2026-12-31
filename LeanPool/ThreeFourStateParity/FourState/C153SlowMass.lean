/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153SlowRateStats
/-! # Exact endpoint-mass realization of the slow law and its repeated powers -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.SlowParity

open FastSmoothing IntegerSmoothing

/-- Fixing the right convolution factor gives a bounded linear operator. -/
def convFixedRight (g : Mass) : Mass →L[ℝ] Mass :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ conv f g
      map_add' f h := by
        ext x
        simp only [FunLike.coe_add, Pi.add_apply, conv_apply, add_mul]
        have hs (f : Mass) : Summable (fun a : ℤ ↦ f a * g (x - a)) := by
          apply Summable.of_norm
          have hb : HasSum (fun a : ℤ ↦ ‖f a‖) ‖f‖ := by
            simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) f
          apply (hb.mul_right ‖g‖).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
          intro a
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) g _) (norm_nonneg _)
        exact (hs f).tsum_add (hs h)
      map_smul' r f := by
        ext x
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          conv_apply, mul_assoc, tsum_mul_left] }
    ‖g‖ (fun f ↦ (norm_conv_le f g).trans_eq (mul_comm _ _))

@[simp] theorem convFixedRight_apply (g f : Mass) : convFixedRight g f = conv f g := rfl

theorem conv_atom_add (a b : ℤ) : conv (atom a) (atom b) = atom (a + b) := by
  ext x
  rw [conv_apply, tsum_eq_single a]
  · have h : x - a = b ↔ x = a + b := by omega
    simp [h]
  · intro c hc
    simp [hc]

namespace PathLaw

/-- Exact probability measure of the natural-valued path on the whole
integer lattice; each observation contributes its true Dirac mass. -/
def pushMass {ι : Type*} (P : PathLaw ι) : Mass :=
  ∑' i, P.weight i • atom (P.value i : ℤ)

theorem pushMass_hasSum {ι : Type*} (P : PathLaw ι) :
    HasSum (fun i ↦ P.weight i • atom (P.value i : ℤ)) P.pushMass := by
  apply (Summable.of_norm ?_).hasSum
  simpa only [norm_smul, norm_atom, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (P.nonneg _)] using P.total.summable

/-- Exact coordinate mass of the atom mixture. -/
theorem pushMass_at {ι : Type*} (P : PathLaw ι) (x : ℤ) :
    HasSum (fun i ↦ P.weight i * atom (P.value i : ℤ) x) (P.pushMass x) := by
  let E := lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 1 x
  exact P.pushMass_hasSum.mapL E

theorem pushMass_zero_of_neg {ι : Type*} (P : PathLaw ι) {x : ℤ} (hx : x < 0) :
    P.pushMass x = 0 := by
  rw [← (P.pushMass_at x).tsum_eq]
  have h (i : ι) : x ≠ (P.value i : ℤ) := by omega
  simp [h]

/-- Actual convolution is exactly realized by the independent product path.
The proof is in ℓ¹ and does not redefine the endpoint convolution. -/
theorem pushMass_seq {ι κ : Type*} (P : PathLaw ι) (Q : PathLaw κ) :
    (P.seq Q).pushMass = conv P.pushMass Q.pushMass := by
  have hp : HasSum (fun i ↦ P.weight i • conv (atom (P.value i : ℤ)) Q.pushMass)
      (conv P.pushMass Q.pushMass) := by
    simpa only [map_smul, convFixedRight_apply] using P.pushMass_hasSum.mapL
      (convFixedRight Q.pushMass)
  have hpair := (P.seq Q).pushMass_hasSum
  have hr (i : ι) : HasSum
      (fun j : κ ↦ (P.seq Q).weight (i, j) • atom ((P.seq Q).value (i, j) : ℤ))
      (P.weight i • conv (atom (P.value i : ℤ)) Q.pushMass) := by
    have h := (Q.pushMass_hasSum.mapL (convFixedRight (atom (P.value i : ℤ)))).const_smul
      (P.weight i)
    convert h using 1
    · funext j
      simp only [PathLaw.seq, Nat.cast_add, map_smul, convFixedRight_apply,
        conv_atom_add, smul_smul]
      rw [add_comm]
    · rw [convFixedRight_apply, conv_comm]
  exact (HasSum.prod_fiberwise hpair hr).unique hp

/-- The Poisson bit path mass is the same law used in the marked semigroup. -/
theorem pushMass_poisson (r : ℝ≥0) : (poisson r).pushMass = slowLawAtRate r := by
  have hr (n : ℕ) : HasSum
      (fun b : Bool ↦ (poisson r).weight (n, b) • atom ((poisson r).value (n, b) : ℤ))
      ((poissonNat r n / 2) •
        (atom (displacement false n : ℤ) + atom (displacement true n : ℤ))) := by
    convert hasSum_fintype
      (fun b : Bool ↦ (poisson r).weight (n, b) • atom ((poisson r).value (n, b) : ℤ)) using 1
    simp [poisson, smul_add, add_comm]
  exact (HasSum.prod_fiberwise (poisson r).pushMass_hasSum hr).tsum_eq.symm

/-- The path-law moment also holds on the actual endpoint mass alone.
Absolute convergence is proved by grouping each path's single atom. -/
theorem Moment.pushMass_hasSum {ι : Type*} {P : PathLaw ι} {F : ℕ → ℝ} {u : ℝ}
    (h : P.Moment F u) :
    HasSum (fun x : ℤ ↦ P.pushMass x * F x.toNat) u := by
  classical
  let G (j : ι × ℤ) := P.weight j.1 * atom (P.value j.1 : ℤ) j.2 * F j.2.toNat
  have hNorm (i : ι) : HasSum (fun x : ℤ ↦ ‖G (i, x)‖)
      ‖P.weight i * F (P.value i)‖ := by
    convert (hasSum_ite_eq ((P.value i : ℕ) : ℤ) ‖P.weight i * F (P.value i)‖) using 1
    funext x
    by_cases hx : x = (P.value i : ℤ)
    · subst x; simp [G]
    · simp [G, hx]
  have hG : Summable (fun j : ι × ℤ ↦ ‖G j‖) := by
    apply (summable_prod_of_nonneg (fun j ↦ norm_nonneg (G j))).mpr
    refine ⟨fun i ↦ (hNorm i).summable, ?_⟩
    simp_rw [fun i ↦ (hNorm i).tsum_eq]
    exact h.summable.norm
  have hrow (i : ι) : HasSum (fun x : ℤ ↦ G (i, x)) (P.weight i * F (P.value i)) := by
    convert hasSum_ite_eq (P.value i : ℤ) (P.weight i * F (P.value i)) using 1
    funext x
    by_cases hx : x = (P.value i : ℤ)
    · subst x; simp [G]
    · simp [G, hx]
  have hval := (HasSum.prod_fiberwise hG.of_norm.hasSum hrow).unique h
  have hg' : HasSum (fun j : ℤ × ι ↦ G (j.2, j.1)) u := by
    exact (Equiv.prodComm ℤ ι).hasSum_iff.mpr (hval ▸ hG.of_norm.hasSum)
  exact HasSum.prod_fiberwise hg' (fun x ↦ (P.pushMass_at x).mul_right (F x.toNat))

end PathLaw

/-- The actual ℓ¹ time-one convolution power. -/
def oneStepPower : ℕ → Mass
  | 0 => atom 0
  | n + 1 => conv (oneStepPower n) (slowLaw 1)

theorem timePath_mass (n : ℕ) : (timePath n).pushMass = slowLaw (n : ℝ≥0) := by
  rw [timePath, PathLaw.pushMass_poisson, slowLaw, mul_comm (n : ℝ≥0) slowRate]

theorem repeatedPath_mass (n : ℕ) : (repeatedPath n).pushMass = oneStepPower n := by
  induction n with
  | zero => simp [repeatedPath, PathLaw.power, PathLaw.zero, PathLaw.pushMass, oneStepPower]
  | succ n ih =>
    change ((repeatedPath n).seq (PathLaw.poisson slowRate)).pushMass = _
    rw [PathLaw.pushMass_seq, ih, PathLaw.pushMass_poisson, oneStepPower]
    simp only [slowLaw, mul_one]

/-- (D.2) parity-class cancellation for the actual endpoint masses, not merely
the exponential scalar samples. -/
theorem D2_actual_parity_cancellation (n : ℕ) (b : Bool) :
    let q := (-Real.exp (-Real.pi)) ^ n
    let mass := (1 + (if b then 1 else -1) * q) / 2
    let first := Real.pi * n / 4
    let α := slowLaw (n : ℝ≥0)
    let γ := oneStepPower n
    HasSum (fun x : ℤ ↦ α x * classMassTest b x.toNat) mass ∧
    HasSum (fun x : ℤ ↦ γ x * classMassTest b x.toNat) mass ∧
    HasSum (fun x : ℤ ↦ α x * classFirstTest b x.toNat) first ∧
    HasSum (fun x : ℤ ↦ γ x * classFirstTest b x.toNat) first := by
  obtain ⟨ha, hb, hc, hd⟩ := D2_class_cancellation n b
  simpa only [timePath_mass, repeatedPath_mass] using
    (And.intro ha.pushMass_hasSum (And.intro hb.pushMass_hasSum
      (And.intro hc.pushMass_hasSum hd.pushMass_hasSum)))

end C153.SlowParity
