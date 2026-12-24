/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DPRoutePolynomial

/-! # Source-to-register polynomial for gate-complete physical DP traffic -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding Resource Resource.Binary InnerScan Finset Polynomial

/-- Row input padding is a separate one-time operation, not a free
representation conversion. -/
noncomputable def routedNativePolynomial (M prec k R : ℕ) : ℕ[X] :=
  let q : ℕ[X] := (2 * (X + 1)) ^ M
  let p := 2 * (C prec * q)
  let h := p + q * (C R * p) + 1
  C R * ((2 * p + 1) * (2 * h + 1)) + routePolynomial M prec k R

/-- Result and measured effort against the exact numerical physical-source
implementation, on any inputs. Positivity is needed only downstream for
statistical *correctness*, not for equivalence of these two programs. -/
theorem routedNative_poly {R k : ℕ} (M prec D B : ℕ) (boxes : Fin R → Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :
    let L := geom M D;
    let p := 2 * (prec * L)
    let out := sourceRouted L p B boxes blank read
    out.1 = (Parameter.sourceDP L p B boxes blank read).1 ∧
      out.2 ≤ (routedNativePolynomial M prec k R).eval D :=
  by
  intro L p out
  let H := jointWidth p L R
  let rows := Vector.ofFn fun j : Fin R => rowCircuit (Parameter.boxCells (boxes j) p B)
  let a := Vector.ofFn fun j : Fin R => SiteArray.build (fun i => pad H (rows[j].rows.get i))
  have ha (j : Fin R) (i : Sites p) : (a[j].get i).length ≤ H := by simp [a, (pad_spec ..).1]
  have all :=
    routeDP_spec L H (by dsimp [H, jointWidth]; omega) blank read (fun j => a[j].get) ha L
      le_rfl
  let q := (2 * (D + 1)) ^ M
  let bp := 2 * (prec * q); let hp := bp + q * (R * bp) + 1
  have lq : L ≤ q :=
    Nat.lt_two_pow_self.le.trans (alphabet_bound_geom (M := M) (d := D) (w := L) le_rfl)
  have ps : p ≤ bp := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lq)
  have hh : H ≤ hp :=
    Nat.add_le_add_right (Nat.add_le_add ps (Nat.mul_le_mul lq (Nat.mul_le_mul_left _ ps))) 1
  have copy : R * ((2 * p + 1) * (2 * H + 1)) ≤ R * ((2 * bp + 1) * (2 * hp + 1)) := by gcongr
  have v :
    (routeDP L H blank read (fun j => a[j].get) L).2 ≤
      routeFee L k p H R (nativeAlphabet L k).size :=
    all.2.2
  refine
    ⟨all.1, (Nat.add_le_add copy (v.trans (nativeRouteFee_poly M prec k R D))).trans_eq ?_⟩
  dsimp only [q, hp, bp]
  simp only [routedNativePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
    Polynomial.eval_one]
end C200.Coding.InnerBits
