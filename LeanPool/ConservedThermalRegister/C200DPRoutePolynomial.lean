/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DPRoutedLoop
public import LeanPool.ConservedThermalRegister.C200SourceDP

/-! # Real physical Gaussian bit rows routed through an original-depth polynomial address circuit -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding Resource Resource.Binary InnerScan Finset Polynomial

/-- Monotone arithmetic expression charging every table row, original finite
state label, ROM tree, scalar coordinate, bit multiply, and result write. -/
def routeFee {A : Type*} [CommSemiring A] (L k p H R S : A) : A :=
  let offset :=
    (7 * L + 3 + L * (11 * L + 5)) + (13 * L + 3) + (L * (6 * (3 * L) + 1) + 2 * L + 1) +
          2 * L +
        1 +
      (k + 1) * (9 * L + 1)
  let fetch :=
    offset + (k + 1) * (9 * L + 1) + 4 * ((k + 1) * L) + 1 + (H * (8 * S + 2) + 3 * H + 1)
  let mac := H * (6 * (3 * H) + 1) + 6 * (3 * H) + H + 1
  let cell := (2 * p + 1) * mac + (2 * p + 1) * (fetch + 2 * H + 1) + H + 1
  S * (2 * ((k + 1) * L) + H + 1) + L * (R * (S * cell))

/-- All dimensions of the source implementation except constants are
replaced by genuine polynomials in original unblocked depth. -/
noncomputable def routePolynomial (M prec k R : ℕ) : ℕ[X] :=
  let q : ℕ[X] := (2 * (X + 1)) ^ M
  let s : ℕ[X] := (2 * (X + 1)) ^ (M * (k + 1))
  let p := 2 * (C prec * q)
  let h := p + q * (C R * p) + 1
  routeFee q (C k) p h (C R) s

theorem nativeRouteFee_poly (M prec k R D : ℕ) :
    let L := geom M D;
    let p := 2 * (prec * L);
    let H := jointWidth p L R
    routeFee L k p H R (nativeAlphabet L k).size ≤ (routePolynomial M prec k R).eval D :=
  by
  intro L p H
  let q := (2 * (D + 1)) ^ M; let s := (2 * (D + 1)) ^ (M * (k + 1))
  let bp := 2 * (prec * q); let hp := bp + q * (R * bp) + 1
  have lq : L ≤ q :=
    Nat.lt_two_pow_self.le.trans (alphabet_bound_geom (M := M) (d := D) (w := L) le_rfl)
  have st : (nativeAlphabet L k).size ≤ s := full_state_bound M D k
  have ps : p ≤ bp := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lq)
  have hh : H ≤ hp :=
    Nat.add_le_add_right (Nat.add_le_add ps (Nat.mul_le_mul lq (Nat.mul_le_mul_left _ ps))) 1
  have bound : routeFee L k p H R (nativeAlphabet L k).size ≤ routeFee q k bp hp R s := by
    dsimp only [routeFee]; gcongr
  apply bound.trans_eq
  dsimp only [q, s, hp, bp]
  simp only [routePolynomial, routeFee, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
    Polynomial.eval_one]

/-- Feed the exact physical Gaussian output wires to *every* routed DP row.
The one-time padding and digit distribution has a separate explicit traffic
charge, in addition to the repeated predecessor and scalar arithmetic gates. -/
def sourceRouted {R k : ℕ} (L b B : ℕ) (boxes : Fin R → Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :=
  let rows := Vector.ofFn fun j : Fin R => rowCircuit (Parameter.boxCells (boxes j) b B)
  let h := jointWidth b L R
  let a := Vector.ofFn fun j : Fin R => SiteArray.build (fun i => pad h (rows[j].rows.get i))
  let q := routeDP L h blank read (fun j => a[j].get) L
  (q.1, R * ((2 * b + 1) * (2 * h + 1)) + q.2)

/-- No separately supplied numerical probability table: output words are
identical, including all length tags, to the native physical code's table. -/
theorem sourceRouted_spec {R k : ℕ} (L b B : ℕ) (name : Fin R → ℕ → Box)
    (fit : ∀ j, (name j b).Fits B) (lo : ∀ j, 0 < (name j b).cold)
    (hi : ∀ j, 0 < (name j b).hot) (blank : Fin R) (read : Fin (k + 1) → Fin R) :
    let H := jointWidth b L R
    let out := sourceRouted L b B (fun j => name j b) blank read
    out.1 = (nativeBitDP L b name blank read).1 ∧
      out.2 ≤
        R * ((2 * b + 1) * (2 * H + 1)) + routeFee L k b H R (nativeAlphabet L k).size :=
  by
  intro H out
  let boxes := fun j : Fin R => name j b
  let rows := Vector.ofFn fun j : Fin R => rowCircuit (Parameter.boxCells (boxes j) b B)
  let a := Vector.ofFn fun j : Fin R => SiteArray.build (fun i => pad H (rows[j].rows.get i))
  have ha (j : Fin R) (i : Sites b) : (a[j].get i).length ≤ H := by simp [a, (pad_spec ..).1]
  have all :=
    routeDP_spec L H (by dsimp [H, jointWidth]; omega) blank read (fun j => a[j].get) ha L
      le_rfl
  have old := Parameter.sourceDP_eq L b B name fit lo hi blank read
  refine ⟨all.1.trans (congrArg Prod.fst old), Nat.add_le_add_left all.2.2 _⟩
end C200.Coding.InnerBits
