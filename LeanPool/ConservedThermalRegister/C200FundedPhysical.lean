/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200NamedInputPins
public import LeanPool.ConservedThermalRegister.C200RoutedPhysical

/-! # Polynomial bit-time physical theorem from ordinary polynomial-time fixed u and T
Single common physical word bank, live addresses and sparse data, with both genuine
parameter Turing programs, guard arithmetic and per-exponent bit-pins accounted for. -/

@[expose] public section

namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Filter Finset Polynomial
open scoped NNReal ENNReal Topology
local notation "DyName" => Parameter.Dyadic.PolyName
/-- The two fixed physical-parameter programs' cost, at the selected original-depth geometry.
Using an affine upper envelope for the logarithmic precision suffices. -/
noncomputable def fixedNamePoly {u T : ℝ} (U : DyName u) (Temp : DyName T) (M prec : ℕ) :
    Polynomial ℕ :=
  (Parameter.Dyadic.framePoly U + Parameter.Dyadic.framePoly Temp).comp
    (C (2 * (prec * M)) * (X + 2))
private theorem frame_mono {x : ℝ} (P : DyName x) {a b : ℕ} (h : a ≤ b) :
    (Parameter.Dyadic.framePoly P).eval a ≤ (Parameter.Dyadic.framePoly P).eval b := by
  simp only [Parameter.Dyadic.framePoly, eq_natCast, Nat.cast_add, eval_add, eval_X, eval_ofNat,
    eval_mul, eval_natCast, Nat.cast_id, eval_pow, eval_one]
  gcongr
private theorem name_bound {u T : ℝ} (U : DyName u) (Temp : DyName T) (M prec D : ℕ) :
    let p := 2 * (prec * geom M D)
    (Parameter.Dyadic.frame U p).fee + (Parameter.Dyadic.frame Temp p).fee ≤
      (fixedNamePoly U Temp M prec).eval D :=
  by
  dsimp only
  let p := 2 * (prec * geom M D)
  have bw : bitWindow D ≤ D + 2 := by
    dsimp [bitWindow]; have e := Nat.log2_le_self (D + 1)
    omega
  have pv : p ≤ 2 * (prec * M) * (D + 2) := by
    calc
      p ≤ 2 * (prec * ((D + 2) * M)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bw))
      _ = _ := by ring
  have tu := (Parameter.Dyadic.frame_spec U p).2.2.trans (frame_mono U pv)
  have tt := (Parameter.Dyadic.frame_spec Temp p).2.2.trans (frame_mono Temp pv)
  simpa [fixedNamePoly] using Nat.add_le_add tu tt
/-- Every gate budget below concerns the same specimens and same code witnesses as the
physical risk. Both original scalar programs are charged and produce all ten raw input pins.
-/
def FundedPhysicalAt {u T : ℝ} (U : Parameter.Dyadic.PolyName u)
    (Temp : Parameter.Dyadic.PolyName T) (tp : 0 < T) (k : ℕ) (target c : ℝ) (ri ro : ℚ)
    (M prec num den A E D : ℕ) : Prop :=
  let name := Parameter.Dyadic.box U.fn Temp.fn
  let L := geom M D;
  let n := D / L;
  let b := D % L;
  let d := n * L + b;
  let w := scheduleFloor ri L
  let q := scheduleFloor ro n;
  let z := (n - q) / 2;
  let p := 2 * (prec * L)
  let names := fun _ : Fin (k + 2) => name
  let dp := sourceRouted L p (A * (p + 1) ^ E) (fun j => names j p) 0 Fin.succ
  let post :=
    postWire w (jointWidth p L (k + 2)) num den d dp.1 (weightAt L L) (weightAt L (L - 1))
  let row := rowCircuit (Parameter.boxCells (name p) p (A * (p + 1) ^ E))
  d = D ∧
    Nat.card (Fin q → Word w) = 2 ^ (w * q) ∧
      target * D ≤ (w : ℝ) * q ∧
        (∀ i, value (row.rows.get i) = coldTicks names p 0 i) ∧
          (∀ (z : ℤ) (h : ℕ) (hot : Bool) (j : PKey),
              Parameter.Dyadic.pinWord (Parameter.Dyadic.frame U p)
                  (Parameter.Dyadic.frame Temp p) hot z h j =
                word h
                  (Parameter.inputs (name p) z
                    (Parameter.Dyadic.pick hot (name p).cold (name p).hot) j)) ∧
            ∃ hw : 0 < w,
              (∀ msg : Fin q → Word w,
                  ∀ y : Fin (k + 1) → List Bool,
                    (k + 2) * row.pay + post.cost + dp.2 + (Maps.wordLabels w).2 +
                              (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags
                                  msg).2 +
                            (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table
                                post.flags z y).2 +
                          (Parameter.Dyadic.frame U p).fee +
                        (Parameter.Dyadic.frame Temp p).fee ≤
                      (totalWirePolynomial k M prec A E num den +
                              routedNativePolynomial M prec k (k + 2) +
                            fixedNamePoly U Temp M prec).eval
                        D) ∧
                let enc := fun msg : Fin q → Word w =>
                  (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags msg).1
                let dec := fun (y : Fin (k + 1) → G d) (j : Fin q) =>
                  (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table post.flags z
                        (readBits y)).1[j]
                ∀ (msg : Fin q → Word w) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ)
                  (hp : 0 < η) (h₁ : η ≤ 1),
                  let P := fun x y => paperRead hm hm' u tp hp h₁ x y
                  ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
                    (∀ x, ∑' a, H x a = 1) →
                      (∀ a, (∑' x, gibbsProduct u T x * H x a) = gibbsProduct u T a) →
                        holdReadTest (gibbsProduct u T) (firstRead H P (U3.addr (enc msg))) P
                            k (reject enc dec msg) ≤
                          (ee (-(D : ℝ)) + ee (-c * D)) +
                            2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))

private theorem joinFees {a e f P Q : ℕ} (h : a ≤ P) (fee : e + f ≤ Q) : a + e + f ≤ P + Q :=
  by omega

/-- Use this exact previously chosen report count and numerical code, without reselection. -/
theorem funded_of_routed {u T : ℝ} (U : DyName u) (Temp : DyName T) (tp : 0 < T)
    {k M prec num den A E D : ℕ} {ri ro : ℚ} {r c : ℝ}
    (base : RoutedPhysicalAt U.fn Temp.fn u tp k r c ri ro M prec num den A E D)
    (tempPos :
      ∀ _j : Fin (k + 2),
        let b := Parameter.Dyadic.box U.fn Temp.fn (2 * (prec * geom M D));
        0 < b.cold ∧ 0 < b.hot) :
    FundedPhysicalAt U Temp tp k r c ri ro M prec num den A E D :=
  by
  let p := 2 * (prec * geom M D)
  obtain ⟨idD, card, rate, rows, hw, pay, risk⟩ := base
  refine ⟨idD, card, rate, rows, ?_, hw, ?_, risk⟩
  · intro z h hot j
    have pos :
      0 <
        Parameter.Dyadic.pick hot (Parameter.Dyadic.bound Temp.fn p false)
          (Parameter.Dyadic.bound Temp.fn p true) :=
      by
      cases hot <;>
        first
        | exact (tempPos 0).1
        | exact (tempPos 0).2
    exact Parameter.Dyadic.pins_eq U Temp p h hot z pos j
  · intro msg y; have h := pay msg y
    rw [Polynomial.eval_add]
    exact joinFees h (name_bound U Temp M prec D)

/-- Frozen §§5/7 all rates strictly below capacity on the exact infinite register, including
code synthesis, both positive-temperature parameter programs, the actual binary-address ROM,
original writer and receiver, under the stated polynomial-time computability of the two fixed
reals. The bound is not uniform as physical parameters or rate margins vary. -/
theorem funded_physical_all_rates {u T : ℝ} (U : DyName u) (Temp : DyName T) (tp : 0 < T)
    {r : ℝ} (rp : 0 < r) (low : r < integerCapacity (thermalSite u T)) :
    ∃ A k : ℕ,
      ∃ ri ro : ℚ,
        0 < ri ∧
          0 < ro ∧
            ri < 1 ∧
              ro < 1 ∧
                ∃ M prec num den : ℕ,
                  0 < M ∧
                    0 < prec ∧
                      0 < den ∧
                        ∃ c : ℝ,
                          0 < c ∧
                            ∀ᶠ D : ℕ in atTop,
                              FundedPhysicalAt U Temp tp k r c ri ro M prec num den A 1 D :=
  by
  have hu : Parameter.Dyadic.Names U.fn u := U.correct
  have ht : Parameter.Dyadic.Names Temp.fn T := Temp.correct
  obtain ⟨A, k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, dp, c, cp, ok⟩ :=
    routed_physical_all_rates hu ht tp rp low
  let name := Parameter.Dyadic.box U.fn Temp.fn
  let names := fun _ : Fin (k + 2) => name
  have valid := Parameter.Dyadic.valid hu ht
  refine ⟨A, k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, dp, c, cp, ?_⟩
  filter_upwards [ok,
    memo_eventual names (fun _ => u) (fun _ => T) (fun _ => tp) (fun _ => valid) mp pp] with D
    base tempPos
  exact funded_of_routed U Temp tp base tempPos

end C200.Physical.Patch.Array
