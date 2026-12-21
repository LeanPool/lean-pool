/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdExpNativeBits

/-! # Both actual scalar Gaussian probability endpoints of the native thermal row have
a uniform Boolean budget derived from the four original emitted parameter-box heights. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource Finset
/-- A valid common bit cap for each exponent at the two addressed original box endpoints. -/
def addressHeight (b H : ℕ) : ℕ :=
  2 * (H + b + 1) + (1 + H)
/-- Two complete Gaussian bit tapes, in ordered low and high orientation.
No complete Gaussian cell, finite law, or prior likelihood is provided as input. -/
def nativeCellTapes (B : Box) (b H : ℕ) (i : Sites b) : EndpointWord × EndpointWord :=
  let x := addressed B (site i);
  let W := addressHeight b H
  (nativeExpTape W b x.1 false, nativeExpTape W b x.2 true)
/-- For the actual cold physical row, each returned vector of bits represents precisely the
original grid endpoint and their joint gate cost is polynomial in precision and the height
of the four input rationals. -/
theorem nativeCellTapes_ok {B : Box} {b H : ℕ} (fit : B.Fits H) (lo : 0 < B.cold)
    (hi : 0 < B.hot) (i : Sites b) :
    let p := nativeCellTapes B b H i;
    let W := addressHeight b H
    (value p.1.bits, value p.2.bits) = fixedCell B b i ∧
      p.1.pay + p.2.pay ≤ 2 * nativeExpFee W b :=
  by
  let x := addressed B (site i)
  obtain ⟨f1, f2, f3, f4⟩ := fit
  obtain ⟨hx, hy⟩ := addressed_height f1 f2 f3 f4 i
  have xx : 0 ≤ x.1 := by dsimp [x, addressed]; positivity
  have yy : 0 ≤ x.2 := by dsimp [x, addressed]; positivity
  obtain ⟨xl, xc⟩ := nativeExpTape_ok xx hx b false
  obtain ⟨yl, yc⟩ := nativeExpTape_ok yy hy b true
  exact ⟨Prod.ext xl yl, by rw [two_mul]; exact Nat.add_le_add xc yc⟩
/-- Sum of payments of *all* the real Gaussian tapes for one native row; charge each
signed site once, not once per downstream call into the shared cached array. -/
def totalTapecost (B : Box) (b H : ℕ) : ℕ :=
  let cache := SiteArray.build (nativeCellTapes B b H)
  ∑ i, ((cache.get i).1.pay + (cache.get i).2.pay)
/-- Explicit original row cost upper bound; at b=2ML this is polynomial at fixed positive
temperature, polynomial-time parameter names and fixed promised target rate. -/
theorem totalTapecost_le {B : Box} {b H : ℕ} (fit : B.Fits H) (lo : 0 < B.cold)
    (hi : 0 < B.hot) :
    totalTapecost B b H ≤ (2 * b + 1) * (2 * nativeExpFee (addressHeight b H) b) :=
  by
  unfold totalTapecost
  simp only [SiteArray.get_build]
  have h := sum_le_sum (s := univ) (fun (i : Sites b) _ => (nativeCellTapes_ok fit lo hi i).2)
  have card : Fintype.card (Sites b) = 2 * b + 1 := by simp [Sites, Nat.mul_comm]
  simpa only [sum_const, card_univ, card, nsmul_eq_mul, Nat.cast_id] using h
/-- Row assembled from bit-computed endpoints and true binary Euclidean roundings; only
integer additions for partition and residual plus cache addressing are left in native Nat. -/
def bitColdRow (B : Box) (b H : ℕ) : SiteArray ℕ b :=
  let e :=
    SiteArray.build
      (fun i : Sites b =>
        let v := nativeCellTapes B b H i;
        (value v.1.bits, value v.2.bits))
  let U := denTicks e.get;
  let N := 2 ^ b
  let a := SiteArray.build (fun i => value (coldBitRound b U (N * (e.get i).1)).q)
  let res := N - ∑ i, a.get i
  SiteArray.build (fun i => a.get i + if i = none then res else 0)
/-- Exact bit-computed codebook input, retaining the native order, denominator, and
residual. This theorem lets the physical receiver reuse its strict error guarantee
without treating computationally convenient rounded probabilities as physical mass. -/
theorem bitColdRow_exact {B : Box} {b H : ℕ} (fit : B.Fits H) (lo : 0 < B.cold)
    (hi : 0 < B.hot) (i : Sites b) :
    (bitColdRow B b H).get i = filled (nativeCell B b b) (2 ^ b) i :=
  by
  let v := fixedCell B b
  have e :
    (SiteArray.build
          (fun j : Sites b =>
            let t := nativeCellTapes B b H j;
            (value t.1.bits, value t.2.bits))).get =
      v :=
    by funext j; rw [SiteArray.get_build]; exact (nativeCellTapes_ok fit lo hi j).1
  have digits (j : Sites b) :
    value (coldBitRound b (denTicks v) (2 ^ b * (v j).1)).q =
      remTicks (2 ^ b) (denTicks v) v j :=
    (coldBitRound_spec lo hi b j).1
  have deq : (SiteArray.build (fixedCell B b)).get = v := funext (SiteArray.get_build _)
  have left (j : Sites b) : value (nativeCellTapes B b H j).1.bits = (v j).1 := by
    have ee := (nativeCellTapes_ok fit lo hi j).1; exact congrArg Prod.fst ee
  rw [← buildColdRow_eq lo hi b i]
  simp only [bitColdRow, buildColdRow, e, deq]
  simp only [SiteArray.get_build, digits]
end C200.Coding.InnerBits
