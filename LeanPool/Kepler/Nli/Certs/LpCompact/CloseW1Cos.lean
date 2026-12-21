/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Helpers
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1CosB5
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1CosB4
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1CosB2
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1CosB0
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1CosB6
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1CosB1
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1CosB3
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1CosB8
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1CosB7

/-!
# Close W1Cos

Kepler.Nli.LpCompact.CloseW1Cos — Wave W1 CosElim LP NLI Closures (all 23 theorems).

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_055 lpIneqStatement_074 lpIneqStatement_043
  lpIneqStatement_077 lpIneqStatement_026 lpIneqStatement_024 lpIneqStatement_038
  lpIneqStatement_064 lpIneqStatement_079 lpIneqStatement_022 lpIneqStatement_011
  lpIneqStatement_018 lpIneqStatement_054 lpIneqStatement_073 lpIneqStatement_028
  lpIneqStatement_032)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W1
open scoped BigOperators


private theorem qr_le_sound {a b : QR} (h : a.le b = true) :
    (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold QR.le at h
  have h' := of_decide_eq_true h
  simp only [qrToQ_def]; push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h'

private theorem memVec6_qr (b : CBox6) (y1 y2 y3 y4 y5 y6 : ℝ)
    (l1 l2 l3 l4 l5 l6 u1 u2 u3 u4 u5 u6 : QR)
    (hchk : (b.lo 0).le l1 && u1.le (b.hi 0) &&
            (b.lo 1).le l2 && u2.le (b.hi 1) &&
            (b.lo 2).le l3 && u3.le (b.hi 2) &&
            (b.lo 3).le l4 && u4.le (b.hi 3) &&
            (b.lo 4).le l5 && u5.le (b.hi 4) &&
            (b.lo 5).le l6 && u6.le (b.hi 5) = true)
    (h1 : (qrToQ l1 : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ u1 : ℝ))
    (h2 : (qrToQ l2 : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ u2 : ℝ))
    (h3 : (qrToQ l3 : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ u3 : ℝ))
    (h4 : (qrToQ l4 : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ u4 : ℝ))
    (h5 : (qrToQ l5 : ℝ) ≤ y5 ∧ y5 ≤ (qrToQ u5 : ℝ))
    (h6 : (qrToQ l6 : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ u6 : ℝ)) :
    (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6) := by
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hu0⟩, hl1⟩, hu1⟩, hl2⟩, hu2⟩, hl3⟩, hu3⟩, hl4⟩, hu4⟩, hl5⟩, hu5⟩
  intro i; match i with
  | 0 => exact ⟨le_trans (qr_le_sound hl0) h1.1, le_trans h1.2 (qr_le_sound hu0)⟩
  | 1 => exact ⟨le_trans (qr_le_sound hl1) h2.1, le_trans h2.2 (qr_le_sound hu1)⟩
  | 2 => exact ⟨le_trans (qr_le_sound hl2) h3.1, le_trans h3.2 (qr_le_sound hu2)⟩
  | 3 => exact ⟨le_trans (qr_le_sound hl3) h4.1, le_trans h4.2 (qr_le_sound hu3)⟩
  | 4 => exact ⟨le_trans (qr_le_sound hl4) h5.1, le_trans h5.2 (qr_le_sound hu4)⟩
  | 5 => exact ⟨le_trans (qr_le_sound hl5) h6.1, le_trans h6.2 (qr_le_sound hu5)⟩

private theorem qr_vec6_eq {q0 q1 q2 q3 q4 q5 : QR} {r0 r1 r2 r3 r4 r5 : ℝ}
    (h0 : (qrToQ q0 : ℝ) = r0) (h1 : (qrToQ q1 : ℝ) = r1) (h2 : (qrToQ q2 : ℝ) = r2)
    (h3 : (qrToQ q3 : ℝ) = r3) (h4 : (qrToQ q4 : ℝ) = r4) (h5 : (qrToQ q5 : ℝ) = r5) :
    (fun i : Fin 6 => (qrToQ (vec6 q0 q1 q2 q3 q4 q5 i) : ℝ)) = vec6 r0 r1 r2 r3 r4 r5 := by
  funext i; match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  | 3 => exact h3 | 4 => exact h4 | 5 => exact h5

private theorem qrToQ_rat_eq (q : QR) (a b : Nat)
    (hb : 0 < b := by decide)
    (h : q.n * (b : Int) = (a : Int) * ((q.d : Int) + 1) := by decide +kernel) :
    (qrToQ q : ℝ) = (a : ℝ) / (b : ℝ) := by
  simp only [qrToQ_def]; push_cast
  rw [div_eq_div_iff (by positivity) (by exact_mod_cast hb.ne')]
  exact_mod_cast h

private theorem qrToQ_neg_rat_eq (q : QR) (a b : Nat)
    (hb : 0 < b := by decide)
    (h : q.n * (b : Int) = -(a : Int) * ((q.d : Int) + 1) := by decide +kernel) :
    (qrToQ q : ℝ) = -((a : ℝ) / (b : ℝ)) := by
  simp only [qrToQ_def]; push_cast
  rw [← neg_div, div_eq_div_iff (by positivity) (by exact_mod_cast hb.ne')]
  exact_mod_cast h

private theorem qrToQ_one_rat_eq (q : QR) (b : Nat)
    (hb : 0 < b := by decide)
    (h : q.n * (b : Int) = (q.d : Int) + 1 := by decide +kernel) :
    (qrToQ q : ℝ) = 1 / (b : ℝ) := by
  simp only [qrToQ_def]; push_cast
  rw [div_eq_div_iff (by positivity) (by exact_mod_cast hb.ne')]
  have hr : ((q.n * (b : Int) : Int) : ℝ) = ((q.d : Int) + 1 : Int) := by exact_mod_cast h
  push_cast at hr; linarith only [hr]

private theorem qrToQ_nat_eq (q : QR) (a : Nat)
    (h : q.n = (a : Int) * ((q.d : Int) + 1) := by decide +kernel) :
    (qrToQ q : ℝ) = (a : ℝ) := by
  simp only [qrToQ_def]; push_cast
  rw [div_eq_iff (by positivity)]
  exact_mod_cast h

private theorem qrToQ_zero_eq : (qrToQ ⟨(0 : Int), 0⟩ : ℝ) = (0 : ℝ) := by simp [qrToQ_def]
private theorem qrToQ_one_eq : (qrToQ ⟨(1 : Int), 0⟩ : ℝ) = (1 : ℝ) := by simp [qrToQ_def]

private theorem pow13_div_le (p q r s_den : Nat)
    (hq : 0 < q := by decide) (hs : 0 < s_den := by decide)
    (h : p ^ 13 * s_den ≤ r * 6227020800 * q ^ 13 := by decide +kernel) :
    ((p : ℝ) / (q : ℝ)) ^ 13 / 6227020800 ≤ (r : ℝ) / (s_den : ℝ) := by
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs' : (0 : ℝ) < (s_den : ℝ) := by exact_mod_cast hs
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hs']
  have hr : ((p ^ 13 * s_den : Nat) : ℝ) ≤ ((r * 6227020800 * q ^ 13 : Nat) : ℝ) := Nat.cast_le.mpr
    h
  push_cast at hr; linarith only [hr]

private theorem pow13_div_le_one (p q s_den : Nat)
    (hq : 0 < q := by decide) (hs : 0 < s_den := by decide)
    (h : p ^ 13 * s_den ≤ 6227020800 * q ^ 13 := by decide +kernel) :
    ((p : ℝ) / (q : ℝ)) ^ 13 / 6227020800 ≤ 1 / (s_den : ℝ) := by
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs' : (0 : ℝ) < (s_den : ℝ) := by exact_mod_cast hs
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hs']
  have hr : ((p ^ 13 * s_den : Nat) : ℝ) ≤ ((6227020800 * q ^ 13 : Nat) : ℝ) := Nat.cast_le.mpr h
  push_cast at hr; linarith only [hr]

private theorem ofSci_eq_rat (m e a b : Nat)
    (hb : 0 < b := by decide)
    (h : m * b = a * 10 ^ e := by decide +kernel) :
    (OfScientific.ofScientific m true e : ℝ) = (a : ℝ) / (b : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat]
  rw [div_eq_div_iff (by exact_mod_cast (Nat.pow_pos (by decide : 0 < 10) (n := e)).ne') (by
    exact_mod_cast hb.ne')]
  exact_mod_cast h

private theorem ofSci_eq_one_rat (m e b : Nat)
    (hb : 0 < b := by decide)
    (h : m * b = 10 ^ e := by decide +kernel) :
    (OfScientific.ofScientific m true e : ℝ) = 1 / (b : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat]
  rw [div_eq_div_iff (by exact_mod_cast (Nat.pow_pos (by decide : 0 < 10) (n := e)).ne') (by
    exact_mod_cast hb.ne')]
  simpa only [Nat.cast_mul, Nat.cast_one, one_mul] using (congrArg (Nat.cast (R := ℝ)) h)

private theorem ofSci_eq_nat (m e a : Nat)
    (h : m = a * 10 ^ e := by decide +kernel) :
    (OfScientific.ofScientific m true e : ℝ) = (a : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat]
  rw [div_eq_iff (by exact_mod_cast (Nat.pow_pos (by decide : 0 < 10) (n := e)).ne')]
  exact_mod_cast h

private theorem ofSci_eq_zero (e : Nat) :
    (OfScientific.ofScientific 0 true e : ℝ) = (0 : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat, Nat.cast_zero, zero_div]

private def qr2 : QR := ⟨2, 0⟩
private def qr109 : QR := ⟨109, 49⟩
private def qr9_4 : QR := ⟨9, 3⟩
private def qr113 : QR := ⟨113, 49⟩
private def qr59_25 : QR := ⟨59, 24⟩
private def qr252 : QR := ⟨63, 24⟩
private def qrS8Lo : QR := ⟨1414213562373, 499999999999⟩
private def qrS8Hi : QR := ⟨2828427124747, 999999999999⟩
private def qr3 : QR := ⟨3, 0⟩

private theorem qr2_eq : (qrToQ qr2 : ℝ) = (2 : ℝ) := by simp [qr2, qrToQ_def]
private theorem qr109_eq : (qrToQ qr109 : ℝ) = (109 / 50 : ℝ) := qrToQ_rat_eq qr109 109 50
private theorem qr9_4_eq : (qrToQ qr9_4 : ℝ) = (9 / 4 : ℝ) := qrToQ_rat_eq qr9_4 9 4
private theorem qr113_eq : (qrToQ qr113 : ℝ) = (113 / 50 : ℝ) := qrToQ_rat_eq qr113 113 50
private theorem qr59_25_eq : (qrToQ qr59_25 : ℝ) = (59 / 25 : ℝ) := qrToQ_rat_eq qr59_25 59 25
private theorem qr252_eq : (qrToQ qr252 : ℝ) = (63 / 25 : ℝ) := qrToQ_rat_eq qr252 63 25
private theorem qrS8Lo_eq : (qrToQ qrS8Lo : ℝ) = (1414213562373 / 500000000000 : ℝ) := qrToQ_rat_eq
  qrS8Lo 1414213562373 500000000000
private theorem qrS8Hi_eq : (qrToQ qrS8Hi : ℝ) = (2828427124747 / 1000000000000 : ℝ) := qrToQ_rat_eq
  qrS8Hi 2828427124747 1000000000000
private theorem qr3_eq : (qrToQ qr3 : ℝ) = (3 : ℝ) := by simp [qr3, qrToQ_def]

private theorem hfl_0_4 : (0.4 : ℝ) = (2 / 5 : ℝ) := ofSci_eq_rat 4 1 2 5
private theorem hfl_0_49688 : (0.49688 : ℝ) = (6211 / 12500 : ℝ) := ofSci_eq_rat 49688 5 6211 12500
private theorem hfl_1_903 : (1.903 : ℝ) = (1903 / 1000 : ℝ) := ofSci_eq_rat 1903 3 1903 1000
private theorem hfl_2_0 : (2.0 : ℝ) = (2 : ℝ) := ofSci_eq_nat 20 1 2
private theorem hfl_2_52 : (2.52 : ℝ) = (63 / 25 : ℝ) := ofSci_eq_rat 252 2 63 25
private theorem hfl_3_0 : (3.0 : ℝ) = (3 : ℝ) := ofSci_eq_nat 30 1 3
private theorem hfl_0_0 : (0.0 : ℝ) = (0 : ℝ) := ofSci_eq_zero 1
private theorem hfl_0_315 : (0.315 : ℝ) = (63 / 200 : ℝ) := ofSci_eq_rat 315 3 63 200
private theorem hfl_0_414 : (0.414 : ℝ) = (207 / 500 : ℝ) := ofSci_eq_rat 414 3 207 500
private theorem hfl_0_763 : (0.763 : ℝ) = (763 / 1000 : ℝ) := ofSci_eq_rat 763 3 763 1000
private theorem hfl_1_629 : (1.629 : ℝ) = (1629 / 1000 : ℝ) := ofSci_eq_rat 1629 3 1629 1000
private theorem hfl_8_0 : (8.0 : ℝ) = (8 : ℝ) := ofSci_eq_nat 80 1 8
private theorem hfl_0_54 : (0.54 : ℝ) = (27 / 50 : ℝ) := ofSci_eq_rat 54 2 27 50
private theorem hfl_0_578 : (0.578 : ℝ) = (289 / 500 : ℝ) := ofSci_eq_rat 578 3 289 500
private theorem hfl_2_09 : (2.09 : ℝ) = (209 / 100 : ℝ) := ofSci_eq_rat 209 2 209 100
private theorem hfl_0_0031 : (0.0031 : ℝ) = (31 / 10000 : ℝ) := ofSci_eq_rat 31 4 31 10000
private theorem hfl_0_036457 : (0.036457 : ℝ) = (36457 / 1000000 : ℝ) := ofSci_eq_rat 36457 6 36457
  1000000
private theorem hfl_0_112679 : (0.112679 : ℝ) = (112679 / 1000000 : ℝ) := ofSci_eq_rat 112679 6
  112679 1000000
private theorem hfl_0_288794 : (0.288794 : ℝ) = (144397 / 500000 : ℝ) := ofSci_eq_rat 288794 6
  144397 500000
private theorem hfl_0_292829 : (0.292829 : ℝ) = (292829 / 1000000 : ℝ) := ofSci_eq_rat 292829 6
  292829 1000000
private theorem hfl_0_348796 : (0.348796 : ℝ) = (87199 / 250000 : ℝ) := ofSci_eq_rat 348796 6 87199
  250000
private theorem hfl_0_762602 : (0.762602 : ℝ) = (381301 / 500000 : ℝ) := ofSci_eq_rat 762602 6
  381301 500000
private theorem hfl_1_08346 : (1.08346 : ℝ) = (54173 / 50000 : ℝ) := ofSci_eq_rat 108346 5 54173
  50000
private theorem hfl_0_402 : (0.402 : ℝ) = (201 / 500 : ℝ) := ofSci_eq_rat 402 3 201 500
private theorem hfl_0_0009 : (0.0009 : ℝ) = (9 / 10000 : ℝ) := ofSci_eq_rat 9 4 9 10000
private theorem hfl_0_100814 : (0.100814 : ℝ) = (50407 / 500000 : ℝ) := ofSci_eq_rat 100814 6 50407
  500000
private theorem hfl_0_120003 : (0.120003 : ℝ) = (120003 / 1000000 : ℝ) := ofSci_eq_rat 120003 6
  120003 1000000
private theorem hfl_0_157745 : (0.157745 : ℝ) = (31549 / 200000 : ℝ) := ofSci_eq_rat 157745 6 31549
  200000
private theorem hfl_0_302956 : (0.302956 : ℝ) = (75739 / 250000 : ℝ) := ofSci_eq_rat 302956 6 75739
  250000
private theorem hfl_0_547359 : (0.547359 : ℝ) = (547359 / 1000000 : ℝ) := ofSci_eq_rat 547359 6
  547359 1000000
private theorem hfl_0_637397 : (0.637397 : ℝ) = (637397 / 1000000 : ℝ) := ofSci_eq_rat 637397 6
  637397 1000000
private theorem hfl_0_947391 : (0.947391 : ℝ) = (947391 / 1000000 : ℝ) := ofSci_eq_rat 947391 6
  947391 1000000
private theorem hfl_2_2 : (2.2 : ℝ) = (11 / 5 : ℝ) := ofSci_eq_rat 22 1 11 5
private theorem hfl_2_3 : (2.3 : ℝ) = (23 / 10 : ℝ) := ofSci_eq_rat 23 1 23 10
private theorem hfl_2_65 : (2.65 : ℝ) = (53 / 20 : ℝ) := ofSci_eq_rat 265 2 53 20
private theorem hfl_0_0047 : (0.0047 : ℝ) = (47 / 10000 : ℝ) := ofSci_eq_rat 47 4 47 10000
private theorem hfl_0_0521775 : (0.0521775 : ℝ) = (20871 / 400000 : ℝ) := ofSci_eq_rat 521775 7
  20871 400000
private theorem hfl_0_0771734 : (0.0771734 : ℝ) = (385867 / 5000000 : ℝ) := ofSci_eq_rat 771734 7
  385867 5000000
private theorem hfl_0_140759 : (0.140759 : ℝ) = (140759 / 1000000 : ℝ) := ofSci_eq_rat 140759 6
  140759 1000000
private theorem hfl_0_591328 : (0.591328 : ℝ) = (18479 / 31250 : ℝ) := ofSci_eq_rat 591328 6 18479
  31250
private theorem hfl_0_636113 : (0.636113 : ℝ) = (636113 / 1000000 : ℝ) := ofSci_eq_rat 636113 6
  636113 1000000
private theorem hfl_0_936544 : (0.936544 : ℝ) = (29267 / 31250 : ℝ) := ofSci_eq_rat 936544 6 29267
  31250
private theorem hfl_1_29068 : (1.29068 : ℝ) = (32267 / 25000 : ℝ) := ofSci_eq_rat 129068 5 32267
  25000
private theorem hfl_2_1 : (2.1 : ℝ) = (21 / 10 : ℝ) := ofSci_eq_rat 21 1 21 10
private theorem hfl_2_82843 : (2.82843 : ℝ) = (282843 / 100000 : ℝ) := ofSci_eq_rat 282843 5 282843
  100000
private theorem hfl_0_0025 : (0.0025 : ℝ) = (1 / 400 : ℝ) := ofSci_eq_one_rat 25 4 400
private theorem hfl_0_196313 : (0.196313 : ℝ) = (196313 / 1000000 : ℝ) := ofSci_eq_rat 196313 6
  196313 1000000
private theorem hfl_0_208935 : (0.208935 : ℝ) = (41787 / 200000 : ℝ) := ofSci_eq_rat 208935 6 41787
  200000
private theorem hfl_0_218063 : (0.218063 : ℝ) = (218063 / 1000000 : ℝ) := ofSci_eq_rat 218063 6
  218063 1000000
private theorem hfl_0_296776 : (0.296776 : ℝ) = (37097 / 125000 : ℝ) := ofSci_eq_rat 296776 6 37097
  125000
private theorem hfl_0_360575 : (0.360575 : ℝ) = (14423 / 40000 : ℝ) := ofSci_eq_rat 360575 6 14423
  40000
private theorem hfl_0_652861 : (0.652861 : ℝ) = (652861 / 1000000 : ℝ) := ofSci_eq_rat 652861 6
  652861 1000000
private theorem hfl_1_16613 : (1.16613 : ℝ) = (116613 / 100000 : ℝ) := ofSci_eq_rat 116613 5 116613
  100000
private theorem hfl_2_18 : (2.18 : ℝ) = (109 / 50 : ℝ) := ofSci_eq_rat 218 2 109 50
private theorem hfl_2_25 : (2.25 : ℝ) = (9 / 4 : ℝ) := ofSci_eq_rat 225 2 9 4
private theorem hfl_0_2357 : (0.2357 : ℝ) = (2357 / 10000 : ℝ) := ofSci_eq_rat 2357 4 2357 10000
private theorem hfl_0_2493 : (0.2493 : ℝ) = (2493 / 10000 : ℝ) := ofSci_eq_rat 2493 4 2493 10000
private theorem hfl_0_3035 : (0.3035 : ℝ) = (607 / 2000 : ℝ) := ofSci_eq_rat 3035 4 607 2000
private theorem hfl_0_682 : (0.682 : ℝ) = (341 / 500 : ℝ) := ofSci_eq_rat 682 3 341 500
private theorem hfl_1_230 : (1.230 : ℝ) = (123 / 100 : ℝ) := ofSci_eq_rat 1230 3 123 100
private theorem hfl_4_0 : (4.0 : ℝ) = (4 : ℝ) := ofSci_eq_nat 40 1 4
private theorem hfl_0_2213 : (0.2213 : ℝ) = (2213 / 10000 : ℝ) := ofSci_eq_rat 2213 4 2213 10000
private theorem hfl_0_728 : (0.728 : ℝ) = (91 / 125 : ℝ) := ofSci_eq_rat 728 3 91 125
private theorem hfl_0_913 : (0.913 : ℝ) = (913 / 1000 : ℝ) := ofSci_eq_rat 913 3 913 1000
private theorem hfl_1_6294 : (1.6294 : ℝ) = (8147 / 5000 : ℝ) := ofSci_eq_rat 16294 4 8147 5000
private theorem hfl_0_0402827 : (0.0402827 : ℝ) = (402827 / 10000000 : ℝ) := ofSci_eq_rat 402827 7
  402827 10000000
private theorem hfl_0_212119 : (0.212119 : ℝ) = (212119 / 1000000 : ℝ) := ofSci_eq_rat 212119 6
  212119 1000000
private theorem hfl_0_266118 : (0.266118 : ℝ) = (133059 / 500000 : ℝ) := ofSci_eq_rat 266118 6
  133059 500000
private theorem hfl_0_299046 : (0.299046 : ℝ) = (149523 / 500000 : ℝ) := ofSci_eq_rat 299046 6
  149523 500000
private theorem hfl_0_404131 : (0.404131 : ℝ) = (404131 / 1000000 : ℝ) := ofSci_eq_rat 404131 6
  404131 1000000
private theorem hfl_0_643273 : (0.643273 : ℝ) = (643273 / 1000000 : ℝ) := ofSci_eq_rat 643273 6
  643273 1000000
private theorem hfl_1_0494 : (1.0494 : ℝ) = (5247 / 5000 : ℝ) := ofSci_eq_rat 10494 4 5247 5000
private theorem hfl_2_36 : (2.36 : ℝ) = (59 / 25 : ℝ) := ofSci_eq_rat 236 2 59 25

theorem lpW1_1085358243 : lpIneqStatement_055 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2
    ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((1414213562373 / 500000000000 : ℝ) ≤
    y4 ∧ y4 ≤ (3 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) →
    y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → (1124806437627 / 500000000000 : ℝ) + (y1 * (2 / 5 : ℝ) + y2 *
    -(6211 / 12500 : ℝ) + y3 * -(6211 / 12500 : ℝ) + y4 * (1 : ℝ) + y5 * -(6211 / 12500 : ℝ) + y6 *
    -(6211 / 12500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    simp only [hfl_0_4, hfl_0_49688, hfl_1_903, hfl_2_0, hfl_2_52, hfl_3_0]
      at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 :
      ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (1414213562373 /
      500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ) := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩; have hb5 : (2 :
      ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (1124806437627 / 500000000000 : ℝ) + (y1 * (2 / 5 : ℝ) + y2 * -(6211 / 12500 : ℝ) +
      y3 * -(6211 / 12500 : ℝ) + y4 * (1 : ℝ) + y5 * -(6211 / 12500 : ℝ) + y6 * -(6211 / 12500 : ℝ))
      < dihY y1 y2 y3 y4 y5 y6 := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤
      (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) →
      ((1414213562373 / 500000000000 : ℝ) ≤ a4 ∧ a4 ≤ (3 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ))
      → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (1124806437627 / 500000000000 : ℝ) + (a1 * (2 / 5 : ℝ)
      + a2 * -(6211 / 12500 : ℝ) + a3 * -(6211 / 12500 : ℝ) + a4 * (1 : ℝ) + a5 * -(6211 / 12500 :
      ℝ) + a6 * -(6211 / 12500 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h3 h2 h4 h6 h5
        rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h6 h5 h4 h3 h2
        rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5
        h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    have hs8l := lo5_le_sqrt8; have hs8h := sqrt8_le_hi; linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(1124806437627 : Int), 499999999999⟩ : ℝ) = (1124806437627 / 500000000000 :
    ℝ) := qrToQ_rat_eq ⟨(1124806437627 : Int), 499999999999⟩ 1124806437627 500000000000
  have hRm_c : (qrToQ ⟨(1 : Int), 499999999999⟩ : ℝ) = (1 / 500000000000 : ℝ) := qrToQ_one_rat_eq
    ⟨(1 : Int), 499999999999⟩ 500000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(2 : Int), 4⟩ ⟨(-6211 : Int), 12499⟩ ⟨(-6211 : Int),
    12499⟩ ⟨(1 : Int), 0⟩ ⟨(-6211 : Int), 12499⟩ ⟨(-6211 : Int), 12499⟩ i) : ℝ)) = vec6 ((2 / 5 :
    ℝ)) (-(6211 / 12500 : ℝ)) (-(6211 / 12500 : ℝ)) ((1 : ℝ)) (-(6211 / 12500 : ℝ)) (-(6211 / 12500
    : ℝ)) := qr_vec6_eq (qrToQ_rat_eq ⟨(2 : Int), 4⟩ 2 5) (qrToQ_neg_rat_eq ⟨(-6211 : Int), 12499⟩
    6211 12500) (qrToQ_neg_rat_eq ⟨(-6211 : Int), 12499⟩ 6211 12500) (qrToQ_one_eq)
    (qrToQ_neg_rat_eq ⟨(-6211 : Int), 12499⟩ 6211 12500) (qrToQ_neg_rat_eq ⟨(-6211 : Int), 12499⟩
    6211 12500)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 false
    ⟨(1124806437627 : Int), 499999999999⟩ (vec6 ⟨(2 : Int), 4⟩ ⟨(-6211 : Int), 12499⟩ ⟨(-6211 :
    Int), 12499⟩ ⟨(1 : Int), 0⟩ ⟨(-6211 : Int), 12499⟩ ⟨(-6211 : Int), 12499⟩) ⟨(1 : Int),
    499999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t = true → (tBox b).mem x → 0 < cosElimTarget 0
    false (1124806437627 / 500000000000 : ℝ) (vec6 ((2 / 5 : ℝ)) (-(6211 / 12500 : ℝ)) (-(6211 /
    12500 : ℝ)) ((1 : ℝ)) (-(6211 / 12500 : ℝ)) (-(6211 / 12500 : ℝ))) (1 / 500000000000 : ℝ) x :=
    by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 false ⟨(1124806437627 : Int),
      499999999999⟩ (vec6 ⟨(2 : Int), 4⟩ ⟨(-6211 : Int), 12499⟩ ⟨(-6211 : Int), 12499⟩ ⟨(1 : Int),
      0⟩ ⟨(-6211 : Int), 12499⟩ ⟨(-6211 : Int), 12499⟩) ⟨(1 : Int), 499999999999⟩ none b [(1, 2),
      (1, 4), (1, 5)] t hchk x hmem
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hsp0
        · exact hsp1
        · exact hsp2) trivial
    rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (1124806437627 / 500000000000 : ℝ) (vec6 ((2 / 5 : ℝ))
    (-(6211 / 12500 : ℝ)) (-(6211 / 12500 : ℝ)) ((1 : ℝ)) (-(6211 / 12500 : ℝ)) (-(6211 / 12500 :
    ℝ))) (1 / 500000000000 : ℝ) x := by
    by_cases hc_0_992 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_452 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_4_720 : y5 ≤ (113 / 50 : ℝ)
        · by_cases hc_2_761 : y3 ≤ (113 / 50 : ℝ)
          · exact hrun box_nliLp_1085358243_cos_elim_s0 tree_nliLp_1085358243_cos_elim_s0
              cert_nliLp_1085358243_cos_elim_s0 (by
                have hm := memVec6_qr box_nliLp_1085358243_cos_elim_s0
                  y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qrS8Lo qr2 qr2 qr113 qr113 qr113 qr3 qr113 qr252
                  (by decide +kernel)
                simp only [qr2_eq, qr113_eq, qrS8Lo_eq, qr3_eq, qr252_eq] at hm
                exact hm ⟨hb1.1, hc_0_992⟩ ⟨hb2.1, hc_1_452⟩ ⟨hb3.1, hc_2_761⟩ ⟨hb4.1, hb4.2⟩
                  ⟨hb5.1, hc_4_720⟩ ⟨hb6.1, hb6.2⟩)
          · exact hrun box_nliLp_1085358243_cos_elim_s1 tree_nliLp_1085358243_cos_elim_s1
              cert_nliLp_1085358243_cos_elim_s1 (by
                have hm := memVec6_qr box_nliLp_1085358243_cos_elim_s1
                  y1 y2 y3 y4 y5 y6 qr2 qr2 qr113 qrS8Lo qr2 qr2 qr113 qr113 qr252 qr3 qr113 qr252
                  (by decide +kernel)
                simp only [qr2_eq, qr113_eq, qr252_eq, qrS8Lo_eq, qr3_eq] at hm
                exact hm ⟨hb1.1, hc_0_992⟩ ⟨hb2.1, hc_1_452⟩ ⟨le_of_not_ge hc_2_761, hb3.2⟩
                  ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hc_4_720⟩ ⟨hb6.1, hb6.2⟩)
        · exact hrun box_nliLp_1085358243_cos_elim_s2 tree_nliLp_1085358243_cos_elim_s2
            cert_nliLp_1085358243_cos_elim_s2 (by
              have hm := memVec6_qr box_nliLp_1085358243_cos_elim_s2
                y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qrS8Lo qr113 qr2 qr113 qr113 qr252 qr3 qr252 qr252
                (by decide +kernel)
              simp only [qr2_eq, qr113_eq, qr252_eq, qrS8Lo_eq, qr3_eq] at hm
              exact hm ⟨hb1.1, hc_0_992⟩ ⟨hb2.1, hc_1_452⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩
                ⟨le_of_not_ge hc_4_720, hb5.2⟩ ⟨hb6.1, hb6.2⟩)
      · exact hrun box_nliLp_1085358243_cos_elim_s3 tree_nliLp_1085358243_cos_elim_s3
          cert_nliLp_1085358243_cos_elim_s3 (by
            have hm := memVec6_qr box_nliLp_1085358243_cos_elim_s3
              y1 y2 y3 y4 y5 y6 qr2 qr113 qr2 qrS8Lo qr2 qr2 qr113 qr252 qr252 qr3 qr252 qr252 (by
              decide +kernel)
            simp only [qr2_eq, qr113_eq, qr252_eq, qrS8Lo_eq, qr3_eq] at hm
            exact hm ⟨hb1.1, hc_0_992⟩ ⟨le_of_not_ge hc_1_452, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩
              ⟨hb5.1, hb5.2⟩ ⟨hb6.1, hb6.2⟩)
    · exact hrun box_nliLp_1085358243_cos_elim_s4 tree_nliLp_1085358243_cos_elim_s4
        cert_nliLp_1085358243_cos_elim_s4 (by
          have hm := memVec6_qr box_nliLp_1085358243_cos_elim_s4
            y1 y2 y3 y4 y5 y6 qr113 qr2 qr2 qrS8Lo qr2 qr2 qr252 qr252 qr252 qr3 qr252 qr252 (by
            decide +kernel)
          simp only [qr113_eq, qr252_eq, qr2_eq, qrS8Lo_eq, qr3_eq] at hm
          exact hm ⟨le_of_not_ge hc_0_992, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩
            ⟨hb5.1, hb5.2⟩ ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (712 / 1000 : ℝ)) 0 false
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le_one 712 1000 500000000000) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero] at hres; linarith only [hres]

theorem lpW1_3318775219 : lpIneqStatement_074 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2
    ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ y4 ∧ y4 ≤
    (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6
    ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → (29853 / 12500 : ℝ) + (y1 * (63 / 200 : ℝ) + y2
    * -(207 / 500 : ℝ) + y3 * -(207 / 500 : ℝ) + y4 * (763 / 1000 : ℝ) + y5 * -(207 / 500 : ℝ) + y6
    * -(207 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    simp only [hfl_0_0, hfl_0_315, hfl_0_414, hfl_0_763, hfl_1_629, hfl_2_0, hfl_2_52, hfl_8_0]
      at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 :
      ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4
      ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 :
      (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (29853 / 12500 : ℝ) + (y1 * (63 / 200 : ℝ) + y2 * -(207 / 500 : ℝ) + y3 * -(207 /
      500 : ℝ) + y4 * (763 / 1000 : ℝ) + y5 * -(207 / 500 : ℝ) + y6 * -(207 / 500 : ℝ)) < dihY y1 y2
      y3 y4 y5 y6 := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ))
      → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤
      a4 ∧ a4 ≤ (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 :
      ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (29853 / 12500 : ℝ) + (a1 * (63 / 200 : ℝ) + a2 * -(207 / 500
      : ℝ) + a3 * -(207 / 500 : ℝ) + a4 * (763 / 1000 : ℝ) + a5 * -(207 / 500 : ℝ) + a6 * -(207 /
      500 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h3 h2 h4 h6 h5
        rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h6 h5 h4 h3 h2
        rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5
        h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(29853 : Int), 12499⟩ : ℝ) = (29853 / 12500 : ℝ) := qrToQ_rat_eq ⟨(29853 :
    Int), 12499⟩ 29853 12500
  have hRm_c : (qrToQ ⟨(1 : Int), 99999999999⟩ : ℝ) = (1 / 100000000000 : ℝ) := qrToQ_one_rat_eq ⟨(1
    : Int), 99999999999⟩ 100000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(63 : Int), 199⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int),
    499⟩ ⟨(763 : Int), 999⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩ i) : ℝ)) = vec6 ((63 / 200 : ℝ))
    (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ)) ((763 / 1000 : ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ))
    := qr_vec6_eq (qrToQ_rat_eq ⟨(63 : Int), 199⟩ 63 200) (qrToQ_neg_rat_eq ⟨(-207 : Int), 499⟩ 207
    500) (qrToQ_neg_rat_eq ⟨(-207 : Int), 499⟩ 207 500) (qrToQ_rat_eq ⟨(763 : Int), 999⟩ 763 1000)
    (qrToQ_neg_rat_eq ⟨(-207 : Int), 499⟩ 207 500) (qrToQ_neg_rat_eq ⟨(-207 : Int), 499⟩ 207 500)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 false ⟨(29853 :
    Int), 12499⟩ (vec6 ⟨(63 : Int), 199⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩ ⟨(763 : Int), 999⟩
    ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩) ⟨(1 : Int), 99999999999⟩] none [(1, 2), (1, 4), (1, 5)]
    b t = true → (tBox b).mem x → 0 < cosElimTarget 0 false (29853 / 12500 : ℝ) (vec6 ((63 / 200 :
    ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ)) ((763 / 1000 : ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 :
    ℝ))) (1 / 100000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 false ⟨(29853 : Int), 12499⟩ (vec6
      ⟨(63 : Int), 199⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩ ⟨(763 : Int), 999⟩ ⟨(-207 : Int),
      499⟩ ⟨(-207 : Int), 499⟩) ⟨(1 : Int), 99999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x
      hmem
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hsp0
        · exact hsp1
        · exact hsp2) trivial
    rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (29853 / 12500 : ℝ) (vec6 ((63 / 200 : ℝ)) (-(207 / 500 :
    ℝ)) (-(207 / 500 : ℝ)) ((763 / 1000 : ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ))) (1 /
    100000000000 : ℝ) x := by
    by_cases hc_0_992 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_452 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_4_720 : y5 ≤ (113 / 50 : ℝ)
        · exact hrun box_nliLp_3318775219_cos_elim_s0 tree_nliLp_3318775219_cos_elim_s0
            cert_nliLp_3318775219_cos_elim_s0 (by
              have hm := memVec6_qr box_nliLp_3318775219_cos_elim_s0
                y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr252 qr2 qr2 qr113 qr113 qr252 qrS8Hi qr113 qr252
                (by decide +kernel)
              simp only [qr2_eq, qr113_eq, qr252_eq, qrS8Hi_eq] at hm
              exact hm ⟨hb1.1, hc_0_992⟩ ⟨hb2.1, hc_1_452⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩
                ⟨hb5.1, hc_4_720⟩ ⟨hb6.1, hb6.2⟩)
        · exact hrun box_nliLp_3318775219_cos_elim_s1 tree_nliLp_3318775219_cos_elim_s1
            cert_nliLp_3318775219_cos_elim_s1 (by
              have hm := memVec6_qr box_nliLp_3318775219_cos_elim_s1
                y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr252 qr113 qr2 qr113 qr113 qr252 qrS8Hi qr252 qr252
                (by decide +kernel)
              simp only [qr2_eq, qr113_eq, qr252_eq, qrS8Hi_eq] at hm
              exact hm ⟨hb1.1, hc_0_992⟩ ⟨hb2.1, hc_1_452⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩
                ⟨le_of_not_ge hc_4_720, hb5.2⟩ ⟨hb6.1, hb6.2⟩)
      · exact hrun box_nliLp_3318775219_cos_elim_s2 tree_nliLp_3318775219_cos_elim_s2
          cert_nliLp_3318775219_cos_elim_s2 (by
            have hm := memVec6_qr box_nliLp_3318775219_cos_elim_s2
              y1 y2 y3 y4 y5 y6 qr2 qr113 qr2 qr252 qr2 qr2 qr113 qr252 qr252 qrS8Hi qr252 qr252
              (by decide +kernel)
            simp only [qr2_eq, qr113_eq, qr252_eq, qrS8Hi_eq] at hm
            exact hm ⟨hb1.1, hc_0_992⟩ ⟨le_of_not_ge hc_1_452, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩
              ⟨hb5.1, hb5.2⟩ ⟨hb6.1, hb6.2⟩)
    · exact hrun box_nliLp_3318775219_cos_elim_s3 tree_nliLp_3318775219_cos_elim_s3
        cert_nliLp_3318775219_cos_elim_s3 (by
          have hm := memVec6_qr box_nliLp_3318775219_cos_elim_s3
            y1 y2 y3 y4 y5 y6 qr113 qr2 qr2 qr252 qr2 qr2 qr252 qr252 qr252 qrS8Hi qr252 qr252 (by
            decide +kernel)
          simp only [qr113_eq, qr252_eq, qr2_eq, qrS8Hi_eq] at hm
          exact hm ⟨le_of_not_ge hc_0_992, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩
            ⟨hb5.1, hb5.2⟩ ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (803 / 1000 : ℝ)) 0 false
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le_one 803 1000 100000000000) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero] at hres; linarith only [hres]

theorem lpW1_9995621667 : lpIneqStatement_077 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2
    ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ)) → ((2 :
    ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤
    y6 → (2817 / 500 : ℝ) + (y1 * (27 / 50 : ℝ) + y2 * -(289 / 500 : ℝ) + y3 * -(289 / 500 : ℝ) + y4
    * (0 : ℝ) + y5 * -(289 / 500 : ℝ) + y6 * -(289 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    simp only [hfl_0_0, hfl_0_54, hfl_0_578, hfl_2_0, hfl_2_09, hfl_2_52, hfl_3_0, hfl_8_0]
      at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 :
      ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤
      (3 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧
      y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (2817 / 500 : ℝ) + (y1 * (27 / 50 : ℝ) + y2 * -(289 / 500 : ℝ) + y3 * -(289 / 500 :
      ℝ) + y4 * (0 : ℝ) + y5 * -(289 / 500 : ℝ) + y6 * -(289 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 :=
      v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2
      ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((3 : ℝ) ≤ a4 ∧ a4 ≤ (3 : ℝ)) →
      ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (2817 / 500 : ℝ) +
      (a1 * (27 / 50 : ℝ) + a2 * -(289 / 500 : ℝ) + a3 * -(289 / 500 : ℝ) + a4 * (0 : ℝ) + a5 *
      -(289 / 500 : ℝ) + a6 * -(289 / 500 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h3 h2 h4 h6 h5
        rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h6 h5 h4 h3 h2
        rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5
        h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(2817 : Int), 499⟩ : ℝ) = (2817 / 500 : ℝ) := qrToQ_rat_eq ⟨(2817 : Int),
    499⟩ 2817 500
  have hRm_c : (qrToQ ⟨(9 : Int), 999999999999⟩ : ℝ) = (9 / 1000000000000 : ℝ) := qrToQ_rat_eq ⟨(9 :
    Int), 999999999999⟩ 9 1000000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(27 : Int), 49⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int),
    499⟩ ⟨(0 : Int), 0⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int), 499⟩ i) : ℝ)) = vec6 ((27 / 50 : ℝ))
    (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ)) ((0 : ℝ)) (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ)) :=
    qr_vec6_eq (qrToQ_rat_eq ⟨(27 : Int), 49⟩ 27 50) (qrToQ_neg_rat_eq ⟨(-289 : Int), 499⟩ 289 500)
    (qrToQ_neg_rat_eq ⟨(-289 : Int), 499⟩ 289 500) (qrToQ_zero_eq) (qrToQ_neg_rat_eq ⟨(-289 : Int),
    499⟩ 289 500) (qrToQ_neg_rat_eq ⟨(-289 : Int), 499⟩ 289 500)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 false ⟨(2817 : Int),
    499⟩ (vec6 ⟨(27 : Int), 49⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-289 :
    Int), 499⟩ ⟨(-289 : Int), 499⟩) ⟨(9 : Int), 999999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t =
    true → (tBox b).mem x → 0 < cosElimTarget 0 false (2817 / 500 : ℝ) (vec6 ((27 / 50 : ℝ)) (-(289
    / 500 : ℝ)) (-(289 / 500 : ℝ)) ((0 : ℝ)) (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ))) (9 /
    1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 false ⟨(2817 : Int), 499⟩ (vec6 ⟨(27 :
      Int), 49⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 :
      Int), 499⟩) ⟨(9 : Int), 999999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hsp0
        · exact hsp1
        · exact hsp2) trivial
    rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (2817 / 500 : ℝ) (vec6 ((27 / 50 : ℝ)) (-(289 / 500 : ℝ))
    (-(289 / 500 : ℝ)) ((0 : ℝ)) (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ))) (9 / 1000000000000 : ℝ) x :=
    by
    by_cases hc_0_992 : y1 ≤ (113 / 50 : ℝ)
    · exact hrun box_nliLp_9995621667_cos_elim_s0 tree_nliLp_9995621667_cos_elim_s0
        cert_nliLp_9995621667_cos_elim_s0 (by
          have hm := memVec6_qr box_nliLp_9995621667_cos_elim_s0
            y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr3 qr2 qr2 qr113 qr252 qr252 qr3 qr252 qr252
            (by decide +kernel)
          simp only [qr2_eq, qr113_eq, qr252_eq, qr3_eq] at hm
          exact hm ⟨hb1.1, hc_0_992⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
            ⟨hb6.1, hb6.2⟩)
    · exact hrun box_nliLp_9995621667_cos_elim_s1 tree_nliLp_9995621667_cos_elim_s1
        cert_nliLp_9995621667_cos_elim_s1 (by
          have hm := memVec6_qr box_nliLp_9995621667_cos_elim_s1
            y1 y2 y3 y4 y5 y6 qr113 qr2 qr2 qr3 qr2 qr2 qr252 qr252 qr252 qr3 qr252 qr252 (by
            decide +kernel)
          simp only [qr113_eq, qr252_eq, qr2_eq, qr3_eq] at hm
          exact hm ⟨le_of_not_ge hc_0_992, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩
            ⟨hb5.1, hb5.2⟩ ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (8001 / 10000 : ℝ)) 0 false
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le 8001 10000 9 1000000000000) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero] at hres; linarith only [hres]

theorem lpW1_4750199435 : lpIneqStatement_026 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  simp only [hfl_0_0031, hfl_0_036457, hfl_0_112679, hfl_0_288794, hfl_0_292829, hfl_0_348796,
    hfl_0_762602, hfl_1_08346, hfl_2_0, hfl_2_52] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)
    := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4
    ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ)
    ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(3497599 : Int), 12499999⟩ : ℝ) = (3497599 / 12500000 : ℝ) := qrToQ_rat_eq
    ⟨(3497599 : Int), 12499999⟩ 3497599 12500000
  have hRm_c : (qrToQ ⟨(1 : Int), 199999999999⟩ : ℝ) = (1 / 200000000000 : ℝ) := qrToQ_one_rat_eq
    ⟨(1 : Int), 199999999999⟩ 200000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-144397 : Int), 499999⟩ ⟨(292829 : Int), 999999⟩
    ⟨(-36457 : Int), 999999⟩ ⟨(-87199 : Int), 249999⟩ ⟨(381301 : Int), 499999⟩ ⟨(112679 : Int),
    999999⟩ i) : ℝ)) = vec6 (-(144397 / 500000 : ℝ)) ((292829 / 1000000 : ℝ)) (-(36457 / 1000000 :
    ℝ)) (-(87199 / 250000 : ℝ)) ((381301 / 500000 : ℝ)) ((112679 / 1000000 : ℝ)) := qr_vec6_eq
    (qrToQ_neg_rat_eq ⟨(-144397 : Int), 499999⟩ 144397 500000) (qrToQ_rat_eq ⟨(292829 : Int),
    999999⟩ 292829 1000000) (qrToQ_neg_rat_eq ⟨(-36457 : Int), 999999⟩ 36457 1000000)
    (qrToQ_neg_rat_eq ⟨(-87199 : Int), 249999⟩ 87199 250000) (qrToQ_rat_eq ⟨(381301 : Int), 499999⟩
    381301 500000) (qrToQ_rat_eq ⟨(112679 : Int), 999999⟩ 112679 1000000)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 true ⟨(3497599 :
    Int), 12499999⟩ (vec6 ⟨(-144397 : Int), 499999⟩ ⟨(292829 : Int), 999999⟩ ⟨(-36457 : Int),
    999999⟩ ⟨(-87199 : Int), 249999⟩ ⟨(381301 : Int), 499999⟩ ⟨(112679 : Int), 999999⟩) ⟨(1 : Int),
    199999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 true (3497599 /
    12500000 : ℝ) (vec6 (-(144397 / 500000 : ℝ)) ((292829 / 1000000 : ℝ)) (-(36457 / 1000000 : ℝ))
    (-(87199 / 250000 : ℝ)) ((381301 / 500000 : ℝ)) ((112679 / 1000000 : ℝ))) (1 / 200000000000 : ℝ)
    x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 true ⟨(3497599 : Int), 12499999⟩ (vec6
      ⟨(-144397 : Int), 499999⟩ ⟨(292829 : Int), 999999⟩ ⟨(-36457 : Int), 999999⟩ ⟨(-87199 : Int),
      249999⟩ ⟨(381301 : Int), 499999⟩ ⟨(112679 : Int), 999999⟩) ⟨(1 : Int), 199999999999⟩ none b []
      t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 true (3497599 / 12500000 : ℝ) (vec6 (-(144397 / 500000 : ℝ))
    ((292829 / 1000000 : ℝ)) (-(36457 / 1000000 : ℝ)) (-(87199 / 250000 : ℝ)) ((381301 / 500000 :
    ℝ)) ((112679 / 1000000 : ℝ))) (1 / 200000000000 : ℝ) x := by
    by_cases hc_1_299 : y2 ≤ (113 / 50 : ℝ)
    · by_cases hc_5_147 : y6 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_4750199435_cos_elim_s0 tree_nliLp_4750199435_cos_elim_s0
          cert_nliLp_4750199435_cos_elim_s0 (by
            have hm := memVec6_qr box_nliLp_4750199435_cos_elim_s0
              y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr252 qr2 qr2 qr252 qr113 qr252 qrS8Hi qr252 qr113 (by
              decide +kernel)
            simp only [qr2_eq, qr252_eq, qr113_eq, qrS8Hi_eq] at hm
            exact hm ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hc_1_299⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
              ⟨hb6.1, hc_5_147⟩)
      · exact hrun box_nliLp_4750199435_cos_elim_s1 tree_nliLp_4750199435_cos_elim_s1
          cert_nliLp_4750199435_cos_elim_s1 (by
            have hm := memVec6_qr box_nliLp_4750199435_cos_elim_s1
              y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr252 qr2 qr113 qr252 qr113 qr252 qrS8Hi qr252 qr252
              (by decide +kernel)
            simp only [qr2_eq, qr252_eq, qr113_eq, qrS8Hi_eq] at hm
            exact hm ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hc_1_299⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
              ⟨le_of_not_ge hc_5_147, hb6.2⟩)
    · exact hrun box_nliLp_4750199435_cos_elim_s2 tree_nliLp_4750199435_cos_elim_s2
        cert_nliLp_4750199435_cos_elim_s2 (by
          have hm := memVec6_qr box_nliLp_4750199435_cos_elim_s2
            y1 y2 y3 y4 y5 y6 qr2 qr113 qr2 qr252 qr2 qr2 qr252 qr252 qr252 qrS8Hi qr252 qr252 (by
            decide +kernel)
          simp only [qr2_eq, qr252_eq, qr113_eq, qrS8Hi_eq] at hm
          exact hm ⟨hb1.1, hb1.2⟩ ⟨le_of_not_ge hc_1_299, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩
            ⟨hb5.1, hb5.2⟩ ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (761 / 1000 : ℝ)) 1 true
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le_one 761 1000 200000000000) hpos
  simp only [↓reduceIte, vec6, Fin.val_one] at hres; linarith only [hres]

theorem lpW1_3020140039 : lpIneqStatement_079 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2
    ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 :
    ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤
    y5 → y2 ≤ y6 → (843 / 200 : ℝ) + (y1 * (63 / 200 : ℝ) + y2 * -(201 / 500 : ℝ) + y3 * -(201 / 500
    : ℝ) + y4 * (0 : ℝ) + y5 * -(201 / 500 : ℝ) + y6 * -(201 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    simp only [hfl_0_0, hfl_0_315, hfl_0_402, hfl_1_629, hfl_2_0, hfl_2_52, hfl_8_0]
      at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 :
      ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4
      ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 :
      (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (843 / 200 : ℝ) + (y1 * (63 / 200 : ℝ) + y2 * -(201 / 500 : ℝ) + y3 * -(201 / 500 :
      ℝ) + y4 * (0 : ℝ) + y5 * -(201 / 500 : ℝ) + y6 * -(201 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 :=
      v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2
      ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ a4 ∧ a4 ≤ (63 /
      25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (843 /
      200 : ℝ) + (a1 * (63 / 200 : ℝ) + a2 * -(201 / 500 : ℝ) + a3 * -(201 / 500 : ℝ) + a4 * (0 : ℝ)
      + a5 * -(201 / 500 : ℝ) + a6 * -(201 / 500 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h3 h2 h4 h6 h5
        rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h6 h5 h4 h3 h2
        rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5
        h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(843 : Int), 199⟩ : ℝ) = (843 / 200 : ℝ) := qrToQ_rat_eq ⟨(843 : Int), 199⟩
    843 200
  have hRm_c : (qrToQ ⟨(7 : Int), 999999999999⟩ : ℝ) = (7 / 1000000000000 : ℝ) := qrToQ_rat_eq ⟨(7 :
    Int), 999999999999⟩ 7 1000000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(63 : Int), 199⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int),
    499⟩ ⟨(0 : Int), 0⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int), 499⟩ i) : ℝ)) = vec6 ((63 / 200 : ℝ))
    (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ)) ((0 : ℝ)) (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ)) :=
    qr_vec6_eq (qrToQ_rat_eq ⟨(63 : Int), 199⟩ 63 200) (qrToQ_neg_rat_eq ⟨(-201 : Int), 499⟩ 201
    500) (qrToQ_neg_rat_eq ⟨(-201 : Int), 499⟩ 201 500) (qrToQ_zero_eq) (qrToQ_neg_rat_eq ⟨(-201 :
    Int), 499⟩ 201 500) (qrToQ_neg_rat_eq ⟨(-201 : Int), 499⟩ 201 500)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 false ⟨(843 : Int),
    199⟩ (vec6 ⟨(63 : Int), 199⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-201 :
    Int), 499⟩ ⟨(-201 : Int), 499⟩) ⟨(7 : Int), 999999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t =
    true → (tBox b).mem x → 0 < cosElimTarget 0 false (843 / 200 : ℝ) (vec6 ((63 / 200 : ℝ)) (-(201
    / 500 : ℝ)) (-(201 / 500 : ℝ)) ((0 : ℝ)) (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ))) (7 /
    1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 false ⟨(843 : Int), 199⟩ (vec6 ⟨(63 :
      Int), 199⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 :
      Int), 499⟩) ⟨(7 : Int), 999999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hsp0
        · exact hsp1
        · exact hsp2) trivial
    rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (843 / 200 : ℝ) (vec6 ((63 / 200 : ℝ)) (-(201 / 500 : ℝ))
    (-(201 / 500 : ℝ)) ((0 : ℝ)) (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ))) (7 / 1000000000000 : ℝ) x :=
    by
    exact hrun box_nliLp_3020140039_cos_elim tree_nliLp_3020140039_cos_elim
      cert_nliLp_3020140039_cos_elim (by
        have hm := memVec6_qr box_nliLp_3020140039_cos_elim
          y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr252 qr2 qr2 qr252 qr252 qr252 qr252 qr252 qr252 (by
          decide +kernel)
        simp only [qr2_eq, qr252_eq] at hm
        exact hm ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
          ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (389 / 500 : ℝ)) 0 false
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le 389 500 7 1000000000000) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero] at hres; linarith only [hres]

theorem lpW1_7291663656 : lpIneqStatement_022 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  simp only [hfl_0_0009, hfl_0_100814, hfl_0_120003, hfl_0_157745, hfl_0_302956, hfl_0_547359,
    hfl_0_637397, hfl_0_947391, hfl_2_0, hfl_2_2, hfl_2_3, hfl_2_52, hfl_2_65]
    at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)
    := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4
    ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ)
    ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(1417691 : Int), 624999⟩ : ℝ) = (1417691 / 625000 : ℝ) := qrToQ_rat_eq
    ⟨(1417691 : Int), 624999⟩ 1417691 625000
  have hRm_c : (qrToQ ⟨(451 : Int), 999999999999⟩ : ℝ) = (451 / 1000000000000 : ℝ) := qrToQ_rat_eq
    ⟨(451 : Int), 999999999999⟩ 451 1000000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-637397 : Int), 999999⟩ ⟨(120003 : Int), 999999⟩
    ⟨(-50407 : Int), 499999⟩ ⟨(-75739 : Int), 249999⟩ ⟨(547359 : Int), 999999⟩ ⟨(-31549 : Int),
    199999⟩ i) : ℝ)) = vec6 (-(637397 / 1000000 : ℝ)) ((120003 / 1000000 : ℝ)) (-(50407 / 500000 :
    ℝ)) (-(75739 / 250000 : ℝ)) ((547359 / 1000000 : ℝ)) (-(31549 / 200000 : ℝ)) := qr_vec6_eq
    (qrToQ_neg_rat_eq ⟨(-637397 : Int), 999999⟩ 637397 1000000) (qrToQ_rat_eq ⟨(120003 : Int),
    999999⟩ 120003 1000000) (qrToQ_neg_rat_eq ⟨(-50407 : Int), 499999⟩ 50407 500000)
    (qrToQ_neg_rat_eq ⟨(-75739 : Int), 249999⟩ 75739 250000) (qrToQ_rat_eq ⟨(547359 : Int), 999999⟩
    547359 1000000) (qrToQ_neg_rat_eq ⟨(-31549 : Int), 199999⟩ 31549 200000)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(1417691 :
    Int), 624999⟩ (vec6 ⟨(-637397 : Int), 999999⟩ ⟨(120003 : Int), 999999⟩ ⟨(-50407 : Int), 499999⟩
    ⟨(-75739 : Int), 249999⟩ ⟨(547359 : Int), 999999⟩ ⟨(-31549 : Int), 199999⟩) ⟨(451 : Int),
    999999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (1417691 / 625000
    : ℝ) (vec6 (-(637397 / 1000000 : ℝ)) ((120003 / 1000000 : ℝ)) (-(50407 / 500000 : ℝ)) (-(75739 /
    250000 : ℝ)) ((547359 / 1000000 : ℝ)) (-(31549 / 200000 : ℝ))) (451 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(1417691 : Int), 624999⟩ (vec6
      ⟨(-637397 : Int), 999999⟩ ⟨(120003 : Int), 999999⟩ ⟨(-50407 : Int), 499999⟩ ⟨(-75739 : Int),
      249999⟩ ⟨(547359 : Int), 999999⟩ ⟨(-31549 : Int), 199999⟩) ⟨(451 : Int), 999999999999⟩ none b
      [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (1417691 / 625000 : ℝ) (vec6 (-(637397 / 1000000 : ℝ))
    ((120003 / 1000000 : ℝ)) (-(50407 / 500000 : ℝ)) (-(75739 / 250000 : ℝ)) ((547359 / 1000000 :
    ℝ)) (-(31549 / 200000 : ℝ))) (451 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_7291663656_cos_elim tree_nliLp_7291663656_cos_elim
      cert_nliLp_7291663656_cos_elim (by
        have hm := memVec6_qr box_nliLp_7291663656_cos_elim
          y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr252 qr2 qr2 qr252 qr252 qr252 qrS8Hi qr252 qr252 (by
          decide +kernel)
        simp only [qr2_eq, qr252_eq, qrS8Hi_eq] at hm
        exact hm ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
          ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (433 / 400 : ℝ)) 1 false
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le 433 400 451 1000000000000) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith only [hres]

theorem lpW1_5943578801 : lpIneqStatement_011 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  simp only [hfl_0_0047, hfl_0_0521775, hfl_0_0771734, hfl_0_140759, hfl_0_591328, hfl_0_636113,
    hfl_0_936544, hfl_1_29068, hfl_2_0, hfl_2_1, hfl_2_3, hfl_2_52, hfl_2_82843, hfl_3_0]
    at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)
    := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (1414213562373 /
    500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ) := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩; have hb5 : (2 :
    ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(5834960253 : Int), 1249999999⟩ : ℝ) = (5834960253 / 1250000000 : ℝ) :=
    qrToQ_rat_eq ⟨(5834960253 : Int), 1249999999⟩ 5834960253 1250000000
  have hRm_c : (qrToQ ⟨(21 : Int), 7999999999⟩ : ℝ) = (21 / 8000000000 : ℝ) := qrToQ_rat_eq ⟨(21 :
    Int), 7999999999⟩ 21 8000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-636113 : Int), 999999⟩ ⟨(140759 : Int), 999999⟩
    ⟨(-385867 : Int), 4999999⟩ ⟨(-32267 : Int), 24999⟩ ⟨(18479 : Int), 31249⟩ ⟨(-20871 : Int),
    399999⟩ i) : ℝ)) = vec6 (-(636113 / 1000000 : ℝ)) ((140759 / 1000000 : ℝ)) (-(385867 / 5000000 :
    ℝ)) (-(32267 / 25000 : ℝ)) ((18479 / 31250 : ℝ)) (-(20871 / 400000 : ℝ)) := qr_vec6_eq
    (qrToQ_neg_rat_eq ⟨(-636113 : Int), 999999⟩ 636113 1000000) (qrToQ_rat_eq ⟨(140759 : Int),
    999999⟩ 140759 1000000) (qrToQ_neg_rat_eq ⟨(-385867 : Int), 4999999⟩ 385867 5000000)
    (qrToQ_neg_rat_eq ⟨(-32267 : Int), 24999⟩ 32267 25000) (qrToQ_rat_eq ⟨(18479 : Int), 31249⟩
    18479 31250) (qrToQ_neg_rat_eq ⟨(-20871 : Int), 399999⟩ 20871 400000)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(5834960253 :
    Int), 1249999999⟩ (vec6 ⟨(-636113 : Int), 999999⟩ ⟨(140759 : Int), 999999⟩ ⟨(-385867 : Int),
    4999999⟩ ⟨(-32267 : Int), 24999⟩ ⟨(18479 : Int), 31249⟩ ⟨(-20871 : Int), 399999⟩) ⟨(21 : Int),
    7999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (5834960253 /
    1250000000 : ℝ) (vec6 (-(636113 / 1000000 : ℝ)) ((140759 / 1000000 : ℝ)) (-(385867 / 5000000 :
    ℝ)) (-(32267 / 25000 : ℝ)) ((18479 / 31250 : ℝ)) (-(20871 / 400000 : ℝ))) (21 / 8000000000 : ℝ)
    x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(5834960253 : Int), 1249999999⟩
      (vec6 ⟨(-636113 : Int), 999999⟩ ⟨(140759 : Int), 999999⟩ ⟨(-385867 : Int), 4999999⟩ ⟨(-32267 :
      Int), 24999⟩ ⟨(18479 : Int), 31249⟩ ⟨(-20871 : Int), 399999⟩) ⟨(21 : Int), 7999999999⟩ none b
      [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (5834960253 / 1250000000 : ℝ) (vec6 (-(636113 / 1000000 :
    ℝ)) ((140759 / 1000000 : ℝ)) (-(385867 / 5000000 : ℝ)) (-(32267 / 25000 : ℝ)) ((18479 / 31250 :
    ℝ)) (-(20871 / 400000 : ℝ))) (21 / 8000000000 : ℝ) x := by
    exact hrun box_nliLp_5943578801_cos_elim tree_nliLp_5943578801_cos_elim
      cert_nliLp_5943578801_cos_elim (by
        have hm := memVec6_qr box_nliLp_5943578801_cos_elim
          y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qrS8Lo qr2 qr2 qr252 qr252 qr252 qr3 qr252 qr252 (by
          decide +kernel)
        simp only [qr2_eq, qr252_eq, qrS8Lo_eq, qr3_eq] at hm
        exact hm ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
          ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (12397 / 10000 : ℝ)) 1 false
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le 12397 10000 21 8000000000) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith only [hres]

theorem lpW1_5756588587 : lpIneqStatement_018 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  simp only [hfl_0_0025, hfl_0_196313, hfl_0_208935, hfl_0_218063, hfl_0_296776, hfl_0_360575,
    hfl_0_652861, hfl_1_16613, hfl_2_18, hfl_2_25, hfl_2_52] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 :
    ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (9 / 4 : ℝ) ≤ y4 ∧
    y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 :
    ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(6694543 : Int), 3999999⟩ : ℝ) = (6694543 / 4000000 : ℝ) := qrToQ_rat_eq
    ⟨(6694543 : Int), 3999999⟩ 6694543 4000000
  have hRm_c : (qrToQ ⟨(1 : Int), 499999999999⟩ : ℝ) = (1 / 500000000000 : ℝ) := qrToQ_one_rat_eq
    ⟨(1 : Int), 499999999999⟩ 500000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-37097 : Int), 124999⟩ ⟨(41787 : Int), 199999⟩
    ⟨(-196313 : Int), 999999⟩ ⟨(-14423 : Int), 39999⟩ ⟨(652861 : Int), 999999⟩ ⟨(-218063 : Int),
    999999⟩ i) : ℝ)) = vec6 (-(37097 / 125000 : ℝ)) ((41787 / 200000 : ℝ)) (-(196313 / 1000000 : ℝ))
    (-(14423 / 40000 : ℝ)) ((652861 / 1000000 : ℝ)) (-(218063 / 1000000 : ℝ)) := qr_vec6_eq
    (qrToQ_neg_rat_eq ⟨(-37097 : Int), 124999⟩ 37097 125000) (qrToQ_rat_eq ⟨(41787 : Int), 199999⟩
    41787 200000) (qrToQ_neg_rat_eq ⟨(-196313 : Int), 999999⟩ 196313 1000000) (qrToQ_neg_rat_eq
    ⟨(-14423 : Int), 39999⟩ 14423 40000) (qrToQ_rat_eq ⟨(652861 : Int), 999999⟩ 652861 1000000)
    (qrToQ_neg_rat_eq ⟨(-218063 : Int), 999999⟩ 218063 1000000)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(6694543 :
    Int), 3999999⟩ (vec6 ⟨(-37097 : Int), 124999⟩ ⟨(41787 : Int), 199999⟩ ⟨(-196313 : Int), 999999⟩
    ⟨(-14423 : Int), 39999⟩ ⟨(652861 : Int), 999999⟩ ⟨(-218063 : Int), 999999⟩) ⟨(1 : Int),
    499999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (6694543 /
    4000000 : ℝ) (vec6 (-(37097 / 125000 : ℝ)) ((41787 / 200000 : ℝ)) (-(196313 / 1000000 : ℝ))
    (-(14423 / 40000 : ℝ)) ((652861 / 1000000 : ℝ)) (-(218063 / 1000000 : ℝ))) (1 / 500000000000 :
    ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(6694543 : Int), 3999999⟩ (vec6
      ⟨(-37097 : Int), 124999⟩ ⟨(41787 : Int), 199999⟩ ⟨(-196313 : Int), 999999⟩ ⟨(-14423 : Int),
      39999⟩ ⟨(652861 : Int), 999999⟩ ⟨(-218063 : Int), 999999⟩) ⟨(1 : Int), 499999999999⟩ none b []
      t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (6694543 / 4000000 : ℝ) (vec6 (-(37097 / 125000 : ℝ))
    ((41787 / 200000 : ℝ)) (-(196313 / 1000000 : ℝ)) (-(14423 / 40000 : ℝ)) ((652861 / 1000000 : ℝ))
    (-(218063 / 1000000 : ℝ))) (1 / 500000000000 : ℝ) x := by
    exact hrun box_nliLp_5756588587_cos_elim tree_nliLp_5756588587_cos_elim
      cert_nliLp_5756588587_cos_elim (by
        have hm := memVec6_qr box_nliLp_5756588587_cos_elim
          y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr9_4 qr2 qr2 qr109 qr109 qr109 qr252 qr252 qr252 (by
          decide +kernel)
        simp only [qr2_eq, qr109_eq, qr9_4_eq, qr252_eq] at hm
        exact hm ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
          ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (7067 / 10000 : ℝ)) 1 false
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le_one 7067 10000 500000000000) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith only [hres]

theorem lpW1_9229542852 : lpIneqStatement_054 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y2 ∧
    y2 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (9 / 4 : ℝ))
    → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (9 / 4 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (9 / 4 : ℝ)) → y2 ≤ y3 → (8029 / 5000
    : ℝ) + (y1 * (2357 / 10000 : ℝ) + y2 * -(2493 / 10000 : ℝ) + y3 * -(2493 / 10000 : ℝ) + y4 *
    (341 / 500 : ℝ) + y5 * -(607 / 2000 : ℝ) + y6 * -(607 / 2000 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    simp only [hfl_0_0, hfl_0_2357, hfl_0_2493, hfl_0_3035, hfl_0_682, hfl_1_230, hfl_2_0, hfl_2_18,
      hfl_2_25, hfl_4_0] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 :
      ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4
      ≤ (9 / 4 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (9 / 4 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤
      y6 ∧ y6 ≤ (9 / 4 : ℝ) := hy6
    have hcmp : (8029 / 5000 : ℝ) + (y1 * (2357 / 10000 : ℝ) + y2 * -(2493 / 10000 : ℝ) + y3 *
      -(2493 / 10000 : ℝ) + y4 * (341 / 500 : ℝ) + y5 * -(607 / 2000 : ℝ) + y6 * -(607 / 2000 : ℝ))
      < dihY y1 y2 y3 y4 y5 y6 := by
      by_cases h23 : y2 ≤ y3
      · exact hcore y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 h23
      · have h := hcore y1 y3 y2 y4 y6 y5 hb1 hb3 hb2 hb4 hb6 hb5 (le_of_not_ge h23); rw [←
        dihY_sym_wing y1 y2 y3 y4 y5 y6] at h; linarith
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(8029 : Int), 4999⟩ : ℝ) = (8029 / 5000 : ℝ) := qrToQ_rat_eq ⟨(8029 : Int),
    4999⟩ 8029 5000
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := qrToQ_one_rat_eq
    ⟨(1 : Int), 999999999999⟩ 1000000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(2357 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(-2493 :
    Int), 9999⟩ ⟨(341 : Int), 499⟩ ⟨(-607 : Int), 1999⟩ ⟨(-607 : Int), 1999⟩ i) : ℝ)) = vec6 ((2357
    / 10000 : ℝ)) (-(2493 / 10000 : ℝ)) (-(2493 / 10000 : ℝ)) ((341 / 500 : ℝ)) (-(607 / 2000 : ℝ))
    (-(607 / 2000 : ℝ)) := qr_vec6_eq (qrToQ_rat_eq ⟨(2357 : Int), 9999⟩ 2357 10000)
    (qrToQ_neg_rat_eq ⟨(-2493 : Int), 9999⟩ 2493 10000) (qrToQ_neg_rat_eq ⟨(-2493 : Int), 9999⟩ 2493
    10000) (qrToQ_rat_eq ⟨(341 : Int), 499⟩ 341 500) (qrToQ_neg_rat_eq ⟨(-607 : Int), 1999⟩ 607
    2000) (qrToQ_neg_rat_eq ⟨(-607 : Int), 1999⟩ 607 2000)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 false ⟨(8029 : Int),
    4999⟩ (vec6 ⟨(2357 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(341 : Int), 499⟩
    ⟨(-607 : Int), 1999⟩ ⟨(-607 : Int), 1999⟩) ⟨(1 : Int), 999999999999⟩] none [(1, 2)] b t = true →
    (tBox b).mem x → 0 < cosElimTarget 0 false (8029 / 5000 : ℝ) (vec6 ((2357 / 10000 : ℝ)) (-(2493
    / 10000 : ℝ)) (-(2493 / 10000 : ℝ)) ((341 / 500 : ℝ)) (-(607 / 2000 : ℝ)) (-(607 / 2000 : ℝ)))
    (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 false ⟨(8029 : Int), 4999⟩ (vec6
      ⟨(2357 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(341 : Int), 499⟩ ⟨(-607 :
      Int), 1999⟩ ⟨(-607 : Int), 1999⟩) ⟨(1 : Int), 999999999999⟩ none b [(1, 2)] t hchk x hmem
      (fun p hp => by
        simp only [List.mem_singleton] at hp
        subst hp
        exact hsp0) trivial
    rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (8029 / 5000 : ℝ) (vec6 ((2357 / 10000 : ℝ)) (-(2493 / 10000
    : ℝ)) (-(2493 / 10000 : ℝ)) ((341 / 500 : ℝ)) (-(607 / 2000 : ℝ)) (-(607 / 2000 : ℝ))) (1 /
    1000000000000 : ℝ) x := by
    exact hrun box_nliLp_9229542852_cos_elim tree_nliLp_9229542852_cos_elim
      cert_nliLp_9229542852_cos_elim (by
        have hm := memVec6_qr box_nliLp_9229542852_cos_elim
          y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr2 qr2 qr2 qr109 qr109 qr109 qr9_4 qr9_4 qr9_4 (by
          decide +kernel)
        simp only [qr2_eq, qr109_eq, qr9_4_eq] at hm
        exact hm ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
          ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (5823 / 10000 : ℝ)) 0 false
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le_one 5823 10000 1000000000000) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero] at hres; linarith only [hres]

theorem lpW1_9922699028 : lpIneqStatement_073 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2
    ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ y4 ∧ y4 ≤
    (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6
    ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → dihY y1 y2 y3 y4 y5 y6 < -(2231 / 6250 : ℝ) +
    (y1 * (91 / 125 : ℝ) + y2 * -(2213 / 10000 : ℝ) + y3 * -(2213 / 10000 : ℝ) + y4 * (913 / 1000 :
    ℝ) + y5 * -(2213 / 10000 : ℝ) + y6 * -(2213 / 10000 : ℝ)) by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    simp only [hfl_0_0, hfl_0_2213, hfl_0_728, hfl_0_913, hfl_1_6294, hfl_2_0, hfl_2_52, hfl_8_0]
      at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 :
      ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4
      ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 :
      (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : dihY y1 y2 y3 y4 y5 y6 < -(2231 / 6250 : ℝ) + (y1 * (91 / 125 : ℝ) + y2 * -(2213 /
      10000 : ℝ) + y3 * -(2213 / 10000 : ℝ) + y4 * (913 / 1000 : ℝ) + y5 * -(2213 / 10000 : ℝ) + y6
      * -(2213 / 10000 : ℝ)) := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63
      / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((63
      / 25 : ℝ) ≤ a4 ∧ a4 ≤ (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 :
      ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → dihY a1 a2 a3 a4 a5 a6 < -(2231 / 6250 : ℝ) + (a1
      * (91 / 125 : ℝ) + a2 * -(2213 / 10000 : ℝ) + a3 * -(2213 / 10000 : ℝ) + a4 * (913 / 1000 : ℝ)
      + a5 * -(2213 / 10000 : ℝ) + a6 * -(2213 / 10000 : ℝ)))
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h3 h2 h4 h6 h5
        rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by
        have hperm := h h1 h6 h5 h4 h3 h2
        rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at hperm
        linarith only [hperm])
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5
        h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(-2231 : Int), 6249⟩ : ℝ) = -(2231 / 6250 : ℝ) := qrToQ_neg_rat_eq ⟨(-2231 :
    Int), 6249⟩ 2231 6250
  have hRm_c : (qrToQ ⟨(3 : Int), 999999999999⟩ : ℝ) = (3 / 1000000000000 : ℝ) := qrToQ_rat_eq ⟨(3 :
    Int), 999999999999⟩ 3 1000000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(91 : Int), 124⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 :
    Int), 9999⟩ ⟨(913 : Int), 999⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩ i) : ℝ)) = vec6 ((91
    / 125 : ℝ)) (-(2213 / 10000 : ℝ)) (-(2213 / 10000 : ℝ)) ((913 / 1000 : ℝ)) (-(2213 / 10000 : ℝ))
    (-(2213 / 10000 : ℝ)) := qr_vec6_eq (qrToQ_rat_eq ⟨(91 : Int), 124⟩ 91 125) (qrToQ_neg_rat_eq
    ⟨(-2213 : Int), 9999⟩ 2213 10000) (qrToQ_neg_rat_eq ⟨(-2213 : Int), 9999⟩ 2213 10000)
    (qrToQ_rat_eq ⟨(913 : Int), 999⟩ 913 1000) (qrToQ_neg_rat_eq ⟨(-2213 : Int), 9999⟩ 2213 10000)
    (qrToQ_neg_rat_eq ⟨(-2213 : Int), 9999⟩ 2213 10000)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 true ⟨(-2231 : Int),
    6249⟩ (vec6 ⟨(91 : Int), 124⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩ ⟨(913 : Int), 999⟩
    ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩) ⟨(3 : Int), 999999999999⟩] none [(1, 2), (1, 4),
    (1, 5)] b t = true → (tBox b).mem x → 0 < cosElimTarget 0 true (-(2231 / 6250 : ℝ)) (vec6 ((91 /
    125 : ℝ)) (-(2213 / 10000 : ℝ)) (-(2213 / 10000 : ℝ)) ((913 / 1000 : ℝ)) (-(2213 / 10000 : ℝ))
    (-(2213 / 10000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 true ⟨(-2231 : Int), 6249⟩ (vec6 ⟨(91
      : Int), 124⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩ ⟨(913 : Int), 999⟩ ⟨(-2213 : Int),
      9999⟩ ⟨(-2213 : Int), 9999⟩) ⟨(3 : Int), 999999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk
      x hmem
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hsp0
        · exact hsp1
        · exact hsp2) trivial
    rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 true (-(2231 / 6250 : ℝ)) (vec6 ((91 / 125 : ℝ)) (-(2213 / 10000 :
    ℝ)) (-(2213 / 10000 : ℝ)) ((913 / 1000 : ℝ)) (-(2213 / 10000 : ℝ)) (-(2213 / 10000 : ℝ))) (3 /
    1000000000000 : ℝ) x := by
    exact hrun box_nliLp_9922699028_cos_elim tree_nliLp_9922699028_cos_elim
      cert_nliLp_9922699028_cos_elim (by
        have hm := memVec6_qr box_nliLp_9922699028_cos_elim
          y1 y2 y3 y4 y5 y6 qr2 qr2 qr2 qr252 qr2 qr2 qr252 qr252 qr252 qrS8Hi qr252 qr252 (by
          decide +kernel)
        simp only [qr2_eq, qr252_eq, qrS8Hi_eq] at hm
        exact hm ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
          ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (1797 / 2500 : ℝ)) 0 true
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le 1797 2500 3 1000000000000) hpos
  simp only [↓reduceIte, vec6, Fin.val_zero] at hres; linarith only [hres]

theorem lpW1_5835568093 : lpIneqStatement_028 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  simp only [hfl_0_0402827, hfl_0_212119, hfl_0_266118, hfl_0_299046, hfl_0_404131, hfl_0_643273,
    hfl_1_0494, hfl_2_18, hfl_2_25, hfl_2_36, hfl_2_52] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (59 / 25 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 /
    50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧
    y4 ≤ (9 / 4 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ)
    ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(78901003 : Int), 49999999⟩ : ℝ) = (78901003 / 50000000 : ℝ) := qrToQ_rat_eq
    ⟨(78901003 : Int), 49999999⟩ 78901003 50000000
  have hRm_c : (qrToQ ⟨(3 : Int), 999999999999⟩ : ℝ) = (3 / 1000000000000 : ℝ) := qrToQ_rat_eq ⟨(3 :
    Int), 999999999999⟩ 3 1000000000000
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-404131 : Int), 999999⟩ ⟨(212119 : Int), 999999⟩
    ⟨(-402827 : Int), 9999999⟩ ⟨(-149523 : Int), 499999⟩ ⟨(643273 : Int), 999999⟩ ⟨(-133059 : Int),
    499999⟩ i) : ℝ)) = vec6 (-(404131 / 1000000 : ℝ)) ((212119 / 1000000 : ℝ)) (-(402827 / 10000000
    : ℝ)) (-(149523 / 500000 : ℝ)) ((643273 / 1000000 : ℝ)) (-(133059 / 500000 : ℝ)) := qr_vec6_eq
    (qrToQ_neg_rat_eq ⟨(-404131 : Int), 999999⟩ 404131 1000000) (qrToQ_rat_eq ⟨(212119 : Int),
    999999⟩ 212119 1000000) (qrToQ_neg_rat_eq ⟨(-402827 : Int), 9999999⟩ 402827 10000000)
    (qrToQ_neg_rat_eq ⟨(-149523 : Int), 499999⟩ 149523 500000) (qrToQ_rat_eq ⟨(643273 : Int),
    999999⟩ 643273 1000000) (qrToQ_neg_rat_eq ⟨(-133059 : Int), 499999⟩ 133059 500000)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(78901003 :
    Int), 49999999⟩ (vec6 ⟨(-404131 : Int), 999999⟩ ⟨(212119 : Int), 999999⟩ ⟨(-402827 : Int),
    9999999⟩ ⟨(-149523 : Int), 499999⟩ ⟨(643273 : Int), 999999⟩ ⟨(-133059 : Int), 499999⟩) ⟨(3 :
    Int), 999999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (78901003 /
    50000000 : ℝ) (vec6 (-(404131 / 1000000 : ℝ)) ((212119 / 1000000 : ℝ)) (-(402827 / 10000000 :
    ℝ)) (-(149523 / 500000 : ℝ)) ((643273 / 1000000 : ℝ)) (-(133059 / 500000 : ℝ))) (3 /
    1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(78901003 : Int), 49999999⟩
      (vec6 ⟨(-404131 : Int), 999999⟩ ⟨(212119 : Int), 999999⟩ ⟨(-402827 : Int), 9999999⟩ ⟨(-149523
      : Int), 499999⟩ ⟨(643273 : Int), 999999⟩ ⟨(-133059 : Int), 499999⟩) ⟨(3 : Int), 999999999999⟩
      none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (78901003 / 50000000 : ℝ) (vec6 (-(404131 / 1000000 : ℝ))
    ((212119 / 1000000 : ℝ)) (-(402827 / 10000000 : ℝ)) (-(149523 / 500000 : ℝ)) ((643273 / 1000000
    : ℝ)) (-(133059 / 500000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_5835568093_cos_elim tree_nliLp_5835568093_cos_elim
      cert_nliLp_5835568093_cos_elim (by
        have hm := memVec6_qr box_nliLp_5835568093_cos_elim
          y1 y2 y3 y4 y5 y6 qr59_25 qr2 qr2 qr2 qr2 qr2 qr252 qr109 qr109 qr9_4 qr252 qr252 (by
          decide +kernel)
        simp only [qr59_25_eq, qr252_eq, qr2_eq, qr109_eq, qr9_4_eq] at hm
        exact hm ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hb2.2⟩ ⟨hb3.1, hb3.2⟩ ⟨hb4.1, hb4.2⟩ ⟨hb5.1, hb5.2⟩
          ⟨hb6.1, hb6.2⟩)
  have hres := dihSlot_of_cosElim_box (M_up := (7317 / 10000 : ℝ)) 1 false
    ⟨by linarith only [hb1.1], by linarith only [hb1.2]⟩
    ⟨by linarith only [hb2.1], by linarith only [hb2.2]⟩
    ⟨by linarith only [hb3.1], by linarith only [hb3.2]⟩
    ⟨by linarith only [hb4.1], by linarith only [hb4.2]⟩
    ⟨by linarith only [hb5.1], by linarith only [hb5.2]⟩
    ⟨by linarith only [hb6.1], by linarith only [hb6.2]⟩
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (by
      dsimp only [vec6]
      linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2,
        hb5.1, hb5.2, hb6.1, hb6.2])
    (pow13_div_le 7317 10000 3 1000000000000) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith only [hres]

end Kepler.Nli.LpCompact.CloseW1
