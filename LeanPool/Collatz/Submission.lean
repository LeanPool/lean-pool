/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Collatz.Certificate.Circuit
public import LeanPool.Collatz.Certificate.MCycle
public import LeanPool.Collatz.Certificate.VerifiedRange
public import LeanPool.Collatz.Korec
public import LeanPool.Collatz.TwoAdic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_reachesOne_below :
    ∀ (n : Nat), LE.le 1 n → LT.lt n 7281311744 → Collatz.ReachesOne n :=
  _root_.CollatzBig.Ext.reachesOne_below

public theorem problem_cycle_length_ge :
    ∀ {n p : Nat}, Collatz.IsCycle n p → Not (Collatz.ReachesOne n) → LE.le 492531 p :=
  _root_.CollatzBig.Ext.cycle_length_ge

public theorem problem_stopsBy_iff_goodSet :
    ∀ {k n : Nat},
      LT.lt k 301994 →
        LE.le 2 n →
          Iff
            (Exists fun (j : Nat) ↦
              And (Membership.mem (Finset.Icc 1 k) j)
                (LT.lt (Nat.iterate Collatz.kstepT j n) n))
            (Membership.mem (Collatz.goodSet k) (HMod.hMod n (HPow.hPow 2 k))) :=
  _root_.CollatzBig.Ext.stopsBy_iff_goodSet

public theorem problem_no_circuit :
    ∀ {n k l : Nat},
      Collatz.IsCircuit n k l → LT.lt k 6586818670 → And (Eq n 1) (And (Eq k 1) (Eq l 1)) :=
  _root_.CollatzBig.Circuit.no_circuit

public theorem problem_reachesOne_of_blocks_le_68 :
    ∀ {n K : Nat},
      LE.le 1 n →
        LE.le 1 K →
          Eq (Nat.iterate Collatz.kstepT K n) n →
            LE.le (Collatz.oddBlocks K n) 68 →
              LT.lt (Collatz.oddCount K n) 64497107 → Collatz.ReachesOne n :=
  _root_.CollatzBig.MCycle.reachesOne_of_blocks_le_68

public theorem problem_Qequiv_conj :
    ∀ (x : PadicInt 2),
      Eq ((Collatz.TwoAdic.Qequiv : PadicInt 2 → PadicInt 2) (Collatz.TwoAdic.T x))
        (Collatz.TwoAdic.shift ((Collatz.TwoAdic.Qequiv : PadicInt 2 → PadicInt 2) x)) :=
  _root_.Collatz.TwoAdic.Qequiv_conj

public theorem problem_korec :
    ∀ {c : Real},
      LT.lt (HDiv.hDiv (Real.log 3) (Real.log 4)) c →
        ∀ (q : Nat),
          Exists fun (N0 : Nat) ↦
            ∀ (N : Nat),
              GE.ge N N0 →
                LE.le
                  (HMul.hMul q
                    (Finset.card
                      (@Finset.filter _
                        (fun (n : Nat) ↦
                          ∀ (j : Nat),
                            LE.le (HPow.hPow (α := Real) (↑n : Real) c)
                              (↑(Nat.iterate Collatz.step j n) : Real))
                        (fun (a : Nat) ↦
                          Classical.propDecidable
                            (∀ (j : Nat),
                              LE.le (HPow.hPow (α := Real) (↑a : Real) c)
                                (↑(Nat.iterate Collatz.step j a) : Real)))
                        (Finset.range N))))
                  N :=
  _root_.Collatz.korec
