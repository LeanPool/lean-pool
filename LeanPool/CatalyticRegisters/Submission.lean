/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CatalyticRegisters.BalancedProduct
public import LeanPool.CatalyticRegisters.DigitSumDichotomy
public import LeanPool.CatalyticRegisters.FourRegisterPowering
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_rp_pass_two_iff :
    ∀ (p t : Nat),
      Catalytic.IsPrime p →
        LE.le 1 t →
          ∀ (f : List Nat),
            Iff (Catalytic.InRPPass2 p t f)
              (∀ (d : Nat),
                LE.le 2 d →
                  Ne (HMod.hMod (List.getD f d 0) p) 0 →
                    LE.le (Catalytic.digitSum p d)
                      (Min.min (HSub.hSub p 1) (HSub.hSub t 1))) :=
  _root_.Catalytic.rp_pass_two_iff

public theorem problem_four_reg_powering_x13.{u} :
    ∀ {R : Type u} [Catalytic.CRing R] (N : Nat),
      LE.le 1 N →
        ∀ (invD8 invFact12 invFactLen : R),
          Eq (HMul.hMul invD8 (Catalytic.CRing.intCast 2656207148788801777680)) 1 →
            Eq (HMul.hMul invFact12 (Catalytic.CRing.natCast (Catalytic.fact 12))) 1 →
              Eq
                  (HMul.hMul invFactLen
                    (Catalytic.CRing.natCast
                      (Catalytic.fact
                        (List.length
                          (Catalytic.baseDigits 13 Catalytic.four_reg_powering_x13._proof_1
                            N)))))
                  1 →
                Exists fun (prog : List (Catalytic.Pass4Instr R)) ↦
                  have ℓ :=
                    HSub.hSub
                      (List.length
                        (Catalytic.baseDigits 13 Catalytic.four_reg_powering_x13._proof_1
                          N))
                      1;
                  And (LE.le (HPow.hPow 13 ℓ) N)
                    (And
                      (LT.lt (HMul.hMul 3 (Catalytic.Pass4Prog.accesses prog))
                        (HMul.hMul 104 (HPow.hPow 8 ℓ)))
                      (∀ (x o u r1 r2 : R),
                        Eq
                          (Catalytic.Pass4Prog.exec x prog
                            (Prod.mk o (Prod.mk u (Prod.mk r1 r2))))
                          (Prod.mk (HAdd.hAdd o (Catalytic.CRing.pow x N))
                            (Prod.mk u (Prod.mk r1 r2))))) :=
  _root_.Catalytic.four_reg_powering_x13

public theorem problem_balancedProdProg_clean.{u} :
    ∀ {R : Type u} [Catalytic.CRing R] (k target : Nat) (sign : Int)
      (pool : List Nat) (offset : Nat),
      Or (Eq k 0) (LE.le (HAdd.hAdd k 1) (List.length pool)) →
        List.Nodup (List.cons target pool) →
          ∀ (xs st : Nat → R),
            Eq
              (Catalytic.CatProg.exec xs
                (Catalytic.balancedProdProg k target sign pool offset) st)
              fun (r : Nat) ↦
              ite (Eq r target)
                (HAdd.hAdd (st target)
                  (HMul.hMul (Catalytic.CRing.intCast sign)
                    (Catalytic.rangeProd xs offset (HPow.hPow 2 k))))
                (st r) :=
  _root_.Catalytic.balancedProdProg_clean
