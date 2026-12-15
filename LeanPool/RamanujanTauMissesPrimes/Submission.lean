/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RamanujanTauMissesPrimes.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_theorem :
    ∀ (R : RamanujanTau),
      ABC →
        Proposition54 R →
          @Exists.{1} Real fun C ↦
            And
              (@LT.lt.{0} Real Real.instLT
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                C)
              (@Exists.{1} Real fun X₀ ↦
                And
                  (@LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0)
                      (@Zero.toOfNat0.{0} Real Real.instZero))
                    X₀)
                  (∀ (X : Real),
                    @LT.lt.{0} Real Real.instLT X₀ X →
                      @LE.le.{0} Real Real.instLE
                        (@Nat.cast.{0} Real Real.instNatCast (S R X))
                        (@HMul.hMul.{0, 0, 0} Real Real Real
                          (@instHMul.{0} Real Real.instMul) C
                          (@HPow.hPow.{0, 0, 0} Real Real Real
                            (@instHPow.{0, 0} Real Real Real.instPow) X
                            (@HDiv.hDiv.{0, 0, 0} Real Real Real
                              (@instHDiv.{0} Real
                                (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                              (@OfNat.ofNat.{0} Real (nat_lit 13)
                                (@instOfNatAtLeastTwo.{0} Real (nat_lit 13) Real.instNatCast
                                  (@Nat.instAtLeastTwoHAddOfNat
                                    (@OfNat.ofNat.{0} Nat (nat_lit 12)
                                      (instOfNatNat (nat_lit 12)))
                                    (@Nat.instNeZeroSucc
                                      (@OfNat.ofNat.{0} Nat (nat_lit 11)
                                        (instOfNatNat (nat_lit 11)))))))
                              (@OfNat.ofNat.{0} Real (nat_lit 22)
                                (@instOfNatAtLeastTwo.{0} Real (nat_lit 22) Real.instNatCast
                                  (@Nat.instAtLeastTwoHAddOfNat
                                    (@OfNat.ofNat.{0} Nat (nat_lit 21)
                                      (instOfNatNat (nat_lit 21)))
                                    (@Nat.instNeZeroSucc
                                      (@OfNat.ofNat.{0} Nat (nat_lit 20)
                                        (instOfNatNat (nat_lit 20)))))))))))) :=
  _root_.main_theorem

public theorem problem_reduction_lemma :
    ∀ (R : RamanujanTau),
      ABC →
        Proposition54 R →
          @Exists.{1} Real fun C ↦
            And
              (@LT.lt.{0} Real Real.instLT
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                C)
              (@Exists.{1} Real fun X₀ ↦
                And
                  (@LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0)
                      (@Zero.toOfNat0.{0} Real Real.instZero))
                    X₀)
                  (∀ (X : Real),
                    @LT.lt.{0} Real Real.instLT X₀ X →
                      @LE.le.{0} Real Real.instLE
                        (@Nat.cast.{0} Real Real.instNatCast (S R X))
                        (@HMul.hMul.{0, 0, 0} Real Real Real
                          (@instHMul.{0} Real Real.instMul) C
                          (@HAdd.hAdd.{0, 0, 0} Real Real Real
                            (@instHAdd.{0} Real Real.instAdd)
                            (@HAdd.hAdd.{0, 0, 0} Real Real Real
                              (@instHAdd.{0} Real Real.instAdd)
                              (@HAdd.hAdd.{0, 0, 0} Real Real Real
                                (@instHAdd.{0} Real Real.instAdd)
                                (@HAdd.hAdd.{0, 0, 0} Real Real Real
                                  (@instHAdd.{0} Real Real.instAdd)
                                  (@HMul.hMul.{0, 0, 0} Real Real Real
                                    (@instHMul.{0} Real Real.instMul)
                                    (@HPow.hPow.{0, 0, 0} Real Real Real
                                      (@instHPow.{0, 0} Real Real Real.instPow) X
                                      (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                        (@instHDiv.{0} Real
                                          (@DivInvMonoid.toDiv.{0} Real
                                            Real.instDivInvMonoid))
                                        (@OfNat.ofNat.{0} Real (nat_lit 1)
                                          (@One.toOfNat1.{0} Real Real.instOne))
                                        (@OfNat.ofNat.{0} Real (nat_lit 2)
                                          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                                            Real.instNatCast
                                            (@Nat.instAtLeastTwoHAddOfNat
                                              (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                                (instOfNatNat (nat_lit 1)))
                                              (@Nat.instNeZeroSucc
                                                (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                                  (instOfNatNat (nat_lit 0)))))))))
                                    (Real.log X))
                                  (@HPow.hPow.{0, 0, 0} Real Real Real
                                    (@instHPow.{0, 0} Real Real Real.instPow) X
                                    (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                      (@instHDiv.{0} Real
                                        (@DivInvMonoid.toDiv.{0} Real
                                          Real.instDivInvMonoid))
                                      (@OfNat.ofNat.{0} Real (nat_lit 13)
                                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 13)
                                          Real.instNatCast
                                          (@Nat.instAtLeastTwoHAddOfNat
                                            (@OfNat.ofNat.{0} Nat (nat_lit 12)
                                              (instOfNatNat (nat_lit 12)))
                                            (@Nat.instNeZeroSucc
                                              (@OfNat.ofNat.{0} Nat (nat_lit 11)
                                                (instOfNatNat (nat_lit 11)))))))
                                      (@OfNat.ofNat.{0} Real (nat_lit 22)
                                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 22)
                                          Real.instNatCast
                                          (@Nat.instAtLeastTwoHAddOfNat
                                            (@OfNat.ofNat.{0} Nat (nat_lit 21)
                                              (instOfNatNat (nat_lit 21)))
                                            (@Nat.instNeZeroSucc
                                              (@OfNat.ofNat.{0} Nat (nat_lit 20)
                                                (instOfNatNat (nat_lit 20))))))))))
                                (@HPow.hPow.{0, 0, 0} Real Real Real
                                  (@instHPow.{0, 0} Real Real Real.instPow) X
                                  (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                    (@instHDiv.{0} Real
                                      (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                    (@OfNat.ofNat.{0} Real (nat_lit 6)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 6)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                            (instOfNatNat (nat_lit 5)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                              (instOfNatNat (nat_lit 4)))))))
                                    (@OfNat.ofNat.{0} Real (nat_lit 11)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 11)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 10)
                                            (instOfNatNat (nat_lit 10)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 9)
                                              (instOfNatNat (nat_lit 9))))))))))
                              (@Nat.cast.{0} Real Real.instNatCast (E2 X)))
                            (@Nat.cast.{0} Real Real.instNatCast (E4 X)))))) :=
  _root_.reduction_lemma

public theorem problem_abc_bound_E2 :
    ABC →
      ∀ (η : Real),
        @LT.lt.{0} Real Real.instLT
            (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) η →
          @Exists.{1} Real fun C ↦
            And
              (@LT.lt.{0} Real Real.instLT
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                C)
              (@Exists.{1} Real fun X₀ ↦
                And
                  (@LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0)
                      (@Zero.toOfNat0.{0} Real Real.instZero))
                    X₀)
                  (∀ (X : Real),
                    @LT.lt.{0} Real Real.instLT X₀ X →
                      @LE.le.{0} Real Real.instLE
                        (@Nat.cast.{0} Real Real.instNatCast (E2 X))
                        (@HMul.hMul.{0, 0, 0} Real Real Real
                          (@instHMul.{0} Real Real.instMul) C
                          (@HPow.hPow.{0, 0, 0} Real Real Real
                            (@instHPow.{0, 0} Real Real Real.instPow) X
                            (@HAdd.hAdd.{0, 0, 0} Real Real Real
                              (@instHAdd.{0} Real Real.instAdd)
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real
                                  (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                (@OfNat.ofNat.{0} Real (nat_lit 4)
                                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 4)
                                    Real.instNatCast
                                    (@Nat.instAtLeastTwoHAddOfNat
                                      (@OfNat.ofNat.{0} Nat (nat_lit 3)
                                        (instOfNatNat (nat_lit 3)))
                                      (@Nat.instNeZeroSucc
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2)))))))
                                (@OfNat.ofNat.{0} Real (nat_lit 9)
                                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 9)
                                    Real.instNatCast
                                    (@Nat.instAtLeastTwoHAddOfNat
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                        (instOfNatNat (nat_lit 8)))
                                      (@Nat.instNeZeroSucc
                                        (@OfNat.ofNat.{0} Nat (nat_lit 7)
                                          (instOfNatNat (nat_lit 7))))))))
                              η))))) :=
  _root_.abc_bound_E2

public theorem problem_abc_bound_E4 :
    ABC →
      ∀ (η : Real),
        @LT.lt.{0} Real Real.instLT
            (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) η →
          @Exists.{1} Real fun C ↦
            And
              (@LT.lt.{0} Real Real.instLT
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                C)
              (@Exists.{1} Real fun X₀ ↦
                And
                  (@LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0)
                      (@Zero.toOfNat0.{0} Real Real.instZero))
                    X₀)
                  (∀ (X : Real),
                    @LT.lt.{0} Real Real.instLT X₀ X →
                      @LE.le.{0} Real Real.instLE
                        (@Nat.cast.{0} Real Real.instNatCast (E4 X))
                        (@HMul.hMul.{0, 0, 0} Real Real Real
                          (@instHMul.{0} Real Real.instMul) C
                          (@HPow.hPow.{0, 0, 0} Real Real Real
                            (@instHPow.{0, 0} Real Real Real.instPow) X
                            (@HAdd.hAdd.{0, 0, 0} Real Real Real
                              (@instHAdd.{0} Real Real.instAdd)
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real
                                  (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                (@OfNat.ofNat.{0} Real (nat_lit 1)
                                  (@One.toOfNat1.{0} Real Real.instOne))
                                (@OfNat.ofNat.{0} Real (nat_lit 5)
                                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 5)
                                    Real.instNatCast
                                    (@Nat.instAtLeastTwoHAddOfNat
                                      (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                        (instOfNatNat (nat_lit 4)))
                                      (@Nat.instNeZeroSucc
                                        (@OfNat.ofNat.{0} Nat (nat_lit 3)
                                          (instOfNatNat (nat_lit 3))))))))
                              η))))) :=
  _root_.abc_bound_E4
