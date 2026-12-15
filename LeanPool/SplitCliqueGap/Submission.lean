/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SplitCliqueGap.R434.PolylogGap
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_universal_R434_linear :
    @Exists.{1} Nat fun N ↦
      ∀ (n : Nat),
        @LE.le.{0} Nat instLENat N n →
          @Exists.{2} Type fun V ↦
            @Exists.{1} (Fintype.{0} V) fun x ↦
              @Exists.{1} (DecidableEq.{1} V) fun x_1 ↦
                @Exists.{1} (SimpleGraph.{0} V) fun G ↦
                  And (@Eq.{1} Nat (@Fintype.card.{0} V x) n)
                    (And (@GapExtremal.IsSplit.{0} V G)
                      (And (@SimpleGraph.Connected.{0} V G)
                        (And
                          (@GapExtremal.R434.SurvivesCuts.{0} V x G
                            (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat
                              (@instHDiv.{0} Nat Nat.instDiv)
                              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                (@instHAdd.{0} Nat instAddNat) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                  (instOfNatNat (nat_lit 4))))
                              (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                (instOfNatNat (nat_lit 5)))))
                          (@LE.le.{0} Real Real.instLE
                            (@HMul.hMul.{0, 0, 0} Real Real Real
                              (@instHMul.{0} Real Real.instMul)
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real
                                  (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                (@HMul.hMul.{0, 0, 0} Real Real Real
                                  (@instHMul.{0} Real Real.instMul)
                                  (@HMul.hMul.{0, 0, 0} Real Real Real
                                    (@instHMul.{0} Real Real.instMul)
                                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                            (instOfNatNat (nat_lit 1)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                              (instOfNatNat (nat_lit 0)))))))
                                    (GapExtremal.R434.orderAmplitude
                                      (@OfNat.ofNat.{0} Real (nat_lit 78375)
                                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 78375)
                                          Real.instNatCast
                                          (@Nat.instAtLeastTwoHAddOfNat
                                            (@OfNat.ofNat.{0} Nat (nat_lit 78374)
                                              (instOfNatNat (nat_lit 78374)))
                                            (@Nat.instNeZeroSucc
                                              (@OfNat.ofNat.{0} Nat (nat_lit 78373)
                                                (instOfNatNat (nat_lit 78373)))))))
                                      (@HMul.hMul.{0, 0, 0} Real Real Real
                                        (@instHMul.{0} Real Real.instMul)
                                        (@OfNat.ofNat.{0} Real (nat_lit 200)
                                          (@instOfNatAtLeastTwo.{0} Real (nat_lit 200)
                                            Real.instNatCast
                                            (@Nat.instAtLeastTwoHAddOfNat
                                              (@OfNat.ofNat.{0} Nat (nat_lit 199)
                                                (instOfNatNat (nat_lit 199)))
                                              (@Nat.instNeZeroSucc
                                                (@OfNat.ofNat.{0} Nat (nat_lit 198)
                                                  (instOfNatNat (nat_lit 198)))))))
                                        (@HPow.hPow.{0, 0, 0} Real Nat Real
                                          (@instHPow.{0, 0} Real Nat
                                            (@NPow.toPow.{0} Real
                                              (@Monoid.toNPow.{0} Real Real.instMonoid)))
                                          (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                            (@instHDiv.{0} Real
                                              (@DivInvMonoid.toDiv.{0} Real
                                                Real.instDivInvMonoid))
                                            (@OfNat.ofNat.{0} Real (nat_lit 1080)
                                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 1080)
                                                Real.instNatCast
                                                (@Nat.instAtLeastTwoHAddOfNat
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 1079)
                                                    (instOfNatNat (nat_lit 1079)))
                                                  (@Nat.instNeZeroSucc
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 1078)
                                                      (instOfNatNat (nat_lit 1078)))))))
                                            (@OfNat.ofNat.{0} Real (nat_lit 7)
                                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 7)
                                                Real.instNatCast
                                                (@Nat.instAtLeastTwoHAddOfNat
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 6)
                                                    (instOfNatNat (nat_lit 6)))
                                                  (@Nat.instNeZeroSucc
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                                      (instOfNatNat (nat_lit 5))))))))
                                          (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                            (instOfNatNat (nat_lit 2)))))
                                      (Real.log
                                        (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                          (@instHDiv.{0} Real
                                            (@DivInvMonoid.toDiv.{0} Real
                                              Real.instDivInvMonoid))
                                          (@OfNat.ofNat.{0} Real (nat_lit 24)
                                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 24)
                                              Real.instNatCast
                                              (@Nat.instAtLeastTwoHAddOfNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 23)
                                                  (instOfNatNat (nat_lit 23)))
                                                (@Nat.instNeZeroSucc
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 22)
                                                    (instOfNatNat (nat_lit 22)))))))
                                          (@OfNat.ofNat.{0} Real (nat_lit 7)
                                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 7)
                                              Real.instNatCast
                                              (@Nat.instAtLeastTwoHAddOfNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 6)
                                                  (instOfNatNat (nat_lit 6)))
                                                (@Nat.instNeZeroSucc
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                                    (instOfNatNat (nat_lit 5)))))))))))
                                  (@HPow.hPow.{0, 0, 0} Real Nat Real
                                    (@instHPow.{0, 0} Real Nat
                                      (@NPow.toPow.{0} Real
                                        (@Monoid.toNPow.{0} Real Real.instMonoid)))
                                    (@Nat.cast.{0} Real Real.instNatCast n)
                                    (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                      (instOfNatNat (nat_lit 2)))))
                                (@HPow.hPow.{0, 0, 0} Real Real Real
                                  (@instHPow.{0, 0} Real Real Real.instPow)
                                  (Real.log (@Nat.cast.{0} Real Real.instNatCast n))
                                  (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                    (@instHDiv.{0} Real
                                      (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                    (@OfNat.ofNat.{0} Real (nat_lit 5)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 5)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                            (instOfNatNat (nat_lit 4)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 3)
                                              (instOfNatNat (nat_lit 3)))))))
                                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                            (instOfNatNat (nat_lit 1)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                              (instOfNatNat (nat_lit 0))))))))))
                              (Real.exp
                                (@HMul.hMul.{0, 0, 0} Real Real Real
                                  (@instHMul.{0} Real Real.instMul)
                                  (@Neg.neg.{0} Real Real.instNeg
                                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                            (instOfNatNat (nat_lit 1)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                              (instOfNatNat (nat_lit 0))))))))
                                  (Real.sqrt
                                    (@HMul.hMul.{0, 0, 0} Real Real Real
                                      (@instHMul.{0} Real Real.instMul)
                                      (Real.log
                                        (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                          (@instHDiv.{0} Real
                                            (@DivInvMonoid.toDiv.{0} Real
                                              Real.instDivInvMonoid))
                                          (@OfNat.ofNat.{0} Real (nat_lit 24)
                                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 24)
                                              Real.instNatCast
                                              (@Nat.instAtLeastTwoHAddOfNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 23)
                                                  (instOfNatNat (nat_lit 23)))
                                                (@Nat.instNeZeroSucc
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 22)
                                                    (instOfNatNat (nat_lit 22)))))))
                                          (@OfNat.ofNat.{0} Real (nat_lit 7)
                                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 7)
                                              Real.instNatCast
                                              (@Nat.instAtLeastTwoHAddOfNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 6)
                                                  (instOfNatNat (nat_lit 6)))
                                                (@Nat.instNeZeroSucc
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                                    (instOfNatNat (nat_lit 5)))))))))
                                      (Real.log
                                        (@Nat.cast.{0} Real Real.instNatCast n)))))))
                            (@GapExtremal.gap.{0} V x x_1 G))))) :=
  _root_.GapExtremal.R434.universal_R434_linear

public theorem problem_universal_R434_linear_mixed :
    @Exists.{1} Nat fun N ↦
      ∀ (n : Nat),
        @LE.le.{0} Nat instLENat N n →
          @Exists.{2} Type fun V ↦
            @Exists.{1} (Fintype.{0} V) fun x ↦
              @Exists.{1} (DecidableEq.{1} V) fun x_1 ↦
                @Exists.{1} (SimpleGraph.{0} V) fun G ↦
                  And (@Eq.{1} Nat (@Fintype.card.{0} V x) n)
                    (And (@GapExtremal.IsSplit.{0} V G)
                      (And (@SimpleGraph.Connected.{0} V G)
                        (And
                          (@GapExtremal.R434.SurvivesCuts.{0} V x G
                            (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat
                              (@instHDiv.{0} Nat Nat.instDiv)
                              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                (@instHAdd.{0} Nat instAddNat) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                  (instOfNatNat (nat_lit 4))))
                              (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                (instOfNatNat (nat_lit 5)))))
                          (@LE.le.{0} Real Real.instLE
                            (@HMul.hMul.{0, 0, 0} Real Real Real
                              (@instHMul.{0} Real Real.instMul)
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real
                                  (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                (@HMul.hMul.{0, 0, 0} Real Real Real
                                  (@instHMul.{0} Real Real.instMul)
                                  (@HMul.hMul.{0, 0, 0} Real Real Real
                                    (@instHMul.{0} Real Real.instMul)
                                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                            (instOfNatNat (nat_lit 1)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                              (instOfNatNat (nat_lit 0)))))))
                                    (GapExtremal.R434.orderAmplitude
                                      (@OfNat.ofNat.{0} Real (nat_lit 78375)
                                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 78375)
                                          Real.instNatCast
                                          (@Nat.instAtLeastTwoHAddOfNat
                                            (@OfNat.ofNat.{0} Nat (nat_lit 78374)
                                              (instOfNatNat (nat_lit 78374)))
                                            (@Nat.instNeZeroSucc
                                              (@OfNat.ofNat.{0} Nat (nat_lit 78373)
                                                (instOfNatNat (nat_lit 78373)))))))
                                      (@HMul.hMul.{0, 0, 0} Real Real Real
                                        (@instHMul.{0} Real Real.instMul)
                                        (@OfNat.ofNat.{0} Real (nat_lit 200)
                                          (@instOfNatAtLeastTwo.{0} Real (nat_lit 200)
                                            Real.instNatCast
                                            (@Nat.instAtLeastTwoHAddOfNat
                                              (@OfNat.ofNat.{0} Nat (nat_lit 199)
                                                (instOfNatNat (nat_lit 199)))
                                              (@Nat.instNeZeroSucc
                                                (@OfNat.ofNat.{0} Nat (nat_lit 198)
                                                  (instOfNatNat (nat_lit 198)))))))
                                        (@HPow.hPow.{0, 0, 0} Real Nat Real
                                          (@instHPow.{0, 0} Real Nat
                                            (@NPow.toPow.{0} Real
                                              (@Monoid.toNPow.{0} Real Real.instMonoid)))
                                          (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                            (@instHDiv.{0} Real
                                              (@DivInvMonoid.toDiv.{0} Real
                                                Real.instDivInvMonoid))
                                            (@OfNat.ofNat.{0} Real (nat_lit 1080)
                                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 1080)
                                                Real.instNatCast
                                                (@Nat.instAtLeastTwoHAddOfNat
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 1079)
                                                    (instOfNatNat (nat_lit 1079)))
                                                  (@Nat.instNeZeroSucc
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 1078)
                                                      (instOfNatNat (nat_lit 1078)))))))
                                            (@OfNat.ofNat.{0} Real (nat_lit 7)
                                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 7)
                                                Real.instNatCast
                                                (@Nat.instAtLeastTwoHAddOfNat
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 6)
                                                    (instOfNatNat (nat_lit 6)))
                                                  (@Nat.instNeZeroSucc
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                                      (instOfNatNat (nat_lit 5))))))))
                                          (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                            (instOfNatNat (nat_lit 2)))))
                                      (Real.log
                                        (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                          (@instHDiv.{0} Real
                                            (@DivInvMonoid.toDiv.{0} Real
                                              Real.instDivInvMonoid))
                                          (@OfNat.ofNat.{0} Real (nat_lit 24)
                                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 24)
                                              Real.instNatCast
                                              (@Nat.instAtLeastTwoHAddOfNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 23)
                                                  (instOfNatNat (nat_lit 23)))
                                                (@Nat.instNeZeroSucc
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 22)
                                                    (instOfNatNat (nat_lit 22)))))))
                                          (@OfNat.ofNat.{0} Real (nat_lit 7)
                                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 7)
                                              Real.instNatCast
                                              (@Nat.instAtLeastTwoHAddOfNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 6)
                                                  (instOfNatNat (nat_lit 6)))
                                                (@Nat.instNeZeroSucc
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                                    (instOfNatNat (nat_lit 5)))))))))))
                                  (@HPow.hPow.{0, 0, 0} Real Nat Real
                                    (@instHPow.{0, 0} Real Nat
                                      (@NPow.toPow.{0} Real
                                        (@Monoid.toNPow.{0} Real Real.instMonoid)))
                                    (@Nat.cast.{0} Real Real.instNatCast n)
                                    (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                      (instOfNatNat (nat_lit 2)))))
                                (@HPow.hPow.{0, 0, 0} Real Real Real
                                  (@instHPow.{0, 0} Real Real Real.instPow)
                                  (Real.log (@Nat.cast.{0} Real Real.instNatCast n))
                                  (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                    (@instHDiv.{0} Real
                                      (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                    (@OfNat.ofNat.{0} Real (nat_lit 5)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 5)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                            (instOfNatNat (nat_lit 4)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 3)
                                              (instOfNatNat (nat_lit 3)))))))
                                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                            (instOfNatNat (nat_lit 1)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                              (instOfNatNat (nat_lit 0))))))))))
                              (Real.exp
                                (@HMul.hMul.{0, 0, 0} Real Real Real
                                  (@instHMul.{0} Real Real.instMul)
                                  (@Neg.neg.{0} Real Real.instNeg
                                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                                        Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                            (instOfNatNat (nat_lit 1)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                              (instOfNatNat (nat_lit 0))))))))
                                  (Real.sqrt
                                    (@HMul.hMul.{0, 0, 0} Real Real Real
                                      (@instHMul.{0} Real Real.instMul)
                                      (Real.log
                                        (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                          (@instHDiv.{0} Real
                                            (@DivInvMonoid.toDiv.{0} Real
                                              Real.instDivInvMonoid))
                                          (@OfNat.ofNat.{0} Real (nat_lit 24)
                                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 24)
                                              Real.instNatCast
                                              (@Nat.instAtLeastTwoHAddOfNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 23)
                                                  (instOfNatNat (nat_lit 23)))
                                                (@Nat.instNeZeroSucc
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 22)
                                                    (instOfNatNat (nat_lit 22)))))))
                                          (@OfNat.ofNat.{0} Real (nat_lit 7)
                                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 7)
                                              Real.instNatCast
                                              (@Nat.instAtLeastTwoHAddOfNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 6)
                                                  (instOfNatNat (nat_lit 6)))
                                                (@Nat.instNeZeroSucc
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                                    (instOfNatNat (nat_lit 5)))))))))
                                      (Real.log
                                        (@Nat.cast.{0} Real Real.instNatCast n)))))))
                            (@GapExtremal.gapWithFracFour.{0} V x x_1 G))))) :=
  _root_.GapExtremal.R434.universal_R434_linear_mixed

public theorem problem_universal_R434_polylog :
    @Exists.{1} Real fun k ↦
      And
        (@LT.lt.{0} Real Real.instLT
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) k)
        (@Exists.{1} Nat fun N ↦
          ∀ (n : Nat),
            @LE.le.{0} Nat instLENat N n →
              @Exists.{2} Type fun V ↦
                @Exists.{1} (Fintype.{0} V) fun x ↦
                  @Exists.{1} (DecidableEq.{1} V) fun x_1 ↦
                    @Exists.{1} (SimpleGraph.{0} V) fun G ↦
                      And (@Eq.{1} Nat (@Fintype.card.{0} V x) n)
                        (And (@GapExtremal.IsSplit.{0} V G)
                          (And (@SimpleGraph.Connected.{0} V G)
                            (@LE.le.{0} Real Real.instLE
                              (@HMul.hMul.{0, 0, 0} Real Real Real
                                (@instHMul.{0} Real Real.instMul)
                                (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                  (@instHDiv.{0} Real
                                    (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                  (@HMul.hMul.{0, 0, 0} Real Real Real
                                    (@instHMul.{0} Real Real.instMul) k
                                    (@HPow.hPow.{0, 0, 0} Real Nat Real
                                      (@instHPow.{0, 0} Real Nat
                                        (@NPow.toPow.{0} Real
                                          (@Monoid.toNPow.{0} Real Real.instMonoid)))
                                      (@Nat.cast.{0} Real Real.instNatCast n)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                        (instOfNatNat (nat_lit 2)))))
                                  (@HPow.hPow.{0, 0, 0} Real Real Real
                                    (@instHPow.{0, 0} Real Real Real.instPow)
                                    (Real.log (@Nat.cast.{0} Real Real.instNatCast n))
                                    (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                      (@instHDiv.{0} Real
                                        (@DivInvMonoid.toDiv.{0} Real
                                          Real.instDivInvMonoid))
                                      (@OfNat.ofNat.{0} Real (nat_lit 5)
                                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 5)
                                          Real.instNatCast
                                          (@Nat.instAtLeastTwoHAddOfNat
                                            (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                              (instOfNatNat (nat_lit 4)))
                                            (@Nat.instNeZeroSucc
                                              (@OfNat.ofNat.{0} Nat (nat_lit 3)
                                                (instOfNatNat (nat_lit 3)))))))
                                      (@OfNat.ofNat.{0} Real (nat_lit 2)
                                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                                          Real.instNatCast
                                          (@Nat.instAtLeastTwoHAddOfNat
                                            (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                              (instOfNatNat (nat_lit 1)))
                                            (@Nat.instNeZeroSucc
                                              (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                                (instOfNatNat (nat_lit 0))))))))))
                                (Real.exp
                                  (@HMul.hMul.{0, 0, 0} Real Real Real
                                    (@instHMul.{0} Real Real.instMul)
                                    (@Neg.neg.{0} Real Real.instNeg
                                      (@OfNat.ofNat.{0} Real (nat_lit 2)
                                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                                          Real.instNatCast
                                          (@Nat.instAtLeastTwoHAddOfNat
                                            (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                              (instOfNatNat (nat_lit 1)))
                                            (@Nat.instNeZeroSucc
                                              (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                                (instOfNatNat (nat_lit 0))))))))
                                    (Real.sqrt
                                      (@HMul.hMul.{0, 0, 0} Real Real Real
                                        (@instHMul.{0} Real Real.instMul)
                                        (Real.log
                                          (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                            (@instHDiv.{0} Real
                                              (@DivInvMonoid.toDiv.{0} Real
                                                Real.instDivInvMonoid))
                                            (@OfNat.ofNat.{0} Real (nat_lit 24)
                                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 24)
                                                Real.instNatCast
                                                (@Nat.instAtLeastTwoHAddOfNat
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 23)
                                                    (instOfNatNat (nat_lit 23)))
                                                  (@Nat.instNeZeroSucc
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 22)
                                                      (instOfNatNat (nat_lit 22)))))))
                                            (@OfNat.ofNat.{0} Real (nat_lit 7)
                                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 7)
                                                Real.instNatCast
                                                (@Nat.instAtLeastTwoHAddOfNat
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 6)
                                                    (instOfNatNat (nat_lit 6)))
                                                  (@Nat.instNeZeroSucc
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 5)
                                                      (instOfNatNat (nat_lit 5)))))))))
                                        (Real.log
                                          (@Nat.cast.{0} Real Real.instNatCast n)))))))
                              (@GapExtremal.gap.{0} V x x_1 G))))) :=
  _root_.GapExtremal.R434.universal_R434_polylog
