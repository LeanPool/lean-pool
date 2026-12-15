/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Hilbert16.Main
public import LeanPool.Hilbert16.Paper.FiniteWitnesses
public import LeanPool.Hilbert16.Paper.RootCertification
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_hilbert16_power_lower_bound :
    Hilbert16Target.MainClaim :=
  _root_.hilbert16_power_lower_bound

public theorem problem_finite_witnesses :
    ∀ (D : Nat),
      @LE.le.{0} Nat instLENat
          (@OfNat.ofNat.{0} Nat (nat_lit 343) (instOfNatNat (nat_lit 343))) D →
        have q :=
          Real.sqrt
            (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
             (@OfNat.ofNat.{0} Real (nat_lit 101)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 101) Real.instNatCast
               (@Nat.instAtLeastTwoHAddOfNat
                (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))
                (@Nat.instNeZeroSucc
                 (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99)))))))
             (Real.sqrt
              (@OfNat.ofNat.{0} Real (nat_lit 10593)
               (@instOfNatAtLeastTwo.{0} Real (nat_lit 10593) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat
                 (@OfNat.ofNat.{0} Nat (nat_lit 10592) (instOfNatNat (nat_lit 10592)))
                 (@Nat.instNeZeroSucc
                  (@OfNat.ofNat.{0} Nat (nat_lit 10591)
                   (instOfNatNat (nat_lit 10591)))))))));
        have β :=
          @HDiv.hDiv.{0, 0, 0} Real Real Real
            (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (Real.log
             (@OfNat.ofNat.{0} Real (nat_lit 367)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 367) Real.instNatCast
               (@Nat.instAtLeastTwoHAddOfNat
                (@OfNat.ofNat.{0} Nat (nat_lit 366) (instOfNatNat (nat_lit 366)))
                (@Nat.instNeZeroSucc
                 (@OfNat.ofNat.{0} Nat (nat_lit 365) (instOfNatNat (nat_lit 365))))))))
            (Real.log q);
        @Exists.{1} Nat fun j ↦
          @Exists.{1} Hilbert16Target.PolynomialVectorField fun X ↦
            @Exists.{1} Nat fun k ↦
             @Exists.{1} (Fin k → Set.{0} Hilbert16Target.Plane) fun O ↦
              And
               (@LE.le.{0} Nat instLENat
                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) j)
               (And
                (@Eq.{1} Nat k
                 (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                  (@instHPow.{0, 0} Nat Nat
                   (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))
                  (@OfNat.ofNat.{0} Nat (nat_lit 367) (instOfNatNat (nat_lit 367)))
                  j))
                (And
                 (@LE.le.{0} Real Real.instLE
                  (@HMul.hMul.{0, 0, 0} Real Real Real
                   (@instHMul.{0} Real Real.instMul)
                   (@OfNat.ofNat.{0} Real (nat_lit 24)
                    (@instOfNatAtLeastTwo.{0} Real (nat_lit 24) Real.instNatCast
                     (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 23)
                       (instOfNatNat (nat_lit 23)))
                      (@Nat.instNeZeroSucc
                       (@OfNat.ofNat.{0} Nat (nat_lit 22)
                        (instOfNatNat (nat_lit 22)))))))
                   (@HPow.hPow.{0, 0, 0} Real Nat Real
                    (@instHPow.{0, 0} Real Nat
                     (@NPow.toPow.{0} Real
                      (@Monoid.toNPow.{0} Real Real.instMonoid)))
                    q j))
                  (@Nat.cast.{0} Real Real.instNatCast D))
                 (And
                  (@LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast D)
                   (@HMul.hMul.{0, 0, 0} Real Real Real
                    (@instHMul.{0} Real Real.instMul)
                    (@OfNat.ofNat.{0} Real (nat_lit 24)
                     (@instOfNatAtLeastTwo.{0} Real (nat_lit 24) Real.instNatCast
                      (@Nat.instAtLeastTwoHAddOfNat
                       (@OfNat.ofNat.{0} Nat (nat_lit 23)
                        (instOfNatNat (nat_lit 23)))
                       (@Nat.instNeZeroSucc
                        (@OfNat.ofNat.{0} Nat (nat_lit 22)
                         (instOfNatNat (nat_lit 22)))))))
                    (@HPow.hPow.{0, 0, 0} Real Nat Real
                     (@instHPow.{0, 0} Real Nat
                      (@NPow.toPow.{0} Real
                       (@Monoid.toNPow.{0} Real Real.instMonoid)))
                     q
                     (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                      (@instHAdd.{0} Nat instAddNat) j
                      (@OfNat.ofNat.{0} Nat (nat_lit 1)
                       (instOfNatNat (nat_lit 1)))))))
                  (And
                   (∀
                    (i :
                     Fin
                      (@OfNat.ofNat.{0} Nat (nat_lit 2)
                       (instOfNatNat (nat_lit 2)))),
                    @LE.le.{0} Nat instLENat
                     (@MvPolynomial.totalDegree.{0, 0} Real
                      (Fin
                       (@OfNat.ofNat.{0} Nat (nat_lit 2)
                        (instOfNatNat (nat_lit 2))))
                      Real.instCommSemiring (X i))
                     D)
                   (And
                    (@LT.lt.{0} Real Real.instLT
                     (@HPow.hPow.{0, 0, 0} Real Real Real
                      (@instHPow.{0, 0} Real Real Real.instPow)
                      (@HDiv.hDiv.{0, 0, 0} Real Real Real
                       (@instHDiv.{0} Real
                        (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                       (@Nat.cast.{0} Real Real.instNatCast D)
                       (@OfNat.ofNat.{0} Real (nat_lit 343)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 343)
                         Real.instNatCast
                         (@Nat.instAtLeastTwoHAddOfNat
                          (@OfNat.ofNat.{0} Nat (nat_lit 342)
                           (instOfNatNat (nat_lit 342)))
                          (@Nat.instNeZeroSucc
                           (@OfNat.ofNat.{0} Nat (nat_lit 341)
                            (instOfNatNat (nat_lit 341))))))))
                      β)
                     (@Nat.cast.{0} Real Real.instNatCast k))
                    (And
                     (@Function.Injective.{1, 1} (Fin k)
                      (Set.{0} Hilbert16Target.Plane) O)
                     (∀ (r : Fin k),
                      Hilbert16Target.HyperbolicLimitCycle X (O r)))))))) :=
  _root_.Hilbert16.Paper.finite_witnesses

public theorem problem_root_certification :
    @Exists.{1} Real fun a ↦
      @Exists.{1} Real fun γ ↦
        @Exists.{1}
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 49) (instOfNatNat (nat_lit 49))) → Real)
          fun α ↦
          @Exists.{1}
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 49) (instOfNatNat (nat_lit 49))) → Real)
            fun b ↦
            And
             (@LT.lt.{0} Real Real.instLT
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
              a)
             (And
              (@LT.lt.{0} Real Real.instLT
               (@OfNat.ofNat.{0} Real (nat_lit 0)
                (@Zero.toOfNat0.{0} Real Real.instZero))
               γ)
              (And
               (∀
                (i :
                 Fin (@OfNat.ofNat.{0} Nat (nat_lit 49) (instOfNatNat (nat_lit 49)))),
                And
                 (@LT.lt.{0} Real Real.instLT
                  (@OfNat.ofNat.{0} Real (nat_lit 0)
                   (@Zero.toOfNat0.{0} Real Real.instZero))
                  (α i))
                 (@LT.lt.{0} Real Real.instLT
                  (@OfNat.ofNat.{0} Real (nat_lit 0)
                   (@Zero.toOfNat0.{0} Real Real.instZero))
                  (b i)))
               (And
                (@Eq.{1} Real γ
                 (@HPow.hPow.{0, 0, 0} Real Int Real
                  (@instHPow.{0, 0} Real Int
                   (@ZPow.toPow.{0} Real
                    (@DivInvMonoid.toZPow.{0} Real Real.instDivInvMonoid)))
                  (@OfNat.ofNat.{0} Real (nat_lit 2)
                   (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                     (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                     (@Nat.instNeZeroSucc
                      (@OfNat.ofNat.{0} Nat (nat_lit 0)
                       (instOfNatNat (nat_lit 0)))))))
                  (@Neg.neg.{0} Int Int.instNegInt
                   (@OfNat.ofNat.{0} Int (nat_lit 360) (@instOfNat (nat_lit 360))))))
                (And
                 (@Exists.{1} Int fun m ↦
                  @Exists.{1} Int fun e ↦
                   @Eq.{1} Real a
                    (@HMul.hMul.{0, 0, 0} Real Real Real
                     (@instHMul.{0} Real Real.instMul)
                     (@Int.cast.{0} Real Real.instIntCast m)
                     (@HPow.hPow.{0, 0, 0} Real Int Real
                      (@instHPow.{0, 0} Real Int
                       (@ZPow.toPow.{0} Real
                        (@DivInvMonoid.toZPow.{0} Real Real.instDivInvMonoid)))
                      (@OfNat.ofNat.{0} Real (nat_lit 2)
                       (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                        Real.instNatCast
                        (@Nat.instAtLeastTwoHAddOfNat
                         (@OfNat.ofNat.{0} Nat (nat_lit 1)
                          (instOfNatNat (nat_lit 1)))
                         (@Nat.instNeZeroSucc
                          (@OfNat.ofNat.{0} Nat (nat_lit 0)
                           (instOfNatNat (nat_lit 0)))))))
                      e)))
                 (And
                  (@Exists.{1} Int fun m ↦
                   @Exists.{1} Int fun e ↦
                    @Eq.{1} Real γ
                     (@HMul.hMul.{0, 0, 0} Real Real Real
                      (@instHMul.{0} Real Real.instMul)
                      (@Int.cast.{0} Real Real.instIntCast m)
                      (@HPow.hPow.{0, 0, 0} Real Int Real
                       (@instHPow.{0, 0} Real Int
                        (@ZPow.toPow.{0} Real
                         (@DivInvMonoid.toZPow.{0} Real
                          Real.instDivInvMonoid)))
                       (@OfNat.ofNat.{0} Real (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                         Real.instNatCast
                         (@Nat.instAtLeastTwoHAddOfNat
                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                           (instOfNatNat (nat_lit 1)))
                          (@Nat.instNeZeroSucc
                           (@OfNat.ofNat.{0} Nat (nat_lit 0)
                            (instOfNatNat (nat_lit 0)))))))
                       e)))
                  (And
                   (∀
                    (i :
                     Fin
                      (@OfNat.ofNat.{0} Nat (nat_lit 49)
                       (instOfNatNat (nat_lit 49)))),
                    And
                     (@Exists.{1} Int fun m ↦
                      @Exists.{1} Int fun e ↦
                       @Eq.{1} Real (α i)
                        (@HMul.hMul.{0, 0, 0} Real Real Real
                         (@instHMul.{0} Real Real.instMul)
                         (@Int.cast.{0} Real Real.instIntCast m)
                         (@HPow.hPow.{0, 0, 0} Real Int Real
                          (@instHPow.{0, 0} Real Int
                           (@ZPow.toPow.{0} Real
                            (@DivInvMonoid.toZPow.{0} Real
                             Real.instDivInvMonoid)))
                          (@OfNat.ofNat.{0} Real (nat_lit 2)
                           (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                            Real.instNatCast
                            (@Nat.instAtLeastTwoHAddOfNat
                             (@OfNat.ofNat.{0} Nat (nat_lit 1)
                              (instOfNatNat (nat_lit 1)))
                             (@Nat.instNeZeroSucc
                              (@OfNat.ofNat.{0} Nat (nat_lit 0)
                               (instOfNatNat (nat_lit 0)))))))
                          e)))
                     (@Exists.{1} Int fun m ↦
                      @Exists.{1} Int fun e ↦
                       @Eq.{1} Real (b i)
                        (@HMul.hMul.{0, 0, 0} Real Real Real
                         (@instHMul.{0} Real Real.instMul)
                         (@Int.cast.{0} Real Real.instIntCast m)
                         (@HPow.hPow.{0, 0, 0} Real Int Real
                          (@instHPow.{0, 0} Real Int
                           (@ZPow.toPow.{0} Real
                            (@DivInvMonoid.toZPow.{0} Real
                             Real.instDivInvMonoid)))
                          (@OfNat.ofNat.{0} Real (nat_lit 2)
                           (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                            Real.instNatCast
                            (@Nat.instAtLeastTwoHAddOfNat
                             (@OfNat.ofNat.{0} Nat (nat_lit 1)
                              (instOfNatNat (nat_lit 1)))
                             (@Nat.instNeZeroSucc
                              (@OfNat.ofNat.{0} Nat (nat_lit 0)
                               (instOfNatNat (nat_lit 0)))))))
                          e))))
                   (@Exists.{1}
                    (Fin
                      (@OfNat.ofNat.{0} Nat (nat_lit 367)
                       (instOfNatNat (nat_lit 367))) →
                     Real)
                    fun z ↦
                    And
                     (@Function.Injective.{1, 1}
                      (Fin
                       (@OfNat.ofNat.{0} Nat (nat_lit 367)
                        (instOfNatNat (nat_lit 367))))
                      Real z)
                     (And
                      (@Eq.{1} Real
                       (z
                        (@OfNat.ofNat.{0}
                         (Fin
                          (@OfNat.ofNat.{0} Nat (nat_lit 367)
                           (instOfNatNat (nat_lit 367))))
                         (nat_lit 0)
                         (@Fin.instOfNat
                          (@OfNat.ofNat.{0} Nat (nat_lit 367)
                           (instOfNatNat (nat_lit 367)))
                          (@Nat.instNeZeroSucc
                           (@OfNat.ofNat.{0} Nat (nat_lit 366)
                            (instOfNatNat (nat_lit 366))))
                          (nat_lit 0))))
                       (@OfNat.ofNat.{0} Real (nat_lit 0)
                        (@Zero.toOfNat0.{0} Real Real.instZero)))
                      (∀
                       (j :
                        Fin
                         (@OfNat.ofNat.{0} Nat (nat_lit 367)
                          (instOfNatNat (nat_lit 367)))),
                       And
                        (@Membership.mem.{0, 0} Real (Set.{0} Real)
                         (@Set.instMembership.{0} Real)
                         (@Set.Ioo.{0} Real Real.instPreorder
                          (@Neg.neg.{0} Real Real.instNeg
                           (@OfNat.ofNat.{0} Real (nat_lit 22)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 22)
                             Real.instNatCast
                             (@Nat.instAtLeastTwoHAddOfNat
                              (@OfNat.ofNat.{0} Nat (nat_lit 21)
                               (instOfNatNat (nat_lit 21)))
                              (@Nat.instNeZeroSucc
                               (@OfNat.ofNat.{0} Nat (nat_lit 20)
                                (instOfNatNat (nat_lit 20))))))))
                          (@OfNat.ofNat.{0} Real (nat_lit 22)
                           (@instOfNatAtLeastTwo.{0} Real (nat_lit 22)
                            Real.instNatCast
                            (@Nat.instAtLeastTwoHAddOfNat
                             (@OfNat.ofNat.{0} Nat (nat_lit 21)
                              (instOfNatNat (nat_lit 21)))
                             (@Nat.instNeZeroSucc
                              (@OfNat.ofNat.{0} Nat (nat_lit 20)
                               (instOfNatNat (nat_lit 20))))))))
                         (z j))
                        (And
                         (@Eq.{1} Real
                          (Hilbert16.template
                           (@OfNat.ofNat.{0} Nat (nat_lit 49)
                            (instOfNatNat (nat_lit 49)))
                           a γ α b (z j))
                          (@OfNat.ofNat.{0} Real (nat_lit 0)
                           (@Zero.toOfNat0.{0} Real Real.instZero)))
                         (And
                          (@DifferentiableAt.{0, 0, 0} Real
                           (@DenselyNormedField.toNontriviallyNormedField.{0}
                            Real Real.denselyNormedField)
                           Real Real.instAddCommGroup
                           (@Semiring.toModule.{0} Real
                            (@CommSemiring.toSemiring.{0} Real
                             (@Semifield.toCommSemiring.{0} Real
                              (@Field.toSemifield.{0} Real
                               (@NormedField.toField.{0} Real
                                (@NontriviallyNormedField.toNormedField.{0}
                                 Real
                                 (@DenselyNormedField.toNontriviallyNormedField.{0}
                                  Real Real.denselyNormedField)))))))
                           (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real
                             Real.pseudoMetricSpace))
                           Real Real.instAddCommGroup
                           (@Semiring.toModule.{0} Real
                            (@CommSemiring.toSemiring.{0} Real
                             (@Semifield.toCommSemiring.{0} Real
                              (@Field.toSemifield.{0} Real
                               (@NormedField.toField.{0} Real
                                (@NontriviallyNormedField.toNormedField.{0}
                                 Real
                                 (@DenselyNormedField.toNontriviallyNormedField.{0}
                                  Real Real.denselyNormedField)))))))
                           (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real
                             Real.pseudoMetricSpace))
                           (Hilbert16.template
                            (@OfNat.ofNat.{0} Nat (nat_lit 49)
                             (instOfNatNat (nat_lit 49)))
                            a γ α b)
                           (z j))
                          (@Ne.{1} Real
                           (@deriv.{0, 0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0}
                             Real Real.denselyNormedField)
                            Real Real.instAddCommGroup
                            (@Semiring.toModule.{0} Real
                             (@CommSemiring.toSemiring.{0} Real
                              (@Semifield.toCommSemiring.{0} Real
                               (@Field.toSemifield.{0} Real
                                (@NormedField.toField.{0} Real
                                 (@NontriviallyNormedField.toNormedField.{0}
                                  Real
                                  (@DenselyNormedField.toNontriviallyNormedField.{0}
                                   Real
                                   Real.denselyNormedField)))))))
                            (@UniformSpace.toTopologicalSpace.{0} Real
                             (@PseudoMetricSpace.toUniformSpace.{0} Real
                              Real.pseudoMetricSpace))
                            (Hilbert16.template
                             (@OfNat.ofNat.{0} Nat (nat_lit 49)
                              (instOfNatNat (nat_lit 49)))
                             a γ α b)
                            (z j))
                           (@OfNat.ofNat.{0} Real (nat_lit 0)
                            (@Zero.toOfNat0.{0} Real
                             Real.instZero)))))))))))))) :=
  _root_.Hilbert16.root_certification
