/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CompactnessAndDegeneracy.Compactness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_quantitativeCompactnessCounterexample :
    @Exists.{1} (Finset.{0} CompactnessConjecture.FiniteGraph) fun family ↦
      @Exists.{1} Real fun c ↦
        @Exists.{1} Real fun C ↦
          And (@Finset.Nonempty.{0} CompactnessConjecture.FiniteGraph family)
            (And
              (∀ (forbidden : CompactnessConjecture.FiniteGraph),
                @Membership.mem.{0, 0} CompactnessConjecture.FiniteGraph
                    (Finset.{0} CompactnessConjecture.FiniteGraph)
                    (@SetLike.instMembership.{0, 0}
                      (Finset.{0} CompactnessConjecture.FiniteGraph)
                      CompactnessConjecture.FiniteGraph
                      (@Finset.instSetLike.{0} CompactnessConjecture.FiniteGraph))
                    family forbidden →
                  And
                    (@SimpleGraph.Connected.{0}
                      (Fin (CompactnessConjecture.FiniteGraph.order forbidden))
                      (CompactnessConjecture.FiniteGraph.graph forbidden))
                    (And
                      (@SimpleGraph.IsBipartite.{0}
                        (Fin (CompactnessConjecture.FiniteGraph.order forbidden))
                        (CompactnessConjecture.FiniteGraph.graph forbidden))
                      (Not
                        (@SimpleGraph.IsAcyclic.{0}
                          (Fin (CompactnessConjecture.FiniteGraph.order forbidden))
                          (CompactnessConjecture.FiniteGraph.graph forbidden)))))
              (And
                (@LT.lt.{0} Real Real.instLT
                  (@OfNat.ofNat.{0} Real (nat_lit 0)
                    (@Zero.toOfNat0.{0} Real Real.instZero))
                  c)
                (And
                  (@LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0)
                      (@Zero.toOfNat0.{0} Real Real.instZero))
                    C)
                  (And (CompactnessConjecture.UniformMemberLower family c)
                    (And
                      (∀ (n : Nat) (host : SimpleGraph.{0} (Fin n)),
                        @CompactnessConjecture.FamilyFree family n host →
                          @LE.le.{0} Real Real.instLE
                            (@HPow.hPow.{0, 0, 0} Real Nat Real
                              (@instHPow.{0, 0} Real Nat
                                (@NPow.toPow.{0} Real
                                  (@Monoid.toNPow.{0} Real Real.instMonoid)))
                              (@Nat.cast.{0} Real Real.instNatCast
                                (@Finset.card.{0} (Sym2.{0} (Fin n))
                                  (@SimpleGraph.edgeFinset.{0} (Fin n) host
                                    (@SimpleGraph.fintypeEdgeSet.{0} (Fin n) host
                                      (@Sym2.instFintype.{0} (Fin n) (Fin.fintype n))
                                      fun a b ↦
                                      Classical.propDecidable
                                        (@SimpleGraph.Adj.{0} (Fin n) host a b)))))
                              (@OfNat.ofNat.{0} Nat (nat_lit 16)
                                (instOfNatNat (nat_lit 16))))
                            (@HMul.hMul.{0, 0, 0} Real Real Real
                              (@instHMul.{0} Real Real.instMul) C
                              (@HPow.hPow.{0, 0, 0} Real Nat Real
                                (@instHPow.{0, 0} Real Nat
                                  (@NPow.toPow.{0} Real
                                    (@Monoid.toNPow.{0} Real Real.instMonoid)))
                                (@Nat.cast.{0} Real Real.instNatCast n)
                                (@OfNat.ofNat.{0} Nat (nat_lit 21)
                                  (instOfNatNat (nat_lit 21))))))
                      (And
                        (∀ (n : Nat),
                          @LE.le.{0} Real Real.instLE
                            (@HPow.hPow.{0, 0, 0} Real Nat Real
                              (@instHPow.{0, 0} Real Nat
                                (@NPow.toPow.{0} Real
                                  (@Monoid.toNPow.{0} Real Real.instMonoid)))
                              (@Nat.cast.{0} Real Real.instNatCast
                                (CompactnessConjecture.familyExtremal family n))
                              (@OfNat.ofNat.{0} Nat (nat_lit 16)
                                (instOfNatNat (nat_lit 16))))
                            (@HMul.hMul.{0, 0, 0} Real Real Real
                              (@instHMul.{0} Real Real.instMul) C
                              (@HPow.hPow.{0, 0, 0} Real Nat Real
                                (@instHPow.{0, 0} Real Nat
                                  (@NPow.toPow.{0} Real
                                    (@Monoid.toNPow.{0} Real Real.instMonoid)))
                                (@Nat.cast.{0} Real Real.instNatCast n)
                                (@OfNat.ofNat.{0} Nat (nat_lit 21)
                                  (instOfNatNat (nat_lit 21))))))
                        (And
                          (@LT.lt.{0} Real Real.instLT
                            (@OfNat.ofNat.{0} Real (nat_lit 0)
                              (@Zero.toOfNat0.{0} Real Real.instZero))
                            (@HDiv.hDiv.{0, 0, 0} Real Real Real
                              (@instHDiv.{0} Real
                                (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                              (@OfNat.ofNat.{0} Real (nat_lit 1)
                                (@One.toOfNat1.{0} Real Real.instOne))
                              (@OfNat.ofNat.{0} Real (nat_lit 48)
                                (@instOfNatAtLeastTwo.{0} Real (nat_lit 48) Real.instNatCast
                                  (@Nat.instAtLeastTwoHAddOfNat
                                    (@OfNat.ofNat.{0} Nat (nat_lit 47)
                                      (instOfNatNat (nat_lit 47)))
                                    (@Nat.instNeZeroSucc
                                      (@OfNat.ofNat.{0} Nat (nat_lit 46)
                                        (instOfNatNat (nat_lit 46)))))))))
                          (And
                            (@Eq.{1} Real
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real
                                  (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                (@OfNat.ofNat.{0} Real (nat_lit 21)
                                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 21)
                                    Real.instNatCast
                                    (@Nat.instAtLeastTwoHAddOfNat
                                      (@OfNat.ofNat.{0} Nat (nat_lit 20)
                                        (instOfNatNat (nat_lit 20)))
                                      (@Nat.instNeZeroSucc
                                        (@OfNat.ofNat.{0} Nat (nat_lit 19)
                                          (instOfNatNat (nat_lit 19)))))))
                                (@OfNat.ofNat.{0} Real (nat_lit 16)
                                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 16)
                                    Real.instNatCast
                                    (@Nat.instAtLeastTwoHAddOfNat
                                      (@OfNat.ofNat.{0} Nat (nat_lit 15)
                                        (instOfNatNat (nat_lit 15)))
                                      (@Nat.instNeZeroSucc
                                        (@OfNat.ofNat.{0} Nat (nat_lit 14)
                                          (instOfNatNat (nat_lit 14))))))))
                              (@HSub.hSub.{0, 0, 0} Real Real Real
                                (@instHSub.{0} Real Real.instSub)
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
                                  (@OfNat.ofNat.{0} Real (nat_lit 3)
                                    (@instOfNatAtLeastTwo.{0} Real (nat_lit 3)
                                      Real.instNatCast
                                      (@Nat.instAtLeastTwoHAddOfNat
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                                          (instOfNatNat (nat_lit 2)))
                                        (@Nat.instNeZeroSucc
                                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                            (instOfNatNat (nat_lit 1))))))))
                                (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                  (@instHDiv.{0} Real
                                    (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                  (@OfNat.ofNat.{0} Real (nat_lit 1)
                                    (@One.toOfNat1.{0} Real Real.instOne))
                                  (@OfNat.ofNat.{0} Real (nat_lit 48)
                                    (@instOfNatAtLeastTwo.{0} Real (nat_lit 48)
                                      Real.instNatCast
                                      (@Nat.instAtLeastTwoHAddOfNat
                                        (@OfNat.ofNat.{0} Nat (nat_lit 47)
                                          (instOfNatNat (nat_lit 47)))
                                        (@Nat.instNeZeroSucc
                                          (@OfNat.ofNat.{0} Nat (nat_lit 46)
                                            (instOfNatNat (nat_lit 46))))))))))
                            (And (Not (CompactnessConjecture.IsCompactFamily family))
                              (Not
                                CompactnessConjecture.CompactnessConjectureStatement)))))))))) :=
  _root_.CompactnessConjecture.quantitativeCompactnessCounterexample
