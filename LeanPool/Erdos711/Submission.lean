/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos711.Barriers
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_barrier1_unabsorbed_two_thirds.{u_1} :
    @Exists.{1} Real fun c ↦
      And
        (@LT.lt.{0} Real Real.instLT
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c)
        (@Exists.{1} Nat fun N₀ ↦
          ∀ (N : Nat),
            @LE.le.{0} Nat instLENat N₀ N →
              have H :=
                @Nat.floor.{0} Real Real.semiring Real.partialOrder
                  (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder
                    Real.instFloorRing)
                  (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                    (@Nat.cast.{0} Real Real.instNatCast N)
                    (@HDiv.hDiv.{0, 0, 0} Real Real Real
                      (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                      (@OfNat.ofNat.{0} Real (nat_lit 4)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat
                            (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                            (@Nat.instNeZeroSucc
                              (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))
                      (@OfNat.ofNat.{0} Real (nat_lit 3)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat
                            (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                            (@Nat.instNeZeroSucc
                              (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))));
              ∀ {ι : Type u_1} (idx : Finset.{u_1} ι) (S : ι → Finset.{0} Nat),
                @LE.le.{0} (Finset.{0} Nat)
                    (@Preorder.toLE.{0} (Finset.{0} Nat)
                      (@PartialOrder.toPreorder.{0} (Finset.{0} Nat)
                        (@Finset.instPartialOrder.{0} Nat)))
                    (@Finset.Ioc.{0} Nat Nat.instPreorder Nat.instLocallyFiniteOrder
                      (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) N
                        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      N)
                    (@Finset.biUnion.{u_1, 0} ι Nat instDecidableEqNat idx S) →
                  @LE.le.{0} Real Real.instLE
                    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                      (@HPow.hPow.{0, 0, 0} Real Real Real
                        (@instHPow.{0, 0} Real Real Real.instPow)
                        (@Nat.cast.{0} Real Real.instNatCast N)
                        (@HDiv.hDiv.{0, 0, 0} Real Real Real
                          (@instHDiv.{0} Real
                            (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                          (@OfNat.ofNat.{0} Real (nat_lit 1)
                            (@One.toOfNat1.{0} Real Real.instOne))
                          (@OfNat.ofNat.{0} Real (nat_lit 3)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                              (@Nat.instAtLeastTwoHAddOfNat
                                (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                (@Nat.instNeZeroSucc
                                  (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                    (instOfNatNat (nat_lit 1)))))))))
                      (Real.exp
                        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c
                          (@HPow.hPow.{0, 0, 0} Real Real Real
                            (@instHPow.{0, 0} Real Real Real.instPow)
                            (@HDiv.hDiv.{0, 0, 0} Real Real Real
                              (@instHDiv.{0} Real
                                (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                              (Real.log (@Nat.cast.{0} Real Real.instNatCast N))
                              (Real.log (Real.log (@Nat.cast.{0} Real Real.instNatCast N))))
                            (@HDiv.hDiv.{0, 0, 0} Real Real Real
                              (@instHDiv.{0} Real
                                (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                              (@OfNat.ofNat.{0} Real (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                                  (@Nat.instAtLeastTwoHAddOfNat
                                    (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                    (@Nat.instNeZeroSucc
                                      (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                        (instOfNatNat (nat_lit 0)))))))
                              (@OfNat.ofNat.{0} Real (nat_lit 3)
                                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                                  (@Nat.instAtLeastTwoHAddOfNat
                                    (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                    (@Nat.instNeZeroSucc
                                      (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                        (instOfNatNat (nat_lit 1))))))))))))
                    (@Finset.sum.{u_1, 0} ι Real Real.instAddCommMonoid idx fun α ↦
                      @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                        (@HPow.hPow.{0, 0, 0} Real Real Real
                          (@instHPow.{0, 0} Real Real Real.instPow)
                          (@Nat.cast.{0} Real Real.instNatCast
                            (@Finset.sup.{0, 0} Nat Nat
                              (@Lattice.toSemilatticeSup.{0} Nat Nat.instLattice) Nat.instOrderBot
                              (@Finset.Icc.{0} Nat Nat.instPreorder Nat.instLocallyFiniteOrder
                                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) H)
                              fun t ↦
                              @Finset.card.{0} Nat
                                (@Finset.filter.{0} Nat (fun d ↦ @Dvd.dvd.{0} Nat Nat.instDvd d t)
                                  (fun a ↦ a.decidable_dvd t) (S α))))
                          (@HDiv.hDiv.{0, 0, 0} Real Real Real
                            (@instHDiv.{0} Real
                              (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                            (@OfNat.ofNat.{0} Real (nat_lit 2)
                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                                (@Nat.instAtLeastTwoHAddOfNat
                                  (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                  (@Nat.instNeZeroSucc
                                    (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                      (instOfNatNat (nat_lit 0)))))))
                            (@OfNat.ofNat.{0} Real (nat_lit 3)
                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                                (@Nat.instAtLeastTwoHAddOfNat
                                  (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                  (@Nat.instNeZeroSucc
                                    (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                      (instOfNatNat (nat_lit 1)))))))))
                        (@HPow.hPow.{0, 0, 0} Real Real Real
                          (@instHPow.{0, 0} Real Real Real.instPow)
                          (@Nat.cast.{0} Real Real.instNatCast (@Finset.card.{0} Nat (S α)))
                          (@HDiv.hDiv.{0, 0, 0} Real Real Real
                            (@instHDiv.{0} Real
                              (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                            (@OfNat.ofNat.{0} Real (nat_lit 1)
                              (@One.toOfNat1.{0} Real Real.instOne))
                            (@OfNat.ofNat.{0} Real (nat_lit 3)
                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                                (@Nat.instAtLeastTwoHAddOfNat
                                  (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                  (@Nat.instNeZeroSucc
                                    (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                      (instOfNatNat (nat_lit 1))))))))))) :=
  _root_.Erdos711.Barriers.barrier1_unabsorbed_two_thirds

public theorem problem_barrier2a_absorbed_half.{u_1} :
    @Exists.{1} Real fun c ↦
      And
        (@LT.lt.{0} Real Real.instLT
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c)
        (@Exists.{1} Nat fun N₀ ↦
          ∀ (N : Nat),
            @LE.le.{0} Nat instLENat N₀ N →
              have H :=
                @Nat.floor.{0} Real Real.semiring Real.partialOrder
                  (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder
                    Real.instFloorRing)
                  (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                    (@Nat.cast.{0} Real Real.instNatCast N)
                    (@HDiv.hDiv.{0, 0, 0} Real Real Real
                      (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                      (@OfNat.ofNat.{0} Real (nat_lit 4)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat
                            (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                            (@Nat.instNeZeroSucc
                              (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))
                      (@OfNat.ofNat.{0} Real (nat_lit 3)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat
                            (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                            (@Nat.instNeZeroSucc
                              (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))));
              ∀ {ι : Type u_1} (idx : Finset.{u_1} ι) (S : ι → Finset.{0} Nat),
                @LE.le.{0} (Finset.{0} Nat)
                    (@Preorder.toLE.{0} (Finset.{0} Nat)
                      (@PartialOrder.toPreorder.{0} (Finset.{0} Nat)
                        (@Finset.instPartialOrder.{0} Nat)))
                    (@Finset.Ioc.{0} Nat Nat.instPreorder Nat.instLocallyFiniteOrder
                      (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) N
                        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      N)
                    (@Finset.biUnion.{u_1, 0} ι Nat instDecidableEqNat idx S) →
                  @LE.le.{0} Real Real.instLE
                    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                      (@HPow.hPow.{0, 0, 0} Real Real Real
                        (@instHPow.{0, 0} Real Real Real.instPow)
                        (@Nat.cast.{0} Real Real.instNatCast N)
                        (@HDiv.hDiv.{0, 0, 0} Real Real Real
                          (@instHDiv.{0} Real
                            (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                          (@OfNat.ofNat.{0} Real (nat_lit 1)
                            (@One.toOfNat1.{0} Real Real.instOne))
                          (@OfNat.ofNat.{0} Real (nat_lit 3)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                              (@Nat.instAtLeastTwoHAddOfNat
                                (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                (@Nat.instNeZeroSucc
                                  (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                    (instOfNatNat (nat_lit 1)))))))))
                      (Real.exp
                        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c
                          (@HPow.hPow.{0, 0, 0} Real Real Real
                            (@instHPow.{0, 0} Real Real Real.instPow)
                            (@HDiv.hDiv.{0, 0, 0} Real Real Real
                              (@instHDiv.{0} Real
                                (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                              (Real.log (@Nat.cast.{0} Real Real.instNatCast N))
                              (Real.log (Real.log (@Nat.cast.{0} Real Real.instNatCast N))))
                            (@HDiv.hDiv.{0, 0, 0} Real Real Real
                              (@instHDiv.{0} Real
                                (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                              (@OfNat.ofNat.{0} Real (nat_lit 1)
                                (@One.toOfNat1.{0} Real Real.instOne))
                              (@OfNat.ofNat.{0} Real (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                                  (@Nat.instAtLeastTwoHAddOfNat
                                    (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                    (@Nat.instNeZeroSucc
                                      (@OfNat.ofNat.{0} Nat (nat_lit 0)
                                        (instOfNatNat (nat_lit 0))))))))))))
                    (@Finset.sum.{u_1, 0} ι Real Real.instAddCommMonoid idx fun α ↦
                      @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                        (@HPow.hPow.{0, 0, 0} Real Real Real
                          (@instHPow.{0, 0} Real Real Real.instPow)
                          (@Nat.cast.{0} Real Real.instNatCast
                            (@Finset.sup.{0, 0} Nat Nat
                              (@Lattice.toSemilatticeSup.{0} Nat Nat.instLattice) Nat.instOrderBot
                              (@Finset.Icc.{0} Nat Nat.instPreorder Nat.instLocallyFiniteOrder
                                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) H)
                              fun t ↦
                              @Finset.card.{0} Nat
                                (@Finset.filter.{0} Nat (fun d ↦ @Dvd.dvd.{0} Nat Nat.instDvd d t)
                                  (fun a ↦ a.decidable_dvd t) (S α))))
                          (@HDiv.hDiv.{0, 0, 0} Real Real Real
                            (@instHDiv.{0} Real
                              (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                            (@OfNat.ofNat.{0} Real (nat_lit 1)
                              (@One.toOfNat1.{0} Real Real.instOne))
                            (@OfNat.ofNat.{0} Real (nat_lit 3)
                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                                (@Nat.instAtLeastTwoHAddOfNat
                                  (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                  (@Nat.instNeZeroSucc
                                    (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                      (instOfNatNat (nat_lit 1)))))))))
                        (@HPow.hPow.{0, 0, 0} Real Real Real
                          (@instHPow.{0, 0} Real Real Real.instPow)
                          (@Nat.cast.{0} Real Real.instNatCast (@Finset.card.{0} Nat (S α)))
                          (@HDiv.hDiv.{0, 0, 0} Real Real Real
                            (@instHDiv.{0} Real
                              (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                            (@OfNat.ofNat.{0} Real (nat_lit 1)
                              (@One.toOfNat1.{0} Real Real.instOne))
                            (@OfNat.ofNat.{0} Real (nat_lit 3)
                              (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                                (@Nat.instAtLeastTwoHAddOfNat
                                  (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                  (@Nat.instNeZeroSucc
                                    (@OfNat.ofNat.{0} Nat (nat_lit 1)
                                      (instOfNatNat (nat_lit 1))))))))))) :=
  _root_.Erdos711.Barriers.barrier2a_absorbed_half
