/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ApollonianSuperharmonic.BandLatticeEquality
public import LeanPool.ApollonianSuperharmonic.BandOdometerTheorem
public import LeanPool.ApollonianSuperharmonic.IntegerSuperharmonicCharacterization
public import LeanPool.ApollonianSuperharmonic.IntegralityTiling
public import LeanPool.ApollonianSuperharmonic.LambdaTiling
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_IntegerSuperharmonicCharacterization :
    ∀
      (A :
        Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real),
      @Matrix.IsSymm.{0, 0} Real
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) A →
        Iff
          (@Exists.{1} ApollonianSuperharmonic.IntegerLatticeFunction fun g ↦
            ApollonianSuperharmonic.IntegerSuperharmonicRepresentative A g)
          (Or
            (@Exists.{1} ApollonianSuperharmonic.BandCircle fun C ↦
              @Matrix.PosSemidef.{0, 0}
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
                Real.instRing Real.partialOrder instStarRingReal
                (@HSub.hSub.{0, 0, 0}
                  (Matrix.{0, 0, 0}
                    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
                  (Matrix.{0, 0, 0}
                    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
                  (Matrix.{0, 0, 0}
                    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
                  (@instHSub.{0}
                    (Matrix.{0, 0, 0}
                      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
                    (@Matrix.sub.{0, 0, 0}
                      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
                      Real.instSub))
                  (ApollonianSuperharmonic.CircleMatrix C) A))
            (@LE.le.{0} Real Real.instLE
              (@Matrix.trace.{0, 0}
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                Real.instAddCommMonoid A)
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  _root_.ApollonianSuperharmonic.IntegerSuperharmonicCharacterization

public theorem problem_BandOdometerTheorem :
    ∀ (C : ApollonianSuperharmonic.BandCircle),
      @Exists.{1} ApollonianSuperharmonic.IntegerLatticeFunction fun g ↦
        And
          (ApollonianSuperharmonic.IntegerSuperharmonicRepresentative
            (ApollonianSuperharmonic.CircleMatrix C) g)
          (And
            (∀ (v : GaussianInt),
              @Membership.mem.{0, 0} GaussianInt
                  (@AddSubgroup.{0} GaussianInt
                    (@AddGroupWithOne.toAddGroup.{0} GaussianInt
                      (@Zsqrtd.addGroupWithOne
                        (@Neg.neg.{0} Int Int.instNegInt
                          (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1)))))))
                  (@SetLike.instMembership.{0, 0}
                    (@AddSubgroup.{0} GaussianInt
                      (@AddGroupWithOne.toAddGroup.{0} GaussianInt
                        (@Zsqrtd.addGroupWithOne
                          (@Neg.neg.{0} Int Int.instNegInt
                            (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1)))))))
                    GaussianInt
                    (@AddSubgroup.instSetLike.{0} GaussianInt
                      (@AddGroupWithOne.toAddGroup.{0} GaussianInt
                        (@Zsqrtd.addGroupWithOne
                          (@Neg.neg.{0} Int Int.instNegInt
                            (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))))))
                  (ApollonianSuperharmonic.IntegralityLattice C) v →
                @Exists.{1} GaussianInt fun a ↦
                  And
                    (@Eq.{1}
                      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real)
                      (@Matrix.mulVec.{0, 0, 0}
                        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (Fin.fintype
                          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        (ApollonianSuperharmonic.CircleMatrix C)
                        (@Matrix.vecCons.{0} Real
                          (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                          (@Int.cast.{0} Real Real.instIntCast
                            (@Zsqrtd.re
                              (@Neg.neg.{0} Int Int.instNegInt
                                (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                              v))
                          (@Matrix.vecCons.{0} Real
                            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                            (@Int.cast.{0} Real Real.instIntCast
                              (@Zsqrtd.im
                                (@Neg.neg.{0} Int Int.instNegInt
                                  (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                                v))
                            (@Matrix.vecEmpty.{0} Real))))
                      (@Matrix.vecCons.{0} Real
                        (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                        (@Int.cast.{0} Real Real.instIntCast
                          (@Zsqrtd.re
                            (@Neg.neg.{0} Int Int.instNegInt
                              (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                            a))
                        (@Matrix.vecCons.{0} Real
                          (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                          (@Int.cast.{0} Real Real.instIntCast
                            (@Zsqrtd.im
                              (@Neg.neg.{0} Int Int.instNegInt
                                (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                              a))
                          (@Matrix.vecEmpty.{0} Real))))
                    (∀ (x : GaussianInt),
                      @Eq.{1} Int
                        (g
                          (@HAdd.hAdd.{0, 0, 0} GaussianInt GaussianInt GaussianInt
                            (@instHAdd.{0} GaussianInt
                              (@Zsqrtd.instAdd
                                (@Neg.neg.{0} Int Int.instNegInt
                                  (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))))
                            x v))
                        (@HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd)
                          (@HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd)
                            (@HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd)
                              (g x)
                              (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul)
                                (@Zsqrtd.re
                                  (@Neg.neg.{0} Int Int.instNegInt
                                    (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                                  x)
                                (@Zsqrtd.re
                                  (@Neg.neg.{0} Int Int.instNegInt
                                    (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                                  a)))
                            (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul)
                              (@Zsqrtd.im
                                (@Neg.neg.{0} Int Int.instNegInt
                                  (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                                x)
                              (@Zsqrtd.im
                                (@Neg.neg.{0} Int Int.instNegInt
                                  (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                                a)))
                          (g v))))
            (∀ (f : ApollonianSuperharmonic.IntegerLatticeFunction),
              (∀ (x : GaussianInt), @LE.le.{0} Int Int.instLEInt (g x) (f x)) →
                (∀ (x : GaussianInt),
                    @LE.le.{0} Int Int.instLEInt
                      (ApollonianSuperharmonic.FourNeighborLaplacian f x)
                      (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1)))) →
                  ApollonianSuperharmonic.BoundedDifference f g)) :=
  _root_.ApollonianSuperharmonic.BandOdometerTheorem

public theorem problem_IntegralityTiling :
    ∀ (C : ApollonianSuperharmonic.BandCircle),
      @Exists.{1} ApollonianSuperharmonic.ProtoTile fun T ↦
        And (ApollonianSuperharmonic.LatticeTile T)
          (And (ApollonianSuperharmonic.QuarterTurnSymmetric T)
            (And
              (ApollonianSuperharmonic.ExactTileTiling
                (ApollonianSuperharmonic.RegularTileFamily T
                  (ApollonianSuperharmonic.IntegralityLattice C)))
              (@Ne.{1} Int
                  (@Prod.fst.{0, 0} Int GaussianInt
                    (@Subtype.val.{1} ApollonianSuperharmonic.CircleCoordinates
                      (fun C ↦
                        And
                          (Or
                            (@LT.lt.{0} Int Int.instLTInt
                              (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))
                              (@Prod.fst.{0, 0} Int GaussianInt C))
                            (And
                              (@Eq.{1} Int (@Prod.fst.{0, 0} Int GaussianInt C)
                                (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))))
                              (Or
                                (@Eq.{1} GaussianInt (@Prod.snd.{0, 0} Int GaussianInt C)
                                  (@OfNat.ofNat.{0} GaussianInt (nat_lit 1)
                                    (@One.toOfNat1.{0} GaussianInt
                                      (@Zsqrtd.instOne
                                        (@Neg.neg.{0} Int Int.instNegInt
                                          (@OfNat.ofNat.{0} Int (nat_lit 1)
                                            (@instOfNat (nat_lit 1))))))))
                                (@Eq.{1} GaussianInt (@Prod.snd.{0, 0} Int GaussianInt C)
                                  (@Neg.neg.{0} GaussianInt
                                    (@Zsqrtd.instNeg
                                      (@Neg.neg.{0} Int Int.instNegInt
                                        (@OfNat.ofNat.{0} Int (nat_lit 1)
                                          (@instOfNat (nat_lit 1)))))
                                    (@OfNat.ofNat.{0} GaussianInt (nat_lit 1)
                                      (@One.toOfNat1.{0} GaussianInt
                                        (@Zsqrtd.instOne
                                          (@Neg.neg.{0} Int Int.instNegInt
                                            (@OfNat.ofNat.{0} Int (nat_lit 1)
                                              (@instOfNat (nat_lit 1))))))))))))
                          (@Exists.{1}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) →
                              ApollonianSuperharmonic.CircleCoordinates)
                            fun q ↦
                            And (ApollonianSuperharmonic.SemiProperQuadruple q)
                              (@Exists.{1}
                                (Fin
                                  (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                                fun j ↦
                                @Eq.{1} ApollonianSuperharmonic.CircleCoordinates (q j) C)))
                      (@Subtype.val.{1} ApollonianSuperharmonic.BandGeneralCircle
                        (fun C ↦
                          @LT.lt.{0} Int Int.instLTInt
                            (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))
                            (@Prod.fst.{0, 0} Int GaussianInt
                              (@Subtype.val.{1} ApollonianSuperharmonic.CircleCoordinates
                                (fun C ↦
                                  And
                                    (Or
                                      (@LT.lt.{0} Int Int.instLTInt
                                        (@OfNat.ofNat.{0} Int (nat_lit 0)
                                          (@instOfNat (nat_lit 0)))
                                        (@Prod.fst.{0, 0} Int GaussianInt C))
                                      (And
                                        (@Eq.{1} Int (@Prod.fst.{0, 0} Int GaussianInt C)
                                          (@OfNat.ofNat.{0} Int (nat_lit 0)
                                            (@instOfNat (nat_lit 0))))
                                        (Or
                                          (@Eq.{1} GaussianInt
                                            (@Prod.snd.{0, 0} Int GaussianInt C)
                                            (@OfNat.ofNat.{0} GaussianInt (nat_lit 1)
                                              (@One.toOfNat1.{0} GaussianInt
                                                (@Zsqrtd.instOne
                                                  (@Neg.neg.{0} Int Int.instNegInt
                                                    (@OfNat.ofNat.{0} Int (nat_lit 1)
                                                      (@instOfNat (nat_lit 1))))))))
                                          (@Eq.{1} GaussianInt
                                            (@Prod.snd.{0, 0} Int GaussianInt C)
                                            (@Neg.neg.{0} GaussianInt
                                              (@Zsqrtd.instNeg
                                                (@Neg.neg.{0} Int Int.instNegInt
                                                  (@OfNat.ofNat.{0} Int (nat_lit 1)
                                                    (@instOfNat (nat_lit 1)))))
                                              (@OfNat.ofNat.{0} GaussianInt (nat_lit 1)
                                                (@One.toOfNat1.{0} GaussianInt
                                                  (@Zsqrtd.instOne
                                                    (@Neg.neg.{0} Int Int.instNegInt
                                                      (@OfNat.ofNat.{0} Int (nat_lit 1)
                                                        (@instOfNat (nat_lit 1))))))))))))
                                    (@Exists.{1}
                                      (Fin
                                          (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                            (instOfNatNat (nat_lit 4))) →
                                        ApollonianSuperharmonic.CircleCoordinates)
                                      fun q ↦
                                      And (ApollonianSuperharmonic.SemiProperQuadruple q)
                                        (@Exists.{1}
                                          (Fin
                                            (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                              (instOfNatNat (nat_lit 4))))
                                          fun j ↦
                                          @Eq.{1} ApollonianSuperharmonic.CircleCoordinates (q j)
                                            C)))
                                C)))
                        C)))
                  (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))) →
                @Eq.{1} Nat
                  (Nat.card.{0}
                    (@Subtype.{1} ApollonianSuperharmonic.ProtoTile fun U ↦
                      And
                        (@Membership.mem.{0, 0} ApollonianSuperharmonic.ProtoTile
                          (Set.{0} ApollonianSuperharmonic.ProtoTile)
                          (@Set.instMembership.{0} ApollonianSuperharmonic.ProtoTile)
                          (ApollonianSuperharmonic.RegularTileFamily T
                            (ApollonianSuperharmonic.IntegralityLattice C))
                          U)
                        (And (@Ne.{1} ApollonianSuperharmonic.ProtoTile U T)
                          (ApollonianSuperharmonic.TileBordering T U))))
                  (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))) :=
  _root_.ApollonianSuperharmonic.IntegralityTiling

public theorem problem_LambdaTiling :
    ∀ (C : ApollonianSuperharmonic.BandCircle),
      @Exists.{1} ApollonianSuperharmonic.ProtoTile fun T ↦
        And (ApollonianSuperharmonic.LatticeTile T)
          (And (ApollonianSuperharmonic.QuarterTurnSymmetric T)
            (And
              (ApollonianSuperharmonic.ExactTileTiling
                (ApollonianSuperharmonic.RegularTileFamily T
                  (ApollonianSuperharmonic.TilingLattice C)))
              (@Ne.{1} Int
                  (@Prod.fst.{0, 0} Int GaussianInt
                    (@Subtype.val.{1} ApollonianSuperharmonic.CircleCoordinates
                      (fun C ↦
                        And
                          (Or
                            (@LT.lt.{0} Int Int.instLTInt
                              (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))
                              (@Prod.fst.{0, 0} Int GaussianInt C))
                            (And
                              (@Eq.{1} Int (@Prod.fst.{0, 0} Int GaussianInt C)
                                (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))))
                              (Or
                                (@Eq.{1} GaussianInt (@Prod.snd.{0, 0} Int GaussianInt C)
                                  (@OfNat.ofNat.{0} GaussianInt (nat_lit 1)
                                    (@One.toOfNat1.{0} GaussianInt
                                      (@Zsqrtd.instOne
                                        (@Neg.neg.{0} Int Int.instNegInt
                                          (@OfNat.ofNat.{0} Int (nat_lit 1)
                                            (@instOfNat (nat_lit 1))))))))
                                (@Eq.{1} GaussianInt (@Prod.snd.{0, 0} Int GaussianInt C)
                                  (@Neg.neg.{0} GaussianInt
                                    (@Zsqrtd.instNeg
                                      (@Neg.neg.{0} Int Int.instNegInt
                                        (@OfNat.ofNat.{0} Int (nat_lit 1)
                                          (@instOfNat (nat_lit 1)))))
                                    (@OfNat.ofNat.{0} GaussianInt (nat_lit 1)
                                      (@One.toOfNat1.{0} GaussianInt
                                        (@Zsqrtd.instOne
                                          (@Neg.neg.{0} Int Int.instNegInt
                                            (@OfNat.ofNat.{0} Int (nat_lit 1)
                                              (@instOfNat (nat_lit 1))))))))))))
                          (@Exists.{1}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) →
                              ApollonianSuperharmonic.CircleCoordinates)
                            fun q ↦
                            And (ApollonianSuperharmonic.SemiProperQuadruple q)
                              (@Exists.{1}
                                (Fin
                                  (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                                fun j ↦
                                @Eq.{1} ApollonianSuperharmonic.CircleCoordinates (q j) C)))
                      (@Subtype.val.{1} ApollonianSuperharmonic.BandGeneralCircle
                        (fun C ↦
                          @LT.lt.{0} Int Int.instLTInt
                            (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))
                            (@Prod.fst.{0, 0} Int GaussianInt
                              (@Subtype.val.{1} ApollonianSuperharmonic.CircleCoordinates
                                (fun C ↦
                                  And
                                    (Or
                                      (@LT.lt.{0} Int Int.instLTInt
                                        (@OfNat.ofNat.{0} Int (nat_lit 0)
                                          (@instOfNat (nat_lit 0)))
                                        (@Prod.fst.{0, 0} Int GaussianInt C))
                                      (And
                                        (@Eq.{1} Int (@Prod.fst.{0, 0} Int GaussianInt C)
                                          (@OfNat.ofNat.{0} Int (nat_lit 0)
                                            (@instOfNat (nat_lit 0))))
                                        (Or
                                          (@Eq.{1} GaussianInt
                                            (@Prod.snd.{0, 0} Int GaussianInt C)
                                            (@OfNat.ofNat.{0} GaussianInt (nat_lit 1)
                                              (@One.toOfNat1.{0} GaussianInt
                                                (@Zsqrtd.instOne
                                                  (@Neg.neg.{0} Int Int.instNegInt
                                                    (@OfNat.ofNat.{0} Int (nat_lit 1)
                                                      (@instOfNat (nat_lit 1))))))))
                                          (@Eq.{1} GaussianInt
                                            (@Prod.snd.{0, 0} Int GaussianInt C)
                                            (@Neg.neg.{0} GaussianInt
                                              (@Zsqrtd.instNeg
                                                (@Neg.neg.{0} Int Int.instNegInt
                                                  (@OfNat.ofNat.{0} Int (nat_lit 1)
                                                    (@instOfNat (nat_lit 1)))))
                                              (@OfNat.ofNat.{0} GaussianInt (nat_lit 1)
                                                (@One.toOfNat1.{0} GaussianInt
                                                  (@Zsqrtd.instOne
                                                    (@Neg.neg.{0} Int Int.instNegInt
                                                      (@OfNat.ofNat.{0} Int (nat_lit 1)
                                                        (@instOfNat (nat_lit 1))))))))))))
                                    (@Exists.{1}
                                      (Fin
                                          (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                            (instOfNatNat (nat_lit 4))) →
                                        ApollonianSuperharmonic.CircleCoordinates)
                                      fun q ↦
                                      And (ApollonianSuperharmonic.SemiProperQuadruple q)
                                        (@Exists.{1}
                                          (Fin
                                            (@OfNat.ofNat.{0} Nat (nat_lit 4)
                                              (instOfNatNat (nat_lit 4))))
                                          fun j ↦
                                          @Eq.{1} ApollonianSuperharmonic.CircleCoordinates (q j)
                                            C)))
                                C)))
                        C)))
                  (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))) →
                @Eq.{1} Nat
                  (Nat.card.{0}
                    (@Subtype.{1} ApollonianSuperharmonic.ProtoTile fun U ↦
                      And
                        (@Membership.mem.{0, 0} ApollonianSuperharmonic.ProtoTile
                          (Set.{0} ApollonianSuperharmonic.ProtoTile)
                          (@Set.instMembership.{0} ApollonianSuperharmonic.ProtoTile)
                          (ApollonianSuperharmonic.RegularTileFamily T
                            (ApollonianSuperharmonic.TilingLattice C))
                          U)
                        (And (@Ne.{1} ApollonianSuperharmonic.ProtoTile U T)
                          (ApollonianSuperharmonic.TileBordering T U))))
                  (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))) :=
  _root_.ApollonianSuperharmonic.LambdaTiling

public theorem problem_BandLatticeEquality :
    ∀ (C : ApollonianSuperharmonic.BandCircle),
      @Eq.{1}
        (@AddSubgroup.{0} GaussianInt
          (@AddGroupWithOne.toAddGroup.{0} GaussianInt
            (@Zsqrtd.addGroupWithOne
              (@Neg.neg.{0} Int Int.instNegInt
                (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1)))))))
        (ApollonianSuperharmonic.IntegralityLattice C) (ApollonianSuperharmonic.TilingLattice C) :=
  _root_.ApollonianSuperharmonic.BandLatticeEquality
