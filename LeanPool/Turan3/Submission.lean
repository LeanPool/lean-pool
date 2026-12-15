/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Turan3.Turans3rdProof
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_turans.{u_1} :
    ∀ {α : Type u_1} (G : SimpleGraph.{u_1} α) [inst : Fintype.{u_1} α]
      [inst_1 : @DecidableRel.{u_1 + 1, u_1 + 1} α α (@SimpleGraph.Adj.{u_1} α G)]
      {p : Nat},
      @GE.ge.{0} Nat instLENat p
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) →
        @SimpleGraph.CliqueFree.{u_1} α G p →
          @LE.le.{0} Real Real.instLE
            (@Nat.cast.{0} Real Real.instNatCast
              (@Finset.card.{u_1} (Sym2.{u_1} α)
                (@SimpleGraph.edgeFinset.{u_1} α G
                  (@SimpleGraph.fintypeEdgeSet.{u_1} α G (@Sym2.instFintype.{u_1} α inst)
                    inst_1))))
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                (@HDiv.hDiv.{0, 0, 0} Real Real Real
                  (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                  (@OfNat.ofNat.{0} Real (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                      (@Nat.instAtLeastTwoHAddOfNat
                        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                        (@Nat.instNeZeroSucc
                          (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
                (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                  (@HDiv.hDiv.{0, 0, 0} Real Real Real
                    (@instHDiv.{0} Real
                      (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                    (@OfNat.ofNat.{0} Real (nat_lit 1)
                      (@One.toOfNat1.{0} Real Real.instOne))
                    (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
                      (@Nat.cast.{0} Real Real.instNatCast p)
                      (@OfNat.ofNat.{0} Real (nat_lit 1)
                        (@One.toOfNat1.{0} Real Real.instOne))))))
              (@HPow.hPow.{0, 0, 0} Real Nat Real
                (@instHPow.{0, 0} Real Nat
                  (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))
                (@Nat.cast.{0} Real Real.instNatCast
                  (@Finset.card.{u_1} α (@Finset.univ.{u_1} α inst)))
                (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) :=
  _root_.Turan3.turans

public theorem problem_finale_bound.{u_1} :
    ∀ {α : Type u_1} (G : SimpleGraph.{u_1} α) [inst : Fintype.{u_1} α]
      [inst_1 : @DecidableRel.{u_1 + 1, u_1 + 1} α α (@SimpleGraph.Adj.{u_1} α G)]
      {p : Nat},
      @GE.ge.{0} Nat instLENat p
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) →
        @SimpleGraph.CliqueFree.{u_1} α G p →
          ∀ (W : @Turan3.FunToMax.{u_1} α G inst),
            @LE.le.{0} NNReal
              (@Preorder.toLE.{0} NNReal
                (@PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder))
              (@Turan3.FunToMax.fw.{u_1} α inst G inst_1 W)
              (@HMul.hMul.{0, 0, 0} NNReal NNReal NNReal
                (@instHMul.{0} NNReal
                  (@Distrib.toMul.{0} NNReal
                    (@instDistribOfSemiring.{0} NNReal NNReal.instSemiring)))
                (@HDiv.hDiv.{0, 0, 0} NNReal NNReal NNReal
                  (@instHDiv.{0} NNReal NNReal.instDiv)
                  (@HMul.hMul.{0, 0, 0} NNReal NNReal NNReal
                    (@instHMul.{0} NNReal
                      (@Distrib.toMul.{0} NNReal
                        (@instDistribOfSemiring.{0} NNReal NNReal.instSemiring)))
                    (@HSub.hSub.{0, 0, 0} NNReal NNReal NNReal
                      (@instHSub.{0} NNReal NNReal.instSub)
                      (@Nat.cast.{0} NNReal
                        (@AddMonoidWithOne.toNatCast.{0} NNReal
                          (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} NNReal
                            (@NonAssocSemiring.toAddCommMonoidWithOne.{0} NNReal
                              (@Semiring.toNonAssocSemiring.{0} NNReal
                                NNReal.instSemiring))))
                        p)
                      (@OfNat.ofNat.{0} NNReal (nat_lit 1)
                        (@One.toOfNat1.{0} NNReal NNReal.instOne)))
                    (@HSub.hSub.{0, 0, 0} NNReal NNReal NNReal
                      (@instHSub.{0} NNReal NNReal.instSub)
                      (@HSub.hSub.{0, 0, 0} NNReal NNReal NNReal
                        (@instHSub.{0} NNReal NNReal.instSub)
                        (@Nat.cast.{0} NNReal
                          (@AddMonoidWithOne.toNatCast.{0} NNReal
                            (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} NNReal
                              (@NonAssocSemiring.toAddCommMonoidWithOne.{0} NNReal
                                (@Semiring.toNonAssocSemiring.{0} NNReal
                                  NNReal.instSemiring))))
                          p)
                        (@OfNat.ofNat.{0} NNReal (nat_lit 1)
                          (@One.toOfNat1.{0} NNReal NNReal.instOne)))
                      (@OfNat.ofNat.{0} NNReal (nat_lit 1)
                        (@One.toOfNat1.{0} NNReal NNReal.instOne))))
                  (@OfNat.ofNat.{0} NNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} NNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} NNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} NNReal
                          (@NonAssocSemiring.toAddCommMonoidWithOne.{0} NNReal
                            (@Semiring.toNonAssocSemiring.{0} NNReal NNReal.instSemiring))))
                      (@Nat.instAtLeastTwoHAddOfNat
                        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                        (@Nat.instNeZeroSucc
                          (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
                (@HPow.hPow.{0, 0, 0} NNReal Nat NNReal
                  (@instHPow.{0, 0} NNReal Nat
                    (@NPow.toPow.{0} NNReal
                      (@Monoid.toNPow.{0} NNReal
                        (@Semiring.toMonoid.{0} NNReal NNReal.instSemiring))))
                  (@HDiv.hDiv.{0, 0, 0} NNReal NNReal NNReal
                    (@instHDiv.{0} NNReal NNReal.instDiv)
                    (@OfNat.ofNat.{0} NNReal (nat_lit 1)
                      (@One.toOfNat1.{0} NNReal NNReal.instOne))
                    (@HSub.hSub.{0, 0, 0} NNReal NNReal NNReal
                      (@instHSub.{0} NNReal NNReal.instSub)
                      (@Nat.cast.{0} NNReal
                        (@AddMonoidWithOne.toNatCast.{0} NNReal
                          (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} NNReal
                            (@NonAssocSemiring.toAddCommMonoidWithOne.{0} NNReal
                              (@Semiring.toNonAssocSemiring.{0} NNReal
                                NNReal.instSemiring))))
                        p)
                      (@OfNat.ofNat.{0} NNReal (nat_lit 1)
                        (@One.toOfNat1.{0} NNReal NNReal.instOne))))
                  (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) :=
  _root_.Turan3.finale_bound

public theorem problem_Better_forms_clique.{u_1} :
    ∀ {α : Type u_1} (G : SimpleGraph.{u_1} α) [inst : Fintype.{u_1} α]
      [inst_1 : @DecidableRel.{u_1 + 1, u_1 + 1} α α (@SimpleGraph.Adj.{u_1} α G)]
      (W : @Turan3.FunToMax.{u_1} α G inst),
      @SimpleGraph.IsClique.{u_1} α G
        (@SetLike.coe.{u_1, u_1} (Finset.{u_1} α) α (@Finset.instSetLike.{u_1} α)
          (@Finset.filter.{u_1} α
            (fun i ↦
              @GT.gt.{0} NNReal
                (@Preorder.toLT.{0} NNReal
                  (@PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder))
                (@Turan3.FunToMax.w.{u_1} α G inst (@Turan3.Better.{u_1} α G inst inst_1 W)
                  i)
                (@OfNat.ofNat.{0} NNReal (nat_lit 0)
                  (@Zero.toOfNat0.{0} NNReal NNReal.instZero)))
            (fun a ↦
              @LinearOrder.toDecidableLT.{0} NNReal NNReal.instLinearOrder
                (@OfNat.ofNat.{0} NNReal (nat_lit 0)
                  (@Zero.toOfNat0.{0} NNReal NNReal.instZero))
                (@Turan3.FunToMax.w.{u_1} α G inst (@Turan3.Better.{u_1} α G inst inst_1 W)
                  a))
            (@Finset.univ.{u_1} α inst))) :=
  _root_.Turan3.Better_forms_clique
