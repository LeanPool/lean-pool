/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RemovalExtremalStability.GraphRemoval
public import LeanPool.RemovalExtremalStability.TuranStability
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_stability :
    ∀ {β : Type} [Finite.{1} β] (L : SimpleGraph.{0} β) {p : Nat},
      @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
          p →
        @SimpleGraph.Colorable.{0} β L
            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) p
             (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) →
          ∀ {ε : Real},
            @LT.lt.{0} Real Real.instLT
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
              ε →
             @Exists.{1} Real fun δ ↦
              And
               (@LT.lt.{0} Real Real.instLT
                (@OfNat.ofNat.{0} Real (nat_lit 0)
                 (@Zero.toOfNat0.{0} Real Real.instZero))
                δ)
               (@Exists.{1} Nat fun n₀ ↦
                ∀ (W : Type) [inst : Fintype.{0} W] (G : SimpleGraph.{0} W),
                 @LE.le.{0} Nat instLENat n₀ (@Fintype.card.{0} W inst) →
                  Not (@SimpleGraph.IsContained.{0, 0} W β L G) →
                   @LE.le.{0} Real Real.instLE
                     (@HSub.hSub.{0, 0, 0} Real Real Real
                      (@instHSub.{0} Real Real.instSub)
                      (@HDiv.hDiv.{0, 0, 0} Real Real Real
                       (@instHDiv.{0} Real
                        (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                       (@HMul.hMul.{0, 0, 0} Real Real Real
                        (@instHMul.{0} Real Real.instMul)
                        (@HSub.hSub.{0, 0, 0} Real Real Real
                         (@instHSub.{0} Real Real.instSub)
                         (@OfNat.ofNat.{0} Real (nat_lit 1)
                          (@One.toOfNat1.{0} Real Real.instOne))
                         (@HDiv.hDiv.{0, 0, 0} Real Real Real
                          (@instHDiv.{0} Real
                           (@DivInvMonoid.toDiv.{0} Real
                            Real.instDivInvMonoid))
                          (@OfNat.ofNat.{0} Real (nat_lit 1)
                           (@One.toOfNat1.{0} Real Real.instOne))
                          (@Nat.cast.{0} Real Real.instNatCast p)))
                        (@HPow.hPow.{0, 0, 0} Real Nat Real
                         (@instHPow.{0, 0} Real Nat
                          (@NPow.toPow.{0} Real
                           (@Monoid.toNPow.{0} Real Real.instMonoid)))
                         (@Nat.cast.{0} Real Real.instNatCast
                          (@Fintype.card.{0} W inst))
                         (@OfNat.ofNat.{0} Nat (nat_lit 2)
                          (instOfNatNat (nat_lit 2)))))
                       (@OfNat.ofNat.{0} Real (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 2)
                         Real.instNatCast
                         (@Nat.instAtLeastTwoHAddOfNat
                          (@OfNat.ofNat.{0} Nat (nat_lit 1)
                           (instOfNatNat (nat_lit 1)))
                          (@Nat.instNeZeroSucc
                           (@OfNat.ofNat.{0} Nat (nat_lit 0)
                            (instOfNatNat (nat_lit 0))))))))
                      (@HMul.hMul.{0, 0, 0} Real Real Real
                       (@instHMul.{0} Real Real.instMul) δ
                       (@HPow.hPow.{0, 0, 0} Real Nat Real
                        (@instHPow.{0, 0} Real Nat
                         (@NPow.toPow.{0} Real
                          (@Monoid.toNPow.{0} Real Real.instMonoid)))
                        (@Nat.cast.{0} Real Real.instNatCast
                         (@Fintype.card.{0} W inst))
                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                         (instOfNatNat (nat_lit 2))))))
                     (@Nat.cast.{0} Real Real.instNatCast
                      (@Set.ncard.{0} (Sym2.{0} W)
                       (@SimpleGraph.edgeSet.{0} W G))) →
                    @Exists.{1} (W → Fin p) fun f ↦
                     @LE.le.{0} Real Real.instLE
                      (@Nat.cast.{0} Real Real.instNatCast
                       (@Set.ncard.{0} (Sym2.{0} W)
                        (@SimpleGraph.edgeSet.{0} W
                         (@symmDiff.{0} (SimpleGraph.{0} W)
                          (@SimpleGraph.instMax.{0} W)
                          (@SimpleGraph.sdiff.{0} W) G
                          (@SimpleGraph.comap.{0, 0} W (Fin p) f
                           (@Top.top.{0} (SimpleGraph.{0} (Fin p))
                            (@BooleanAlgebra.toTop.{0}
                             (SimpleGraph.{0} (Fin p))
                             (@CompleteBooleanAlgebra.toBooleanAlgebra.{0}
                              (SimpleGraph.{0} (Fin p))
                              (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra.{0}
                               (SimpleGraph.{0} (Fin p))
                               (@SimpleGraph.completeAtomicBooleanAlgebra.{0}
                                (Fin p)))))))))))
                      (@HMul.hMul.{0, 0, 0} Real Real Real
                       (@instHMul.{0} Real Real.instMul) ε
                       (@HPow.hPow.{0, 0, 0} Real Nat Real
                        (@instHPow.{0, 0} Real Nat
                         (@NPow.toPow.{0} Real
                          (@Monoid.toNPow.{0} Real Real.instMonoid)))
                        (@Nat.cast.{0} Real Real.instNatCast
                         (@Fintype.card.{0} W inst))
                        (@OfNat.ofNat.{0} Nat (nat_lit 2)
                         (instOfNatNat (nat_lit 2)))))) :=
  _root_.TuranStability.stability

public theorem problem_graph_removal :
    ∀ {β : Type} [inst : Fintype.{0} β] (H : SimpleGraph.{0} β) {ε : Real},
      @LT.lt.{0} Real Real.instLT
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε →
        @Exists.{1} Real fun δ ↦
          And
            (@LT.lt.{0} Real Real.instLT
             (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) δ)
            (∀ (α : Type) [inst_1 : Fintype.{0} α] [DecidableEq.{1} α]
             (G : SimpleGraph.{0} α)
             [inst_3 : @DecidableRel.{1, 1} α α (@SimpleGraph.Adj.{0} α G)],
             @LT.lt.{0} Real Real.instLT
               (@Nat.cast.{0} Real Real.instNatCast
                (@SimpleGraph.labelledCopyCount.{0, 0} α β inst_1 inst G H))
               (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) δ
                (@HPow.hPow.{0, 0, 0} Real Nat Real
                 (@instHPow.{0, 0} Real Nat
                  (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))
                 (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} α inst_1))
                 (@Fintype.card.{0} β inst))) →
              @Exists.{1} (SimpleGraph.{0} α) fun G' ↦
               And (@LE.le.{0} (SimpleGraph.{0} α) (@SimpleGraph.instLE.{0} α) G' G)
                (@Exists.{1} (@DecidableRel.{1, 1} α α (@SimpleGraph.Adj.{0} α G'))
                 fun x ↦
                 And
                  (@LT.lt.{0} Real Real.instLT
                   (@HSub.hSub.{0, 0, 0} Real Real Real
                    (@instHSub.{0} Real Real.instSub)
                    (@Nat.cast.{0} Real Real.instNatCast
                     (@Finset.card.{0} (Sym2.{0} α)
                      (@SimpleGraph.edgeFinset.{0} α G
                       (@SimpleGraph.fintypeEdgeSet.{0} α G
                        (@Sym2.instFintype.{0} α inst_1) inst_3))))
                    (@Nat.cast.{0} Real Real.instNatCast
                     (@Finset.card.{0} (Sym2.{0} α)
                      (@SimpleGraph.edgeFinset.{0} α G'
                       (@SimpleGraph.fintypeEdgeSet.{0} α G'
                        (@Sym2.instFintype.{0} α inst_1) x)))))
                   (@HMul.hMul.{0, 0, 0} Real Real Real
                    (@instHMul.{0} Real Real.instMul) ε
                    (@Nat.cast.{0} Real Real.instNatCast
                     (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                      (@instHPow.{0, 0} Nat Nat
                       (@NPow.toPow.{0} Nat
                        (@Monoid.toNPow.{0} Nat Nat.instMonoid)))
                      (@Fintype.card.{0} α inst_1)
                      (@OfNat.ofNat.{0} Nat (nat_lit 2)
                       (instOfNatNat (nat_lit 2)))))))
                  (@SimpleGraph.Free.{0, 0} α β H G'))) :=
  _root_.RemovalLemma.graph_removal
