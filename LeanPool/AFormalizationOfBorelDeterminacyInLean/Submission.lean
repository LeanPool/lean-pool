/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_borel_determinacy :
    ∀ {A : Type} {G : GaleStewartGame.Game.{0} A},
      @MeasurableSet.{0} _
          (@borel.{0} (↑(Descriptive.Tree.body.{0} (GaleStewartGame.Game.tree.{0} G)) : Type)
            (instTopologicalSpaceSubtype.{0} (p := fun x ↦
              Membership.mem.{0, 0} (Descriptive.Tree.body.{0} (GaleStewartGame.Game.tree.{0} G))
                x)
              (t := Stream'.Discrete.prodDisc.{0} A)))
          (GaleStewartGame.Game.payoff.{0} G) →
        Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G) →
          GaleStewartGame.Game.IsDetermined.{0} G :=
  _root_.GaleStewartGame.borel_determinacy

public theorem problem_borel_determinacy_2 :
    ∀ (G : GaleStewartGame.Covering.Games.{0}),
      @MeasurableSet.{0} _
          (@borel.{0}
            (↑(Descriptive.Tree.body.{0}
                  (GaleStewartGame.Game.tree.{0}
                    (PSigma.fst.{1, 0} (β := fun G_1 ↦
                      Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G_1) ∧
                        Membership.mem.{0, 0} (GaleStewartGame.Game.tree.{0} G_1) List.nil.{0})
                      (PSigma.snd.{2, 1} (β := fun A ↦
                        (G : GaleStewartGame.Game.{0} A) ×'
                          Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G) ∧
                            Membership.mem.{0, 0} (GaleStewartGame.Game.tree.{0} G) List.nil.{0})
                        G)))) :
              Type)
            (instTopologicalSpaceSubtype.{0} (p := fun x ↦
              Membership.mem.{0, 0}
                (Descriptive.Tree.body.{0}
                  (GaleStewartGame.Game.tree.{0}
                    (PSigma.fst.{1, 0} (β := fun G_1 ↦
                      Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G_1) ∧
                        Membership.mem.{0, 0} (GaleStewartGame.Game.tree.{0} G_1) List.nil.{0})
                      (PSigma.snd.{2, 1} (β := fun A ↦
                        (G : GaleStewartGame.Game.{0} A) ×'
                          Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G) ∧
                            Membership.mem.{0, 0} (GaleStewartGame.Game.tree.{0} G) List.nil.{0})
                        G))))
                x)
              (t :=
              Stream'.Discrete.prodDisc.{0}
                (PSigma.fst.{2, 1} (β := fun A ↦
                  (G : GaleStewartGame.Game.{0} A) ×'
                    Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G) ∧
                      Membership.mem.{0, 0} (GaleStewartGame.Game.tree.{0} G) List.nil.{0})
                  G))))
          (GaleStewartGame.Game.payoff.{0}
            (PSigma.fst.{1, 0} (β := fun G_1 ↦
              Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G_1) ∧
                Membership.mem.{0, 0} (GaleStewartGame.Game.tree.{0} G_1) List.nil.{0})
              (PSigma.snd.{2, 1} (β := fun A ↦
                (G : GaleStewartGame.Game.{0} A) ×'
                  Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G) ∧
                    Membership.mem.{0, 0} (GaleStewartGame.Game.tree.{0} G) List.nil.{0})
                G))) →
        GaleStewartGame.Game.IsDetermined.{0}
          (PSigma.fst.{1, 0} (β := fun G_1 ↦
            Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G_1) ∧
              Membership.mem.{0, 0} (GaleStewartGame.Game.tree.{0} G_1) List.nil.{0})
            (PSigma.snd.{2, 1} (β := fun A ↦
              (G : GaleStewartGame.Game.{0} A) ×'
                Descriptive.Tree.IsPruned.{0} (GaleStewartGame.Game.tree.{0} G) ∧
                  Membership.mem.{0, 0} (GaleStewartGame.Game.tree.{0} G) List.nil.{0})
              G)) :=
  _root_.GaleStewartGame.Games.borel_determinacy
