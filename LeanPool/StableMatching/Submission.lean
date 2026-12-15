/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.StableMatching.Blocking
public import LeanPool.StableMatching.DeferredAcceptance
public import LeanPool.StableMatching.Impossibility
public import LeanPool.StableMatching.Lattice
public import LeanPool.StableMatching.Optimality
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_isStable_man_eq_deferredAcceptance.{u_1, u_2} :
    ∀ {M : Type u_1} {W : Type u_2} (P : LeanPool.StableMatching.Market M W)
      [Fintype M] [Fintype W] [DecidableEq M]
      [DecidableEq W],
      ∃ (μ : M ≃. W), (⇑μ : M → Option W) = P.deferredAcceptance ∧ P.IsStable μ :=
  _root_.LeanPool.StableMatching.Market.exists_isStable_man_eq_deferredAcceptance

public theorem problem_exists_isStable.{u_1, u_2} :
    ∀ {M : Type u_1} {W : Type u_2} [Finite M] [Finite W]
      (P : LeanPool.StableMatching.Market M W), ∃ (μ : M ≃. W), P.IsStable μ :=
  _root_.LeanPool.StableMatching.Market.exists_isStable

public theorem problem_rankM_deferredAcceptance_le.{u_1, u_2} :
    ∀ {M : Type u_1} {W : Type u_2} {P : LeanPool.StableMatching.Market M W}
      [Fintype M] [Fintype W] [DecidableEq M]
      [DecidableEq W] {ν : M ≃. W},
      P.IsStable ν →
        ∀ (m : M), P.rankM m (P.deferredAcceptance m) ≤ P.rankM m ((ν : M → Option W) m) :=
  _root_.LeanPool.StableMatching.Market.rankM_deferredAcceptance_le

public theorem problem_exists_isStable_manSup.{u_1, u_2} :
    ∀ {M : Type u_1} {W : Type u_2} {P : LeanPool.StableMatching.Market M W} {μ ν : M ≃. W}
      [Finite M] [Finite W],
      P.IsStable μ →
        P.IsStable ν →
          ∃ (ρ : M ≃. W),
            P.IsStable ρ ∧
              ∀ (m : M),
                Eq.{u_2 + 1} (α := Option W) ((ρ : M → Option W) m : Option W)
                  (if
                        P.rankM m ((μ : M → Option W) m) ≤
                          P.rankM m ((ν : M → Option W) m) then
                      (μ : M → Option W) m
                    else (ν : M → Option W) m :
                    Option W) :=
  _root_.LeanPool.StableMatching.Market.exists_isStable_manSup

public theorem problem_exists_isStable_manInf.{u_1, u_2} :
    ∀ {M : Type u_1} {W : Type u_2} {P : LeanPool.StableMatching.Market M W} {μ ν : M ≃. W}
      [Finite M] [Finite W],
      P.IsStable μ →
        P.IsStable ν →
          ∃ (ρ : M ≃. W),
            P.IsStable ρ ∧
              ∀ (m : M),
                Eq.{u_2 + 1} (α := Option W) ((ρ : M → Option W) m : Option W)
                  (if
                        P.rankM m ((ν : M → Option W) m) ≤
                          P.rankM m ((μ : M → Option W) m) then
                      (μ : M → Option W) m
                    else (ν : M → Option W) m :
                    Option W) :=
  _root_.LeanPool.StableMatching.Market.exists_isStable_manInf

public theorem problem_man_eq_none_iff_of_isStable.{u_1, u_2} :
    ∀ {M : Type u_1} {W : Type u_2} {P : LeanPool.StableMatching.Market M W} {μ ν : M ≃. W}
      [Finite M] [Finite W],
      P.IsStable μ →
        P.IsStable ν →
          ∀ (m : M),
            Eq.{u_2 + 1} (α := Option W) ((μ : M → Option W) m : Option W)
                (Option.none : Option W) ↔
              Eq.{u_2 + 1} (α := Option W) ((ν : M → Option W) m : Option W)
                (Option.none : Option W) :=
  _root_.LeanPool.StableMatching.Market.man_eq_none_iff_of_isStable

public theorem problem_woman_eq_none_iff_of_isStable.{u_1, u_2} :
    ∀ {M : Type u_1} {W : Type u_2} {P : LeanPool.StableMatching.Market M W} {μ ν : M ≃. W}
      [Finite M] [Finite W],
      P.IsStable μ →
        P.IsStable ν →
          ∀ (w : W),
            Eq.{u_1 + 1} (α := Option M) ((μ.symm : W → Option M) w : Option M)
                (Option.none : Option M) ↔
              Eq.{u_1 + 1} (α := Option M) ((ν.symm : W → Option M) w : Option M)
                (Option.none : Option M) :=
  _root_.LeanPool.StableMatching.Market.woman_eq_none_iff_of_isStable

public theorem problem_not_forall_rankM_lt_deferredAcceptance.{u_1, u_2} :
    ∀ {M : Type u_1} {W : Type u_2} {P : LeanPool.StableMatching.Market M W}
      [Fintype M] [Fintype W] [DecidableEq M]
      [DecidableEq W] [Nonempty M] {ν : M ≃. W},
      P.IsIndividuallyRational ν →
        ¬∀ (m : M), P.rankM m ((ν : M → Option W) m) < P.rankM m (P.deferredAcceptance m) :=
  _root_.LeanPool.StableMatching.Market.not_forall_rankM_lt_deferredAcceptance

public theorem problem_rankM_deferredAcceptance_le_updateMan.{u_1, u_2} :
    ∀ {M : Type u_1} {W : Type u_2} {P : LeanPool.StableMatching.Market M W}
      [Fintype M] [Fintype W] [DecidableEq M]
      [DecidableEq W] (m : M) (r : Option W → ℕ) (hr : Function.Injective r),
      P.rankM m (P.deferredAcceptance m) ≤
        P.rankM m ((P.updateMan m r hr).deferredAcceptance m) :=
  _root_.LeanPool.StableMatching.Market.rankM_deferredAcceptance_le_updateMan

public theorem problem_not_exists_truthful_stable_mechanism.{u_2, u_3} :
    ∀ {M : Type u_2} {W : Type u_3} [Fintype M] [Fintype W]
      [DecidableEq M] [DecidableEq W],
      2 ≤ Fintype.card M →
        2 ≤ Fintype.card W →
          ¬∃ (h : LeanPool.StableMatching.Market M W → M ≃. W),
              (∀ (P : LeanPool.StableMatching.Market M W), P.IsStable (h P)) ∧
                (∀ (P : LeanPool.StableMatching.Market M W) (m : M) (r : Option W → ℕ)
                    (hr : Function.Injective r),
                    P.rankM m ((h P : M → Option W) m) ≤
                      P.rankM m ((h (P.updateMan m r hr) : M → Option W) m)) ∧
                  ∀ (P : LeanPool.StableMatching.Market M W) (w : W) (r : Option M → ℕ)
                    (hr : Function.Injective r),
                    P.rankW w (((h P).symm : W → Option M) w) ≤
                      P.rankW w (((h (P.updateWoman w r hr)).symm : W → Option M) w) :=
  _root_.LeanPool.StableMatching.not_exists_truthful_stable_mechanism
