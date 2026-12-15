/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SpectralPositivity.Matrix.PerronFrobenius
public import LeanPool.SpectralPositivity.Operator.JentzschProof
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_allpos_has_pos_eigenvec.{u_1} :
    ∀ {n : Type u_1} [Fintype n],
      Nonempty n →
        ∀ {B : Matrix n n Real},
          (∀ (i j : n), LT.lt 0 (B i j)) →
            Exists fun (μ : Real) ↦
              Exists fun (w : n → Real) ↦
                And (LT.lt 0 μ)
                  (And (∀ (i : n), LT.lt 0 (w i))
                    (Eq (Matrix.mulVec B w) (HSMul.hSMul μ w))) :=
  _root_.allpos_has_pos_eigenvec

public theorem problem_perron_frobenius.{u_1} :
    ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {A : Matrix n n Real},
      Matrix.IsIrreducible A →
        Exists fun (lam₀ : Real) ↦
          Exists fun (v : n → Real) ↦
            And (LT.lt 0 lam₀)
              (And (∀ (i : n), LT.lt 0 (v i)) (Eq (Matrix.mulVec A v) (HSMul.hSMul lam₀ v))) :=
  _root_.perron_frobenius

public theorem problem_ground_state_strictly_positive.{u_1} :
    ∀ {Ω : Type u_1} [MeasureTheory.MeasureSpace Ω]
      (T :
        ContinuousLinearMap (RingHom.id Real)
          (Subtype
            fun (x : MeasureTheory.AEEqFun Ω Real MeasureTheory.MeasureSpace.volume) ↦
            Membership.mem (γ :=
              AddSubgroup (MeasureTheory.AEEqFun Ω Real MeasureTheory.MeasureSpace.volume))
              (MeasureTheory.Lp Real 2 MeasureTheory.MeasureSpace.volume) x)
          (Subtype
            fun (x : MeasureTheory.AEEqFun Ω Real MeasureTheory.MeasureSpace.volume) ↦
            Membership.mem (γ :=
              AddSubgroup (MeasureTheory.AEEqFun Ω Real MeasureTheory.MeasureSpace.volume))
              (MeasureTheory.Lp Real 2 MeasureTheory.MeasureSpace.volume) x)),
      IsPositivityImproving' T →
        ∀
          (e₀ :
            Subtype
              fun (x : MeasureTheory.AEEqFun Ω Real MeasureTheory.MeasureSpace.volume) ↦
              Membership.mem (γ :=
                AddSubgroup
                  (MeasureTheory.AEEqFun Ω Real MeasureTheory.MeasureSpace.volume))
                (MeasureTheory.Lp Real 2 MeasureTheory.MeasureSpace.volume) x),
          Ne e₀ 0 →
            LE.le 0 e₀ →
              ∀ (lam₀ : Real),
                LT.lt 0 lam₀ →
                  Eq
                      (((↑T :
                            LinearMap (RingHom.id Real)
                              (Subtype
                                fun
                                  (x :
                                    MeasureTheory.AEEqFun Ω Real
                                      MeasureTheory.MeasureSpace.volume) ↦
                                Membership.mem
                                  (MeasureTheory.Lp Real 2
                                    MeasureTheory.MeasureSpace.volume)
                                  x)
                              (Subtype
                                fun
                                  (x :
                                    MeasureTheory.AEEqFun Ω Real
                                      MeasureTheory.MeasureSpace.volume) ↦
                                Membership.mem
                                  (MeasureTheory.Lp Real 2
                                    MeasureTheory.MeasureSpace.volume)
                                  x)) :
                          (Subtype
                              fun
                                (x :
                                  MeasureTheory.AEEqFun Ω Real
                                    MeasureTheory.MeasureSpace.volume) ↦
                              Membership.mem
                                (MeasureTheory.Lp Real 2 MeasureTheory.MeasureSpace.volume)
                                x) →
                            Subtype
                              fun
                                (x :
                                  MeasureTheory.AEEqFun Ω Real
                                    MeasureTheory.MeasureSpace.volume) ↦
                              Membership.mem
                                (MeasureTheory.Lp Real 2 MeasureTheory.MeasureSpace.volume)
                                x)
                        e₀)
                      (HSMul.hSMul lam₀ e₀) →
                    Filter.Eventually
                      (fun (x : Ω) ↦
                        LT.lt 0
                          ((↑(↑e₀ :
                                  MeasureTheory.AEEqFun Ω Real
                                    MeasureTheory.MeasureSpace.volume) :
                              Ω → Real)
                            x))
                      (MeasureTheory.ae (F := MeasureTheory.Measure Ω)
                        MeasureTheory.MeasureSpace.volume) :=
  _root_.ground_state_strictly_positive
