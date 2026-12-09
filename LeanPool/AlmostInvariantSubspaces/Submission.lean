/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AlmostInvariantSubspaces.FinalS2
public import LeanPool.AlmostInvariantSubspaces.Question
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_kp_family_finite_form_sharp.{u_1, u_2, u_3, u_4} :
    ∀ {K : Type u_1} {V : Type u_2} {G : Type u_3} {X : Type u_4} [DivisionRing K]
      [AddCommGroup V] [Module K V] [Group G] [MulAction G X]
      [Nonempty X] (ρ : MonoidHom.{u_3, u_2} G (LinearEquiv (RingHom.id K) V V))
      (A : X → Submodule K V),
      (∀ (g : G) (x : X),
          Eq (A (HSMul.hSMul g x))
            (Submodule.map
              (↑((ρ : G → LinearEquiv (RingHom.id K) V V) g) : LinearMap (RingHom.id K) V V)
              (A x))) →
        ∀ (r : Nat),
          (∀ (x y : X),
              LE.le
                (Module.rank K
                  (HasQuotient.Quotient (Subtype fun (x_1 : V) ↦ Membership.mem (A x) x_1) (B :=
                    Submodule K (Subtype fun (x_1 : V) ↦ Membership.mem (A x) x_1))
                    ((A y).submoduleOf (A x))))
                (↑r : Cardinal)) →
            Exists fun (S : Finset (Finset X)) ↦
              Exists fun (W : Submodule K V) ↦
                And S.Nonempty
                  (And (∀ (s : Finset X), Membership.mem S s → s.Nonempty)
                    (And
                      (Eq W
                        (iSup fun (s : Finset X) ↦
                          iSup fun (_h : Membership.mem S s) ↦
                            iInf fun (x : X) ↦ iInf fun (_h : Membership.mem s x) ↦ A x))
                      (And
                        (∀ (g : G),
                          Eq
                            (Submodule.map
                              (↑((ρ : G → LinearEquiv (RingHom.id K) V V) g) :
                                LinearMap (RingHom.id K) V V)
                              W)
                            W)
                        (∀ (x : X),
                          And
                            (LE.le
                              (Module.rank K
                                (HasQuotient.Quotient (Subtype fun (x : V) ↦ Membership.mem W x)
                                  ((A x).submoduleOf W)))
                              (↑r : Cardinal))
                            (LE.le
                              (Module.rank K
                                (HasQuotient.Quotient
                                  (Subtype fun (x_1 : V) ↦ Membership.mem (A x) x_1) (B :=
                                  Submodule K (Subtype fun (x_1 : V) ↦ Membership.mem (A x) x_1))
                                  (W.submoduleOf (A x))))
                              (↑(HMul.hMul r
                                    ((Finset.Icc 1 r).sum fun j ↦
                                      Nat.ceil (HDiv.hDiv (HAdd.hAdd (↑r : Rat) 1) (↑j : Rat)))) :
                                Cardinal)))))) :=
  _root_.KPFullFinal.kp_family_finite_form_sharp

public theorem problem_kp_family_canonical.{u_1, u_2, u_3} :
    ∀ {K : Type u_1} {V : Type u_2} {X : Type u_3} [DivisionRing K]
      [AddCommGroup V] [Module K V] [Nonempty X] (A : X → Submodule K V)
      (r : Nat),
      (∀ (x y : X),
          LE.le
            (Module.rank K
              (HasQuotient.Quotient (Subtype fun (x_1 : V) ↦ Membership.mem (A x) x_1) (B :=
                Submodule K (Subtype fun (x_1 : V) ↦ Membership.mem (A x) x_1))
                ((A y).submoduleOf (A x))))
            (↑r : Cardinal)) →
        Exists fun (S : Finset (Finset X)) ↦
          Exists fun (W : Submodule K V) ↦
            And S.Nonempty
              (And (∀ (s : Finset X), Membership.mem S s → s.Nonempty)
                (And
                  (Eq W
                    (iSup fun (s : Finset X) ↦
                      iSup fun (_h : Membership.mem S s) ↦
                        iInf fun (x : X) ↦ iInf fun (_h : Membership.mem s x) ↦ A x))
                  (And
                    (∀ (φ : OrderIso (Submodule K V) (Submodule K V)),
                      (∀ (x : X),
                          Exists fun (y : X) ↦
                            Eq ((φ : Submodule K V → Submodule K V) (A x)) (A y)) →
                        (∀ (y : X),
                            Exists fun (x : X) ↦
                              Eq ((φ : Submodule K V → Submodule K V) (A x)) (A y)) →
                          Eq ((φ : Submodule K V → Submodule K V) W) W)
                    (∀ (x : X),
                      And
                        (LE.le
                          (Module.rank K
                            (HasQuotient.Quotient (Subtype fun (x : V) ↦ Membership.mem W x)
                              ((A x).submoduleOf W)))
                          (↑r : Cardinal))
                        (LE.le
                          (Module.rank K
                            (HasQuotient.Quotient
                              (Subtype fun (x_1 : V) ↦ Membership.mem (A x) x_1) (B :=
                              Submodule K (Subtype fun (x_1 : V) ↦ Membership.mem (A x) x_1))
                              (W.submoduleOf (A x))))
                          (↑(HMul.hMul r
                                ((Finset.Icc 1 r).sum fun j ↦
                                  Nat.ceil (HDiv.hDiv (HAdd.hAdd (↑r : Rat) 1) (↑j : Rat)))) :
                            Cardinal)))))) :=
  _root_.KPFullFinal.kp_family_canonical

public theorem problem_kp_family_finite_form_lattice.{u_1, u_2, u_3, u_4} :
    ∀ {R : Type u_1} {M : Type u_2} {G : Type u_3} {X : Type u_4} [Ring R]
      [AddCommGroup M] [Module R M] [Group G] [Nonempty X]
      (ρ : MonoidHom.{u_3, u_2} G (OrderIso (Submodule R M) (Submodule R M)))
      (A : X → Submodule R M),
      (∀ (g : G) (x : X),
          Exists fun (y : X) ↦
            Eq
              ((((ρ : G → OrderIso (Submodule R M) (Submodule R M)) g :
                    OrderIso (Submodule R M) (Submodule R M)) :
                  Submodule R M → Submodule R M)
                (A x))
              (A y)) →
        ∀ (r : Nat),
          (∀ (x y : X),
              LE.le
                (Module.length.{u_1, u_2} R
                  (HasQuotient.Quotient (Subtype fun (x_1 : M) ↦ Membership.mem (A x) x_1) (B :=
                    Submodule R (Subtype fun (x_1 : M) ↦ Membership.mem (A x) x_1))
                    ((A y).submoduleOf (A x))))
                (↑r : ENat)) →
            Exists fun (S : Finset (Finset X)) ↦
              Exists fun (W : Submodule R M) ↦
                And S.Nonempty
                  (And (∀ (s : Finset X), Membership.mem S s → s.Nonempty)
                    (And
                      (Eq W
                        (iSup fun (s : Finset X) ↦
                          iSup fun (_h : Membership.mem S s) ↦
                            iInf fun (x : X) ↦ iInf fun (_h : Membership.mem s x) ↦ A x))
                      (And
                        (∀ (g : G),
                          Eq
                            ((((ρ : G → OrderIso (Submodule R M) (Submodule R M)) g :
                                  OrderIso (Submodule R M) (Submodule R M)) :
                                Submodule R M → Submodule R M)
                              W)
                            W)
                        (∀ (x : X),
                          And
                            (LE.le
                              (Module.length.{u_1, u_2} R
                                (HasQuotient.Quotient (Subtype fun (x : M) ↦ Membership.mem W x)
                                  ((A x).submoduleOf W)))
                              (↑r : ENat))
                            (LE.le
                              (Module.length.{u_1, u_2} R
                                (HasQuotient.Quotient
                                  (Subtype fun (x_1 : M) ↦ Membership.mem (A x) x_1) (B :=
                                  Submodule R (Subtype fun (x_1 : M) ↦ Membership.mem (A x) x_1))
                                  (W.submoduleOf (A x))))
                              (↑(HMul.hMul r
                                    ((Finset.Icc 1 r).sum fun j ↦
                                      Nat.ceil (HDiv.hDiv (HAdd.hAdd (↑r : Rat) 1) (↑j : Rat)))) :
                                ENat)))))) :=
  _root_.KPFullFinal.kp_family_finite_form_lattice

public theorem problem_question_negative_complex :
    ∀ (c : Nat),
      Exists fun (n : Nat) ↦
        Exists fun (H : Type) ↦
          Exists fun (_x : Group H) ↦
            Exists fun (_x_1 : Finite H) ↦
              Exists
                fun
                  (ρ :
                    MonoidHom H
                      (LinearEquiv (RingHom.id Complex) (Fin n → Complex) (Fin n → Complex))) ↦
                Exists fun (A : Submodule Complex (Fin n → Complex)) ↦
                  And
                    (∀ (g : H),
                      LE.le
                        (Module.rank Complex
                          (HasQuotient.Quotient
                            (Subtype fun (x : Fin n → Complex) ↦ Membership.mem A x)
                            (Submodule.submoduleOf
                              (Submodule.map
                                (↑((ρ :
                                        H →
                                          LinearEquiv (RingHom.id Complex) (Fin n → Complex)
                                            (Fin n → Complex))
                                      g) :
                                  LinearMap (RingHom.id Complex) (Fin n → Complex)
                                    (Fin n → Complex))
                                A)
                              A)))
                        1)
                    (∀ (A₀ : Submodule Complex (Fin n → Complex)),
                      Eq A₀
                          (iSup
                            fun
                              (S :
                                Subtype fun (S : Finset H) ↦
                                  LT.lt (Nat.card H) (HMul.hMul 2 S.card)) ↦
                            iInf fun (g : H) ↦
                              iInf fun (_h : Membership.mem (↑S : Finset H) g) ↦
                                Submodule.map
                                  (↑((ρ :
                                          H →
                                            LinearEquiv (RingHom.id Complex) (Fin n → Complex)
                                              (Fin n → Complex))
                                        g) :
                                    LinearMap (RingHom.id Complex) (Fin n → Complex)
                                      (Fin n → Complex))
                                  A) →
                        LT.lt c
                          (Module.finrank Complex
                            (HasQuotient.Quotient
                              (Subtype fun (x : Fin n → Complex) ↦ Membership.mem A x)
                              (A₀.submoduleOf A)))) :=
  _root_.AlmostInvariant.question_negative_complex
