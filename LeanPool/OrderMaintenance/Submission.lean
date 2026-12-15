/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OrderMaintenance.Impl.FlatRun
public import LeanPool.OrderMaintenance.Impl.PeakWord
public import LeanPool.OrderMaintenance.Proof.Cost.Zeroing
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theoremAB_word :
    ∀ {m₀ : OrderMaintenance.Machine.State} {KB w : ℕ},
      m₀.loc "kb" = KB →
        4 ≤ KB →
          KB < 2 ^ 512 →
            ∀ (ops : List OrderMaintenance.Spec.Op),
              OrderMaintenance.Spec.Valid OrderMaintenance.Spec.State.empty ops →
                128 * (ops.length + 1).log2 + 1286 ≤ w →
                  (OrderMaintenance.Machine.execW w OrderMaintenance.Impl.initWS m₀ =
                        OrderMaintenance.Machine.exec OrderMaintenance.Impl.initWS m₀ ∧
                      OrderMaintenance.Impl.runMw w
                          (OrderMaintenance.Machine.exec OrderMaintenance.Impl.initWS m₀).st
                          ops =
                        OrderMaintenance.Impl.runM
                          (OrderMaintenance.Machine.exec OrderMaintenance.Impl.initWS m₀).st
                          ops) ∧
                    (OrderMaintenance.Machine.execW w OrderMaintenance.Impl.initWS
                            m₀).status =
                        OrderMaintenance.Machine.Status.ok ∧
                      (OrderMaintenance.Machine.execW w OrderMaintenance.Impl.initWS
                              m₀).cost ≤
                          OrderMaintenance.Impl.initB ∧
                        ∃ (cs : List ℕ),
                          OrderMaintenance.Impl.runMw w
                                (OrderMaintenance.Machine.execW w
                                    OrderMaintenance.Impl.initWS m₀).st
                                ops =
                              Option.some
                                (OrderMaintenance.Spec.run OrderMaintenance.Spec.State.empty
                                    ops,
                                  cs) ∧
                            ∀ c ∈ cs, c ≤ OrderMaintenance.Impl.opB KB :=
  _root_.OrderMaintenance.Impl.theoremAB_word

public theorem problem_theoremAB_flat_word :
    ∀ {f₀ : OrderMaintenance.Machine.State} {KB M w : ℕ},
      f₀.loc "kb" = KB →
        4 ≤ KB →
          KB < 2 ^ 512 →
            ∀ (ops : List OrderMaintenance.Spec.Op),
              OrderMaintenance.Spec.Valid OrderMaintenance.Spec.State.empty ops →
                f₀.cap 0 = M →
                  (∀ (i : ℕ), f₀.mem 0 i = 0) →
                    OrderMaintenance.Impl.memFlat ops.length KB ≤ M →
                      M < 2 ^ w →
                        (OrderMaintenance.Machine.execW w (OrderMaintenance.Impl.initFlat M)
                                f₀ =
                              OrderMaintenance.Machine.exec
                                (OrderMaintenance.Impl.initFlat M) f₀ ∧
                            OrderMaintenance.Impl.runFlatW w
                                (OrderMaintenance.Machine.exec
                                    (OrderMaintenance.Impl.initFlat M) f₀).st
                                ops =
                              OrderMaintenance.Impl.runFlat
                                (OrderMaintenance.Machine.exec
                                    (OrderMaintenance.Impl.initFlat M) f₀).st
                                ops) ∧
                          (OrderMaintenance.Machine.execW w
                                  (OrderMaintenance.Impl.initFlat M) f₀).status =
                              OrderMaintenance.Machine.Status.ok ∧
                            (OrderMaintenance.Machine.execW w
                                    (OrderMaintenance.Impl.initFlat M) f₀).cost ≤
                                5 * OrderMaintenance.Impl.initB + 3 ∧
                              ∃ (cs : List ℕ),
                                OrderMaintenance.Impl.runFlatW w
                                      (OrderMaintenance.Machine.execW w
                                          (OrderMaintenance.Impl.initFlat M) f₀).st
                                      ops =
                                    Option.some
                                      (OrderMaintenance.Spec.run
                                          OrderMaintenance.Spec.State.empty ops,
                                        cs) ∧
                                  ∀ c ∈ cs, c ≤ 5 * OrderMaintenance.Impl.opB KB :=
  _root_.OrderMaintenance.Impl.theoremAB_flat_word

public theorem problem_zeroing :
    ∀ {n : ℕ} {R : ℝ},
      0 ≤ R →
        ∀ {x : Fin n → ℝ},
          OrderMaintenance.Zeroing.Reach R x →
            ∀ (i : Fin n), x i ≤ R * (OrderMaintenance.Zeroing.Hn (n - 1) + 1) :=
  _root_.OrderMaintenance.Zeroing.zeroing
