/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GraphIso
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_gi_singleTape :
    ∃ (Γ : Type) (Λ : Type) (_x : Inhabited Γ) (_x_1 : Inhabited Λ),
      Finite Γ ∧
        Finite Λ ∧
          ∃ (M : Turing.TM0.Machine Γ Λ) (ι : GraphIsoPalomar.Sym ↪ Γ) (c : ℕ),
            (∀ (s : GraphIsoPalomar.Sym),
                Ne (α := Γ) ((ι : GraphIsoPalomar.Sym → Γ) s : Γ) (Inhabited.default : Γ)) ∧
              ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
                [DecidableRel H.Adj],
                ∃ (b : Bool),
                  (b = Bool.true ↔ Nonempty (G ≃g H)) ∧
                    ∃ k ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 8),
                      ∃ (q : Λ),
                        Eq (α := Option (Turing.TM0.Cfg Γ Λ))
                            ((flip Bind.bind (Turing.TM0.step M))^[k]
                              (Option.some
                                (Turing.TM0.init
                                  (List.map (⇑ι : GraphIsoPalomar.Sym → Γ)
                                    (GraphIsoPalomar.input G H)))))
                            (Option.some
                              { q := q,
                                Tape :=
                                  Turing.Tape.mk₁
                                    (List.map (⇑ι : GraphIsoPalomar.Sym → Γ)
                                      (GraphIsoPalomar.output b)) }) ∧
                          Eq (α := Option (Turing.TM0.Cfg Γ Λ))
                            (Turing.TM0.step M
                              { q := q,
                                Tape :=
                                  Turing.Tape.mk₁
                                    (List.map (⇑ι : GraphIsoPalomar.Sym → Γ)
                                      (GraphIsoPalomar.output b)) })
                            Option.none :=
  _root_.GraphIsoPalomar.gi_singleTape

public theorem problem_gi_coset_singleTape :
    ∃ (Γ : Type) (Λ : Type) (_x : Inhabited Γ) (_x_1 : Inhabited Λ),
      Finite Γ ∧
        Finite Λ ∧
          ∃ (M : Turing.TM0.Machine Γ Λ) (ιin : GraphIsoPalomar.Sym ↪ Γ) (ιout :
            GraphIsoPalomar.Sym ↪ Γ) (c : ℕ),
            (∀ (s : GraphIsoPalomar.Sym),
                Ne (α := Γ) ((ιin : GraphIsoPalomar.Sym → Γ) s : Γ) (Inhabited.default : Γ)) ∧
              (∀ (s : GraphIsoPalomar.Sym),
                  Ne (α := Γ) ((ιout : GraphIsoPalomar.Sym → Γ) s : Γ) (Inhabited.default : Γ)) ∧
                ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
                  [DecidableRel H.Adj],
                  ∃ (r : Option (Equiv.Perm (Fin n) × List (Equiv.Perm (Fin n)))),
                    (r = Option.none ↔ IsEmpty (G ≃g H)) ∧
                      (∀ (τ : Equiv.Perm (Fin n)) (gs : List (Equiv.Perm (Fin n))),
                          r = Option.some (τ, gs) →
                            ∀ (φ : Equiv.Perm (Fin n)),
                              (∃ (e : G ≃g H), e.toEquiv (r := G.Adj) (s := H.Adj) = φ) ↔
                                Membership.mem (γ := Subgroup (Equiv.Perm (Fin n)))
                                  (Subgroup.closure {g : Equiv.Perm (Fin n) | g ∈ gs})
                                  (τ⁻¹ * φ)) ∧
                        ∃ k ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 8),
                          ∃ (q : Λ),
                            Eq (α := Option (Turing.TM0.Cfg Γ Λ))
                                ((flip Bind.bind (Turing.TM0.step M))^[k]
                                  (Option.some
                                    (Turing.TM0.init
                                      (List.map (⇑ιin : GraphIsoPalomar.Sym → Γ)
                                        (GraphIsoPalomar.input G H)))))
                                (Option.some
                                  { q := q,
                                    Tape :=
                                      Turing.Tape.mk₁
                                        (List.map (⇑ιout : GraphIsoPalomar.Sym → Γ)
                                          (GraphIsoPalomar.cosetWord r)) }) ∧
                              Eq (α := Option (Turing.TM0.Cfg Γ Λ))
                                (Turing.TM0.step M
                                  { q := q,
                                    Tape :=
                                      Turing.Tape.mk₁
                                        (List.map (⇑ιout : GraphIsoPalomar.Sym → Γ)
                                          (GraphIsoPalomar.cosetWord r)) })
                                Option.none :=
  _root_.GraphIsoPalomar.gi_coset_singleTape

public theorem problem_cosetWord_injective :
    ∀ (n : ℕ),
      Function.Injective (α := Option (Equiv.Perm (Fin n) × List (Equiv.Perm (Fin n))))
        GraphIsoPalomar.cosetWord :=
  _root_.GraphIsoPalomar.cosetWord_injective
