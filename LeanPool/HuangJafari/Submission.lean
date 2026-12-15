/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HuangJafari.CyclicFactorization
public import LeanPool.HuangJafari.Factorization
public import LeanPool.HuangJafari.FlatRectangle
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_huang_jafari_flat_rectangle_nonsingular :
    HuangJafari.FlatRectangleNonSingular :=
  _root_.HuangJafari.huang_jafari_flat_rectangle_nonsingular

public theorem problem_existsUnique_rectangleFactorization.{u_1} :
    ∀ {M : Type u_1} [AddCommMonoid M] [IsCancelAdd M] {n : ℕ}
      {S S' : AddSubmonoid M} {s : Fin n → M} {β : Fin n → ℕ},
      HuangJafari.IsFlatAlg S S' →
        (∀ (j : Fin n), s j ∈ S') →
          HuangJafari.IsRectangle S S' s β →
            ∃! p : (Fin n → M) × (Fin n → Fin n → ℕ),
              HuangJafari.IsRectangleFactorization S s β p.1 p.2 :=
  _root_.HuangJafari.existsUnique_rectangleFactorization

public theorem problem_cyclic_hajos_step :
    ∀ {d n : ℕ} [NeZero d] {β : Fin n → ℕ},
      (∀ (i : Fin n), 2 ≤ β i) →
        ∀ {g : Fin n → ZMod d},
          (Function.Bijective (β := ZMod d) fun (c : (i : Fin n) → Fin (β i)) ↦
              ∑ i : Fin n, (↑(c i) : ℕ) • g i) →
            ∀ (J : Finset (Fin n)),
              J.card < n →
                ∀ (H : AddSubgroup (ZMod d)),
                  (∀ (x : ZMod d),
                      x ∈ H ↔
                        ∃ (c : (i : Fin n) → Fin (β i)),
                          (∀ i ∉ J, (↑(c i) : ℕ) = 0) ∧
                            ∑ i : Fin n, (↑(c i) : ℕ) • g i = x) →
                    ∃ (j : Fin n) (H' : AddSubgroup (ZMod d)),
                      j ∉ J ∧
                        β j • g j ∈ H ∧
                          ∀ (x : ZMod d),
                            x ∈ H' ↔
                              ∃ (c : (i : Fin n) → Fin (β i)),
                                (∀ i ∉ Insert.insert j J, (↑(c i) : ℕ) = 0) ∧
                                  ∑ i : Fin n, (↑(c i) : ℕ) • g i = x :=
  _root_.HuangJafari.cyclic_hajos_step
