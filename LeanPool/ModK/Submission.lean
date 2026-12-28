/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ModK.Extras
meta import LeanPoolLinters.Challenge

/-! # Main theorem submissions -/

challenge_pair

open Finset

public theorem problem_modk_chromatic_index_degenerate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hG : ModK.IsDegenerate G d) :
    ∃ c : Sym2 V → Fin (k + 2 * d - 2), ∀ v a,
      (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card = 0 ∨
      (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card % k = 1 :=
  ModK.modk_chromatic_index_degenerate G k d hk hd hG

public theorem problem_modk_sharp (k : ℕ) (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), ModK.IsDegenerate G 2 ∧
      ¬ ∃ c : Sym2 V → Fin (k + 1), ∀ v a,
        (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card % k = 1 :=
  ModK.modk_sharp k hk

public theorem problem_Gk_index_eq (k : ℕ) (hk : 3 ≤ k) :
    (∃ c : Sym2 (ModK.Vert k) → Fin (k + 2), ∀ v a,
        (univ.filter (fun u => (ModK.Gk k).Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => (ModK.Gk k).Adj v u ∧ c s(v, u) = a)).card % k = 1) ∧
    ¬ ∃ c : Sym2 (ModK.Vert k) → Fin (k + 1), ∀ v a,
        (univ.filter (fun u => (ModK.Gk k).Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => (ModK.Gk k).Adj v u ∧ c s(v, u) = a)).card % k = 1 :=
  ModK.Gk_index_eq k hk

public theorem problem_star_sharp (k : ℕ) (hk : 2 ≤ k) :
    ModK.IsDegenerate (ModK.star1 k) 1 ∧
    (∃ c : Sym2 (Option (Fin k)) → Fin k, ∀ v a,
        (univ.filter (fun u => (ModK.star1 k).Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => (ModK.star1 k).Adj v u ∧ c s(v, u) = a)).card % k = 1) ∧
    ¬ ∃ c : Sym2 (Option (Fin k)) → Fin (k - 1), ∀ v a,
        (univ.filter (fun u => (ModK.star1 k).Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => (ModK.star1 k).Adj v u ∧ c s(v, u) = a)).card % k = 1 :=
  ModK.star_sharp k hk

public theorem problem_weighted_sharp {ι α : Type*} [DecidableEq ι] [DecidableEq α] (k : ℕ)
    (hk : 2 ≤ k) (E : Finset ι) (C : Finset α) (hE : E.card = k) (hC : C.card = k - 1) :
    ¬ ∃ g : ι → α, (∀ u ∈ E, g u ∈ C) ∧
      ∀ a, ModK.Ok k (E.filter (fun u => g u = a)).card :=
  ModK.weighted_sharp k hk E C hE hC
