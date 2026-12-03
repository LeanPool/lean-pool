/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Asymptotics
public import LeanPool.CGMS.Main.Theorem
public import LeanPool.CGMS.Sharp

/-!
# An exponential improvement for diagonal Ramsey: the public API

The theorem of Campos, Griffiths, Morris and Sahasrabudhe (their Theorem 1.1): there is `ε > 0`
such that `R(k, k) ≤ (4 - ε)^k` for all sufficiently large `k`. Paulson's Isabelle development
proves it (`Main_1_1` in `The_Proof.thy`) with `ε = 0.00134`. The headline below uses the round
constant `ε = 1/2000`, which the same argument gives with a coarser final estimate;
`ramseyNumber_le_four_sub_pow_paulson` states Paulson's constant exactly.

This file is the stable, public interface of the library. Every statement here uses only
Mathlib vocabulary and `SimpleGraph.ramseyNumber` from the pool's FiniteRamsey project
(defined from Mathlib's edge labellings), takes no hypotheses beyond the obvious ones, and is
stated with `Filter.atTop`. Everything in the namespace `CGMS` is the proof itself: its names
follow the Isabelle development for traceability and carry no stability promise.

The theorem was first formalised by Bhavik Mehta in Lean 3 (2023); this library is an independent
Lean 4 translation of Paulson's Isabelle proof.

## Main declarations

* `SimpleGraph.ramseyNumber_le_four_sub_pow`: `R(k, k) ≤ (4 - 1/2000)^k` eventually.
* `SimpleGraph.exists_isNClique_of_four_sub_pow_le`: the same statement with the Ramsey number
  unfolded: every red/blue colouring of the edges of `K_N`, `N ≥ (4 - 1/2000)^k`, has a
  monochromatic `k`-clique.
* `SimpleGraph.limsup_ramseyNumber_root_le`: `limsup R(k, k)^(1/k) ≤ 4 - 1/2000`.
* `SimpleGraph.ramseyNumber_le_iff_forall_graph`, `SimpleGraph.ramseyNumber_eq_sInf_graph`: the
  Ramsey number in textbook form (graphs and their complements), for users who bring their own
  definition of the Ramsey number.
* `SimpleGraph.ramseyNumber_le_exp_mul_choose_of_le_tenth`: Theorem 9.1 (far from the diagonal),
  in the form proved by Paulson, for `γ₀ ≤ l/(k+l) ≤ 1/10`.
* `SimpleGraph.ramseyNumber_le_exp_mul_choose_of_le_fifth`: Theorem 10.1 (closer to the diagonal),
  in the form proved by Paulson, for `γ₀ ≤ l/(k+l) ≤ 1/5`;
  `SimpleGraph.ramseyNumber_le_exp_mul_choose` is the special case
  `k/100 < l ≤ k/4`, eventually in `k`.
* `SimpleGraph.ramseyNumber_le_four_sub_pow_paulson`: `R(k, k) ≤ (4 - 0.00134)^k` eventually,
  Paulson's `Main_1_1` with his constant.
* `SimpleGraph.ramseyNumber_le_four_sub_pow_sharp`, `SimpleGraph.limsup_ramseyNumber_root_le_sharp`:
  `4 - 1/519`, from a tighter numerical evaluation of the final steps of the same argument
  (`CGMS/Sharp.lean`). This is not new mathematics: the paper itself states `ε = 2^(-7)` for its
  second proof, and Gupta, Ndiaye, Norin and Wei optimised the method to `R(k, k) ≤ 3.8^(k+o(k))`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
* [L. C. Paulson, *Formalising new mathematics in Isabelle — diagonal Ramsey*, ITP
  2025](https://doi.org/10.4230/LIPIcs.ITP.2025.18)
* [P. Gupta, N. Ndiaye, S. Norin and L. Wei, *Optimizing the CGMS upper bound on Ramsey
  numbers*](https://arxiv.org/abs/2407.19026)
-/

@[expose] public section

open Filter

namespace SimpleGraph

/-- **The Ramsey number in graph form.** `R(r, s) ≤ N` if and only if every graph on `N` vertices
has an `r`-clique or its complement has an `s`-clique. -/
theorem ramseyNumber_le_iff_forall_graph {r s N : ℕ} :
    ramseyNumber ![r, s] ≤ N ↔
      ∀ G : SimpleGraph (Fin N), (∃ t, G.IsNClique r t) ∨ (∃ t, Gᶜ.IsNClique s t) := by
  classical
  rw [← exists_isNClique_iff_ramseyNumber_le]
  constructor
  · intro h G
    obtain ⟨c, t, ht⟩ := h Gᶜ.toTopEdgeLabeling
    fin_cases c
    · left; exact ⟨t, by simpa using ht⟩
    · right; exact ⟨t, by simpa using ht⟩
  · intro h C
    rcases h (C.labelGraph 0) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨0, t, by simpa using ht⟩
    · refine ⟨1, t, ?_⟩
      have h1 : C.labelGraph 1 = (C.labelGraph 0)ᶜ := by
        conv_rhs => rw [← TopEdgeLabeling.labelGraph_toTopEdgeLabeling C]
        rw [toTopEdgeLabeling_labelGraph_compl, compl_compl]
      simpa [h1] using ht

/-- **The Ramsey number is the textbook Ramsey number**: the least `N` such that every graph on
`N` vertices has an `r`-clique or an independent set of size `s`. -/
theorem ramseyNumber_eq_sInf_graph (r s : ℕ) :
    ramseyNumber ![r, s] =
      sInf {N | ∀ G : SimpleGraph (Fin N), (∃ t, G.IsNClique r t) ∨ (∃ t, Gᶜ.IsNClique s t)} := by
  simp_rw [← ramseyNumber_le_iff_forall_graph]
  exact (csInf_Ici (a := ramseyNumber ![r, s])).symm

/-- **Campos–Griffiths–Morris–Sahasrabudhe.** For all sufficiently large `k`, the diagonal Ramsey
number satisfies `R(k, k) ≤ (4 - 1/2000)^k`. -/
theorem ramseyNumber_le_four_sub_pow :
    ∀ᶠ k in atTop, (ramseyNumber ![k, k] : ℝ) ≤ (4 - 1 / 2000) ^ k :=
  eventually_atTop.2 CGMS.ramsey_diagonal_exp_improvement

/-- **Campos–Griffiths–Morris–Sahasrabudhe, unfolded.** For all sufficiently large `k`, every
colouring of the edges of the complete graph on `N ≥ (4 - 1/2000)^k` vertices with two colours
has a monochromatic `k`-clique. -/
theorem exists_isNClique_of_four_sub_pow_le :
    ∀ᶠ k in atTop, ∀ N : ℕ, (4 - 1 / 2000 : ℝ) ^ k ≤ N →
      ∀ C : TopEdgeLabeling (Fin N) (Fin 2), ∃ c s, (C.labelGraph c).IsNClique k s := by
  filter_upwards [ramseyNumber_le_four_sub_pow] with k hk N hN C
  have hle : ramseyNumber ![k, k] ≤ N := by exact_mod_cast hk.trans hN
  obtain ⟨c, s, hs⟩ := (exists_isNClique_iff_ramseyNumber_le (n := ![k, k])).2 hle C
  exact ⟨c, s, by fin_cases c <;> simpa using hs⟩

/-- **Campos–Griffiths–Morris–Sahasrabudhe, limit form.**
`limsup_{k → ∞} R(k, k)^(1/k) ≤ 4 - 1/2000`. -/
theorem limsup_ramseyNumber_root_le :
    limsup (fun k : ℕ ↦ (ramseyNumber ![k, k] : ℝ) ^ ((k : ℝ)⁻¹)) atTop ≤ 4 - 1 / 2000 :=
  CGMS.limsup_diagonalRamseyRootSequence_le_cgms

/-- **Paulson’s form of Theorem 9.1 (far from the diagonal).** For every `γ₀ > 0`, for all
sufficiently large `l` and
all `k` with `γ₀ ≤ γ ≤ 1/10`, where `γ = l/(k + l)`, `R(k, l) ≤ exp(-γk/20 + 1) · C(k + l, l)`. -/
theorem ramseyNumber_le_exp_mul_choose_of_le_tenth {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∀ᶠ l : ℕ in atTop, ∀ k : ℕ, γ₀ ≤ (l : ℝ) / ((k : ℝ) + l) → (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 10 →
      (ramseyNumber ![k, l] : ℝ) ≤
        Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 20) * k + 1) * ((k + l).choose l : ℝ) := by
  obtain ⟨L, hL⟩ := CGMS.far91_of hγ₀
  exact eventually_atTop.2 ⟨L, fun l hl k hγ hγ10 ↦ hL k l hl hγ hγ10⟩

/-- **Paulson’s form of Theorem 10.1 (closer to the diagonal).** For every `γ₀ > 0`, for all
sufficiently large `l`
and all `k` with `γ₀ ≤ γ ≤ 1/5`, where `γ = l/(k + l)`, `R(k, l) ≤ exp(-γk/40 + 3) · C(k + l, l)`.
This is Paulson's `Closer_10_1` together with its size condition `Big_Closer_10_1`. -/
theorem ramseyNumber_le_exp_mul_choose_of_le_fifth {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∀ᶠ l : ℕ in atTop, ∀ k : ℕ, γ₀ ≤ (l : ℝ) / ((k : ℝ) + l) →
      (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5 → (ramseyNumber ![k, l] : ℝ) ≤
        Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 40) * k + 3) * ((k + l).choose l : ℝ) := by
  obtain ⟨L, hL⟩ := CGMS.ramseyNumber_le_exp_closer_of_ge hγ₀
  exact eventually_atTop.2 ⟨L, fun l hl k hγ hγ5 ↦ hL k l hl hγ hγ5⟩

/-- **Paulson’s form of Theorem 10.1 (closer to the diagonal), eventually in `k`.** For all
sufficiently large `k`
and all `l` with `k/100 < l` and `4l ≤ k`, `R(k, l) ≤ exp(-γk/40 + 3) · C(k + l, l)` where
`γ = l/(k + l)`. -/
theorem ramseyNumber_le_exp_mul_choose :
    ∀ᶠ k : ℕ in atTop, ∀ l : ℕ, (k : ℝ) / 100 < l → 4 * l ≤ k →
      (ramseyNumber ![k, l] : ℝ) ≤
        Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 40) * k + 3) * ((k + l).choose l : ℝ) := by
  obtain ⟨K, hK⟩ := CGMS.ramseyNumber_le_exp_closer
  exact eventually_atTop.2 ⟨K, fun k hk l hl h4 ↦ hK k l hk hl h4⟩

/-- **Paulson's constant.** For all sufficiently large `k`, `R(k, k) ≤ (4 - 0.00134)^k`: the
statement of Paulson's `Main_1_1` with the `ε` his proof uses. It follows from the bound
`4 - 1/745` that the same argument gives (`CGMS.ramsey_diagonal_exp_improvement_745`). -/
theorem ramseyNumber_le_four_sub_pow_paulson :
    ∀ᶠ k in atTop, (ramseyNumber ![k, k] : ℝ) ≤ (4 - 0.00134) ^ k := by
  filter_upwards [eventually_atTop.2 CGMS.ramsey_diagonal_exp_improvement_745] with k hk
  exact hk.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) k)

/-- **A sharper constant.** For all sufficiently large `k`, `R(k, k) ≤ (4 - 1/519)^k`. This comes
from a tighter numerical evaluation of the final steps of the same argument (`CGMS/Sharp.lean`),
not from new mathematics. -/
theorem ramseyNumber_le_four_sub_pow_sharp :
    ∀ᶠ k in atTop, (ramseyNumber ![k, k] : ℝ) ≤ (4 - 1 / 519) ^ k :=
  eventually_atTop.2 CGMS.ramsey_diagonal_exp_improvement_519

/-- **A sharper constant, limit form.**
`limsup_{k → ∞} R(k, k)^(1/k) ≤ 4 - 1/519`. -/
theorem limsup_ramseyNumber_root_le_sharp :
    limsup (fun k : ℕ ↦ (ramseyNumber ![k, k] : ℝ) ^ ((k : ℝ)⁻¹)) atTop ≤ 4 - 1 / 519 :=
  CGMS.limsup_diagonalRamseyRootSequence_le_cgms_sharp

end SimpleGraph
