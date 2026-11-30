/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.Calculus.ScalarJetCutoff
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smooth realization of one scalar jet

Source: agent expansion of the endpoint-extension step in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213.
DAG node: `G11D_ScalarBorelJet`.
-/

@[expose] public section

open scoped ContDiff

namespace Hilbert16

/-- Every real jet at one point is realized by a globally smooth scalar function.

Source: agent-written completion of the endpoint-extension argument in §2.2,
lines 209–213. DAG node: `G11D_ScalarBorelJet`.

Proof: Fix a compactly supported smooth bump χ, equal to one near zero. For every n
put p_n(y) = jet(n) y^n / n! and v_n(y) = p_n(y) χ(y). Every derivative of v_n is
bounded, since it is continuous and compactly supported. Choose 0 < ε_n ≤ 2^(-n)
such that ε_n^(n-k) sup |v_n^(k)| ≤ 2^(-n) for every k < n. This is possible by
taking the minimum of finitely many positive radii, since n-k > 0; at n=0 there
are no constraints. Set u_n(x) = ε_n^n v_n((x-a)/ε_n). The chain rule gives the
uniform derivative bound |u_n^(k)(x)| ≤ 2^(-n) when k<n. For fixed k the remaining
terms n≤k have finite bounds, so the bounds for the entire derivative series are
summable. In one real dimension the norm of the k-th Frechet derivative equals
the absolute value of the scalar k-th derivative, by the multilinear scalar
equivalence. Apply `contDiff_tsum` to obtain smoothness of g=∑'n,u_n. Apply
`iteratedFDeriv_tsum_apply` and evaluate on the vector of ones to differentiate
the series termwise. Near a, each u_n equals jet(n)(x-a)^n/n!, so its k-th
derivative at a vanishes unless n=k, and equals jet(k) for n=k. Thus the derivative
series at a has a single nonzero term and iteratedDeriv k g a = jet(k), including
k=0. The construction allows arbitrary jet growth because each radius is chosen
after its coefficient. -/
theorem scalarBorelJet (a : ℝ) (jet : ℕ → ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ n : ℕ, iteratedDeriv n g a = jet n := by
  classical
  have hex (n : ℕ) := scalarJetCutoff a (jet n) n ((1 / 2 : ℝ) ^ n) (by positivity)
  choose u hu huc huj hub using hex
  choose C hCnonneg hC using fun n k ↦ (huc n).exists_bound_iteratedFDeriv (hu n) k
  let v : ℕ → ℕ → ℝ := fun k n ↦ if k < n then (1 / 2 : ℝ) ^ n else C n k
  have hv (k : ℕ) : Summable (v k) := by
    apply summable_geometric_two.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    simp [v, show k < n by omega]
  have hbound (k n : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k (u n) x‖ ≤ v k n := by
    by_cases hkn : k < n
    · simpa [v, hkn] using hub n k hkn x
    · simpa [v, hkn] using hC n k k le_rfl x
  refine ⟨fun x ↦ ∑' n, u n x, contDiff_tsum hu (fun k _ ↦ hv k)
    (fun k n x _ ↦ hbound k n x), ?_⟩
  intro k
  have he := iteratedFDeriv_tsum_apply hu (fun k _ ↦ hv k)
    (fun k n x _ ↦ hbound k n x) (k := k) (by simp) a
  have he' := congrArg (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm he
  change (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.toContinuousLinearEquiv
      (iteratedFDeriv ℝ k (fun y ↦ ∑' n, u n y) a) =
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.toContinuousLinearEquiv
        (∑' n, iteratedFDeriv ℝ k (u n) a) at he'
  rw [(ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.toContinuousLinearEquiv.map_tsum]
    at he'
  change iteratedDeriv k (fun x ↦ ∑' n, u n x) a = ∑' n, iteratedDeriv k (u n) a at he'
  rw [he']
  simp only [huj]
  exact tsum_ite_eq' k jet

end Hilbert16
