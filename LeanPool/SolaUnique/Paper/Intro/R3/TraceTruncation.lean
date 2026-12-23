/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import LeanPool.SolaUnique.Library.Sobolev.Trace.Calculus
import LeanPool.SolaUnique.Paper.Intro.Assec.TraceIdentification

/-!
# Truncation of a trace (`R3#trace-truncation`)

Condition (R3): "`Tr T_k u = T_k g` for every `k > 0`". With the trace space
realized as `W^{1,p}(Ω) ⧸ W^{1,p}_0(Ω)` (as in the frozen `HasTruncatedTraces`), `T_k g` is the
class of `T_k G` for a lift `G ∈ W^{1,p}(Ω)` of `g`. The step makes this well defined: for every
`k > 0`, every `g` and all lifts `G, G'` of `g`, `T_k G` is again in `W^{1,p}(Ω)` (a class whose
value is `T_k G` a.e. in `Ω`), and `T_k G - T_k G'` is the value of an element of `W^{1,p}_0(Ω)`,
so the class of `T_k G` depends only on `g`. The difference is written as in `HasTruncatedTraces`,
so that the lift there can be changed. Standing assumptions: `Ω` bounded,
connected, with Lipschitz boundary, `2 < p < n`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `R3#trace-truncation`: `T_k G ∈ W^{1,p}(Ω)` for every lift `G` of `g`, and the
class of `T_k G` modulo `W^{1,p}_0(Ω)` does not depend on the lift. -/
theorem R3.trace_truncation {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∀ (k : ℝ) (hk : 0 < k) (g : TraceSpace Ω hΩb hΩL p) (G G' : SobolevSpace Ω p),
      Submodule.Quotient.mk G = g → Submodule.Quotient.mk G' = g →
      (∃ W : SobolevSpace Ω p,
        W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (G.value x)) ∧
      ∃ w : ↥(zeroTraceSubspace Ω p),
        (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => trunc k hk (G.value x) - trunc k hk (G'.value x) := by
  intro k hk g G G' hG hG'
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  have hn : 2 ≤ n := by
    exact_mod_cast (show (2 : ℝ) ≤ n from (hp.trans hpn).le)
  obtain ⟨W, hW⟩ := (exists_truncation k hk G).exists
  obtain ⟨W', hW'⟩ := (exists_truncation k hk G').exists
  refine ⟨⟨W, hW.1⟩, ?_⟩
  obtain ⟨T, hT⟩ := (existsUnique_trace hn Ω hΩb hΩL p).exists
  obtain ⟨e, he, _⟩ := assec.trace_identification Ω hΩb hΩc hΩL p hp hpn T hT
  have htrace : T G = T G' := by
    rw [← he G, ← he G', hG, hG']
  have hLip := T4_lipschitzWith_trunc k hk
  have hTW := trace_lipschitz_comp hn Ω hΩb hΩL p T hT hLip G W hW.1
  have hTW' := trace_lipschitz_comp hn Ω hΩb hΩL p T hT hLip G' W' hW'.1
  rw [htrace] at hTW
  have htruncTrace : T W = T W' := Lp.ext (hTW.trans hTW'.symm)
  have hclass : (Submodule.Quotient.mk W : TraceSpace Ω hΩb hΩL p) =
      Submodule.Quotient.mk W' :=
    e.injective (Subtype.ext ((he W).trans (htruncTrace.trans (he W').symm)))
  refine ⟨⟨W - W', (Submodule.Quotient.eq _).mp hclass⟩, ?_⟩
  filter_upwards [DT4_value_sub W W', hW.1, hW'.1] with x hsub hx hx'
  rw [hsub, Pi.sub_apply, hx, hx']

end PLaplace.Paper

end
