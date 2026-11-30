/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact

/-!
# ODE uniqueness with continuity at interval endpoints

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274;
`coord/PROOF_ROUTE.md`, Section 2, item 4; DAG node `G09D_ContinuousEndpointUniqueness`.
This expands the uniqueness argument needed to glue regular transition maps along a compact
reference trajectory. It uses only the ODE on the time interval's interior and continuity on
the entire interval, including any endpoints. The proof route is the agent-written expansion
recorded in the DAG, rather than a separately stated theorem in the manuscript.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- Two continuous solutions of a `C¹` autonomous ODE that agree at one time agree on their
whole order-connected time domain, even when the initial time is an endpoint.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274;
`coord/PROOF_ROUTE.md`, Section 2, item 4. This is the explicit endpoint uniqueness argument
in DAG node `G09D_ContinuousEndpointUniqueness`, used by compact flow gluing.

The paths are total functions, but all hypotheses concern `I`. In particular, the derivative
conditions concern only `interior I`; they impose no condition on ambient extensions at an
endpoint. The interval may be open, closed, half-open, unbounded, or a singleton. Its
nonemptiness follows from `ht₀`. No convexity of `Ω`, nonvanishing of `X`, or global
Lipschitz bound is assumed.

Proof:
1. Fix `t ∈ I`. If `t = t₀`, use the initial equality. Otherwise put
   `c = min t t₀` and `d = max t t₀`, so `c < d`. Order-connectedness gives
   `[c,d] ⊆ I`. Since `(c,d)` is open and contained in `I`, it is contained in
   `interior I`. Restrict both paths to `[c,d]`; their ODEs hold on `(c,d)`.
2. The set `C = f '' [c,d] ∪ g '' [c,d]` is compact, by compactness of the real closed
   interval and continuity of the two paths. It is contained in `Ω`. At each `z ∈ C`,
   openness of `Ω` and `ContDiffOn.contDiffAt` give `C¹` regularity at `z`.
   `ContDiffAt.exists_lipschitzOnWith` gives a Lipschitz neighborhood there. Restrict these
   neighborhoods to `C`; `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` supplies
   one constant `K ≥ 0` for `X` on all of `C`. Consequently
   `‖X (f s) - X (g s)‖ ≤ K * ‖f s - g s‖` for every `s ∈ [c,d]`.
3. Put `H s = f s - g s` and `A s = X (f s) - X (g s)`. Both are continuous on
   `[c,d]`, since `ContDiffOn.continuousOn` gives continuity of `X` on `Ω`.
   Subtract the two derivatives to obtain `H' = A` on `(c,d)`. For any
   `c ≤ u ≤ v ≤ d`, continuity makes `A` interval integrable on `[u,v]` by
   `ContinuousOn.intervalIntegrable_of_Icc`. Finite-dimensional real normed spaces are
   complete, so `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` gives
   `H v - H u = ∫ s in u..v, A s`. This uses only derivatives on `(u,v)`; if `u = v`,
   both sides vanish. In particular no endpoint derivative is inferred or assumed.
4. Suppose `c ≤ u ≤ v ≤ d` and `K * (v-u) < 1`. The continuous nonnegative function
   `s ↦ ‖H s‖` attains a maximum `D ≥ 0` on the nonempty compact interval `[u,v]`,
   by `IsCompact.exists_isMaxOn`. Thus `‖A s‖ ≤ K * D` throughout that interval.
5. If `H u = 0`, the integral identity and
   `intervalIntegral.norm_integral_le_of_norm_le_const` give, for `s ∈ [u,v]`,
   `‖H s‖ ≤ K * D * (s-u) ≤ K * D * (v-u)`. If instead `H v = 0`, apply the
   identity on `[s,v]`: its left side is `-H s`, and the same norm bound gives
   `‖H s‖ ≤ K * D * (v-s) ≤ K * D * (v-u)`. Evaluating at a maximizing point yields
   `D ≤ K * (v-u) * D`. A positive `D` would contradict `K * (v-u) < 1`, so `D = 0`
   and `H` vanishes on `[u,v]`. This includes `K = 0` and `u = v`.
6. Choose a positive natural `N` with `(d-c) * (K+1) < N` and let `Δ = (d-c)/N`.
   Then `Δ > 0` and `K * Δ < 1`. The mesh `c + j*Δ`, for `j = 0,...,N`, joins `c`
   to `d` in `N` short intervals of length `Δ`. The initial time `t₀` is either `c`
   or `d`. Starting from `H t₀ = 0`, apply step 5 successively from left to right in
   the first case and from right to left in the second. Thus `H = 0` on `[c,d]`,
   and in particular `f t = g t`. This proves the result for every `t ∈ I`.
   The singleton case uses only step 1, and unbounded intervals require no uniform mesh:
   the compact interval and its constant are chosen for each comparison point.
-/
theorem continuousEndpointUniqueness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (X : E → E) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (I : Set ℝ) (hI : OrdConnected I) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (f g : ℝ → E) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hfΩ : MapsTo f I Ω) (hgΩ : MapsTo g I Ω)
    (hfode : ∀ t ∈ interior I, HasDerivAt f (X (f t)) t)
    (hgode : ∀ t ∈ interior I, HasDerivAt g (X (g t)) t)
    (hfg : f t₀ = g t₀) : EqOn f g I := by
  -- Derive the one-sided initial derivatives from the continuous ODE right-hand side,
  -- then use closed-interval uniqueness on the compact union of both path images.
  -- This replaces the integral/maximum/mesh steps of the docstring by Mathlib's
  -- derivative-extension and ODE-uniqueness theorems; the endpoint assumptions are unchanged.
  intro t ht
  have hseg : uIcc t₀ t ⊆ I := hI.uIcc_subset ht₀ ht
  let C := f '' uIcc t₀ t ∪ g '' uIcc t₀ t
  have hC : IsCompact C :=
    (isCompact_Icc.image_of_continuousOn (hf.mono hseg)).union
      (isCompact_Icc.image_of_continuousOn (hg.mono hseg))
  have hCΩ : C ⊆ Ω := by
    rintro z (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hfΩ (hseg hs)
    · exact hgΩ (hseg hs)
  have hloc : LocallyLipschitzOn C X := by
    intro z hz
    obtain ⟨L, U, hU, hL⟩ :=
      (hX.contDiffAt (hΩ.mem_nhds (hCΩ hz))).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hC
  rcases lt_trichotomy t₀ t with hlt | rfl | hlt
  · have hcc : Icc t₀ t ⊆ I := hI.out ht₀ ht
    have hoo : Ioo t₀ t ⊆ interior I :=
      interior_maximal (Ioo_subset_Icc_self.trans hcc) isOpen_Ioo
    have hright (p : ℝ → E) (hp : ContinuousOn p I) (hpΩ : MapsTo p I Ω)
        (hpode : ∀ s ∈ interior I, HasDerivAt p (X (p s)) s) :
        ∀ s ∈ Ico t₀ t, HasDerivWithinAt p (X (p s)) (Ici s) s := by
      intro s hs
      by_cases hs₀ : s = t₀
      · subst s
        have hcomp : ContinuousWithinAt (fun u ↦ X (p u)) (Ioo t₀ t) t₀ :=
          (hX.continuousOn.comp hp hpΩ t₀ ht₀).mono (Ioo_subset_Icc_self.trans hcc)
        have hlim : Filter.Tendsto (fun u ↦ X (p u))
            (nhdsWithin t₀ (Ioi t₀)) (nhds (X (p t₀))) := by
          simpa only [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hlt] using hcomp
        have heq : Filter.EventuallyEq (nhdsWithin t₀ (Ioi t₀)) (deriv p) (fun u ↦ X (p u)) := by
          filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
          exact (hpode u (hoo hu)).deriv
        exact hasDerivWithinAt_Ici_of_tendsto_deriv
          (fun u hu ↦ (hpode u (hoo hu)).differentiableAt.differentiableWithinAt)
          ((hp t₀ ht₀).mono (Ioo_subset_Icc_self.trans hcc))
          (Ioo_mem_nhdsGT hlt) (hlim.congr' heq.symm)
      · exact (hpode s (hoo ⟨lt_of_le_of_ne hs.1 (Ne.symm hs₀), hs.2⟩)).hasDerivWithinAt
    have heq : EqOn f g (Icc t₀ t) :=
      ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ X z) (s := fun _ ↦ C)
        (fun _ _ ↦ hL) (hf.mono hcc) (hright f hf hfΩ hfode)
        (fun s hs ↦ Or.inl ⟨s, Icc_subset_uIcc ⟨hs.1, hs.2.le⟩, rfl⟩)
        (hg.mono hcc) (hright g hg hgΩ hgode)
        (fun s hs ↦ Or.inr ⟨s, Icc_subset_uIcc ⟨hs.1, hs.2.le⟩, rfl⟩) hfg
    exact heq ⟨hlt.le, le_rfl⟩
  · exact hfg
  · have hcc : Icc t t₀ ⊆ I := hI.out ht ht₀
    have hoo : Ioo t t₀ ⊆ interior I :=
      interior_maximal (Ioo_subset_Icc_self.trans hcc) isOpen_Ioo
    have hleft (p : ℝ → E) (hp : ContinuousOn p I) (hpΩ : MapsTo p I Ω)
        (hpode : ∀ s ∈ interior I, HasDerivAt p (X (p s)) s) :
        ∀ s ∈ Ioc t t₀, HasDerivWithinAt p (X (p s)) (Iic s) s := by
      intro s hs
      by_cases hs₀ : s = t₀
      · subst s
        have hcomp : ContinuousWithinAt (fun u ↦ X (p u)) (Ioo t t₀) t₀ :=
          (hX.continuousOn.comp hp hpΩ t₀ ht₀).mono (Ioo_subset_Icc_self.trans hcc)
        have hlim : Filter.Tendsto (fun u ↦ X (p u))
            (nhdsWithin t₀ (Iio t₀)) (nhds (X (p t₀))) := by
          simpa only [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hlt] using hcomp
        have heq : Filter.EventuallyEq (nhdsWithin t₀ (Iio t₀)) (deriv p) (fun u ↦ X (p u)) := by
          filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
          exact (hpode u (hoo hu)).deriv
        exact hasDerivWithinAt_Iic_of_tendsto_deriv
          (fun u hu ↦ (hpode u (hoo hu)).differentiableAt.differentiableWithinAt)
          ((hp t₀ ht₀).mono (Ioo_subset_Icc_self.trans hcc))
          (Ioo_mem_nhdsLT hlt) (hlim.congr' heq.symm)
      · exact (hpode s (hoo ⟨hs.1, lt_of_le_of_ne hs.2 hs₀⟩)).hasDerivWithinAt
    have hinc : Icc t t₀ ⊆ uIcc t₀ t := by rw [uIcc_of_ge hlt.le]
    have heq : EqOn f g (Icc t t₀) :=
      ODE_solution_unique_of_mem_Icc_left (v := fun _ z ↦ X z) (s := fun _ ↦ C)
        (fun _ _ ↦ hL) (hf.mono hcc) (hleft f hf hfΩ hfode)
        (fun s hs ↦ Or.inl ⟨s, hinc ⟨hs.1.le, hs.2⟩, rfl⟩)
        (hg.mono hcc) (hleft g hg hgΩ hgode)
        (fun s hs ↦ Or.inr ⟨s, hinc ⟨hs.1.le, hs.2⟩, rfl⟩) hfg
    exact heq ⟨le_rfl, hlt.le⟩

end Hilbert16
