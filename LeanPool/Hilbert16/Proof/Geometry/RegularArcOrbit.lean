/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.ReciprocalClock
public import LeanPool.Hilbert16.Proof.Analysis.MonotoneClockInverse

/-!
# A regular oriented arc as a complete heteroclinic trajectory

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213,
where the regular oriented boundary edges are asserted to be connections whose
geometric images remain fixed. DAG node: `G03_RegularArcOrbit`.

The plane is the ordinary real product used by the host geometry. The arc and its
scalar speed are regular on open neighborhoods of the closed parameter interval.
The conclusion constructs a trajectory at every real time and gives its exact image;
the field need not be regular away from the arc. All derivatives are actual Mathlib
derivatives, and no complete trajectory is included among the hypotheses.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- A positive tangent speed vanishing at both endpoints produces a complete oriented
heteroclinic trajectory on a regular embedded arc.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213;
DAG node `G03_RegularArcOrbit`. This is the separation-of-variables justification
of the source's assertion that each oriented regular boundary edge is a connection.

Proof, following the six steps of the DAG:

1. Apply `G03_ReciprocalClock` to `a` on its open neighborhood `Ua`. It constructs
   `T(r) = ∫ u in (1/2)..r, (a(u))⁻¹` on `J = (0,1)`. To obtain infinite endpoint
   times, bound `|a'|` on `[0,1]` by some `M > 0`. The mean value theorem and the
   two zero endpoint values give `0 < a(r) ≤ M*r` and `a(r) ≤ M*(1-r)` on J.
   The reciprocal is continuous and integrable on every closed segment inside J.
   The fundamental theorem of calculus gives `T'(r) = 1/a(r) > 0`, so T is
   continuous and strictly increasing. For `0 < r < 1/2`, oriented integral
   reversal and comparison give `-T(r) ≥ log((1/2)/r)/M`. For `1/2 < r < 1`,
   comparison gives `T(r) ≥ log((1/2)/(1-r))/M`. Thus T tends to negative and
   positive infinity at the corresponding endpoints. The intermediate value
   theorem on compact subintervals of J proves that T maps J onto all of ℝ.

2. Set `d(r) = (a(r))⁻¹`, which is continuous and positive on J.
   `G03_MonotoneClockInverse` gives a strictly increasing C¹ inverse θ with range J,
   `T(θ(t)) = t`, `θ(T(r)) = r` on J, and `θ'(t) = (d(θ(t)))⁻¹ = a(θ(t))`.
   Its continuity follows by bracketing θ(t) between two nearby interior arc
   parameters; its derivative follows from the nonzero derivative of T and the
   inverse identities. This derivative is continuous, giving the stated C¹
   regularity. Order and the full range J give θ → 0 at negative infinity and
   θ → 1 at positive infinity. The inverse construction uses no given trajectory.

3. Define `γ = c ∘ θ`. At `r = θ(t)` the open-neighborhood C² hypothesis supplies
   the ordinary derivative `deriv c r` and the Fréchet derivative sending v to
   `v • deriv c r`. Use `M_C11_CurveChainRule` with the derivative of θ from step 2.
   It gives `γ'(t) = a(r) • deriv c r = V(c(r))`, where the last equality is the
   supplied tangent identity on `[0,1]`. This holds for every real time t. In
   particular this is an actual global solution, without assuming global existence
   for other solutions of V or any regularity of V outside the arc.

4. The range of θ gives `range γ ⊆ c '' J`. For `r ∈ J`, the inverse identity
   gives `γ(T(r)) = c(r)`, proving the reverse inclusion. If `γ(t₁) = γ(t₂)`,
   both θ-values belong to `[0,1]`, so injectivity of c gives `θ(t₁) = θ(t₂)`.
   Strict increase of θ gives `t₁ = t₂`. Hence γ is injective and nonconstant:
   for example its values at 0 and 1 are distinct. Its orientation is that of
   increasing arc parameter because θ is strictly increasing.

5. Continuity of c at both endpoints, supplied by its C² neighborhood, composes
   with the two limits of θ to give `γ → c(0)` at negative infinity and `γ → c(1)`
   at positive infinity. If a finite-time value of γ were either endpoint image,
   injectivity of c on the CLOSED interval would force θ(t) to equal that endpoint.
   This contradicts its range J. Thus neither endpoint is reached at finite time.

6. Evaluate the tangent identity at 0 and 1. The zero speed there gives
   `V(c(0)) = V(c(1)) = 0`. Injectivity of c on `[0,1]` also gives `c(0) ≠ c(1)`.
   Combine these facts with the same θ and γ from steps 2–5 to obtain every clause.

Both neighborhood regularity hypotheses and the nonzero arc derivative are retained.
No nonzero endpoint derivative of a is required: higher-order endpoint zeros are
allowed. `StrictMono θ` and `range θ = Ioo 0 1` express the increasing bijection
as a total real function. Every trajectory clause refers to this same `c ∘ θ`.
-/
theorem regularArcOrbit (c : ℝ → ℝ × ℝ) (a : ℝ → ℝ) (V : (ℝ × ℝ) → ℝ × ℝ)
    (Uc Ua : Set ℝ) (hUc : IsOpen Uc) (hUa : IsOpen Ua)
    (hc_domain : Icc (0 : ℝ) 1 ⊆ Uc) (ha_domain : Icc (0 : ℝ) 1 ⊆ Ua)
    (hc : ContDiffOn ℝ 2 c Uc) (ha : ContDiffOn ℝ 1 a Ua)
    (hc_injective : InjOn c (Icc 0 1))
    (_hc_regular : ∀ r ∈ Icc (0 : ℝ) 1, deriv c r ≠ 0)
    (ha_zero : a 0 = 0) (ha_one : a 1 = 0)
    (ha_positive : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < a r)
    (hV : ∀ r ∈ Icc (0 : ℝ) 1, V (c r) = a r • deriv c r) :
    c 0 ≠ c 1 ∧ V (c 0) = 0 ∧ V (c 1) = 0 ∧
      ∃ θ : ℝ → ℝ,
        ContDiff ℝ 1 θ ∧ StrictMono θ ∧ range θ = Ioo 0 1 ∧
        (∀ t, HasDerivAt θ (a (θ t)) t) ∧
        Function.Injective (c ∘ θ) ∧
        (∃ t₁ t₂ : ℝ, (c ∘ θ) t₁ ≠ (c ∘ θ) t₂) ∧
        range (c ∘ θ) = c '' Ioo 0 1 ∧
        (∀ t, HasDerivAt (c ∘ θ) (V ((c ∘ θ) t)) t) ∧
        Tendsto (c ∘ θ) atBot (𝓝 (c 0)) ∧
        Tendsto (c ∘ θ) atTop (𝓝 (c 1)) ∧
        (∀ t, (c ∘ θ) t ≠ c 0 ∧ (c ∘ θ) t ≠ c 1) := by
  obtain ⟨_, hT_mono, _, hT_deriv, hT_surj, _, _⟩ :=
    reciprocalClock a Ua hUa ha_domain ha ha_zero ha_one ha_positive
  have ha_cont : ContinuousOn a (Ioo (0 : ℝ) 1) :=
    ha.continuousOn.mono (Ioo_subset_Icc_self.trans ha_domain)
  obtain ⟨θ, hθ_smooth, hθ_mono, hθ_range, _, _, hθ_deriv, hθ_bot, hθ_top⟩ :=
    monotoneClockInverse _ (fun r ↦ (a r)⁻¹) hT_mono hT_surj
      (ha_cont.inv₀ (fun r hr ↦ ne_of_gt (ha_positive r hr)))
      (fun r hr ↦ inv_pos.mpr (ha_positive r hr)) hT_deriv
  have hθ_mem (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 := by
    rw [← hθ_range]
    exact mem_range_self t
  have hθ_closed (t : ℝ) : θ t ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (hθ_mem t)
  have hθ_ode (t : ℝ) : HasDerivAt θ (a (θ t)) t := by
    simpa only [inv_inv] using hθ_deriv t
  have hγ_inj : Function.Injective (c ∘ θ) := by
    intro t₁ t₂ h
    exact hθ_mono.injective (hc_injective (hθ_closed t₁) (hθ_closed t₂) h)
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun h ↦ zero_ne_one (hc_injective hzero hone h), ?_, ?_,
    θ, hθ_smooth, hθ_mono, hθ_range, hθ_ode, hγ_inj,
    ⟨0, 1, fun h ↦ zero_ne_one (hγ_inj h)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hV 0 hzero, ha_zero, zero_smul]
  · rw [hV 1 hone, ha_one, zero_smul]
  · rw [range_comp, hθ_range]
  · intro t
    have hcd : HasDerivAt c (deriv c (θ t)) (θ t) :=
      ((hc.differentiableOn (by norm_num)).differentiableAt
        (hUc.mem_nhds (hc_domain (hθ_closed t)))).hasDerivAt
    simpa only [Function.comp_apply, hV (θ t) (hθ_closed t),
      ContinuousLinearMap.toSpanSingleton_apply] using
      hcd.hasFDerivAt.comp_hasDerivAt t (hθ_ode t)
  · exact (hc.continuousOn.continuousAt (hUc.mem_nhds (hc_domain hzero))).tendsto.comp
      hθ_bot
  · exact (hc.continuousOn.continuousAt (hUc.mem_nhds (hc_domain hone))).tendsto.comp
      hθ_top
  · intro t
    constructor
    · intro h
      exact (ne_of_gt (hθ_mem t).1) (hc_injective (hθ_closed t) hzero h)
    · intro h
      exact (ne_of_lt (hθ_mem t).2) (hc_injective (hθ_closed t) hone h)

end Hilbert16
