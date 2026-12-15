/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Smooth periodic gluing from compatible endpoint germs

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, the final sentence
of `thm:host` (line 280); `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14A_SmoothPeriodicGluing`.

This is the generic analytic ingredient in the closed-orbit extension: repeating one
closed solution segment must give a smooth function at every integer-period seam.
The endpoint-germ hypothesis below is supplied by autonomous ODE uniqueness in
`G14A_ClosedOrbitExtension`. Here the curve takes values in any real normed space,
and no ODE, nonconstancy or finite-dimensionality is assumed.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- A smooth curve with matching germs at the ends of a positive period has a smooth
periodic extension, explicitly defined using `toIcoMod`. Near every real time, including
each seam, this extension is one fixed time translate of the original curve whose
argument remains in its smoothness domain.

Source: §2.4, line 280 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2, item 5; DAG node `G14A_SmoothPeriodicGluing`.
This supplies the seam argument omitted in the source's closed-orbit conclusion.

The let-expression specifies one function `γ` for all four conclusions. The open set
`U` need not be an interval. Only smoothness on `U` and the stated endpoint germs are
required; `η` can behave arbitrarily outside `U`. The local conclusion retains both
domain membership and equality, so the parent can transfer the actual ODE derivative.

Proof:

1. Choose `ε > 0` from `hgerm`. Taking `s = 0` gives `η T = η 0`. Write
   `r(t) = toIcoMod hT 0 t`. Apply `toIcoMod_eq_iff`
   (`M_G14A_ToIcoModCharacterization`) to the reflexive equality `r(t) = r(t)`.
   It gives `0 ≤ r(t) < T` and an integer `k` with `t = r(t) + (k : ℝ) * T`.
   The integer scalar action on `ℝ` is ordinary multiplication by the integer cast.

2. The representation `t + T = r(t) + (k + 1) * T` and `r(t) ∈ [0, T)` show,
   by the reverse implication of the same characterization, that `r(t + T) = r(t)`.
   Thus `γ` is `T`-periodic. For `0 ≤ t < T`, the candidate residue `t` with integer
   zero gives `r(t) = t`. At `t = T`, the candidate zero with integer one gives
   `r(T) = 0`, and `η T = η 0` supplies agreement at the right endpoint. Hence
   `γ` equals `η` on the full closed interval `[0, T]`.

3. Fix `t` and its representation from step 1. If `r = r(t) > 0`, choose
   `δ = min r (T - r) / 2 > 0`. Whenever `|u - t| < δ`, put
   `s = u - (k : ℝ) * T = r + (u - t)`. The two bounds on `δ` imply `0 < s < T`.
   Thus `s ∈ U` by `hsegment`, and `u = s + k*T` identifies `r(u) = s` by the
   residue characterization. Therefore `γ u = η (u - k*T)` throughout this
   neighborhood, with the same integer `k` and with its translated argument in `U`.

4. Otherwise `r(t) = 0`, so `t = (k : ℝ) * T` is a seam. Choose
   `δ = min ε T / 2 > 0`. For `|u - t| < δ`, set `s = u - k*T = u - t`.
   Then `|s| < ε` and `|s| < T`. The germ hypothesis gives `s ∈ U`, `T + s ∈ U`
   and `η (T + s) = η s`. If `s ≥ 0`, then `s ∈ [0, T)` and the representation
   `u = s + k*T` gives `r(u) = s`. If `s < 0`, then `s + T ∈ (0, T)` and
   `u = (s + T) + (k - 1)*T` gives `r(u) = s + T`. In the latter case the germ
   equation gives `γ u = η (s + T) = η s`. Both cases yield the identical
   local formula `γ u = η (u - k*T)` with argument in `U`, including at `u = t`.
   The integer `k` can have either sign, so this also covers negative seams.

5. For any fixed real `c`, the translation `u ↦ u - c` is smooth: its first
   derivative is the constant identity and every higher derivative vanishes.
   Equivalently, apply the smooth identity, constant and subtraction rules and
   restrict to any open ball. Here `c = (k : ℝ) * T` is fixed for the chosen `t`;
   no regularity of the integer representative as a function of time is asserted.

6. Take the `k, δ` from step 3 or 4, and let `B` be the open ball of radius `δ`
   centered at `t`. The local conclusion gives `MapsTo (fun u ↦ u - k*T) B U`.
   Apply `ContDiffOn.comp` (`M_C11_ContDiffComposition`) to `hη_smooth`, the smooth
   translation on `B`, and this image-membership proof. The translated curve is
   smooth on `B`. Since `δ > 0`, this ball is a neighborhood of `t`, so
   `ContDiffOn.contDiffAt` (`M_G14A_ContDiffOnInterior`) makes it smooth at `t`.
   Equality on `B` gives `γ =ᶠ[𝓝 t] (fun u ↦ η (u - k*T))` in precisely the
   orientation needed by `ContDiffAt.congr_of_eventuallyEq`
   (`M_G14A_ContDiffGermCongruence`), and therefore `γ` is smooth at `t`.

7. Step 6 applies to every real `t`. The reverse direction of
   `contDiff_iff_contDiffAt` (`M_G14A_ContDiffPointwise`) gives global `C∞`
   smoothness. Combine this with the periodicity and closed-interval agreement
   from step 2 and the local integer/radius witnesses from steps 3 and 4.

The strict positivity of `T` excludes a degenerate period. Constant curves and
arbitrary real normed codomains are permitted; completeness is unnecessary. Matching
endpoint values alone would not suffice: `η(t) = t*(1-t)` on a neighborhood of `[0,1]`
has equal endpoint values but unequal endpoint derivatives and fails `hgerm`.
Choosing `δ` below both `ε` and `T` handles even `ε > T`. The order `∞` denotes
smoothness, not analyticity, and the discontinuous residue function is never
differentiated at a seam.
-/
theorem smoothPeriodicGluing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 < T) (U : Set ℝ) (_hU_open : IsOpen U)
    (hsegment : Set.Icc 0 T ⊆ U) (η : ℝ → E) (hη_smooth : ContDiffOn ℝ ∞ η U)
    (hgerm : ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s| < ε →
      s ∈ U ∧ T + s ∈ U ∧ η (T + s) = η s) :
    let γ : ℝ → E := fun t ↦ η (toIcoMod hT 0 t)
    ContDiff ℝ ∞ γ ∧
      Function.Periodic γ T ∧
      Set.EqOn γ η (Set.Icc 0 T) ∧
      (∀ t : ℝ, ∃ k : ℤ, ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u - t| < δ →
        u - (k : ℝ) * T ∈ U ∧ γ u = η (u - (k : ℝ) * T)) := by
  let γ : ℝ → E := fun t ↦ η (toIcoMod hT 0 t)
  change ContDiff ℝ ∞ γ ∧ Function.Periodic γ T ∧
    Set.EqOn γ η (Set.Icc 0 T) ∧ _
  obtain ⟨ε, hε, hgerm⟩ := hgerm
  have hmod (b c : ℝ) : toIcoMod hT 0 b = c ↔
      0 ≤ c ∧ c < T ∧ ∃ k : ℤ, b = c + (k : ℝ) * T := by
    simpa only [Set.mem_Ico, zero_add, zsmul_eq_mul, and_assoc] using
      (toIcoMod_eq_iff (hp := hT) (a := 0) (b := b) (c := c))
  have hlocal : ∀ t : ℝ, ∃ k : ℤ, ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u - t| < δ →
      u - (k : ℝ) * T ∈ U ∧ γ u = η (u - (k : ℝ) * T) := by
    intro t
    obtain ⟨hr0, hrT, k, hk⟩ := (hmod t (toIcoMod hT 0 t)).mp rfl
    by_cases hr : toIcoMod hT 0 t = 0
    · have htk : t = (k : ℝ) * T := by simpa only [hr, zero_add] using hk
      refine ⟨k, min ε T / 2, half_pos (lt_min hε hT), ?_⟩
      intro u hu
      have hδ : 0 < min ε T := lt_min hε hT
      have hsε : |u - (k : ℝ) * T| < ε := by
        rw [← htk]
        have := min_le_left ε T
        linarith
      have hsT : |u - (k : ℝ) * T| < T := by
        rw [← htk]
        have := min_le_right ε T
        linarith
      obtain ⟨hsU, _, hη⟩ := hgerm (u - (k : ℝ) * T) hsε
      refine ⟨hsU, ?_⟩
      obtain ⟨hslo, hshi⟩ := abs_lt.mp hsT
      change η (toIcoMod hT 0 u) = _
      by_cases hs : 0 ≤ u - (k : ℝ) * T
      · rw [(hmod u (u - (k : ℝ) * T)).mpr ⟨hs, hshi, k, by ring⟩]
      · have hres : toIcoMod hT 0 u = T + (u - (k : ℝ) * T) := by
          apply (hmod _ _).mpr
          refine ⟨by linarith, by linarith, k - 1, ?_⟩
          push_cast
          ring
        rw [hres]
        exact hη
    · have hrpos : 0 < toIcoMod hT 0 t := lt_of_le_of_ne hr0 (Ne.symm hr)
      have hδ : 0 < min (toIcoMod hT 0 t) (T - toIcoMod hT 0 t) :=
        lt_min hrpos (sub_pos.mpr hrT)
      refine ⟨k, min (toIcoMod hT 0 t) (T - toIcoMod hT 0 t) / 2,
        half_pos hδ, ?_⟩
      intro u hu
      obtain ⟨hulo, huhi⟩ := abs_lt.mp hu
      have hlo := min_le_left (toIcoMod hT 0 t) (T - toIcoMod hT 0 t)
      have hhi := min_le_right (toIcoMod hT 0 t) (T - toIcoMod hT 0 t)
      have hs0 : 0 ≤ u - (k : ℝ) * T := by linarith
      have hsT : u - (k : ℝ) * T < T := by linarith
      refine ⟨hsegment ⟨hs0, hsT.le⟩, ?_⟩
      change η (toIcoMod hT 0 u) = _
      rw [(hmod u (u - (k : ℝ) * T)).mpr ⟨hs0, hsT, k, by ring⟩]
  refine ⟨?_, ?_, ?_, hlocal⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    obtain ⟨k, δ, hδ, hloc⟩ := hlocal t
    have htrans : ContDiff ℝ ∞ (fun u : ℝ ↦ u - (k : ℝ) * T) :=
      contDiff_id.sub contDiff_const
    have hball (u : ℝ) (hu : u ∈ Metric.ball t δ) : |u - t| < δ := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hu
    have hcomp := hη_smooth.comp htrans.contDiffOn
      (show Set.MapsTo (fun u : ℝ ↦ u - (k : ℝ) * T) (Metric.ball t δ) U from
        fun u hu ↦ (hloc u (hball u hu)).1)
    apply (hcomp.contDiffAt (Metric.ball_mem_nhds t hδ)).congr_of_eventuallyEq
    exact Filter.mem_of_superset (Metric.ball_mem_nhds t hδ)
      (fun u hu ↦ (hloc u (hball u hu)).2)
  · intro t
    obtain ⟨hr0, hrT, k, hk⟩ := (hmod t (toIcoMod hT 0 t)).mp rfl
    change η (toIcoMod hT 0 (t + T)) = η (toIcoMod hT 0 t)
    congr 1
    apply (hmod _ _).mpr
    refine ⟨hr0, hrT, k + 1, ?_⟩
    push_cast
    linarith
  · intro t ht
    change η (toIcoMod hT 0 t) = η t
    rcases lt_or_eq_of_le ht.2 with htT | htT
    · rw [(hmod t t).mpr ⟨ht.1, htT, 0, by simp⟩]
    · subst t
      have hzero : toIcoMod hT 0 T = 0 :=
        (hmod T 0).mpr ⟨le_rfl, hT, 1, by simp⟩
      rw [hzero]
      simpa only [add_zero] using (hgerm 0 (by simpa using hε)).2.2.symm

end Hilbert16
