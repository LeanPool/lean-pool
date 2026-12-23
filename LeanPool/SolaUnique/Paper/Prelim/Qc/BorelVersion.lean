/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue

import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-!
# A bounded Borel representative on the carrier (`lem:qc#borel-version`)

Clause (q2) of `lem:qc`: `w̃` is the
restriction to the carrier of the representative `(ℰw)~` of the extension, and, for
`|w| ≤ k` a.e., `w̃ = T_k(w̃)` quasi everywhere. The step records what this gives
for a fixed `w ∈ W^{1,p}(Ω) ∩ L^∞(Ω)`: with `k = ‖w‖_{L^∞(Ω)}`, there is a Borel function, bounded
everywhere by `k`, that is a quasi continuous representative of `w` on the carrier `𝓜`
(`IsQuasiRepOn`, which includes the agreement with the representative of every extension
`ŵ ∈ W^{1,p}(ℝⁿ)` of `w`), and that agrees q.e. on `𝓜` with every such representative.

* The carrier is `P.carrier Ω` for either problem (`Ω` in the Dirichlet problem, `closure Ω` in
  the Neumann problem), as in `IsQuasiRepOn`.
* Borel is `Measurable` for the Borel σ-algebra of `ℝⁿ`; the restriction to the carrier is the
  composition with `Subtype.val`, which is then measurable as well.
* `‖w‖_{L^∞(Ω)}` is `(eLpNorm w ⊤ (volume.restrict Ω)).toReal`, as in (q4) of `lem_qc`.
* Standing assumptions: `Ω` bounded, connected, with Lipschitz boundary,
  `2 < p < n`.
-/

public section

open Filter MeasureTheory TopologicalSpace

namespace PLaplace.Paper

/-- `lem:qc#borel-version`: every `w ∈ W^{1,p}(Ω) ∩ L^∞(Ω)` has a Borel
quasi continuous representative on the carrier, bounded everywhere by `‖w‖_{L^∞(Ω)}` and equal
q.e. on the carrier to every quasi continuous representative. -/
theorem lem_qc.borel_version {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∀ (P : Problem) (Ω : Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
        (w : SobolevSpace Ω p),
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∃ f : (Fin n → ℝ) → ℝ, Measurable f ∧
        (∀ x, |f x| ≤ (eLpNorm w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal) ∧
        IsQuasiRepOn p P Ω hΩb hΩL w f ∧
        ∀ g : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL w g →
          QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = g x) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  intro P Ω hb hc hL w hw
  have hp' : 1 < p := one_lt_two.trans hp
  have hn : 0 < n := Nat.cast_pos.mp (lt_trans (by linarith) hpn)
  have hcarrier : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact subset_closure
    · exact Set.Subset.rfl
  obtain ⟨E, _, _, hE⟩ := exists_reflection_extension Ω hb hL p
  obtain ⟨F, hFm, hF, -⟩ := Capacity.exists_preciseRep hn hp' (E w)
  obtain ⟨g, hg, -⟩ := ((lem_qc.closure_representative p hp hpn).1 Ω hb hc hL).1 w
  have hbound := ((lem_qc.identities p hp hpn).1 Ω hb hc hL w w g g hg hg).2.2.2.1 hw
  let k := (eLpNorm w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  let T (t : ℝ) := max (-k) (min t k)
  have hTc : Continuous T := continuous_const.max (continuous_id.min continuous_const)
  have hTid {t : ℝ} (ht : |t| ≤ k) : T t = t := by
    simp only [T, min_eq_left (abs_le.mp ht).2, max_eq_right (abs_le.mp ht).1]
  let f := T ∘ F
  have hfae : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
    have hFE : F =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (E w).value :=
      ae_restrict_of_ae hF.2
    have hFae := hFE.trans (hE w).1
    filter_upwards [hFae, ae_le_eLpNormEssSup (f := (⇑w.value))
      (μ := volume.restrict (Ω : Set (Fin n → ℝ)))] with x heq hle
    rw [← eLpNorm_exponent_top hw.aestronglyMeasurable] at hle
    have hle' := ENNReal.toReal_mono hw.eLpNorm_lt_top.ne hle
    rw [toReal_eNorm, Real.norm_eq_abs] at hle'
    exact (congrArg T heq).trans (hTid hle')
  have hfqc : IsQuasiContinuousOn p (P.carrier Ω) f := by
    intro ε hε
    obtain ⟨O, hO, hOc, hFo⟩ := hF.1 ε hε
    exact ⟨O, hO, hOc, hTc.comp_continuousOn (hFo.mono (fun _ hx => ⟨Set.mem_univ _, hx.2⟩))⟩
  have hfg : QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = g x) := by
    have hgF := hg.2.2 (E w) F (hE w).1 hF
    refine isPolar_mono ?_ (isPolar_union hp' hgF hbound)
    intro x hx
    by_cases h : g x = F x
    · refine Or.inr ⟨hcarrier hx.1, fun hle => hx.2 ?_⟩
      change T (F x) = g x
      rw [← h, hTid hle]
    · exact Or.inl ⟨hcarrier hx.1, h⟩
  have hFcompare (v : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p)
      (G : (Fin n → ℝ) → ℝ)
      (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value)
      (hG : IsQuasiContinuousRep p v G) :
      QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = G x) := by
    refine isPolar_mono ?_ (isPolar_union hp' hfg (hg.2.2 v G hv hG))
    intro x hx
    by_cases h : f x = g x
    · exact Or.inr ⟨hcarrier hx.1, fun h' => hx.2 (h.trans h')⟩
    · exact Or.inl ⟨hx.1, h⟩
  refine ⟨f, hTc.measurable.comp hFm, ?_, ⟨hfqc, hfae, hFcompare⟩, ?_⟩
  · intro x
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  · intro a ha
    refine isPolar_mono ?_ (isPolar_union hp' (hFcompare (E w) F (hE w).1 hF)
      (ha.2.2 (E w) F (hE w).1 hF))
    intro x hx
    by_cases h : f x = F x
    · exact Or.inr ⟨hx.1, fun h' => hx.2 (h.trans h'.symm)⟩
    · exact Or.inl ⟨hx.1, h⟩

end PLaplace.Paper

end
