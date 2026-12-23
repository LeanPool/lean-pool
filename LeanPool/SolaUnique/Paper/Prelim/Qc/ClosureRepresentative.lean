/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs

import LeanPool.SolaUnique.Paper.Appendix.A1
import LeanPool.SolaUnique.Paper.Appendix.ZeroExt
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Capacity.Outer.Null

/-!
# The representative on `closure Ω` and on open sets (`lem:qc#closure-representative`)

From the paper's proof: clause (q2) of `lem:qc`, taken over word for
word from `PLaplace.Paper.lem_qc`. On `closure Ω`: existence and uniqueness up to polar sets of
the representative (`IsQuasiRepOn` with the carrier `closure Ω` of `Problem.neumann`, which
contains the agreement with the representative of every extension `ŵ ∈ W^{1,p}(ℝⁿ)` of `w`), and
coincidence with a continuous representative on `closure Ω`. On an open set `Q`: every
`w ∈ W^{1,p}_loc(Q)` has a quasi continuous representative on `Q`, unique up to polar sets. The
standing assumptions on `Ω` are hypotheses of the clause on `closure Ω` only.
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PLaplace.Paper

private theorem restrict_quasiContinuous {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {S T : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hST : S ⊆ T)
    (hf : IsQuasiContinuousOn p T f) : IsQuasiContinuousOn p S f := by
  intro ε hε
  obtain ⟨O, hO, hcap, hcont⟩ := hf ε hε
  exact ⟨O, hO, hcap, hcont.mono (Set.sdiff_subset_sdiff_left hST)⟩

/-- Choose exceptional open sets with summable capacities, including one covering all patch
disagreements. Off their union the representatives glue by ordinary local continuity. -/
private theorem glue_quasiContinuous {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Q : Opens (Fin n → ℝ)) (U : ℕ → Opens (Fin n → ℝ))
    (hcover : (⋃ j, (U j : Set (Fin n → ℝ))) = Q)
    (w : (Fin n → ℝ) → ℝ) (g : ℕ → (Fin n → ℝ) → ℝ)
    (hg : ∀ j, IsQuasiContinuousOn p (U j : Set (Fin n → ℝ)) (g j))
    (hw : ∀ j, g j =ᵐ[volume.restrict (U j : Set (Fin n → ℝ))] w) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f ∧
      f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w := by
  classical
  let B (i j : ℕ) := {x | x ∈ (U i : Set (Fin n → ℝ)) ∩ U j ∧ g i x ≠ g j x}
  let E := ⋃ i, ⋃ j, B i j
  have hB (i j : ℕ) : IsPolar p (B i j) := by
    let V := U i ⊓ U j
    have hi : (V : Set (Fin n → ℝ)) ⊆ U i := Set.inter_subset_left
    have hj : (V : Set (Fin n → ℝ)) ⊆ U j := Set.inter_subset_right
    have hiw : g i =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] w :=
      ae_mono (Measure.restrict_mono hi le_rfl) (hw i)
    have hjw : g j =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] w :=
      ae_mono (Measure.restrict_mono hj le_rfl) (hw j)
    exact Capacity.qe_eq_of_ae_eq hp V
      (restrict_quasiContinuous hi (hg i)) (restrict_quasiContinuous hj (hg j)) (hiw.trans hjw.symm)
  have hE : IsPolar p E := isPolar_iUnion hp fun i => isPolar_iUnion hp (hB i)
  let f (x : Fin n → ℝ) : ℝ :=
    if h : ∃ j, x ∈ (U j : Set (Fin n → ℝ)) then g h.choose x else 0
  have hfg (j : ℕ) {x : Fin n → ℝ} (hx : x ∈ (U j : Set (Fin n → ℝ)))
      (hxE : x ∉ E) : f x = g j x := by
    dsimp only [f]
    split_ifs with h
    · by_contra heq
      exact hxE (Set.mem_iUnion.2 ⟨h.choose, Set.mem_iUnion.2 ⟨j, ⟨⟨h.choose_spec, hx⟩, heq⟩⟩⟩)
    · exact (h ⟨j, hx⟩).elim
  have hVol : volume E = 0 := le_antisymm ((Capacity.volume_le_wholeCap hp E).trans_eq hE) bot_le
  have hAe : ∀ᵐ x ∂volume, x ∉ E := ae_iff.2 (by simpa using hVol)
  refine ⟨f, ?_, ?_⟩
  · intro ε hε
    let δ (j : ℕ) := ε / 2 * (1 / 2 : ℝ) ^ (j + 1)
    have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
    choose O hOo hOc hOg using fun j => hg j (δ j) (hδ j)
    have hsmall : capacity p E < ENNReal.ofReal (ε / 4) := by
      rw [show capacity p E = 0 from hE]
      exact ENNReal.ofReal_pos.2 (by positivity)
    rw [Capacity.wholeCap_eq_iInf_open hp E] at hsmall
    simp only [iInf_lt_iff] at hsmall
    obtain ⟨N, hNo, hEN, hNc⟩ := hsmall
    let D := N ∪ ⋃ j, O j
    have hδsum : ∑' j, ENNReal.ofReal (δ j) = ENNReal.ofReal (ε / 2) := by
      have hδform (j : ℕ) :
          ENNReal.ofReal (δ j) = ENNReal.ofReal (ε / 2) * (2⁻¹ : ENNReal) ^ (j + 0 + 1) := by
        dsimp [δ]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      simp_rw [hδform]
      rw [ENNReal.tsum_mul_left, Capacity.PR3_tsum_geom 0, pow_zero, mul_one]
    refine ⟨D, hNo.union (isOpen_iUnion hOo), ?_, ?_⟩
    · calc
        capacity p D ≤ capacity p N + capacity p (⋃ j, O j) :=
          capacity_union_le hp _ _
        _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 2) := by
          refine add_le_add hNc.le ((Capacity.wholeCap_iUnion_le hp O).trans ?_)
          rw [← hδsum]
          exact tsum_le_tsum fun j => (hOc j).le
        _ < ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
    · apply continuousOn_of_locally_continuousOn
      intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover.symm ▸ hx.1)
      refine ⟨U j, (U j).isOpen, hj, ((hOg j).mono ?_).congr ?_⟩
      · exact fun y hy => ⟨hy.2, fun h => hy.1.2 (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))⟩
      · exact fun y hy => hfg j hy.2 (fun h => hy.1.2 (Or.inl (hEN h)))
  · rw [← hcover, EventuallyEq, ae_restrict_iUnion_iff]
    intro j
    have hAe' := ae_restrict_of_ae (s := (U j : Set (Fin n → ℝ))) hAe
    filter_upwards [hAe', hw j, ae_restrict_mem (U j).isOpen.measurableSet] with x hx hxe hxU
    exact (hfg j hxU hx).trans hxe

/-- Localize on a compact exhaustion, then patch the whole-space representatives. -/
private theorem exists_local_quasiContinuous {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (Q : Opens (Fin n → ℝ))
    {w : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : MemSobolevLoc Q p Fact.out w G) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f ∧
      f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w := by
  obtain ⟨K, hKc, hKQ, -, hKcov⟩ := W2_exists_exhaustion Q
  have hloc (j : ℕ) : ∃ U : Opens (Fin n → ℝ), K j ⊆ U ∧ (U : Set (Fin n → ℝ)) ⊆ Q ∧
      ∃ g : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (U : Set (Fin n → ℝ)) g ∧
        g =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] w := by
    obtain ⟨V, hVo, hKV, hVQ, hVc⟩ :=
      exists_open_between_and_isCompact_closure (hKc j) Q.isOpen (hKQ j)
    let V' : Opens (Fin n → ℝ) := ⟨V, hVo⟩
    obtain ⟨ζ, hζ, hζc, hζV, -, U, hUo, hKU, hUV, hζU⟩ :=
      Capacity.Q5_exists_cutoff hVo (hKc j) hKV
    have hjet : MemSobolev V' p Fact.out w G :=
      ⟨hw.1 V' hVc hVQ, hw.2.1 V' hVc hVQ,
        hasWeakGradient_restrict (subset_closure.trans hVQ) hw.2.2
          EventuallyEq.rfl (Eventually.of_forall fun _ _ => rfl)⟩
    obtain ⟨v, hv, -⟩ := exists_sobolev_of_memSobolev_fact hjet
    obtain ⟨L, hL⟩ := X8_exists_localize V' p hζ hζc hζV
    obtain ⟨g, hg, -⟩ := (A1.{0} hp hpn).2.1.1 (L v)
    refine ⟨⟨U, hUo⟩, hKU, hUV.trans (subset_closure.trans hVQ), g,
      restrict_quasiContinuous (Set.subset_univ U) hg.1, ?_⟩
    filter_upwards [ae_restrict_of_ae (s := U) (hg.2.trans (hL v)),
      ae_mono (Measure.restrict_mono hUV le_rfl) hv, ae_restrict_mem hUo.measurableSet]
      with x hx hvx hxU
    simpa only [hζU x hxU, one_mul, hvx] using hx
  choose U hKU hUQ g hg hgw using hloc
  exact glue_quasiContinuous (one_lt_two.trans hp) Q U
    (Set.Subset.antisymm (Set.iUnion_subset hUQ) (fun x hx => by
      obtain ⟨j, hj⟩ := hKcov x hx
      exact Set.mem_iUnion.2 ⟨j, hKU j hj⟩)) w g hg hgw

/-- `lem:qc#closure-representative`: clause (q2) of `lem:qc`, on
`closure Ω` and on an open set `Q`. -/
theorem lem_qc.closure_representative {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    -- (q2) on `closure Ω`
    (∀ (Ω : Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      (∀ w : SobolevSpace Ω p,
        ∃ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f ∧
          ∀ g : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w g →
            QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => f x = g x)) ∧
      (∀ (w : SobolevSpace Ω p) (g : (Fin n → ℝ) → ℝ),
        ContinuousOn g (closure (Ω : Set (Fin n → ℝ))) →
        g =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        ∀ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f →
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => f x = g x))) ∧
    -- (q2) on an open set `Q`
    (∀ (Q : Opens (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) w G →
      ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f ∧
        f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w ∧
        ∀ g : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) g →
          g =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => f x = g x)) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  have hp' : 1 < p := one_lt_two.trans hp
  have hA := A1.{0} (n := n) hp hpn
  constructor
  · intro Ω hb hc hL
    obtain ⟨E, _, _, hE⟩ := exists_reflection_extension Ω hb hL p
    constructor
    · intro w
      obtain ⟨f, hf, -⟩ := hA.2.1.1 (E w)
      have hae : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (E w).value :=
        ae_restrict_of_ae hf.2
      refine ⟨f, ⟨restrict_quasiContinuous (Set.subset_univ _) hf.1, hae.trans (hE w).1, ?_⟩, ?_⟩
      · intro v g hv hg
        have hzero : (E w - v).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (0 : (Fin n → ℝ) → ℝ) := by
          filter_upwards [ae_restrict_of_ae (Capacity.PR4_value_sub_ae (E w) v), (hE w).1, hv]
            with x hx hxE hxv
          simp [hx, hxE, hxv]
        have hqe := lem_zero_ext hp hpn Ω hb hc hL (E w - v) hzero _
          (Capacity.PR4_rep_sub hp' hf hg)
        refine isPolar_mono ?_ hqe
        intro x hx
        exact ⟨hx.1, fun h => hx.2 (sub_eq_zero.mp h)⟩
      · intro g hg
        refine isPolar_mono ?_ (hg.2.2 (E w) f (hE w).1 hf)
        intro x hx
        exact ⟨hx.1, fun h => hx.2 h.symm⟩
    · intro w g hg hgw f hf
      obtain ⟨N, F, hN, hFc, hFe, hFg⟩ := (hE w).2.2.2.2.2 g hg hgw.symm
      obtain ⟨z, hz, -⟩ := hA.2.1.1 (E w)
      have hFqc : IsQuasiContinuousOn p (N : Set (Fin n → ℝ)) F := fun ε hε =>
        ⟨∅, isOpen_empty, by rw [capacity_empty hp']; exact ENNReal.ofReal_pos.2 hε,
          hFc.mono Set.sdiff_subset⟩
      have hzN : z =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (E w).value :=
        ae_restrict_of_ae hz.2
      have hNz := hA.2.2.1 N z F
        (restrict_quasiContinuous (Set.subset_univ _) hz.1) hFqc (hzN.trans hFe.symm)
      exact isPolar_mono (fun x hx => by
        by_cases he : f x = z x
        · exact Or.inr ⟨hN hx.1, fun he' => hx.2 (he.trans (he'.trans (hFg hx.1)))⟩
        · exact Or.inl ⟨hx.1, he⟩)
        (isPolar_union hp' (hf.2.2 (E w) z (hE w).1 hz) hNz)
  · intro Q w G hw
    obtain ⟨f, hf, hfw⟩ := exists_local_quasiContinuous hp hpn Q hw
    exact ⟨f, hf, hfw, fun g hg hgw => hA.2.2.1 Q f g hf hg (hfw.trans hgw.symm)⟩

end PLaplace.Paper

end
