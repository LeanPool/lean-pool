/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import Mathlib.Data.EReal.Basic

import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
import LeanPool.SolaUnique.Paper.Appendix.A1
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities

/-!
# The consistent extended-real representative (`lem:finite#consistent`)

From the paper's proof: the first clause of `lem:finite`, taken over word
for word from `PLaplace.Paper.lem_finite` (statement on `closure Ω`). `ũ` is extended-real valued;
its truncation `T_k(ũ)` is the clip `max (-k) (min k ũ)` in `EReal`, read back in `ℝ`.
"`T_k u ∈ W^{1,p}(Ω)`" is the existence of a class whose value is `T_k u` a.e. in `Ω`, and
"`(T_k u)~ = T_k(ũ)` q.e. on `closure Ω`" says that `T_k(ũ)` is the quasi continuous representative
of every such class on `closure Ω` (`IsQuasiRepOn` with the carrier `closure Ω` of
`Problem.neumann`), for every real `k > 0`. The proof defines `ũ` as the limit along the integers
outside one polar set; the statement records only what it yields.
-/

public section

open Filter MeasureTheory

namespace PLaplace.Paper

open DMOP

private theorem finite_rep_congr {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ))
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {w : SobolevSpace Ω p} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f)
    (hfg : QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => f x = g x)) :
    IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w g := by
  let S := closure (Ω : Set (Fin n → ℝ))
  let B := {x | x ∈ S ∧ f x ≠ g x}
  have hB : capacity p B = 0 := hfg
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hBg (ε : ℝ) (hε : 0 < ε) :
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ B ⊆ U ∧ capacity p U < ENNReal.ofReal ε := by
    have hc : capacity p B < ENNReal.ofReal ε := by
      rw [hB]
      exact ENNReal.ofReal_pos.2 hε
    rw [(A1.{0} hp hpn).1.2.2 B] at hc
    obtain ⟨U, hU⟩ := iInf_lt_iff.mp hc
    obtain ⟨ho, hU⟩ := iInf_lt_iff.mp hU
    obtain ⟨hs, hc⟩ := iInf_lt_iff.mp hU
    exact ⟨U, ho, hs, hc⟩
  have hae : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g := by
    change ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), f x = g x
    rw [ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
    refine measure_mono_null (t := B) (fun x hx => ?_) ?_
    · push Not at hx
      exact ⟨subset_closure hx.1, hx.2⟩
    · exact le_antisymm ((Capacity.volume_le_wholeCap hp₁ B).trans_eq hB) zero_le
  refine ⟨?_, hae.symm.trans hf.2.1, ?_⟩
  · intro ε hε
    obtain ⟨U, ho, hs, hU⟩ := hBg (ε / 2) (by positivity)
    obtain ⟨V, hVo, hV, hfc⟩ := hf.1 (ε / 2) (by positivity)
    refine ⟨U ∪ V, ho.union hVo, ?_, ?_⟩
    · calc
        capacity p (U ∪ V) ≤ capacity p U + capacity p V := capacity_union_le hp₁ U V
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hU hV
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    · refine (hfc.mono (Set.sdiff_subset_sdiff_right Set.subset_union_right)).congr ?_
      intro x hx
      exact not_not.mp (fun h => hx.2 (Or.inl (hs ⟨hx.1, Ne.symm h⟩)))
  · intro ŵ F hŵ hF
    refine isPolar_mono ?_ (isPolar_union hp₁ hfg (hf.2.2 ŵ F hŵ hF))
    rintro x ⟨hx, hne⟩
    by_cases h : f x = g x
    · exact Or.inr ⟨hx, fun hxF => hne (h.symm.trans hxF)⟩
    · exact Or.inl ⟨hx, h⟩

private theorem finite_integer_limit {s : ℕ → ℝ}
    (hs : ∀ i j : ℕ, i ≤ j →
      trunc ((i : ℝ) + 1) (Nat.cast_add_one_pos i) (s j) = s i) :
    Tendsto (fun j => (s j : EReal)) atTop (nhds (limsup (fun j => (s j : EReal)) atTop)) := by
  have hsign (i : ℕ) :
      (0 ≤ s 0 → 0 ≤ s i) ∧ (s 0 ≤ 0 → s i ≤ 0) := by
    have h := hs 0 i (Nat.zero_le i)
    simp only [trunc, Nat.cast_zero, zero_add] at h
    constructor
    · intro h₀
      by_contra! hneg
      rw [min_eq_left (by linarith : s i ≤ 1)] at h
      have := max_lt (show (-1 : ℝ) < 0 by norm_num) hneg
      linarith
    · intro h₀
      by_contra! hpos
      have : 0 < min (s i) 1 := lt_min hpos (by norm_num)
      rw [← h] at h₀
      exact (this.trans_le (le_max_right _ _)).not_ge h₀
  by_cases h : ∃ i : ℕ, |s i| < (i : ℝ) + 1
  · obtain ⟨i, hi⟩ := h
    have he : (fun j => (s j : EReal)) =ᶠ[atTop] fun _ => (s i : EReal) := by
      filter_upwards [eventually_ge_atTop i] with j hj
      have hh := hs i j hj
      have hlt : |s j| < (i : ℝ) + 1 := (DP1_abs_trunc_lt_iff
        (Nat.cast_add_one_pos i) (Nat.cast_add_one_pos i) le_rfl (s j)).mp (hh ▸ hi)
      rw [DP1_trunc_eq_self (Nat.cast_add_one_pos i) hlt] at hh
      exact congrArg Real.toEReal hh
    have ht := tendsto_const_nhds.congr' he.symm
    rwa [ht.limsup_eq]
  · have hboundary (i : ℕ) : |s i| = (i : ℝ) + 1 := by
      have hh := abs_trunc_le_height _ (Nat.cast_add_one_pos i) (s i)
      rw [hs i i le_rfl] at hh
      exact le_antisymm hh (le_of_not_gt fun hi => h ⟨i, hi⟩)
    have hlevels : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    rcases le_total 0 (s 0) with h₀ | h₀
    · have he (j : ℕ) : s j = (j : ℝ) + 1 := by
        simpa only [abs_of_nonneg ((hsign j).1 h₀)] using hboundary j
      have ht := (EReal.tendsto_coe_atTop.comp hlevels).congr
        (fun j => congrArg Real.toEReal (he j).symm)
      rwa [ht.limsup_eq]
    · have he (j : ℕ) : s j = -((j : ℝ) + 1) := by
        have hj := hboundary j
        rw [abs_of_nonpos ((hsign j).2 h₀)] at hj
        linarith
      have ht := (EReal.tendsto_coe_atBot.comp (tendsto_neg_atBot_iff.mpr hlevels)).congr
        (fun j => congrArg Real.toEReal (he j).symm)
      rwa [ht.limsup_eq]

/-- `lem:finite#consistent`: an extended-real `ũ` with `(T_k u)~ = T_k(ũ)`
q.e. on `closure Ω` for every `k > 0`. -/
theorem lem_finite.consistent {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∀ (Ω : TopologicalSpace.Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      ∀ u : (Fin n → ℝ) → ℝ, Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))) →
      (∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) →
      ∃ ut : (Fin n → ℝ) → EReal,
        ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w
            (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  intro Ω hΩb hΩc hΩL u _ hT
  let hp₁ : 1 < p := one_lt_two.trans hp
  let S := closure (Ω : Set (Fin n → ℝ))
  let μ : Measure (Fin n → ℝ) := volume.restrict (Ω : Set (Fin n → ℝ))
  have hpos (j : ℕ) : 0 < (j : ℝ) + 1 := Nat.cast_add_one_pos j
  have hrep := (lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL
  choose v hv using fun j : ℕ => hT ((j : ℝ) + 1) (hpos j)
  choose f hf _ using fun j : ℕ => hrep.1 (v j)
  have hclip (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p)
      (hw : w.value =ᵐ[μ] fun x => trunc k hk (u x))
      (g : (Fin n → ℝ) → ℝ) (hg : IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w g)
      (j : ℕ) (hkj : k ≤ (j : ℝ) + 1) :
      QuasiEverywhereOn p S (fun x => g x = trunc k hk (f j x)) := by
    have ha : w.value =ᵐ[μ] fun x => trunc k hk ((v j).value x) := by
      filter_upwards [hw, hv j] with x hx hy
      rw [hy, hx, DP1_trunc_trunc hk (hpos j) hkj]
    exact ((lem_qc.identities p hp hpn).1 Ω hΩb hΩc hΩL
      (v j) (v j) (f j) (f j) (hf j) (hf j)).2.1 1 (trunc k hk)
        (T4_lipschitzWith_trunc k hk) |>.2 w ha g hg
  -- A single polar set covers every pair of integer heights.
  let B : Set (Fin n → ℝ) := ⋃ i : ℕ, ⋃ j : ℕ,
    {x | x ∈ S ∧ i ≤ j ∧ f i x ≠ trunc ((i : ℝ) + 1) (hpos i) (f j x)}
  have hB : IsPolar p B := by
    refine isPolar_iUnion hp₁ fun i => isPolar_iUnion hp₁ fun j => ?_
    by_cases hij : i ≤ j
    · have hq := hclip _ (hpos i) (v i) (hv i) (f i) (hf i) j
          (add_le_add_left (Nat.cast_le.mpr hij) 1)
      unfold QuasiEverywhereOn at hq
      refine isPolar_mono ?_ hq
      rintro x ⟨hx, -, hne⟩
      exact ⟨hx, hne⟩
    · exact isPolar_mono (fun _ hx => (hij hx.2.1).elim) (isPolar_empty hp₁)
  let ut (x : Fin n → ℝ) := limsup (fun j => (f j x : EReal)) atTop
  refine ⟨ut, fun k hk w hw => ?_⟩
  obtain ⟨g, hg, -⟩ := hrep.1 w
  -- Compare the representative at this real height with the tail of the integer sequence.
  obtain ⟨m, hm⟩ := exists_nat_ge k
  have hkm : k ≤ (m : ℝ) + 1 := by linarith
  have hq := hclip k hk w hw g hg m hkm
  refine finite_rep_congr hp hpn hg (isPolar_mono ?_ (isPolar_union hp₁ hB hq))
  rintro x ⟨hx, hne⟩
  by_cases hxB : x ∈ B
  · exact Or.inl hxB
  refine Or.inr ⟨hx, fun h => hne (h.trans ?_)⟩
  have hc (i j : ℕ) (hij : i ≤ j) :
      trunc ((i : ℝ) + 1) (hpos i) (f j x) = f i x := by
    by_contra hn
    exact hxB (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, hx, hij, Ne.symm hn⟩⟩)
  have hcont : Continuous fun y : EReal => max ((-k : ℝ) : EReal) (min (k : EReal) y) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hlim := (hcont.tendsto (ut x)).comp (finite_integer_limit hc)
  have he : (fun j : ℕ => max ((-k : ℝ) : EReal) (min (k : EReal) (f j x : EReal)))
      =ᶠ[atTop] fun _ => (trunc k hk (f m x) : EReal) := by
    filter_upwards [eventually_ge_atTop m] with j hj
    rw [DP1_clip_coe hk, ← hc m j hj, DP1_trunc_trunc hk (hpos m) hkm]
  have hEq := tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds he
  exact (congrArg EReal.toReal hEq).symm.trans (EReal.toReal_coe _)

end PLaplace.Paper

end
