/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NoSizeA
public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB
public import LeanPool.MandelbrotLocalConnectivity.RootMap

/-!
# The hypotheses on the tuning maps, in an order without a circle

`base_of`: from the literature on primitive COPIES (`PrimCopySep`), `SatTuning` and textbook
facts, in this order:
1. `letter`: `root [i]` is on the closed main cardioid iff `i` is satellite (`CardSat`; two prime
copies are disjoint);
2. `quarter`: `1/4` lies in no small copy (`SmallP`, `CardSat`, `SatTuning`, `OneCycle`);
3. `card_disj`: no small copy meets the main cardioid (`SmallP`, `CardSat`, `SatTuning`);
4. `not_attached`, `attached`: a copy is primitive iff its last letter is (`CardSat`, 2, 3);
5. `PrimCopySep.lit`: `PrimLit`, the hypotheses for words with a primitive last letter (4);
6. `SizeFacts`, `TuningFacts` (2, 3, 5 and `Quad.Charts`, `HybHol`, `Pseudo.Rays`), and `rot_ne`.

The class `TuningData.Quarter` is used nowhere.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.NoSize
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy

variable {T : TuningData} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} {𝒦 : List T.P → M → Set ℂ}

/-! ## 1. Letters -/

/-- main components of copies with different first letters are different -/
lemma head_eq {j k : T.P} {s t : List T.P} (h : T.main (j :: s) = T.main (k :: t)) : j = k := by
  by_contra hne
  have h1 := center_mem (j :: s)
  rw [h] at h1
  obtain ⟨_, ⟨x, -, rfl⟩, e⟩ := h1
  exact Set.disjoint_left.1 (T.disj j k hne) ⟨_, rfl⟩ ⟨T.comp t x, Subtype.val_injective e⟩

/-- `CardSat` for one letter; compare `PrimCopy.CardSat.letter`, which uses `TuningFacts` -/
lemma letter (hC : CardSat T) (i : T.P) : T.root [i] ∈ closure Card ↔ T.satellite i := by
  rw [hC [i] (List.cons_ne_nil _ _)]
  exact ⟨fun ⟨j, hj, e⟩ => head_eq e ▸ hj, fun h => ⟨i, h, rfl⟩⟩

/-! ## 2. The point `1/4` -/

/--
**`1/4` lies in no small copy** [Jas26a, proof of Lemma 5.1]; `PrimCopy.quarter_of` without
`TuningFacts`
-/
theorem quarter (S : SmallP T 𝒦) (hC : CardSat T) (St : ParamFacts.SatTuning T rot R)
    (hO1 : RootMap.OneCycle) (i : T.P) (x : M) : ((T.τ i x : M) : ℂ) ≠ 1 / 4 :=
  by
  have hfs :
    ∀ n, 0 < n → ∀ y, (f (1 / 4))^[n] y = y → ‖deriv (f (1 / 4))^[n] y‖ ≤ 1 → y = 1 / 2 :=
    fun n hn y hy hd =>
    by
    have h1 : (f (1 / 4))^[1] (1 / 2) = 1 / 2 := by simp [f]; norm_num
    obtain ⟨k, hk⟩ :=
      hO1 (1 / 4) (1 / 2) 1 1 1 RootMap.isCycle_quarter one_pos IsPrimitiveRoot.one y n hn
        hy hd
    rw [hk, Function.iterate_fixed (by simpa using h1) k]
  intro h
  have hq : 1 < T.period i := T.two_le_period i
  have hw : T.wordPeriod [i] = T.period i := by simp [TuningData.wordPeriod]
  have hc : ((T.comp [i] x : M) : ℂ) = 1 / 4 := h
  by_cases hx : (x : ℂ) = 1 / 4
  · -- `1/4` would be the root of `[i]`, so `i` is satellite and the root is `cardioid μ`, `μ ≠ 1`
    have hr : T.root [i] = 1 / 4 := by
      rw [← hc]
      unfold TuningData.root
      congr 2
      exact Subtype.ext hx.symm
    have hi := (letter hC i).1 (hr ▸ quarter_closure)
    have h1 := St.root_one i hi
    rw [hr, Chart.cardioid] at h1
    have h2 : (Chart.e (rot i) - 1) ^ 2 = 0 := by linear_combination 4 * h1
    exact (St.prim i hi).ne_one hq (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
  · have hoff : OffRootP T [i] x := .inr (.inl hx)
    refine
      quarter_not_small hq hfs
        (Or.inr ⟨𝒦 [i] x, S.compact _ _ hoff, S.zero_mem _ _ hoff, ?_, ?_⟩)
    · have := S.cyc _ _ hoff
      rwa [hc, hw] at this
    · have := S.meet _ _ hoff
      rwa [hc, hw] at this

/-! ## 3. The main cardioid -/

/--
**No small copy meets the main cardioid**, the field `TuningFacts.card_disj`. Off the root the
attracting fixed point would lie in two small Julia sets, but common points of these are repelling
(`meet`, [McM94, Theorem 7.3]). A root on the main
cardioid is that of a satellite (`CardSat`), and this lies on the boundary. -/
theorem card_disj (S : SmallP T 𝒦) (hC : CardSat T) (St : ParamFacts.SatTuning T rot R)
    (i : T.P) (x : M) : ((T.τ i x : M) : ℂ) ∉ Card :=
  by
  intro hmem
  have h2p := T.two_le_period i
  by_cases hx : (x : ℂ) = 1 / 4
  · obtain rfl : x = ⟨1 / 4, quarter_mem_M⟩ := Subtype.ext hx
    have h4 : T.root [i] ∈ Card := hmem
    have hi := (letter hC i).1 (subset_closure h4)
    rw [St.root_one i hi, card_eq] at h4
    obtain ⟨m, hm, he⟩ := h4
    have hm' := mem_ball_zero_iff.1 hm
    have hn : ‖Chart.e (rot i)‖ = 1 := (St.prim i hi).norm'_eq_one (by omega)
    rw [ParamFacts.cardioid_inj hm'.le hn.le he, hn] at hm'
    exact lt_irrefl _ hm'
  · obtain ⟨a, h1, h2⟩ := hmem
    have hoff : OffRootP T [i] x := .inr (.inl hx)
    have hw : T.wordPeriod [i] = T.period i := by simp [TuningData.wordPeriod]
    have hcy := S.cyc [i] x hoff
    have hme := S.meet [i] x hoff
    rw [show T.comp [i] x = T.τ i x from rfl, hw] at hcy hme
    have haK :=
      alpha_mem h1 h2 (p := T.period i) (by omega) (S.compact [i] x hoff)
        (S.zero_mem [i] x hoff) fun z hz => by rw [← hcy]; exact ⟨z, hz, rfl⟩
    have h3 := (hme 0 (by omega) 1 (by omega) zero_ne_one a ⟨⟨a, haK, rfl⟩, ⟨a, haK, h1⟩⟩).2
    have h4 :=
      HasDerivAt.iterate _ ((FinOrb.differentiable_f (T.τ i x : M)) a).hasDerivAt h1
        (T.period i)
    rw [h4.deriv, norm_pow] at h3
    exact absurd h3 (not_lt.2 (pow_le_one₀ (norm_nonneg _) h2.le))

/-! ## 4. Attached copies -/

/-- a copy whose root is on the closed main cardioid is a satellite prime copy -/
lemma one_letter (hC : CardSat T) (hd : ∀ i x, ((T.τ i x : M) : ℂ) ∉ Card) {s : List T.P}
    (hs : s ≠ []) (h : T.root s ∈ closure Card) : ∃ j, T.satellite j ∧ s = [j] :=
  by
  obtain ⟨j, hj, e⟩ := (hC s hs).1 h
  cases s with
  | nil => exact absurd rfl hs
  | cons k t =>
    obtain rfl := head_eq e
    refine ⟨k, hj, ?_⟩
    cases t with
    | nil => rfl
    | cons l t =>
      exfalso
      have h1 := center_mem (k :: l :: t)
      rw [e] at h1
      obtain ⟨_, ⟨x, hx, rfl⟩, e'⟩ := h1
      have h2 : x = T.comp (l :: t) ⟨0, zero_mem_M⟩ := T.inj k (Subtype.val_injective e')
      have hx : (x : ℂ) ∈ Card := hx
      rw [h2] at hx
      exact hd l _ hx

/--
**[Jas26a, Lemma 5.1], first paragraph of the proof**: a copy whose last letter is primitive is
primitive.
-/
theorem not_attached (hC : CardSat T) (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4)
    (hd : ∀ i x, ((T.τ i x : M) : ℂ) ∉ Card) (w : List T.P) {i : T.P}
    (hi : ¬T.satellite i) : ¬Attached T (w ++ [i]) := fun ⟨v, h1, h2⟩ =>
  by
  obtain ⟨s, hs, e, h3⟩ := root_touch hq h1 h2
  obtain ⟨j, hj, rfl⟩ := one_letter hC hd hs h3
  have := (List.append_inj' e rfl).2
  rw [List.singleton_inj] at this
  exact hi (this ▸ hj)

/-- a copy whose last letter is satellite is attached -/
theorem attached (hC : CardSat T) (hd : ∀ i x, ((T.τ i x : M) : ℂ) ∉ Card) (w : List T.P)
    {i : T.P} (hi : T.satellite i) : Attached T (w ++ [i]) :=
  by
  refine ⟨w, fun he => ?_, touch_of_letter ((letter hC i).2 hi)⟩
  have h1 := center_mem w
  rw [he] at h1
  obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := h1
  rw [comp_snoc] at hx
  have h2 := T.comp_injective w (Subtype.val_injective hx)
  exact hd i x (by rw [h2]; exact zero_mem_Card)

/-! ## 5. Words with a primitive last letter -/

/-! ## 6. All of them -/

end MLC.NoSize
