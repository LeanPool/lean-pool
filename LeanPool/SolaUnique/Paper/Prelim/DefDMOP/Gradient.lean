/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Paper.Prelim.Chain
import Mathlib.MeasureTheory.Function.Floor

/-! # Def DMOP: Gradient -/

public section

open MeasureTheory Filter

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

local notation "μ[" U "]" => volume.restrict (U : Set (Fin n → ℝ))

private theorem truncation_compatibility {k m : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hkm : k ≤ m) (t : ℝ) :
    trunc k hk (trunc m hm t) = trunc k hk t ∧ (|trunc m hm t| < k ↔ |t| < k) := by
  constructor
  · simp only [trunc, max_def, min_def]
    split_ifs <;> linarith
  · simp only [trunc, max_def, min_def, abs_lt]
    split_ifs <;> constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

private theorem local_sobolev_one (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (w : SobolevSpace Ω p) :
    MemSobolevLoc Ω 1 le_rfl (⇑w.value) (fun x => WithLp.ofLp (w.grad x)) := by
  have hw := memSobolevLoc_of_sobolevSpace Fact.out w
  have hp : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal Fact.out
  have hfinite (V : TopologicalSpace.Opens (Fin n → ℝ))
      (hV : closure (V : Set (Fin n → ℝ)) ⊆ Ω) :
      IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2
      ((measure_mono (subset_closure.trans hV)).trans_lt hΩb.measure_lt_top).ne
  refine ⟨fun V hV hVΩ => ?_, fun V hV hVΩ => ?_, hw.2.2⟩
  · let := hfinite V hVΩ
    exact (hw.1 V hV hVΩ).mono_exponent hp
  · let := hfinite V hVΩ
    exact (hw.2.1 V hV hVΩ).mono_exponent hp

private theorem gradient_of_lower_truncation
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hp : 2 < p) (hpn : p < n)
    {v : (Fin n → ℝ) → ℝ} {k m : ℝ} (hk : 0 < k) (hm : 0 < m) (hkm : k ≤ m)
    {w z : SobolevSpace Ω p}
    (hw : w.value =ᵐ[μ[Ω]] fun x => trunc k hk (v x))
    (hz : z.value =ᵐ[μ[Ω]] fun x => trunc m hm (v x)) :
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[μ[Ω]]
      {x | |v x| < k}.indicator (fun x => WithLp.ofLp (z.grad x)) := by
  have hchain := ((lem_chain Ω p hp hpn).2.1 _ _ (local_sobolev_one hΩb z)).2 k hk
  have hvalue : w.value =ᵐ[μ[Ω]] fun x => trunc k hk (z.value x) := by
    filter_upwards [hw, hz] with x hxw hxz
    rw [hxw, hxz, (truncation_compatibility hk hm hkm (v x)).1]
  have hwloc := local_sobolev_one hΩb w
  have hwjet : MemSobolevLoc Ω 1 le_rfl (fun x => trunc k hk (z.value x))
      (fun x => WithLp.ofLp (w.grad x)) :=
    ⟨fun V hV hVΩ => (hwloc.1 V hV hVΩ).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hvalue),
      hwloc.2.1, hasWeakGradient_congr_ae hwloc.2.2 hvalue EventuallyEq.rfl⟩
  filter_upwards [weakGradient_ae_eq_of_memLpLoc hwjet hchain, hz] with x hx hxz
  rw [hx, hxz, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, (truncation_compatibility hk hm hkm (v x)).2]

/-- `def:DMOP#gradient`. A single measurable field gives the weak
gradient of every positive truncation, including the zero gradient on the levels `v = ±k`. -/
theorem def_DMOP.gradient
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (v : (Fin n → ℝ) → ℝ) (hv : AEMeasurable v μ[Ω])
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[μ[Ω]] fun x => trunc k hk (v x)) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ), AEMeasurable G μ[Ω] ∧
      ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        (w.value =ᵐ[μ[Ω]] fun x => trunc k hk (v x)) →
        (fun x => WithLp.ofLp (w.grad x)) =ᵐ[μ[Ω]] {x | |v x| < k}.indicator G := by
  classical
  let height (j : ℕ) : ℝ := (j : ℝ) + 1
  have hheight (j : ℕ) : 0 < height j := Nat.cast_add_one_pos j
  choose W _ hW using fun j => hT (height j) (hheight j)
  let g (j : ℕ) (x : Fin n → ℝ) : Fin n → ℝ := WithLp.ofLp ((W j).grad x)
  let index (x : Fin n → ℝ) : ℕ := ⌊|hv.mk v x|⌋₊
  let G (x : Fin n → ℝ) : Fin n → ℝ := g (index x) x
  have hg (j : ℕ) : Measurable (g j) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable.comp
      (Lp.stronglyMeasurable (W j).grad).measurable
  have hindex : Measurable index :=
    (continuous_abs.measurable.comp hv.measurable_mk).nat_floor
  have hgProd : Measurable (fun q : (Fin n → ℝ) × ℕ => g q.2 q.1) :=
    measurable_from_prod_countable_left hg
  have hG : Measurable G := hgProd.comp (measurable_id.prodMk hindex)
  refine ⟨G, hG.aemeasurable, ?_⟩
  intro k hk w hw
  obtain ⟨N, hN⟩ := exists_nat_ge k
  have hkN : k ≤ height N := hN.trans (le_add_of_nonneg_right zero_le_one)
  have hcompare (j : ℕ) : ∀ᵐ x ∂μ[Ω],
      |v x| < k → |v x| < height j → WithLp.ofLp (w.grad x) = g j x := by
    rcases le_total k (height j) with hj | hj
    · filter_upwards [gradient_of_lower_truncation hΩb hp hpn hk (hheight j) hj hw (hW j)]
        with x hx hxk _
      exact hx.trans (Set.indicator_of_mem (show x ∈ {y | |v y| < k} from hxk) _)
    · filter_upwards [gradient_of_lower_truncation hΩb hp hpn (hheight j) hk hj (hW j) hw]
        with x hx _ hxj
      exact (hx.trans (Set.indicator_of_mem (show x ∈ {y | |v y| < height j} from hxj) _)).symm
  filter_upwards [ae_all_iff.2 hcompare,
    gradient_of_lower_truncation hΩb hp hpn hk (hheight N) hkN hw (hW N), hv.ae_eq_mk]
    with x hx hzero hmk
  by_cases hxk : x ∈ {y | |v y| < k}
  · rw [Set.indicator_of_mem hxk]
    apply hx (index x) hxk
    change |v x| < (⌊|hv.mk v x|⌋₊ : ℕ) + (1 : ℝ)
    rw [hmk]
    exact Nat.lt_floor_add_one _
  · rw [Set.indicator_of_notMem hxk, hzero, Set.indicator_of_notMem hxk]

end PLaplace.Paper
