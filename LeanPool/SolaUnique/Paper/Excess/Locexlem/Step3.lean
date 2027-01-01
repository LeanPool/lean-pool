/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Locexlem.Step1

/-!
# locexlem#step3. The remaining points

For each K the two signs are tested on the same sequence of radii. The frequently
occurring sign is chosen only after K has been fixed.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PLaplace.Paper.locexlem

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Q : Opens (Fin n → ℝ)}

variable {d : Data p Q} {N A : Set Q} {μ : Measure Q} {f : Bool → Q → ℝ}

/-- Finite approximate limit at an interior point, in terms of relative volumes. -/
def HasFiniteApproxLimit (w : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ a : ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ => volume.real ({y | ε < |w y - a|} ∩ ball x r) /
      volume.real (ball x r)) (𝓝[>] 0) (𝓝 0)

private theorem vol (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = unitVol n * r ^ n := by
  unfold unitVol ball
  rw [volume_real_euclidBall _ hr, volume_real_euclidBall _ zero_lt_one, one_pow, one_mul, mul_comm]

private theorem half_vol (d : Data p Q) (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    d.c * r ^ n ≤ volume.real (ball x (r / 16)) / 2 := by
  refine (mul_le_mul_of_nonneg_right d.hc' (pow_nonneg hr.le n)).trans_eq ?_
  rw [vol _ (by positivity), div_pow]
  ring

private theorem thin_either (d : Data p Q) (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    Thin d.w d.c x true 1 r ∨ Thin d.w d.c x false 1 r := by
  let B := ball x (r / 16)
  have he : B \ tail d.w true 1 ∪ (B \ tail d.w false 1) = B := by
    refine Set.Subset.antisymm (Set.union_subset Set.sdiff_subset Set.sdiff_subset) ?_
    intro y hy
    by_cases h : d.w y < -1
    · exact .inl ⟨hy, by simpa [tail] using (show d.w y ≤ 1 by linarith)⟩
    · exact .inr ⟨hy, by simpa [tail] using h⟩
  have hh := measureReal_union_le (μ := volume) (B \ tail d.w true 1) (B \ tail d.w false 1)
  rw [he] at hh
  have hv : d.c * r ^ n ≤ volume.real B / 2 := half_vol d x hr
  change d.c * r ^ n ≤ volume.real (B \ tail d.w true 1) ∨
    d.c * r ^ n ≤ volume.real (B \ tail d.w false 1)
  by_contra! h
  linarith

private theorem approx_thin (d : Data p Q) (x : Fin n → ℝ)
    (hlim : HasFiniteApproxLimit d.w x) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, Thin d.w d.c x b l r := by
  obtain ⟨a, ha⟩ := hlim
  obtain ⟨l, hl⟩ := exists_nat_gt (|a| + 1)
  have hl' : (1 : ℝ) ≤ l := by linarith [abs_nonneg a]
  refine ⟨l, by exact_mod_cast hl', ?_⟩
  have hdiv : Tendsto (fun r : ℝ => r / 16) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).div_const 16).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_pos hr (by norm_num)
  have hsmall := ((ha 1 zero_lt_one).comp hdiv).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hr0 b
  let B := ball x (r / 16)
  let S := {y | 1 < |d.w y - a|} ∩ B
  have hs : volume S ≠ ∞ := measure_ne_top_of_subset Set.inter_subset_right
    (volume_euclidBall_ne_top _ _)
  have hp : 0 < volume.real B :=
    ENNReal.toReal_pos (volume_euclidBall_ne_zero x (div_pos hr0 (by norm_num)))
      (volume_euclidBall_ne_top _ _)
  have hh : volume.real S < 1 / 2 * volume.real B :=
    (div_lt_iff₀ hp).mp hr
  have hsub : B \ S ⊆ B \ tail d.w b l := by
    rintro y ⟨hy, h⟩
    refine ⟨hy, fun ht => h ⟨?_, hy⟩⟩
    cases b
    · change d.w y < -(l : ℝ) at ht
      exact lt_of_lt_of_le (by linarith [neg_le_abs a]) (neg_le_abs (d.w y - a))
    · change (l : ℝ) < d.w y at ht
      exact lt_of_lt_of_le (by linarith [le_abs_self a]) (le_abs_self (d.w y - a))
  refine (half_vol d x hr0).trans (le_trans ?_ (measureReal_mono hsub
    (measure_ne_top_of_subset Set.sdiff_subset (volume_euclidBall_ne_top _ _))))
  refine le_trans ?_ (le_measureReal_sdiff hs)
  change volume.real B / 2 ≤ volume.real B - volume.real S
  linarith

omit [Fact (1 ≤ p)] in
private theorem rough_load {r M K V : ℝ} (hp : 2 < p) (hr : 0 < r) (hK : 1 ≤ K)
    (hm : K * r ^ ((n : ℝ) - 1) ≤ M) (hv : 0 ≤ V) (hle : V ≤ unitVol n * r ^ n) :
    load n p r V M ≤ unitVol n ^ q p / K := by
  have hp0 : 0 < p := by linarith
  have hk : 0 < K := by linarith
  have hm0 : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hq : 0 < q p := one_div_pos.mpr (div_pos hp0 (by linarith))
  have hU : 0 ≤ unitVol n := measureReal_nonneg
  have he : ((n : ℝ) - p) / p + n * q p = n - (1 : ℝ) := by
    rw [q, one_div, inv_div]
    field_simp
    ring
  unfold load
  calc
    _ ≤ r ^ (((n : ℝ) - p) / p) * (unitVol n * r ^ n) ^ q p /
        (K * r ^ ((n : ℝ) - 1)) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow hU (by positivity), ← Real.rpow_natCast_mul hr.le,
        mul_left_comm, ← Real.rpow_add hr, he]
      field_simp


private def factor (d : Data p Q) := 2 * 32 ^ ((n : ℝ) - 1) * max d.C 0 * unitVol n ^ q p

private theorem frequent_bound {x : Q} (h : Typical d μ N f x) (hx : x ∈ N)
    (K : ℝ) (hK : 1 ≤ K) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝[>] 0))
    (hgood : ∀ i, 0 < r i ∧ ball x.val (r i) ⊆ Q ∧
      K * (r i) ^ ((n : ℝ) - 1) ≤ mass μ x (r i) ∧
      mass μ x (r i) ≤ (2 * 32 ^ ((n : ℝ) - 1)) * mass μ x (r i / 32))
    (b : Bool) (l : ℕ) (hl : 1 ≤ l)
    (hthin : ∃ᶠ i in atTop, Thin d.w d.c x b l (r i)) : f b x ≤ factor d / K := by
  let D : ℝ := 2 * 32 ^ ((n : ℝ) - 1)
  have he := h.sink b l hl (fun hc => hc.1 hx)
  have ht := ((he.comp hr).add_const (unitVol n ^ q p / K)).const_mul (D * max d.C 0)
  rw [zero_add, ← mul_div_assoc] at ht
  have hr32 : Tendsto (fun i => r i / 32) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i =>
      div_pos (hgood i).1 (by norm_num)⟩
    simpa using (hr.mono_right nhdsWithin_le_nhds).div_const 32
  refine le_of_tendsto_of_tendsto_of_frequently ((h.beta b).comp hr32) ht ?_
  refine hthin.mono fun i hi => ?_
  obtain ⟨hr0, hs, hlow, hd⟩ := hgood i
  apply (h.ratio_le b l hl _ hr0 hs hi D hd _ (le_max_left _ _)).trans
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (mul_nonneg (by unfold D; positivity)
      (le_max_right _ _))
  exact rough_load d.hp hr0 hK hlow measureReal_nonneg
    ((measureReal_mono Set.inter_subset_right (volume_euclidBall_ne_top _ _)).trans_eq (vol _ hr0))

private theorem zero_of_bounds {a C : ℝ} (ha : 0 ≤ a) (h : ∀ K : ℝ, 1 ≤ K → a ≤ C / K) :
    a = 0 := by
  refine le_antisymm ?_ ha
  have ht : Tendsto (fun K : ℝ => C / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact ge_of_tendsto ht ((eventually_ge_atTop (1 : ℝ)).mono h)

/-- `locexlem#step3`. On the polar set at least one
density vanishes. At a finite approximate limit both vanish. -/
theorem step3 (H : Setup d N μ A f) (x : Q) (hx : x ∈ N) (ha : x ∉ A) :
    min (f true x) (f false x) = 0 ∧
      (HasFiniteApproxLimit d.w x → f true x = 0 ∧ f false x = 0) := by
  have h := H.typical x ha
  obtain ⟨t, ht, hsub⟩ := exists_euclidBall_sub Q.isOpen x.property
  have hseq (K : ℝ) (hK : 1 ≤ K) :
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧ (∀ i, 0 < r i) ∧
        ∀ b l, 1 ≤ l → (∃ᶠ i in atTop, Thin d.w d.c x b l (r i)) → f b x ≤ factor d / K := by
    obtain ⟨r, hr, hgood⟩ := h.polar_radii hx K hK t ht
    exact ⟨r, hr, fun i => (hgood i).1.1, frequent_bound h hx K hK r hr fun i =>
      ⟨(hgood i).1.1, (euclidBall_mono _ (hgood i).1.2.le).trans hsub, (hgood i).2⟩⟩
  constructor
  · apply zero_of_bounds (C := factor d) (le_min (H.nn _ _) (H.nn _ _))
    intro K hK
    obtain ⟨r, -, hr, hb⟩ := hseq K hK
    have hor := frequently_or_distrib.mp
      (Eventually.frequently (f := atTop) (Eventually.of_forall fun i => thin_either d x (hr i)))
    rcases hor with hp | hm
    · exact (min_le_left _ _).trans (hb true 1 le_rfl hp)
    · exact (min_le_right _ _).trans (hb false 1 le_rfl hm)
  · intro hlim
    obtain ⟨l, hl, hboth⟩ := approx_thin d x hlim
    have hz (b : Bool) : f b x = 0 := by
      apply zero_of_bounds (C := factor d) (H.nn b x)
      intro K hK
      obtain ⟨r, hr, -, hb⟩ := hseq K hK
      exact hb b l hl ((hr.eventually hboth).mono fun _ hi => hi b).frequently
    exact ⟨hz true, hz false⟩

end PLaplace.Paper.locexlem

end

end
