/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.OpenMapping
public import LeanPool.MandelbrotLocalConnectivity.Linearize
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Inequality (1.1) of [Jas26b] and the exponent of the first step

Lemma 3.5 and Propositions 3.7 and 3.8 of [Jas26b].

`MLC/Linearize.lean` proves Proposition 3.7 from `CycleData`, which contains Lemma 3.5(a) as a
field, and from the
hypothesis `CcwOrder`. Here both are removed.

1. `Per.below`, `Per.not_below`: two disjoint curves with the same period are ordered by height.
2. `exists_ccw`: disjoint arcs permuted by `v ↦ λ v` always have a counterclockwise numbering, in
which `λ` acts as a shift.
3. `exists_per`: a landing ray in the logarithm of the linearizing coordinate.
4. `converges_of_expanding`: the contraction argument of Lemma 3.5(a).
5. `RayData` (accepted facts only), `RayData.lemma_3_5a`, `RayData.exists_order`,
`RayData.rotation_unique`,
   `RayData.prop_3_7`, `RayData.prop_3_7_unordered`.
6. `prop_3_8`: inequality (1.1).
7. `first_step_exponent`: Section 13 with the constants `b` and `θ` of the paper.
8. `firstStep_of_inputs`: `FirstStep` from Propositions 3.1 and 12.1 and the multiplier chart.
9. `Chebyshev.smallJulia`: all hypotheses of Propositions 3.7 and 3.8 hold for `w² - 2` with `p =
2`.

The counterclockwise order is the order at the landing point `z`. That it agrees with the order of
the external angles
(the definition of the rotation number in Milnor 2000) is a standard fact of plane topology and is
NOT proved here. -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real
namespace MLC.Bound
open MLC.Lin

/-! ## 1. Height along a period -/

/-- The height of `x` above the line `ℝ ν`, measured vertically. -/
noncomputable def ht (ν x : ℂ) : ℝ := x.im - ν.im / ν.re * x.re

lemma continuous_ht (ν : ℂ) : Continuous (ht ν) := by unfold ht; fun_prop
lemma ht_add (ν x y : ℂ) : ht ν (x + y) = ht ν x + ht ν y := by simp [ht]; ring
lemma ht_sub (ν x y : ℂ) : ht ν (x - y) = ht ν x - ht ν y := by simp [ht]; ring
lemma ht_self {ν : ℂ} (h : 0 < ν.re) : ht ν ν = 0 := by simp [ht, h.ne']
lemma ht_real_mul (ν x : ℂ) (r : ℝ) : ht ν (r * x) = r * ht ν x := by
  simp [ht]; ring
lemma ht_mul_I (ν : ℂ) (r : ℝ) : ht ν (r * I) = r := by simp [ht]

/-- A curve in `ℂ` with period `-ν`. -/
structure Per (s : ℝ → ℂ) (ν : ℂ) : Prop where
  cont : Continuous s
  pos : 0 < ν.re
  per : ∀ t, s (t + 1) = s t - ν

variable {s : ℝ → ℂ} {ν : ℂ}

lemma Per.add_int (h : Per s ν) (n : ℤ) (t : ℝ) : s (t + n) = s t - n * ν := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := h.per (t + n)
    push_cast at ih ⊢
    rw [← add_assoc, this, ih]; ring
  | pred n ih =>
    have := h.per (t + (-n - 1))
    push_cast at ih ⊢
    rw [show t + (-(n : ℝ) - 1) + 1 = t + -n by ring, ih] at this
    linear_combination -this

lemma Per.translate (h : Per s ν) (δ : ℂ) : Per (fun t => s t + δ) ν :=
  ⟨h.cont.add_const _, h.pos, fun t => by rw [h.per]; ring⟩

lemma Per.exists_bound (h : Per s ν) : ∃ K, ∀ t, ‖s t + t * ν‖ ≤ K :=
  by
  have hp : Function.Periodic (fun t : ℝ => s t + t * ν) 1 := fun t => by
    change s (t + 1) + ((t + 1 : ℝ) : ℂ) * ν = s t + (t : ℂ) * ν
    rw [h.per t]
    push_cast
    ring
  have hc : Continuous fun t : ℝ => s t + t * ν := h.cont.add (by fun_prop)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K, fun t => ?_⟩
  obtain ⟨u, hu, e⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [e]; exact hK u (Ico_subset_Icc_self hu)

lemma Per.exists_max (h : Per s ν) : ∃ t₀, ∀ t, ht ν (s t) ≤ ht ν (s t₀) := by
  have hp : Function.Periodic (fun t : ℝ => ht ν (s t)) 1 := fun t => by
    simp only [h.per, ht_sub, ht_self h.pos, sub_zero]
  obtain ⟨t₀, -, h0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn (by simp)
    ((continuous_ht ν).comp h.cont).continuousOn
  refine ⟨t₀, fun t => ?_⟩
  obtain ⟨u, hu, e⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [e]; exact h0 (Ico_subset_Icc_self hu)

lemma Per.exists_min (h : Per s ν) : ∃ t₀, ∀ t, ht ν (s t₀) ≤ ht ν (s t) := by
  have hp : Function.Periodic (fun t : ℝ => ht ν (s t)) 1 := fun t => by
    simp only [h.per, ht_sub, ht_self h.pos, sub_zero]
  obtain ⟨t₀, -, h0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn (by simp)
    ((continuous_ht ν).comp h.cont).continuousOn
  refine ⟨t₀, fun t => ?_⟩
  obtain ⟨u, hu, e⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [e]; exact h0 (Ico_subset_Icc_self hu)

lemma Per.isClosed_range (h : Per s ν) : IsClosed (range s) := by
  obtain ⟨K, hK⟩ := h.exists_bound
  have hν : 0 < ‖ν‖ := norm_pos_iff.2 fun h0 => by have := h.pos; simp [h0] at this
  have ht : Tendsto s (cocompact ℝ) (cocompact ℂ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) ?_
    have h1 : Tendsto (fun t : ℝ => ‖t‖ * ‖ν‖ - K) (cocompact ℝ) atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop.atTop_mul_const hν)
    refine tendsto_atTop_mono (fun t => ?_) h1
    rw [dist_zero_right]
    have h2 := norm_sub_le (s t + t * ν) (s t)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real] at h2
    linarith [hK t]
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, ht⟩).isClosedMap.isClosed_range

/-- The upper of two translates is `Below`-above the lower. -/
lemma Per.below (h : Per s ν) {δ : ℂ} (hδ : 0 < ht ν δ)
    (hd : Disjoint (range s) (range fun t => s t + δ)) :
    Below (range s) (range fun t => s t + δ) :=
  by
  obtain ⟨t₀, h0⟩ := h.exists_max
  refine
    ⟨hd, s t₀ + δ, ⟨t₀, rfl⟩, 0, fun Y hY =>
      ⟨(fun y : ℝ => s t₀ + δ + y * I) '' Icc 0 Y, isPreconnected_Icc.image _ (by fun_prop),
        ?_, ⟨0, by simp [hY], by simp⟩, ⟨Y, by simp [hY], rfl⟩⟩⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨t, ht'⟩
  have := congrArg (ht ν) ht'
  simp only [ht_add, ht_mul_I] at this
  linarith [h0 t, hy.1]

/-- A path that avoids the curve cannot go from below to above. -/
lemma Per.no_path (h : Per s ν) {x₀ x₁ : ℂ} (hj : JoinedIn (range s)ᶜ x₀ x₁)
    (h0 : ∀ t, ht ν x₀ ≤ ht ν (s t)) (h1 : ∀ t, ht ν (s t) ≤ ht ν x₁) : False :=
  by
  obtain ⟨g, hg⟩ := hj
  obtain ⟨K, hK⟩ := h.exists_bound
  have hgc : Continuous fun t : ℝ => g.extend t := g.continuous_extend
  obtain ⟨G, hG⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hgc.continuousOn
  have hpos := h.pos
  set N : ℝ := (|K| + |G| + 1) / ν.re
  have hN : N * ν.re = |K| + |G| + 1 := div_mul_cancel₀ _ hpos.ne'
  have hN0 : 0 ≤ N := by positivity
  have hre : ∀ t : ℝ, |(s t).re + t * ν.re| ≤ K := fun t =>
    by
    have := (abs_re_le_norm _).trans (hK t)
    simpa [re_ofReal_mul] using this
  obtain ⟨t, ht', b, hb, e⟩ :=
    exists_zero_of_signs (t₀ := 0) (t₁ := 1) (b₀ := -N) (b₁ := N) (h := fun x =>
      ((s (-x.2)).re - (g.extend x.1).re : ℝ) +
        (ht ν (s (-x.2)) - ht ν (g.extend x.1) : ℝ) * I)
      (by linarith)
      (by
        have := h.cont
        have := continuous_ht ν
        exact Continuous.continuousOn (by fun_prop))
      (fun t ht' => by
        rw [uIcc_of_le zero_le_one] at ht'
        have a1 := abs_le.1 ((abs_re_le_norm _).trans (hG t ht'))
        have a2 := abs_le.1 (hre (-(-N)))
        simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
        have := le_abs_self K; have := le_abs_self G
        nlinarith [a1.1, a2.2])
      (fun t ht' => by
        rw [uIcc_of_le zero_le_one] at ht'
        have a1 := abs_le.1 ((abs_re_le_norm _).trans (hG t ht'))
        have a2 := abs_le.1 (hre (-N))
        simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
        have := le_abs_self K; have := le_abs_self G
        nlinarith [a1.2, a2.1])
      (fun b _ => by simpa using h0 _) (fun b _ => by simpa using h1 _)
  have e1 := congrArg re e
  have e2 := congrArg im e
  simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, zero_re] at e1
  simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, zero_im] at e2
  have e3 : s (-b) = g.extend t :=
    by
    refine Complex.ext (by linarith) ?_
    simp only [ht] at e2
    have e4 : (s (-b)).re = (g.extend t).re := by linarith
    rw [e4] at e2; linarith
  have : g.extend t ∈ range g := by rw [← g.extend_range]; exact mem_range_self _
  obtain ⟨u, hu⟩ := this
  exact hg u ⟨-b, by rw [e3, hu]⟩

lemma Per.not_below (h : Per s ν) {δ : ℂ} (hδ : ht ν δ ≤ 0) :
    ¬Below (range s) (range fun t => s t + δ) :=
  by
  rintro ⟨hd, c, hc, Y, hY⟩
  obtain ⟨t₀, h0⟩ := h.exists_min
  obtain ⟨t₁, h1⟩ := h.exists_max
  have hd' := Set.disjoint_right.1 hd
  set Y' := max Y (ht ν (s t₁) - ht ν c)
  obtain ⟨T, a1, a2, a3, a4⟩ :=
    hY Y'
      (le_max_left _ _)
        -- the lower ray, the translate and `T`
  let V : Set ℂ := (fun y : ℝ => s t₀ + δ - y * I) '' Ici 0
  have hV : IsPreconnected V := isPreconnected_Ici.image _ (by fun_prop)
  have hVd : Disjoint V (range s) :=
    by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨t, e⟩
    have e' := congrArg (ht ν) e
    simp only [ht_sub, ht_add, ht_mul_I] at e'
    have hy0 : y = 0 := le_antisymm (by linarith [h0 t]) hy
    refine hd' ⟨t₀, rfl⟩ ⟨t, ?_⟩
    rw [e, hy0]; simp
  have hW : IsPreconnected (V ∪ ((range fun t => s t + δ) ∪ T)) :=
    hV.union (s t₀ + δ) ⟨0, by simp, by simp⟩ (Or.inl ⟨t₀, rfl⟩)
      ((isPreconnected_range (h.cont.add_const _)).union c hc a3 a1)
  have hWs : V ∪ ((range fun t => s t + δ) ∪ T) ⊆ (range s)ᶜ :=
    union_subset hVd.subset_compl_right
      (union_subset hd.symm.subset_compl_right a2.subset_compl_right)
  have ho : IsOpen (range s)ᶜ := h.isClosed_range.isOpen_compl
  have hC : IsPathConnected (connectedComponentIn (range s)ᶜ c) :=
    ho.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 (hWs (Or.inr (Or.inr a3))))
  have hsub := hW.subset_connectedComponentIn (Or.inr (Or.inr a3)) hWs
  refine
    h.no_path
      ((hC.joinedIn _ (hsub (Or.inl ⟨0, by simp, rfl⟩)) _ (hsub (Or.inr (Or.inr a4)))).mono
        (connectedComponentIn_subset _ _))
      (fun t => ?_) (fun t => ?_)
  · simp only [ht_sub, ht_add, ht_mul_I]; linarith [h0 t]
  · simp only [ht_add, ht_mul_I]
    linarith [h1 t, le_max_right Y (ht ν (s t₁) - ht ν c)]

/-! ## 2. Every family of disjoint invariant arcs has a counterclockwise labelling -/

/-- The components of `exp ⁻¹' S`, for an arc `S = exp (s ℝ)` on which `exp ∘ s` is injective. -/
lemma Per.component (h : Per s ν) (hinj : Function.Injective fun t => exp (s t)) (t : ℝ) :
    connectedComponentIn (exp ⁻¹' range fun t => exp (s t)) (s t) = range s := by
  have hpi := Real.pi_pos
  refine Subset.antisymm ?_ ((isPreconnected_range h.cont).subset_connectedComponentIn ⟨t, rfl⟩ ?_)
  swap
  · rintro _ ⟨u, rfl⟩; exact ⟨u, rfl⟩
  obtain ⟨t₀, h0⟩ := h.exists_min
  obtain ⟨t₁, h1⟩ := h.exists_max
  let B : ℤ → Set ℂ := fun n => range fun t => s t + n * (2 * π * I)
  have hht : ∀ n : ℤ, ht ν (n * (2 * π * I)) = n * (2 * π) := fun n => by
    rw [show (n : ℂ) * (2 * π * I) = ((n * (2 * π) : ℝ) : ℂ) * I by push_cast; ring, ht_mul_I]
  have hlf : LocallyFinite B := by
    intro x
    refine ⟨(ht ν) ⁻¹' Ioo (ht ν x - 1) (ht ν x + 1),
      (isOpen_Ioo.preimage (continuous_ht ν)).mem_nhds (by simp), ?_⟩
    refine (Set.finite_Icc ⌊(ht ν x - 1 - ht ν (s t₁)) / (2 * π)⌋
      ⌈(ht ν x + 1 - ht ν (s t₀)) / (2 * π)⌉).subset ?_
    rintro n ⟨_, ⟨u, rfl⟩, hu⟩
    simp only [mem_preimage, ht_add, hht, mem_Ioo] at hu
    constructor
    · refine (Int.floor_le_iff.2 ?_)
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [h1 u]
    · refine (Int.le_ceil_iff.2 ?_)
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [h0 u]
  have hBc : ∀ n, IsClosed (B n) := fun n => (h.translate _).isClosed_range
  have hA' : IsClosed (⋃ n : {n : ℤ // n ≠ 0}, B n) :=
    (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun n => hBc n
  have hdis : range s ∩ (⋃ n : {n : ℤ // n ≠ 0}, B n) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨⟨n, hn⟩, v, hv⟩ := mem_iUnion.1 hu
    simp only at hv
    have e : exp (s v) = exp (s u) := by rw [← hv, exp_periodic.int_mul n (s v)]
    rw [hinj e] at hv
    have : (n : ℂ) * (2 * π * I) = 0 := by linear_combination hv
    simp [hn, hpi.ne', I_ne_zero] at this
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    h.isClosed_range hA' (fun x hx => ?_) (by rw [hdis, inter_empty])).resolve_right fun hh => ?_
  · obtain ⟨u, hu⟩ := connectedComponentIn_subset _ _ hx
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hu.symm
    by_cases h' : n = 0
    · left; exact ⟨u, by rw [hn, h']; simp⟩
    · right; exact mem_iUnion.2 ⟨⟨n, h'⟩, u, hn.symm⟩
  · have hm : s t ∈ connectedComponentIn (exp ⁻¹' range fun t => exp (s t)) (s t) :=
      mem_connectedComponentIn ⟨t, rfl⟩
    exact (Set.eq_empty_iff_forall_notMem.1 hdis (s t)) ⟨⟨t, rfl⟩, hh hm⟩

/-- **Existence of the counterclockwise labelling and of the rotation number.** The `S j` (index
modulo `p`) are
disjoint, multiplication by `λ` maps `S j` onto `S (j + a)`, `a` is prime to `p`, and `S 0` is a
simple arc invariant
under `λᵖ` (`s` is a lift of it under `exp`). No order is assumed. Then for some `u` prime to `p`
the relabelled curves
`S (u j)` are in counterclockwise order, multiplication by `λ` advances the new labels by `a'`,
prime to `p`, and
the period of the lift is a value of `p log λ - 2πi a'`. -/
theorem exists_ccw {p : ℕ} (hp : 0 < p) {a : ℤ} (ha : IsCoprime a (p : ℤ)) {S : ℤ → Set ℂ}
    (hdisj : ∀ i j, ¬ (p : ℤ) ∣ i - j → Disjoint (S i) (S j))
    {lam : ℂ} (hl : lam ≠ 0) (hmul : ∀ j v, v ∈ S j ↔ lam * v ∈ S (j + a)) (h : Per s ν)
    (hinj : Function.Injective fun t => exp (s t)) (hS0 : S 0 = range fun t => exp (s t))
    (hν : exp ν = lam ^ p) :
    ∃ a' u k : ℤ, IsCoprime a' (p : ℤ) ∧ IsCoprime u (p : ℤ) ∧ (p : ℤ) ∣ u * a' - a ∧
      CcwOrder p (fun j => S (u * j)) ∧ ν = p * (log lam + 2 * π * I * k) - 2 * π * I * a' := by
  have hpi := Real.pi_pos
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  set Λ := log lam
  have hΛ : exp Λ = lam := exp_log hl
  have hmulk : ∀ (k j : ℤ) v, v ∈ S j ↔ lam ^ k * v ∈ S (j + k * a) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro j v
      rw [ih, hmul, zpow_add_one₀ hl]
      rw [show lam * (lam ^ (k : ℤ) * v) = lam ^ (k : ℤ) * lam * v by ring]
      congr! 2; ring
    | pred k ih =>
      intro j v
      have e : lam ^ (-(k : ℤ)) = lam ^ (-(k : ℤ) - 1) * lam := by
        rw [← zpow_add_one₀ hl]; congr 1; ring
      rw [ih, hmul (j + (-k - 1) * a), e]
      rw [show lam ^ (-(k : ℤ) - 1) * lam * v = lam * (lam ^ (-(k : ℤ) - 1) * v) by ring]
      congr! 2; ring
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℤ, ν = p * Λ + n * (2 * π * I) := by
    rw [← exp_eq_exp_iff_exists_int, hν, exp_natCast_mul, hΛ]
  -- the period is primitive
  have hco : IsCoprime (-n₀) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set d := Int.gcd (-n₀) p
    have hd : 0 < d := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hp.ne')
    obtain ⟨n', hn'⟩ : (d : ℤ) ∣ n₀ := (dvd_neg.1 (Int.gcd_dvd_left _ _))
    obtain ⟨p', hp'⟩ : (d : ℤ) ∣ p := Int.gcd_dvd_right _ _
    have hν0 : ν ≠ 0 := fun h0 => by have := h.pos; simp [h0] at this
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    obtain ⟨t, -, t', -, e⟩ := periodic_curve_meets_translate (s := fun t => s t / ν) (T := 0)
        (b := 1)
      (h.cont.div_const ν).continuousOn one_pos (fun t _ => by
        rw [h.per, sub_div, div_self hν0]; simp) (1 / d)
    have hpc' : (p : ℂ) = d * p' := by exact_mod_cast hp'
    have hnc' : (n₀ : ℂ) = d * n' := by exact_mod_cast hn'
    have e1 : s t = s t' + (p' * Λ + n' * (2 * π * I)) := by
      have : s t / ν * ν = (s t' / ν + (1 / d : ℝ)) * ν := by rw [e]
      rw [add_mul, div_mul_cancel₀ _ hν0, div_mul_cancel₀ _ hν0, hn₀, hpc', hnc'] at this
      rw [this]; push_cast; field_simp
    have e2 : exp (s t) = lam ^ p' * exp (s t') := by
      rw [e1, exp_add, exp_add, exp_int_mul_two_pi_mul_I, exp_intCast_mul, hΛ]; ring
    have m1 : exp (s t) ∈ S 0 := hS0 ▸ ⟨t, rfl⟩
    have m2 : exp (s t) ∈ S (0 + p' * a) := by
      rw [e2, ← hmulk]; exact hS0 ▸ ⟨t', rfl⟩
    have m3 : (p : ℤ) ∣ 0 - (0 + p' * a) := by
      by_contra hnd
      exact Set.disjoint_left.1 (hdisj _ _ hnd) m1 m2
    rw [zero_add, zero_sub, dvd_neg] at m3
    have m4 : (p : ℤ) ∣ p' := ha.symm.dvd_of_dvd_mul_right m3
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
    have hp'0 : 0 < p' := pos_of_mul_pos_right (hp' ▸ hp0) (by positivity)
    have m5 := Int.le_of_dvd hp'0 m4
    have m6 : (d : ℤ) ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    omega
  obtain ⟨x, y, hxy⟩ := id hco
  set a' := -n₀ with ha'
  have hxyc : (x : ℂ) * a' + y * p = 1 := by exact_mod_cast hxy
  have hn₀c : (n₀ : ℂ) = -a' := by simp [ha']
  let ω : ℂ := x * Λ + 2 * π * I * y
  have hω : exp ω = lam ^ x := by
    simp only [ω]
    rw [exp_add, exp_intCast_mul, hΛ, mul_comm (2 * π * I : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have hpω : (p : ℂ) * ω = x * ν + 2 * π * I := by
    simp only [ω]; rw [hn₀, hn₀c]; linear_combination (2 * π * I) * hxyc
  have hhtω : ht ν ω = 2 * π / p := by
    have e := congrArg (ht ν) hpω
    rw [ht_add, show ((p : ℂ)) = ((p : ℝ) : ℂ) by simp, show ((x : ℂ)) = ((x : ℝ) : ℂ) by simp,
      show (2 * π * I : ℂ) = ((2 * π : ℝ) : ℂ) * I by push_cast; ring, ht_real_mul, ht_real_mul,
      ht_self h.pos, ht_mul_I] at e
    rw [eq_div_iff hpr.ne']; linarith
  have hhtω' : ∀ j : ℤ, ht ν (j * ω) = j * (2 * π / p) := fun j => by
    rw [show ((j : ℂ)) = ((j : ℝ) : ℂ) by simp, ht_real_mul, hhtω]
  have hxp : IsCoprime x (p : ℤ) := ⟨a', y, by rw [← hxy]; ring⟩
  have hup : IsCoprime (x * a) (p : ℤ) := hxp.mul_left ha
  have hexpω : ∀ j : ℤ, exp (j * ω) = lam ^ (x * j) := fun j => by
    rw [exp_intCast_mul, hω, ← zpow_mul]
  -- the lifts of `S (x a j)`
  have hmem : ∀ (j : ℤ) v, v ∈ S 0 ↔ exp (j * ω) * v ∈ S (x * a * j) := fun j v => by
    rw [hexpω, hmulk (x * j) 0 v]; congr! 2; ring
  let β : ℤ → Set ℂ := fun j => range fun t => s t + j * ω
  have hdisjβ : ∀ i j, i ≠ j → Disjoint (β i) (β j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', e⟩
    simp only at e
    have e1 : s t = s t' + ((j - i : ℤ) : ℂ) * ω := by push_cast; linear_combination -e
    have e2 : exp (s t) = exp (((j - i : ℤ) : ℂ) * ω) * exp (s t') := by rw [e1, exp_add]; ring
    have m1 : exp (s t) ∈ S 0 := hS0 ▸ ⟨t, rfl⟩
    have m2 : exp (s t) ∈ S (x * a * (j - i)) := by rw [e2, ← hmem]; exact hS0 ▸ ⟨t', rfl⟩
    have m3 : (p : ℤ) ∣ 0 - (x * a * (j - i)) := by
      by_contra hnd
      exact Set.disjoint_left.1 (hdisj _ _ hnd) m1 m2
    rw [zero_sub, dvd_neg] at m3
    obtain ⟨q, hq⟩ := hup.symm.dvd_of_dvd_mul_left m3
    have hqc : ((j - i : ℤ) : ℂ) * ω = (q * x : ℤ) * ν + q * (2 * π * I) := by
      rw [hq]; push_cast; linear_combination (q : ℂ) * hpω
    have e3 : s t = s (t' + (-(q * x) : ℤ)) + q * (2 * π * I) := by
      rw [e1, hqc, h.add_int]; push_cast; ring
    have e4 : exp (s t) = exp (s (t' + (-(q * x) : ℤ))) := by
      rw [e3, exp_periodic.int_mul q]
    rw [← hinj e4] at e3
    have e5 : (q : ℂ) * (2 * π * I) = 0 := by linear_combination -e3
    have hq0 : q = 0 := by simpa [hpi.ne', I_ne_zero] using e5
    rw [hq0, mul_zero] at hq
    omega
  refine ⟨a', x * a, 0, hco, hup, ⟨-(a * y), by linear_combination a * hxy⟩,
    ⟨β, fun j => ⟨s 0 + j * ω, ?_, ?_⟩, fun j z hz => ?_, fun j => ?_, fun i j => ⟨fun hb => ?_,
        fun hij => ?_⟩⟩,
    ?_⟩
  · rw [exp_add, mul_comm (exp (s 0)), ← hmem]; exact hS0 ▸ ⟨0, rfl⟩
  · have hP : ∀ z, z ∈ exp ⁻¹' S 0 ↔ z + j * ω ∈ exp ⁻¹' S (x * a * j) := fun z => by
      simp only [mem_preimage]; rw [hmem j, exp_add, mul_comm (exp z)]
    have h0 : s 0 ∈ exp ⁻¹' S 0 := by rw [hS0]; exact ⟨0, rfl⟩
    rw [← component_translate hP h0, hS0, h.component hinj, ← range_comp]; rfl
  · have h1 : exp (z - j * ω) ∈ S 0 := by
      rw [hmem j, ← exp_add]; convert hz using 2; ring
    rw [hS0] at h1
    obtain ⟨t, ht'⟩ := h1
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ht'.symm
    refine ⟨n, t + (n * x : ℤ), ?_⟩
    simp only
    rw [h.add_int]; push_cast; linear_combination -hn + (n : ℂ) * hpω
  · rw [← range_comp]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t + (-x : ℤ), ?_⟩
      simp only [Function.comp]
      rw [h.add_int]; push_cast; linear_combination -hpω
    · rintro ⟨t, rfl⟩
      refine ⟨t + (x : ℤ), ?_⟩
      simp only [Function.comp]
      rw [h.add_int]; push_cast; linear_combination hpω
  · by_contra hij
    have h1 := (h.translate (i * ω)).not_below (δ := ((j - i : ℤ) : ℂ) * ω) (by
      rw [hhtω']
      have : ((j - i : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : j - i ≤ 0)
      exact mul_nonpos_of_nonpos_of_nonneg this (by positivity))
    refine h1 ?_
    convert hb using 3 with t
    push_cast; ring
  · have h1 := (h.translate (i * ω)).below (δ := ((j - i : ℤ) : ℂ) * ω) (by
      rw [hhtω']
      have : (0 : ℝ) < ((j - i : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < j - i)
      positivity)
    have e : (range fun t => s t + i * ω + ((j - i : ℤ) : ℂ) * ω) = β j := by
      simp only [β]; congr! 2 with t; push_cast; ring
    rw [e] at h1
    exact h1 (hdisjβ i j hij.ne)
  · rw [hn₀, hn₀c]; push_cast; ring

/-! ## 3. A landing ray in the logarithm of the linearizing coordinate -/

/-- A simple arc `ρ` that lands at the repelling fixed point `z` of `G` and is invariant, `G (ρ
(t+1)) = ρ t`,
becomes in the logarithm of the linearizing coordinate a curve `s` with a period. -/
theorem exists_per {G ψ χ : ℂ → ℂ} {z κ : ℂ} (hκ : 1 < ‖κ‖) (hψ : AnalyticAt ℂ ψ z)
    (hχ0 : χ 0 = z) (hχψ : ∀ᶠ u in 𝓝 z, χ (ψ u) = u) (hψχ : ∀ᶠ v in 𝓝 0, ψ (χ v) = v)
    (hχc : Tendsto χ (𝓝 0) (𝓝 z)) (hG : ∀ᶠ u in 𝓝 z, ψ (G u) = κ * ψ u) {ρ : ℝ → ℂ}
    (hρc : ContinuousOn ρ (Ici 0)) (hρi : InjOn ρ (Ici 0)) (hρz : ∀ t ≥ 0, ρ t ≠ z)
    (hρG : ∀ t ≥ 0, G (ρ (t + 1)) = ρ t) (hρl : Tendsto ρ atTop (𝓝 z)) {R : Set ℂ}
    (hρR : ∀ t ≥ 0, ρ t ∈ R) (hgerm : ∀ T : ℝ, ∀ᶠ u in 𝓝 z, u ∈ R → ∃ t ≥ T, u = ρ t) :
    ∃ (s : ℝ → ℂ) (ν : ℂ), Per s ν ∧ (Function.Injective fun t => exp (s t)) ∧
      linRay χ κ R = (range fun t => exp (s t)) ∧ exp ν = κ := by
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hκ; linarith
  have hκn : ‖κ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hκ
  have ts : Tendsto (fun t : ℝ => t + 1) atTop atTop := tendsto_atTop_add_const_right atTop 1
      tendsto_id
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and ((hρl.eventually hχψ).and
    (((hρl.comp ts).eventually hG).and (hρl.eventually hψ.eventually_analyticAt))))
  have hT0 : 0 ≤ T := (hT T le_rfl).1
  let v : ℝ → ℂ := fun t => ψ (ρ t)
  have hv1 : ∀ t ≥ T, v t = κ * v (t + 1) := fun t ht => by
    have := (hT t ht).2.2.1
    simp only [Function.comp] at this
    rw [hρG t (hT0.trans ht)] at this; exact this
  have hvk : ∀ t ≥ T, ∀ k : ℕ, v t = κ ^ k * v (t + k) := by
    intro t ht k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, hv1 (t + k) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith), pow_succ]
      push_cast; rw [← add_assoc]; ring
  have hvc : ContinuousOn v (Ici T) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := ψ) (hT t ht).2.2.2.continuousAt
      ((hρc t (hT0.trans ht)).mono (Ici_subset_Ici.2 hT0))
  have hvχ : ∀ t ≥ T, χ (v t) = ρ t := fun t ht => (hT t ht).2.1
  have hv0 : ∀ t ≥ T, v t ≠ 0 := fun t ht h => by
    have := hvχ t ht
    rw [h, hχ0] at this
    exact hρz t (hT0.trans ht) this.symm
  -- the full curve
  let n : ℝ → ℕ := fun t => ⌈T - t⌉₊
  have hn : ∀ t, T ≤ t + n t := fun t => by have := Nat.le_ceil (T - t); simp only [n]; linarith
  let σ : ℝ → ℂ := fun t => κ ^ n t * v (t + n t)
  have hσ : ∀ (t : ℝ) (k : ℕ), T ≤ t + k → σ t = κ ^ k * v (t + k) := by
    intro t k hk
    have hle : n t ≤ k := Nat.ceil_le.2 (by linarith)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [σ]
    rw [hvk _ (hn t) j, pow_add]; push_cast; rw [← add_assoc]; ring
  have hσc : Continuous σ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨k, hk⟩ := exists_nat_ge (T - t₀ + 1)
    have h1 : ContinuousOn (fun t : ℝ => κ ^ k * v (t + k)) (Ioi (t₀ - 1)) :=
      continuousOn_const.mul (hvc.comp (by fun_prop) fun t ht => by
        have : t₀ - 1 < t := ht
        change T ≤ t + k; linarith)
    refine (h1.continuousAt (Ioi_mem_nhds (by linarith))).congr ?_
    filter_upwards [Ioi_mem_nhds (show t₀ - 1 < t₀ by linarith)] with t ht
    have : t₀ - 1 < t := ht
    exact (hσ t k (by linarith)).symm
  have hσ1 : ∀ t, σ t = κ * σ (t + 1) := fun t => by
    have h1 := hσ t (n t + 1) (by have := hn t; push_cast; linarith)
    have h2 := hσ (t + 1) (n t) (by have := hn t; linarith)
    rw [h1, h2, pow_succ]; push_cast
    rw [show t + ((n t : ℝ) + 1) = t + 1 + n t by ring]; ring
  have hσ0 : ∀ t, σ t ≠ 0 := fun t => mul_ne_zero (pow_ne_zero _ hκ0) (hv0 _ (hn t))
  have hσi : Function.Injective σ := by
    intro t t' e
    have e1 := hσ t (n t + n t') (by
      have := hn t
      push_cast
      have : (0 : ℝ) ≤ n t' := by positivity
      linarith)
    have e2 := hσ t' (n t + n t') (by
      have := hn t'
      push_cast
      have : (0 : ℝ) ≤ n t := by positivity
      linarith)
    have b1 : T ≤ t + (n t + n t' : ℕ) := by
      have := hn t; push_cast; have : (0 : ℝ) ≤ n t' := by positivity
      linarith
    have b2 : T ≤ t' + (n t + n t' : ℕ) := by
      have := hn t'; push_cast; have : (0 : ℝ) ≤ n t := by positivity
      linarith
    rw [e1, e2] at e
    have e3 := congrArg χ (mul_left_cancel₀ (pow_ne_zero _ hκ0) e)
    rw [hvχ _ b1, hvχ _ b2] at e3
    have := hρi (hT0.trans b1) (hT0.trans b2) e3
    linarith
  -- the lift
  obtain ⟨s, ⟨-, hs⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨σ, hσc⟩ : C(ℝ,
      ℂ))
    (a₀ := 0) (e₀ := log (σ 0)) (exp_log (hσ0 0)) (fun x => hσ0 x)
  have hs' : ∀ t, exp (s t) = σ t := fun t => congrFun hs t
  have hdif : ∀ t, s (t + 1) = s t - (s 0 - s 1) := by
    intro t
    have h1 := lift_sub_log (S := (univ : Set ℝ)) isPreconnected_univ (L := fun t => s (t + 1)
        - s t)
      (v := fun _ => 1) (κ := κ⁻¹) (by fun_prop) continuousOn_const (fun _ _ => by simp)
          (fun t _ => by
        rw [exp_sub, hs', hs', hσ1 t, mul_one, div_mul_cancel_right₀ (hσ0 _)]) (mem_univ t)
            (mem_univ 0)
    simp only [zero_add] at h1
    linear_combination h1
  have hν : exp (s 0 - s 1) = κ := by
    have := hσ1 0
    rw [zero_add] at this
    rw [exp_sub, hs', hs', this, mul_div_cancel_right₀ _ (hσ0 1)]
  have hinj : Function.Injective fun t => exp (s t) := by simp only [hs']; exact hσi
  refine ⟨s, s 0 - s 1, ⟨s.continuous, ?_, hdif⟩, hinj, ?_, hν⟩
  · have := congrArg norm hν
    rw [Complex.norm_exp] at this
    rw [← Real.one_lt_exp_iff, this]; exact hκ
  · simp only [hs']
    ext w
    have t0 : Tendsto (fun k : ℕ => κ⁻¹ ^ k * w) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hκn).mul_const w
    constructor
    · intro hw
      obtain ⟨k, h1, h2, h3⟩ := (Filter.Eventually.and hw ((t0.eventually hψχ).and
        ((hχc.comp t0).eventually (hgerm T)))).exists
      obtain ⟨t, ht, e⟩ := h3 h1
      refine ⟨t - k, ?_⟩
      have e1 := congrArg ψ e
      simp only [Function.comp] at e1
      rw [h2] at e1
      change σ (t - k) = w
      rw [hσ (t - k) k (by linarith), sub_add_cancel]
      simp only [v]
      rw [← e1, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hκ0, one_pow, one_mul]
    · rintro ⟨t, rfl⟩
      change ∀ᶠ k : ℕ in atTop, χ (κ⁻¹ ^ k * σ t) ∈ R
      filter_upwards [eventually_ge_atTop (n t)] with k hk
      have hk' : (n t : ℝ) ≤ k := by exact_mod_cast hk
      have b : T ≤ t + k := by have := hn t; linarith
      rw [hσ t k b, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hκ0, one_pow, one_mul, hvχ _ b]
      exact hρR _ (hT0.trans b)

/-! ## 4. Lemma 3.5(a): the ray has a direction -/

/--
A map with `|G'| > 1` on the unit circle expands small distances near the circle, uniformly.
-/
lemma expanding_near_circle {G : ℂ → ℂ} (hG : ∀ w : ℂ, ‖w‖ = 1 → AnalyticAt ℂ G w)
    (h1 : ∀ w : ℂ, ‖w‖ = 1 → 1 < ‖deriv G w‖) :
    ∃ c > 1,
      ∃ r > 0, ∀ w w' : ℂ, |‖w‖ - 1| < r → ‖w - w'‖ < r → c * ‖w - w'‖ ≤ ‖G w - G w'‖ :=
  by
  have hS : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hmem : ∀ {w : ℂ}, w ∈ sphere (0 : ℂ) 1 ↔ ‖w‖ = 1 := by simp
  obtain ⟨w₀, hw₀, hmin⟩ :=
    hS.exists_isMinOn ⟨1, by simp⟩ (f := fun w => ‖deriv G w‖)
      (fun w hw => (hG w (hmem.1 hw)).deriv.continuousAt.norm.continuousWithinAt)
  set c₀ := ‖deriv G w₀‖
  have hc₀ : 1 < c₀ := h1 _ (hmem.1 hw₀)
  set c := (1 + c₀) / 2
  have hloc :
    ∀ w ∈ sphere (0 : ℂ) 1,
      ∃ ε > 0, ∀ x ∈ ball w ε, ∀ y ∈ ball w ε, c * ‖x - y‖ ≤ ‖G x - G y‖ :=
    by
    intro w hw
    have hs := (hG w (hmem.1 hw)).hasStrictDerivAt
    have h2 := hs.hasStrictFDerivAt.isLittleO.def (c := c₀ - c) (by simp only [c]; linarith)
    rw [nhds_prod_eq] at h2
    obtain ⟨ε, hε, hb⟩ :=
      Metric.eventually_nhds_iff_ball.1 (nhds_prod_eq (x := w) (y := w) ▸ h2)
    refine ⟨ε, hε, fun x hx y hy => ?_⟩
    have h3 := hb (x, y) (by rw [← ball_prod_same]; exact ⟨hx, hy⟩)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h3
    have h4 : c₀ ≤ ‖deriv G w‖ := hmin hw
    have h5 := norm_sub_norm_le ((x - y) * deriv G w) (G x - G y)
    rw [norm_sub_rev ((x - y) * deriv G w), norm_mul] at h5
    nlinarith [norm_nonneg (x - y)]
  choose! ε hε hloc using hloc
  obtain ⟨δ, hδ, hL⟩ :=
    lebesgue_number_lemma_of_metric (s := sphere (0 : ℂ) 1) hS (c :=
      fun w : sphere (0 : ℂ) 1 => ball (w : ℂ) (ε w)) (fun _ => isOpen_ball) fun w hw =>
      mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (hε w hw)⟩
  refine
    ⟨c, by simp only [c]; linarith, min (δ / 2) 1, by positivity, fun w w' hw hww' => ?_⟩
  have hw1 := hw.trans_le (min_le_left _ _)
  have hw2 := hw.trans_le (min_le_right _ _)
  have hww'1 := hww'.trans_le (min_le_left _ _)
  have hn : 0 < ‖w‖ := by have := (abs_lt.1 hw2).1; linarith
  let u : ℂ := (‖w‖⁻¹ : ℝ) * w
  have hu : u ∈ sphere (0 : ℂ) 1 := by
    rw [hmem, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have hwu : ‖w - u‖ = |‖w‖ - 1| :=
    by
    have : w - u = ((1 - ‖w‖⁻¹ : ℝ) : ℂ) * w := by simp only [u]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nth_rewrite 2 [← abs_of_pos hn]
    rw [← abs_mul, sub_mul, inv_mul_cancel₀ hn.ne', one_mul]
  obtain ⟨⟨x, hx⟩, hxb⟩ := hL u hu
  refine hloc x hx w (hxb ?_) w' (hxb ?_)
  · rw [mem_ball, dist_eq_norm, hwu]; linarith
  · rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub w' w u
    rw [norm_sub_rev w' w, hwu] at this; linarith

/-- **The contraction argument of Lemma 3.5(a).** A curve that tends to the circle and is
invariant under a map `G`
expanding near the circle, `G (γ (t + τ)) = γ t`, converges to a point of the circle. -/
theorem converges_of_expanding {G : ℂ → ℂ} {c r : ℝ} (hc : 1 < c) (hr : 0 < r)
    (hG : ∀ w w' : ℂ, |‖w‖ - 1| < r → ‖w - w'‖ < r → c * ‖w - w'‖ ≤ ‖G w - G w'‖) {γ : ℝ → ℂ}
        {T₀ : ℝ}
    (hγ : ContinuousOn γ (Ici T₀)) (hl : Tendsto (fun t => ‖γ t‖) atTop (𝓝 1)) {τ : ℝ} (hτ : 0 < τ)
    (hdyn : ∀ t ≥ T₀, G (γ (t + τ)) = γ t) : ∃ y, ‖y‖ = 1 ∧ Tendsto γ atTop (𝓝 y) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop T₀).and
    (hl.eventually (Metric.ball_mem_nhds 1 hr)))
  have hT0 : ∀ t ≥ T, T₀ ≤ t := fun t ht => (hT t ht).1
  have hcol : ∀ t ≥ T, |‖γ t‖ - 1| < r := fun t ht => by
    have := (hT t ht).2; rwa [Real.dist_eq] at this
  -- modulus of continuity on two fundamental arcs
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hγ.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 (hT0 T le_rfl))) :
      ContinuousOn γ (Icc T (T + 2 * τ)))
  obtain ⟨η₀, hη₀, huc⟩ := Metric.uniformContinuousOn_iff.1 huc (r / 2) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (τ / η₀)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  set η := τ / M with hηd
  have hη : 0 < η := by positivity
  have hηη : η < η₀ := by rw [hηd, div_lt_iff₀ hM0]; rwa [div_lt_iff₀ hη₀, mul_comm] at hM
  have hMη : M * η = τ := by rw [hηd]; field_simp
  have hητ : η ≤ τ := by
    rw [hηd]; refine div_le_self hτ.le ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hM0)
  -- one step
  have hstep : ∀ t ≥ T, ∀ δ ≤ r / 2, (∀ x ∈ Icc 0 η, ‖γ t - γ (t + x)‖ ≤ δ) →
      ∀ x ∈ Icc 0 η, ‖γ (t + τ) - γ (t + τ + x)‖ ≤ δ / c := by
    intro t ht δ hδ h x hx
    have hkey : ∀ y ∈ Icc 0 η, ‖γ (t + τ) - γ (t + τ + y)‖ < r →
        ‖γ (t + τ) - γ (t + τ + y)‖ ≤ δ / c := by
      intro y hy hlt
      have h1 := hG _ _ (hcol (t + τ) (by linarith)) hlt
      rw [hdyn t (hT0 t ht), show t + τ + y = t + y + τ by ring, hdyn (t + y) (hT0 _ (by linarith
          [hy.1]))]
        at h1
      rw [le_div_iff₀ hc0, mul_comm, show t + τ + y = t + y + τ by ring]
      exact h1.trans (h y hy)
    refine hkey x hx ?_
    by_contra hcon
    push Not at hcon
    have hcont : ContinuousOn (fun y => ‖γ (t + τ) - γ (t + τ + y)‖) (Icc 0 x) := by
      refine (continuousOn_const.sub (hγ.comp (by fun_prop) fun y hy => ?_)).norm
      exact hT0 _ (by linarith [hy.1])
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc hx.1 hcont
      (show 3 * r / 4 ∈ Icc _ _ from
        ⟨by simp only [add_zero, sub_self, norm_zero]; positivity, by linarith⟩)
    simp only at e
    have h2 := hkey y ⟨hy.1, hy.2.trans hx.2⟩ (by rw [e]; linarith)
    have h3 : δ / c ≤ r / 2 := by
      have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (h 0 ⟨le_rfl, hη.le⟩)
      exact (div_le_self hδ0 hc.le).trans hδ
    rw [e] at h2; linarith
  have hosc : ∀ n : ℕ, ∀ t ∈ Icc T (T + τ), ∀ x ∈ Icc 0 η,
      ‖γ (t + n * τ) - γ (t + n * τ + x)‖ ≤ r / 2 / c ^ n := by
    intro n t ht
    induction n with
    | zero =>
      intro x hx
      have := huc t ⟨ht.1, by linarith [ht.2]⟩ (t + x) ⟨by linarith [ht.1, hx.1],
          by linarith [ht.2, hx.2]⟩
        (by rw [Real.dist_eq, show t - (t + x) = -x by ring, abs_neg, abs_of_nonneg hx.1]
            linarith [hx.2])
      rw [dist_eq_norm] at this
      simpa using this.le
    | succ n ih =>
      have hn : (0 : ℝ) ≤ n * τ := by positivity
      have := hstep (t + n * τ) (by linarith [ht.1]) _ (div_le_self (by positivity)
          (one_le_pow₀ hc.le)) ih
      intro x hx
      have h2 := this x hx
      rw [show t + ((n + 1 : ℕ) : ℝ) * τ = t + n * τ + τ by push_cast; ring, pow_succ, ← div_div]
      exact h2
  -- the same for all later times
  have hosc' : ∀ n : ℕ, ∀ t ≥ T + n * τ, ∀ x ∈ Icc 0 η, ‖γ t - γ (t + x)‖ ≤ r / 2 / c ^ n := by
    intro n t ht x hx
    have h0 : 0 ≤ (t - T) / τ := div_nonneg (by have : (0 : ℝ) ≤ n * τ := by positivity
                                                linarith) hτ.le
    set k := ⌊(t - T) / τ⌋₊
    have h1 : k * τ ≤ t - T := (le_div_iff₀ hτ).1 (Nat.floor_le h0)
    have h2 : t - T < (k + 1) * τ := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one _)
    have h3 : n ≤ k := Nat.le_floor ((le_div_iff₀ hτ).2 (by linarith))
    have h4 := hosc k (t - k * τ) ⟨by linarith, by linarith⟩ x hx
    rw [sub_add_cancel] at h4
    exact h4.trans (by gcongr; exact hc.le)
  have harc : ∀ n : ℕ, ∀ t ≥ T + n * τ, ∀ i : ℕ, ∀ x ∈ Icc 0 (i * η),
      ‖γ t - γ (t + x)‖ ≤ i * (r / 2 / c ^ n) := by
    intro n t ht i
    induction i with
    | zero => intro x hx; have : x = 0 := le_antisymm (by simpa using hx.2) hx.1
              simp [this]
    | succ i ih =>
      intro x hx
      have hp : 0 ≤ r / 2 / c ^ n := by positivity
      rcases le_total x (i * η) with h | h
      · refine (ih x ⟨hx.1, h⟩).trans ?_
        push_cast; linarith
      · have hi : (0 : ℝ) ≤ i * η := by positivity
        have h1 := ih (i * η) ⟨hi, le_rfl⟩
        have h2 := hosc' n (t + i * η) (by linarith) (x - i * η) ⟨by linarith, by
          have := hx.2; push_cast at this; linarith⟩
        rw [show t + i * η + (x - i * η) = t + x by ring] at h2
        have h3 := norm_sub_le_norm_sub_add_norm_sub (γ t) (γ (t + i * η)) (γ (t + x))
        push_cast; linarith
  set B := M * (r / 2)
  have harc' : ∀ n : ℕ, ∀ t ≥ T + n * τ, ∀ x ∈ Icc 0 τ, ‖γ t - γ (t + x)‖ ≤ B * (c⁻¹) ^ n := by
    intro n t ht x hx
    have := harc n t ht M x (by rwa [hMη])
    rw [inv_pow]; simp only [B]; rw [mul_assoc]; exact this
  have hci : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hseq : CauchySeq fun n : ℕ => γ (T + n * τ) := by
    refine cauchySeq_of_le_geometric c⁻¹ B hci fun n => ?_
    have := harc' n (T + n * τ) le_rfl τ ⟨hτ.le, le_rfl⟩
    rw [dist_eq_norm, show T + ((n + 1 : ℕ) : ℝ) * τ = T + n * τ + τ by push_cast; ring]
    exact this
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hseq
  have hlim : Tendsto γ atTop (𝓝 y) := by
    have hfl : Tendsto (fun t : ℝ => ⌊(t - T) / τ⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_atTop_add_const_right _ (-T)
          tendsto_id).atTop_div_const hτ)
    have h1 := hy.comp hfl
    have h2 : Tendsto (fun t : ℝ => B * (c⁻¹) ^ ⌊(t - T) / τ⌋₊) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hci).comp hfl).const_mul B
    refine h1.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2)
    filter_upwards [eventually_ge_atTop T] with t ht
    have h0 : 0 ≤ (t - T) / τ := div_nonneg (by linarith) hτ.le
    have h3 : (⌊(t - T) / τ⌋₊ : ℝ) * τ ≤ t - T := (le_div_iff₀ hτ).1 (Nat.floor_le h0)
    have h4 : t - T < (⌊(t - T) / τ⌋₊ + 1) * τ := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one _)
    have := harc' ⌊(t - T) / τ⌋₊ _ le_rfl (t - (T + ⌊(t - T) / τ⌋₊ * τ)) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel] at this
    simp only [Function.comp]
    rw [dist_eq_norm]; exact this
  exact ⟨y, tendsto_nhds_unique hlim.norm hl, hlim⟩

/-- Near a point of `K` the exterior coordinate `Θ` has modulus near `1`. -/
lemma norm_near_one {Θ φ : ℂ → ℂ} {K : Set ℂ} {z : ℂ} (hφ : ContinuousOn φ {w | 1 < ‖w‖})
    (hφK : ∀ w : ℂ, 1 < ‖w‖ → φ w ∉ K)
    (hφi : Tendsto φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ))
    (hφΘ : ∀ u ∉ K, φ (Θ u) = u) (hz : z ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 z, u ∉ K → ‖Θ u‖ < 1 + ε :=
  by
  have h1 : ∀ᶠ w in Bornology.cobounded ℂ, ‖z‖ + 1 < ‖φ w‖ :=
    (tendsto_norm_cobounded_atTop.comp hφi).eventually (eventually_gt_atTop _)
  obtain ⟨B, -, hB⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
  have hC : IsCompact ({w : ℂ | 1 + ε ≤ ‖w‖} ∩ closedBall 0 B) :=
    (isCompact_closedBall 0 B).inter_left (isClosed_le continuous_const continuous_norm)
  have hCi :=
    hC.image_of_continuousOn
      (hφ.mono fun w hw => by
        have : 1 + ε ≤ ‖w‖ := hw.1
        change 1 < ‖w‖; linarith)
  have hzC : z ∉ φ '' ({w : ℂ | 1 + ε ≤ ‖w‖} ∩ closedBall 0 B) :=
    by
    rintro ⟨w, hw, e⟩
    have : 1 + ε ≤ ‖w‖ := hw.1
    exact hφK w (by linarith) (e ▸ hz)
  filter_upwards [hCi.isClosed.isOpen_compl.mem_nhds hzC, ball_mem_nhds z one_pos] with u h2
    h3 hu
  by_contra hcon
  push Not at hcon
  by_cases h4 : ‖Θ u‖ ≤ B
  · exact h2 ⟨Θ u, ⟨hcon, by simpa using h4⟩, hφΘ u hu⟩
  · push Not at h4
    have h5 := hB (x := Θ u) h4.le
    rw [hφΘ u hu] at h5
    rw [mem_ball, dist_eq_norm] at h3
    have := norm_sub_norm_le u z
    linarith

/-- The inverse of an injective holomorphic map is continuous. -/
lemma continuousAt_inverse {Θ φ : ℂ → ℂ} {K : Set ℂ} (hφ : DifferentiableOn ℂ φ {w | 1 < ‖w‖})
    (hΘ : ∀ u ∉ K, 1 < ‖Θ u‖) (hΘφ : ∀ w : ℂ, 1 < ‖w‖ → Θ (φ w) = w) (hφΘ : ∀ u ∉ K, φ (Θ u) = u)
    {u : ℂ} (hu : u ∉ K) : ContinuousAt Θ u := by
  have ho : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have ha : AnalyticAt ℂ φ (Θ u) := hφ.analyticAt (ho.mem_nhds (hΘ u hu))
  have hmap : 𝓝 u ≤ map φ (𝓝 (Θ u)) := by
    rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      have h2 : ∀ᶠ w in 𝓝 (Θ u), w = Θ u := by
        filter_upwards [h, ho.mem_nhds (hΘ u hu)] with w h3 h4
        rw [← hΘφ w h4, h3, hΘφ _ (hΘ u hu)]
      have h3 : {Θ u} ∈ 𝓝 (Θ u) := h2
      exact not_isOpen_singleton (Θ u) (isOpen_singleton_iff_nhds_eq_pure _ |>.2
        (le_antisymm (le_pure_iff.2 h3) (pure_le_nhds _)))
    · rwa [hφΘ u hu] at h
  intro V hV
  refine hmap ?_
  change ∀ᶠ w in 𝓝 (Θ u), Θ (φ w) ∈ V
  filter_upwards [hV, ho.mem_nhds (hΘ u hu)] with w h1 h2
  rwa [hΘφ w h2]

/-! ## 5. The data of Proposition 3.7, without Lemma 3.5(a) and without an order of the rays -/

/-- `MLC.Lin.CycleData` with all fields accepted: the ray is given in the dynamical plane, by its
parametrization
`ρ` (the point of potential `G₀ d^{-t}`, where `d` is the degree of `F^{mp}` on potentials), and
nothing is assumed
about its behaviour in the exterior coordinate.

All fields are PROVED where used (`Annul.rayData`). `K_*`, `φ_*`, `Θ_*`, `conj`, `A_an`,
`A_circle`: polynomial-like maps and the external map,
Douady–Hubbard; `φ_inf` is the normalization `φ(∞) = ∞`. `A_exp`: the external map expands some
metric of the circle
([DH85, Chapter I], Section 3.3 of the paper), so an iterate has derivative `> 1`. `z_*`: a
repelling fixed
point of `F^m`. `R_*`, `ρ_*`: external rays are disjoint simple arcs, those landing at `z` are
permuted by `F^m`
near `z` (Milnor 2000; `a` depends on how the rays are numbered), `ρ` runs along `R 0`, lands at
`z`, and `R 0` has no
other points near `z` (points with potential bounded below are not near `z`). -/
structure RayData (F Θ φ A : ℂ → ℂ) (K U : Set ℂ) (z lam : ℂ) (ρ : ℝ → ℂ) (R : ℤ → Set ℂ)
    (m p : ℕ) (a : ℤ) : Prop where
  F_diff : Differentiable ℂ F
  U_open : IsOpen U
  K_sub : K ⊆ U
  K_inv : ∀ u ∈ K, F u ∈ K
  K_back : ∀ u ∈ U, F u ∈ K → u ∈ K
  φ_diff : DifferentiableOn ℂ φ {w | 1 < ‖w‖}
  φ_notMem : ∀ w : ℂ, 1 < ‖w‖ → φ w ∉ K
  φ_bdd : ∃ B : ℝ, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → ‖φ w‖ ≤ B
  φ_inf : Tendsto φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)
  Θ_norm : ∀ u ∉ K, 1 < ‖Θ u‖
  Θ_φ : ∀ w : ℂ, 1 < ‖w‖ → Θ (φ w) = w
  φ_Θ : ∀ u ∉ K, φ (Θ u) = u
  conj : ∀ u ∈ U \ K, A (Θ u) = Θ (F u)
  A_an : ∀ w : ℂ, ‖w‖ = 1 → AnalyticAt ℂ A w
  A_circle : ∀ w : ℂ, ‖w‖ = 1 → ‖A w‖ = 1
  A_exp : ∃ N : ℕ, ∀ w : ℂ, ‖w‖ = 1 → 1 < ‖deriv A^[N] w‖
  z_mem : z ∈ K
  z_fix : F^[m] z = z
  z_deriv : HasDerivAt F^[m] lam z
  lam_gt : 1 < ‖lam‖
  p_pos : 0 < p
  coprime : IsCoprime a (p : ℤ)
  R_per : ∀ j, R (j + p) = R j
  R_disj : ∀ i j, ¬ (p : ℤ) ∣ i - j → Disjoint (R i) (R j)
  R_perm : ∀ j, ∀ᶠ u in 𝓝 z, (u ∈ R j ↔ F^[m] u ∈ R (j + a))
  ρ_cont : ContinuousOn ρ (Ici 0)
  ρ_inj : InjOn ρ (Ici 0)
  ρ_out : ∀ t ≥ 0, ρ t ∉ K
  ρ_ray : ∀ t ≥ 0, ρ t ∈ R 0
  ρ_dyn : ∀ t ≥ 0, F^[m * p] (ρ (t + 1)) = ρ t
  ρ_land : Tendsto ρ atTop (𝓝 z)
  ρ_germ : ∀ T : ℝ, ∀ᶠ u in 𝓝 z, u ∈ R 0 → ∃ t ≥ T, u = ρ t

section
variable {F Θ φ A : ℂ → ℂ} {K U : Set ℂ} {z lam : ℂ} {ρ : ℝ → ℂ} {R : ℤ → Set ℂ} {m p : ℕ} {a : ℤ}

/-- If `|B'| > 1` on the circle, the same holds for the iterates. -/
lemma one_lt_deriv_iterate {B : ℂ → ℂ} (hB : ∀ w : ℂ, ‖w‖ = 1 → AnalyticAt ℂ B w)
    (hB1 : ∀ w : ℂ, ‖w‖ = 1 → ‖B w‖ = 1) (h : ∀ w : ℂ, ‖w‖ = 1 → 1 < ‖deriv B w‖) (n : ℕ)
    {w : ℂ} (hw : ‖w‖ = 1) : 1 < ‖deriv B^[n + 1] w‖ := by
  induction n with
  | zero => simpa using h w hw
  | succ n ih =>
    obtain ⟨h1, h2⟩ := iterate_circle hB hB1 (n + 1) hw
    rw [Function.iterate_succ', deriv_comp _ (hB _ h2).differentiableAt h1.differentiableAt,
      norm_mul]
    exact one_lt_mul_of_lt_of_le (h _ h2) ih.le

lemma RayData.mp_pos (H : RayData F Θ φ A K U z lam ρ R m p a) : 0 < m * p := by
  rcases Nat.eq_zero_or_pos (m * p) with h | h
  · have := H.ρ_dyn 0 le_rfl
    rw [h, Function.iterate_zero, id] at this
    have := H.ρ_inj (by simp) (by simp) this
    norm_num at this
  · exact h

lemma RayData.deriv_ne (H : RayData F Θ φ A K U z lam ρ R m p a) {w : ℂ} (hw : ‖w‖ = 1) :
    deriv A w ≠ 0 := by
  obtain ⟨N, hN⟩ := H.A_exp
  intro h0
  have h1 := hN w hw
  rcases N with - | N
  · simp at h1
  · rw [Function.iterate_succ, deriv_comp _ (iterate_circle H.A_an H.A_circle N
      (H.A_circle w hw)).1.differentiableAt (H.A_an w hw).differentiableAt, h0] at h1
    simp at h1; linarith

/-- Near `z`, off `K`, the exterior coordinate conjugates `F^n` to `A^n`. -/
lemma RayData.conj_iterate (H : RayData F Θ φ A K U z lam ρ R m p a) (n : ℕ) :
    ∀ᶠ u in 𝓝 z, u ∉ K → F^[n] u ∉ K ∧ Θ (F^[n] u) = A^[n] (Θ u) := by
  induction n with
  | zero => exact Eventually.of_forall fun u hu => ⟨hu, rfl⟩
  | succ n ih =>
    have hz : F^[n] z ∈ K := by
      clear ih
      induction n with
      | zero => exact H.z_mem
      | succ n ih => rw [Function.iterate_succ_apply']; exact H.K_inv _ ih
    have hU : ∀ᶠ u in 𝓝 z, F^[n] u ∈ U :=
      (H.F_diff.continuous.iterate n).continuousAt.eventually (H.U_open.mem_nhds (H.K_sub hz))
    filter_upwards [ih, hU] with u h1 h2 hu
    obtain ⟨h3, h4⟩ := h1 hu
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h4]
    exact ⟨fun h => h3 (H.K_back _ h2 h), (H.conj _ ⟨h2, h3⟩).symm⟩

/--
**Lemma 3.5(a)** of [Jas26b]: in the exterior coordinate the ray converges to a point `y` of the
circle, fixed by
`A^{mp}`. -/
theorem RayData.lemma_3_5a (H : RayData F Θ φ A K U z lam ρ R m p a) :
    ∃ y : ℂ, ‖y‖ = 1 ∧ A^[m * p] y = y ∧ Tendsto (fun t => Θ (ρ t)) atTop (𝓝 y) :=
  by
  obtain ⟨N, hN⟩ := H.A_exp
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have := hN 1 (by simp); simp at this
    · exact h
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero H.mp_pos.ne'
  have hAN := fun w hw => iterate_circle H.A_an H.A_circle N (w := w) hw
  obtain ⟨c, hc, r, hr, hG⟩ :=
    expanding_near_circle (G := (A^[N])^[m * p])
      (fun w hw =>
        (iterate_circle (fun w hw => (hAN w hw).1) (fun w hw => (hAN w hw).2) _ hw).1)
      (fun w hw => by
        rw [hn]
        exact
          one_lt_deriv_iterate (fun w hw => (hAN w hw).1) (fun w hw => (hAN w hw).2) hN n
            hw)
  have ts : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  obtain ⟨T, hT⟩ :=
    eventually_atTop.1
      ((eventually_ge_atTop (0 : ℝ)).and
        ((H.ρ_land.comp ts).eventually (H.conj_iterate (m * p))))
  have hT0 : 0 ≤ T := (hT T le_rfl).1
  have hstep : ∀ t ≥ T, A^[m * p] (Θ (ρ (t + 1))) = Θ (ρ t) := fun t ht =>
    by
    have h0 := (hT t ht).1
    have h1 := ((hT t ht).2 (H.ρ_out _ (by linarith : (0 : ℝ) ≤ t + 1))).2
    simp only [Function.comp] at h1
    rw [← h1, H.ρ_dyn t h0]
  have hstepk : ∀ k : ℕ, ∀ t ≥ T, (A^[m * p])^[k] (Θ (ρ (t + k))) = Θ (ρ t) :=
    by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro t ht
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      rw [Function.iterate_succ_apply,
        show t + ((k + 1 : ℕ) : ℝ) = t + k + 1 by push_cast; ring, hstep _ (by linarith),
        ih t ht]
  have hcont : ContinuousOn (fun t => Θ (ρ t)) (Ici T) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := Θ)
      (continuousAt_inverse H.φ_diff H.Θ_norm H.Θ_φ H.φ_Θ (H.ρ_out t (hT0.trans ht)))
      ((H.ρ_cont t (hT0.trans ht)).mono (Ici_subset_Ici.2 hT0))
  have hnorm : Tendsto (fun t => ‖Θ (ρ t)‖) atTop (𝓝 1) :=
    by
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨T', hT'⟩ :=
      eventually_atTop.1
        ((eventually_ge_atTop (0 : ℝ)).and
          (H.ρ_land.eventually
            (norm_near_one H.φ_diff.continuousOn H.φ_notMem H.φ_inf H.φ_Θ H.z_mem hε)))
    refine ⟨T', fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hT' t ht.le
    have h3 := h2 (H.ρ_out t h1)
    have h4 := H.Θ_norm _ (H.ρ_out t h1)
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  obtain ⟨y, hy, hlim⟩ :=
    converges_of_expanding hc hr hG hcont hnorm (τ := N) (by exact_mod_cast hN0) fun t ht =>
      by rw [← Function.iterate_mul, mul_comm, Function.iterate_mul]; exact hstepk N t ht
  refine ⟨y, hy, ?_, hlim⟩
  have h1 :=
    (iterate_circle H.A_an H.A_circle (m * p) hy).1.continuousAt.tendsto.comp (hlim.comp ts)
  refine tendsto_nhds_unique h1 (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (hstep t ht).symm

/-- All of `CycleData` follows: Lemma 3.5(a), and `D > 1`. -/
theorem RayData.exists_cycleData (H : RayData F Θ φ A K U z lam ρ R m p a) :
    ∃ (y : ℂ) (T : ℝ), CycleData F Θ φ A K U z lam y (fun t => Θ (ρ (t + T))) R m p a :=
  by
  obtain ⟨y, hy, hfix, hlim⟩ := H.lemma_3_5a
  have ts : ∀ s : ℝ, Tendsto (fun t : ℝ => t + s) atTop atTop := fun s =>
    tendsto_atTop_add_const_right atTop s tendsto_id
  obtain ⟨T, hT⟩ :=
    eventually_atTop.1
      ((eventually_ge_atTop (0 : ℝ)).and
        ((H.ρ_land.comp (ts 1)).eventually (H.conj_iterate (m * p))))
  have hT0 : 0 ≤ T := (hT T le_rfl).1
  have hφ : ∀ t ≥ 0, φ (Θ (ρ (t + T))) = ρ (t + T) := fun t ht =>
    H.φ_Θ _ (H.ρ_out _ (add_nonneg ht hT0))
  refine
    ⟨y, T, H.F_diff, H.U_open, H.K_sub, H.K_inv, H.K_back, H.φ_diff, H.φ_notMem, H.φ_bdd,
      H.Θ_norm, H.Θ_φ, H.φ_Θ, H.conj, H.A_an, H.A_circle, H.z_mem, H.z_fix, H.z_deriv,
      H.lam_gt, H.p_pos, H.coprime, H.R_per, H.R_disj, H.R_perm, hy, fun t ht => ?_,
      fun t ht => H.Θ_norm _ (H.ρ_out _ (add_nonneg ht hT0)), fun t ht => ?_, fun t ht =>
      ?_, hlim.comp (ts T), ?_, ?_⟩
  · have ht' : (0 : ℝ) ≤ t + T := add_nonneg ht hT0
    have h1 : ContinuousWithinAt (fun t => ρ (t + T)) (Ici 0) t :=
      ContinuousWithinAt.comp (g := ρ) (t := Ici 0) (H.ρ_cont _ ht') (by fun_prop)
        fun s (hs : 0 ≤ s) => add_nonneg hs hT0
    exact
      ContinuousAt.comp_continuousWithinAt (g := Θ)
        (continuousAt_inverse H.φ_diff H.Θ_norm H.Θ_φ H.φ_Θ (H.ρ_out _ ht')) h1
  · rw [hφ t ht]; exact H.ρ_ray _ (add_nonneg ht hT0)
  · have h0 : (0 : ℝ) ≤ t + T := add_nonneg ht hT0
    have h1 :=
      ((hT (t + T) (by linarith [show (0 : ℝ) ≤ t from ht])).2
          (H.ρ_out _ (by linarith : (0 : ℝ) ≤ t + T + 1))).2
    simp only [Function.comp] at h1 ⊢
    rw [show t + 1 + T = t + T + 1 by ring, ← h1, H.ρ_dyn _ h0]
  · refine (H.ρ_land.comp (ts T)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hφ t ht).symm
  · obtain ⟨N, hN⟩ := H.A_exp
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero H.mp_pos.ne'
    have hAN := fun w hw => iterate_circle H.A_an H.A_circle N (w := w) hw
    have h1 :=
      one_lt_deriv_iterate (fun w hw => (hAN w hw).1) (fun w hw => (hAN w hw).2) hN n hy
    have h2 :=
      (HasDerivAt.iterate y
          (iterate_circle H.A_an H.A_circle (m * p) hy).1.differentiableAt.hasDerivAt hfix
          N).deriv
    rw [← Function.iterate_mul, ← Nat.succ_eq_add_one, ← hn, mul_comm, Function.iterate_mul,
      h2, norm_pow] at h1
    by_contra hcon
    exact absurd h1 (not_lt.2 (pow_le_one₀ (norm_nonneg _) (not_lt.1 hcon)))

/-- `χ` is the inverse of the linearizing coordinate of `F^m` at `z`, normalized by `χ' (0) = 1`. -/
def IsKoenigs (F : ℂ → ℂ) (m : ℕ) (z lam : ℂ) (χ : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ χ 0 ∧ χ 0 = z ∧ HasDerivAt χ 1 0 ∧ ∀ᶠ v in 𝓝 0, F^[m] (χ v) = χ (lam * v)

lemma RayData.exists_koenigs (H : RayData F Θ φ A K U z lam ρ R m p a) :
    ∃ χ, IsKoenigs F m z lam χ :=
  koenigs_inverse ((H.F_diff.iterate m).analyticAt z) H.z_fix H.z_deriv H.lam_gt

/-- The rays `R 0, …, R (p-1)` land at `z` in counterclockwise order. -/
def RaysCcw (F : ℂ → ℂ) (m p : ℕ) (z lam : ℂ) (R : ℤ → Set ℂ) : Prop :=
  ∃ χ, IsKoenigs F m z lam χ ∧ CcwOrder p fun j => linRay χ (lam ^ p) (R j)

/--
The rays in the linearizing plane: disjoint, permuted by `λ`, and `R 0` a simple periodic arc.
-/
lemma RayData.linear (H : RayData F Θ φ A K U z lam ρ R m p a) {χ : ℂ → ℂ}
    (hχ : IsKoenigs F m z lam χ) :
    (∀ i j,
        ¬(p : ℤ) ∣ i - j → Disjoint (linRay χ (lam ^ p) (R i)) (linRay χ (lam ^ p) (R j))) ∧
      (∀ j v, v ∈ linRay χ (lam ^ p) (R j) ↔ lam * v ∈ linRay χ (lam ^ p) (R (j + a))) ∧
        ∃ (s : ℝ → ℂ) (ν : ℂ),
          Per s ν ∧
            (Function.Injective fun t => exp (s t)) ∧
              linRay χ (lam ^ p) (R 0) = (range fun t => exp (s t)) ∧ exp ν = lam ^ p :=
  by
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  have hκ1 : 1 < ‖lam ^ p‖ := by rw [norm_pow]; exact one_lt_pow₀ H.lam_gt H.p_pos.ne'
  have hκ : ‖(lam ^ p)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hκ1
  refine ⟨fun i j hij => ?_, fun j v => ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v h5 h6
    obtain ⟨k, h7, h8⟩ := (Filter.Eventually.and h5 h6).exists
    exact Set.disjoint_left.1 (H.R_disj i j hij) h7 h8
  · have t0 : Tendsto (fun k : ℕ => ((lam ^ p)⁻¹) ^ k * v) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hκ).mul_const v
    refine eventually_congr ?_
    filter_upwards [t0.eventually h4,
      ((h1.tendsto h2).comp t0).eventually (H.R_perm j)] with k a1 a2
    simp only [Function.comp] at a2
    rw [a2, a1]; congr! 2; ring
  · obtain ⟨ψ, p1, p2, -, p4, p5⟩ := exists_local_inverse h1 h2 h3 one_ne_zero
    have tψ := p1.tendsto p2
    have hL : LinCoord F m z lam ψ χ :=
      by
      refine ⟨p1, p2, h1, h2, p5, ?_⟩
      have tl : Tendsto (fun u => lam * ψ u) (𝓝 z) (𝓝 0) := by simpa using tψ.const_mul lam
      filter_upwards [p5, tψ.eventually h4, tl.eventually p4] with u a1 a2 a3
      rw [a1] at a2
      rw [a2, a3]
    exact
      exists_per hκ1 p1 h2 p5 p4 (h1.tendsto h2) (hL.iterate H.F_diff.continuous H.z_fix p)
        H.ρ_cont H.ρ_inj (fun t ht h => H.ρ_out t ht (h ▸ H.z_mem)) H.ρ_dyn H.ρ_land H.ρ_ray
        H.ρ_germ

/--
**Proposition 3.7** of [Jas26b] with `C = 24π + 2`, from accepted facts on the rays and the bound
of Lemma 3.4 on
the circle; the rays are numbered counterclockwise, so `a/p` is the rotation number. -/
theorem RayData.prop_3_7 (H : RayData F Θ φ A K U z lam ρ R m p a)
    (hc : RaysCcw F m p z lam R) :
    ∃ y : ℂ,
      ‖y‖ = 1 ∧
        A^[m * p] y = y ∧
          Tendsto (fun t => Θ (ρ t)) atTop (𝓝 y) ∧
            ∃ D : ℝ,
              deriv A^[m * p] y = D ∧
                1 < D ∧
                  (∃ (ν : ℂ) (k : ℤ),
                      ν = p * (log lam + 2 * π * I * k) - 2 * π * I * a ∧
                        ‖ν‖ ^ 2 ≤ 2 * Real.log ‖lam‖ * Real.log D) ∧
                    ∀ L : ℝ,
                      (∀ w : ℂ, ‖w‖ = 1 → Real.log ‖deriv A w‖ ≤ (12 * π + 1) * (1 + L)) →
                        ‖lam - exp (2 * π * I * (a / p))‖ ≤
                          Real.exp ((24 * π + 2) * m * (1 + L) / p) - 1 :=
  by
  obtain ⟨χ, ⟨h1, h2, h3, h4⟩, h5⟩ := hc
  obtain ⟨y, T, C⟩ := H.exists_cycleData
  obtain ⟨y', hy', hf', hl'⟩ := H.lemma_3_5a
  have hyy : y = y' :=
    tendsto_nhds_unique C.γ_lim
      (hl'.comp (tendsto_atTop_add_const_right atTop T tendsto_id))
  obtain ⟨g1, g2, g3, g4⟩ := C.prop_3_7 h1 h2 h3 h4 h5 rfl
  subst hyy
  exact
    ⟨y, hy', hf', hl', _, g1, g2, g3, fun L hL =>
      g4 L (fun w hw => norm_pos_iff.2 (H.deriv_ne hw)) hL⟩

end

/-! ## 6. Proposition 3.8 -/

/-- `L` is an upper bound for the length `𝓛` of Definition 3.2: for every `L' > L` there is a
strip of width `2π²/L'` around
`K`, winding once, that ends at `K`. By (3.1) of the paper (uniformization, PROVED where used
(`Annul.loopBound`)) `𝓛` itself has this property: the
cyclic cover of `ℂ \ (K ∪ E)` is a strip of width `2π²/𝓛`, all of `Re s > 0` if `𝓛 = 0`. -/
def LoopBound (K E V : Set ℂ) (Θ : ℂ → ℂ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ L' > L, ∃ q g, MLC.Harnack.Annulus K E V Θ q g (2 * π ^ 2 / L')

/-- The conclusion of Proposition 3.1 for the return `f` (a polynomial), as used in Proposition
3.7: there are a small
filled Julia set `K` of `f` with loop length at most `L` and a point `z ∈ K` of a cycle, fixed by
`f^m` with multiplier `μ`,
`|μ| > 1`, at which `p` rays land, permuted by `f^m` with rotation number `a/p`. PROVED where used
(`Annul.smallJulia_of`): (a) is Douady–Hubbard and
McMullen; (b), (c) are Milnor 2000 with the paper's short argument that the cycle meets `K`, which
is NEW but routine. -/
def SmallJulia (f : Polynomial ℂ) (m p : ℕ) (a : ℤ) (μ : ℂ) (L : ℝ) : Prop :=
  ∃ (K E V V' U : Set ℂ) (Θ φ A B : ℂ → ℂ) (ϱ : ℝ) (z : ℂ) (ρ : ℝ → ℂ) (R : ℤ → Set ℂ),
    MLC.Harnack.Return f K E V V' Θ A B ϱ ∧ LoopBound K E V Θ L ∧
      RayData (fun w => f.eval w) Θ φ A K U z μ ρ R m p a ∧ RaysCcw (fun w => f.eval w) m p z μ R

theorem SmallJulia.bound {f : Polynomial ℂ} {m p : ℕ} {a : ℤ} {μ : ℂ} {L : ℝ}
    (h : SmallJulia f m p a μ L) :
    ‖μ - exp (2 * π * I * (a / p))‖ ≤ Real.exp ((24 * π + 2) * m * (1 + L) / p) - 1 :=
  by
  obtain ⟨K, E, V, V', U, Θ, φ, A, B, ϱ, z, ρ, R, Q, ⟨hL0, hL⟩, H, hc⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := H.prop_3_7 hc
  have hcont : Continuous fun L' : ℝ => Real.exp ((24 * π + 2) * m * (1 + L') / p) - 1 := by
    fun_prop
  refine ge_of_tendsto (hcont.continuousWithinAt (s := Ioi L) (x := L)) ?_
  filter_upwards [self_mem_nhdsWithin] with L' hL'
  obtain ⟨q, g, Ann⟩ := hL L' hL'
  exact h L' fun w hw => MLC.Harnack.lemma_3_4_of_annulus Q (hL0.trans_lt hL') Ann hw

/-- `e(t) = exp (2πi t)`. -/
noncomputable def e (t : ℝ) : ℂ := exp (2 * π * I * t)

/--
**Proposition 3.8** of [Jas26b], inequality (1.1), with `C = 24π + 2`. `F = fⁿ` and `F⁻ = f^{n₋}`
are the returns of `H` and
of its parent, `t = a/p`, and `μ` is the multiplier at `c`. At the root `μ = e(t)`; at the other
points of the copy
Proposition 3.1(b), (c) gives `SmallJulia F 1 p a μ 𝓛` and `SmallJulia F⁻ k p a μ 𝓛⁻`. -/
theorem prop_3_8 :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (F Fm : Polynomial ℂ) (k p : ℕ) (a : ℤ) (t : ℝ) (μ : ℂ) (L Lm : ℝ),
          t = a / p →
            0 ≤ L →
              0 ≤ Lm →
                ((μ = e t ∨ SmallJulia F 1 p a μ L) →
                    ‖μ - e t‖ ≤ Real.exp (C * (1 + L) / p) - 1) ∧
                  ((μ = e t ∨ SmallJulia Fm k p a μ Lm) →
                    ‖μ - e t‖ ≤ Real.exp (C * k * (1 + Lm) / p) - 1) :=
  by
  refine ⟨24 * π + 2, by positivity, fun F Fm k p a t μ L Lm ht hL hLm => ?_⟩
  have hroot : ∀ x : ℝ, 0 ≤ x → μ = e t → ‖μ - e t‖ ≤ Real.exp x - 1 := fun x hx h => by
    rw [h, sub_self, norm_zero, sub_nonneg]; exact Real.one_le_exp hx
  have he : e t = exp (2 * π * I * (a / p)) := by rw [e, ht]; push_cast; rfl
  constructor
  · rintro (h | h)
    · exact hroot _ (by positivity) h
    · have := h.bound
      rw [he]; simpa using this
  · rintro (h | h)
    · exact hroot _ (by positivity) h
    · rw [he]; exact h.bound

/-! ## 7. Section 13: the exponent at the records -/

/-- `B_δ = B + 1/δ` with `B = exp √(log (10 p))` (Section 7.1). -/
noncomputable def Bd (p : ℕ) (δ : ℝ) : ℝ := Real.exp (√(Real.log (10 * p))) + 1 / δ

/--
The conclusion of Proposition 12.1 (NEW) at one parameter `c`, for a component with multiplier `μ`
at `c` and a
unit number `ζ`: if `1/p ≤ δ ≤ 1`, `|1 - ζ| ≥ δ` and `|μ - ζ| < B_δ^{-C⋆}`, then `𝓛 ≤ B_δ^{C⋆}`.
-/
def LengthBound (p : ℕ) (Cs : ℝ) (ζ μ : ℂ) (L : ℝ) : Prop :=
  ∀ δ : ℝ, 1 / p ≤ δ → δ ≤ 1 → δ ≤ ‖1 - ζ‖ → ‖μ - ζ‖ < Bd p δ ^ (-Cs) → L ≤ Bd p δ ^ Cs

/-- The same for the parent `P` of `H`, as used in Section 13: `𝓛⁻ = 0` if `P` is the main
cardioid. Otherwise `H` is
attached to `P` at `t'`, with denominator `k`, and if `|μ - 1| < r₁` then by (2.4) and (2.2) (NEW)
the multiplier of `P`
is `μ' = e(t') exp(Z/k²)` with `|Z| ≤ 2 |1 - μ|`, and Proposition 12.1 applies to `P` at `e(t')`. -/
def ParentBound (p : ℕ) (Cs r₁ : ℝ) (k : ℕ) (μ : ℂ) (Lm : ℝ) : Prop :=
  Lm = 0 ∨ (‖μ - 1‖ < r₁ → ∃ (t' : ℝ) (Z : ℂ), 1 / k ≤ |t'| ∧ |t'| ≤ 1 / 2 ∧ ‖Z‖ ≤ 2 * ‖1 - μ‖ ∧
    LengthBound p Cs (e t') (e t' * exp (Z / k ^ 2)) Lm)

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e, show (2 * π * I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

lemma norm_one_sub_e (t : ℝ) : ‖1 - e t‖ = 2 * |Real.sin (π * t)| := by
  rw [norm_sub_rev, e, show (2 * π * I * t : ℂ) = I * ((2 * π * t : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  congr 3; ring

/-- `|1 - e(x)| ≥ 4|x|` for `|x| ≤ 1/2`. -/
lemma four_mul_le (t : ℝ) (ht : |t| ≤ 1 / 2) : 4 * |t| ≤ ‖1 - e t‖ := by
  have hpi := Real.pi_pos
  have h1 : |Real.sin (π * t)| = Real.sin (π * |t|) := by
    rw [← abs_of_pos hpi, ← abs_mul, abs_of_pos hpi]
    refine Real.abs_sin_eq_sin_abs_of_abs_le_pi ?_
    rw [abs_mul, abs_of_pos hpi]; nlinarith
  have h2 := Real.mul_le_sin (x := π * |t|) (by positivity) (by nlinarith)
  rw [norm_one_sub_e, h1]
  have h3 : 2 / π * (π * |t|) = 2 * |t| := by field_simp
  linarith

lemma norm_one_sub_e_le (t : ℝ) : ‖1 - e t‖ ≤ 2 * π * |t| := by
  have hpi := Real.pi_pos
  have := Real.abs_sin_le_abs (x := π * t)
  rw [abs_mul, abs_of_pos hpi] at this
  rw [norm_one_sub_e]; linarith

/-- The inequalities "for large `p`" of Section 13, with `b = 1/(10 C⋆)`, `θ = b/(3 C⋆)`. -/
lemma exists_large_p {Cs r₁ : ℝ} (hCs : 1 ≤ Cs) (hr₁ : 0 < r₁) :
    ∃ p₀ : ℕ,
      2 ≤ p₀ ∧
        ∀ p : ℕ,
          p₀ ≤ p →
            Real.exp (√(Real.log (10 * p))) ≤ (p : ℝ) ^ (1 / (30 * Cs ^ 2)) ∧
              (p : ℝ) ^ (-(1 / 4) : ℝ) / 2 < 2 ^ (-Cs) * (p : ℝ) ^ (-(1 / 10) : ℝ) ∧
                8 * (p : ℝ) ^ (-(1 / (10 * Cs))) < r₁ ∧
                  16 * (p : ℝ) ^ (-(1 / (10 * Cs))) ≤ 1 ∧
                    32 * (p : ℝ) ^ (-(1 / (10 * Cs))) <
                      2 ^ (-Cs) * (p : ℝ) ^ (-(1 / (30 * Cs))) :=
  by
  have hCs0 : 0 < Cs := by linarith
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hz :
    ∀ (x : ℝ), 0 < x → ∀ c : ℝ, Tendsto (fun p : ℕ => c * (p : ℝ) ^ (-x)) atTop (𝓝 0) :=
    fun x hx c => by simpa using ((tendsto_rpow_neg_atTop hx).comp hnat).const_mul c
  set θ := 1 / (30 * Cs ^ 2)
  have hθ : 0 < θ := by positivity
  have h2 : (0 : ℝ) < 2 ^ (-Cs) := by
    positivity
      -- `√(log 10 p) ≤ θ log p`
  have e1 : ∀ᶠ p : ℕ in atTop, Real.exp (√(Real.log (10 * p))) ≤ (p : ℝ) ^ θ :=
    by
    have hl : Tendsto (fun p : ℕ => Real.log p) atTop atTop :=
      Real.tendsto_log_atTop.comp hnat
    filter_upwards [hl.eventually_ge_atTop (Real.log 10),
      hl.eventually_ge_atTop (2 / θ ^ 2), eventually_ge_atTop 1] with p h3 h4 h5
    have hp : (0 : ℝ) < p := by exact_mod_cast h5
    rw [Real.rpow_def_of_pos hp, Real.exp_le_exp]
    have h6 : 0 < Real.log p := lt_of_lt_of_le (by positivity) h4
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [Real.log_mul (by norm_num) hp.ne']
    rw [div_le_iff₀ (by positivity)] at h4
    nlinarith
  obtain ⟨p₀, h⟩ :=
    eventually_atTop.1
      (e1.and
        (((hz (3 / 20) (by norm_num) (1 / 2)).eventually (gt_mem_nhds h2)).and
          (((hz _ (by positivity : 0 < 1 / (10 * Cs)) 8).eventually (gt_mem_nhds hr₁)).and
            (((hz _ (by positivity : 0 < 1 / (10 * Cs)) 16).eventually
                  (ge_mem_nhds one_pos)).and
              ((hz _ (by positivity : 0 < 1 / (15 * Cs)) 32).eventually
                (gt_mem_nhds h2))))))
  refine ⟨max p₀ 2, le_max_right _ _, fun p hp => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h p ((le_max_left _ _).trans hp)
  have hp0 : (0 : ℝ) < p := by
    exact_mod_cast lt_of_lt_of_le two_pos ((le_max_right _ _).trans hp)
  refine ⟨a1, ?_, a3, a4, ?_⟩
  · have e2 :
      (p : ℝ) ^ (-(1 / 4) : ℝ) / 2 =
        1 / 2 * (p : ℝ) ^ (-(3 / 20) : ℝ) * (p : ℝ) ^ (-(1 / 10) : ℝ) :=
      by rw [mul_assoc, ← Real.rpow_add hp0]; norm_num; ring
    rw [e2]; gcongr
  · have e2 :
      32 * (p : ℝ) ^ (-(1 / (10 * Cs))) =
        32 * (p : ℝ) ^ (-(1 / (15 * Cs))) * (p : ℝ) ^ (-(1 / (30 * Cs))) :=
      by rw [mul_assoc, ← Real.rpow_add hp0]; congr 2; field_simp; norm_num
    rw [e2]; gcongr

/-! ## 8. The inequality in `FirstStep` -/

/-- The `n`-th iterate of `z² + c`, as a polynomial. -/
noncomputable def quad (c : ℂ) (n : ℕ) : Polynomial ℂ :=
  (Polynomial.X ^ 2 + Polynomial.C c).comp^[n] Polynomial.X

lemma quad_eval (c : ℂ) (n : ℕ) (w : ℂ) : (quad c n).eval w = (fun x => x ^ 2 + c)^[n] w := by
  rw [quad, Polynomial.iterate_comp_eval]; simp

/-!
## 9. The Chebyshev example with `p = 2`

Here `F = w² - 2` and `K = [-2, 2]`. The rays of angles `1/3` and `2/3` land at `z = -1`.

`φ w = w + 1/w`, `A w = w²`, `λ = -2`, `a = 1`. The rays are exchanged by `F`. -/

namespace Chebyshev

/-- The segment `[-2, 2]`. -/
def K : Set ℂ := {u | u.im = 0 ∧ |u.re| ≤ 2}

/-- The Joukowski map. -/
noncomputable def φ (w : ℂ) : ℂ := w + w⁻¹

open Classical in
/-- Its inverse off `K`. -/
noncomputable def Θ (u : ℂ) : ℂ := if h : ∃ w : ℂ, 1 < ‖w‖ ∧ φ w = u then h.choose else 0

lemma φ_im (w : ℂ) : (φ w).im = w.im * (1 - (‖w‖ ^ 2)⁻¹) := by
  simp only [φ, add_im, inv_im, ← Complex.sq_norm]; ring

lemma φ_re (w : ℂ) : (φ w).re = w.re * (1 + (‖w‖ ^ 2)⁻¹) := by
  simp only [φ, add_re, inv_re, ← Complex.sq_norm]; ring

lemma φ_notMem {w : ℂ} (hw : 1 < ‖w‖) : φ w ∉ K :=
  by
  rintro ⟨h1, h2⟩
  have h3 : (‖w‖ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hw two_ne_zero)
  rw [φ_im] at h1
  have h4 : w.im = 0 := (mul_eq_zero.1 h1).resolve_right (by linarith)
  have h5 : ‖w‖ ^ 2 = w.re ^ 2 := by rw [Complex.sq_norm, normSq_apply, h4]; ring
  have h6 : ‖w‖ = |w.re| := by
    rw [← abs_of_nonneg (norm_nonneg w)]
    exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h5
  rw [φ_re, abs_mul, ← h6, abs_of_pos (by positivity)] at h2
  have h7 : ‖w‖ * (1 + (‖w‖ ^ 2)⁻¹) = ‖w‖ + ‖w‖⁻¹ := by field_simp
  rw [h7] at h2
  have h8 : 0 < (‖w‖ - 1) ^ 2 / ‖w‖ :=
    by
    have : 0 < ‖w‖ - 1 := by linarith
    positivity
  have h9 : (‖w‖ - 1) ^ 2 / ‖w‖ = ‖w‖ + ‖w‖⁻¹ - 2 := by field_simp; ring
  linarith

lemma φ_inj {w v : ℂ} (hw : 1 < ‖w‖) (hv : 1 < ‖v‖) (h : φ w = φ v) : w = v := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv; linarith
  simp only [φ] at h
  field_simp at h
  have h1 : (w - v) * (w * v - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · have := congrArg norm (sub_eq_zero.1 h2)
    rw [norm_mul, norm_one] at this
    nlinarith

lemma exists_φ {u : ℂ} (hu : u ∉ K) : ∃ w : ℂ, 1 < ‖w‖ ∧ φ w = u := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 2 - 4) (n := 2) two_pos
  have key : ∀ w v : ℂ, w * v = 1 → w + v = u → 1 ≤ ‖w‖ → ∃ w : ℂ, 1 < ‖w‖ ∧ φ w = u := by
    intro w v h1 h2 h3
    have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one h1
    have hv : v = w⁻¹ := eq_inv_of_mul_eq_one_right h1
    refine ⟨w, lt_of_le_of_ne h3 fun h4 => hu ?_, by rw [φ, ← hv, h2]⟩
    have h5 : φ w = u := by rw [φ, ← hv, h2]
    constructor
    · rw [← h5, φ_im, ← h4]; norm_num
    · rw [← h5, φ_re, ← h4, abs_mul]
      have := abs_re_le_norm w
      norm_num; linarith
  have h1 : (u + d) / 2 * ((u - d) / 2) = 1 := by linear_combination -hd / 4
  rcases le_total 1 ‖(u + d) / 2‖ with h | h
  · exact key _ _ h1 (by ring) h
  · refine key _ _ (by rw [mul_comm]; exact h1) (by ring) ?_
    by_contra hcon
    push Not at hcon
    have := congrArg norm h1
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg ((u + d) / 2), norm_nonneg ((u - d) / 2)]

lemma Θ_spec {u : ℂ} (hu : u ∉ K) : 1 < ‖Θ u‖ ∧ φ (Θ u) = u := by
  have h := exists_φ hu
  rw [Θ, dite_eq_left h]; exact h.choose_spec

lemma Θ_φ {w : ℂ} (hw : 1 < ‖w‖) : Θ (φ w) = w :=
  φ_inj (Θ_spec (φ_notMem hw)).1 hw (Θ_spec (φ_notMem hw)).2

lemma one_lt_sq {w : ℂ} (hw : 1 < ‖w‖) : 1 < ‖w ^ 2‖ := by
  rw [norm_pow]
  exact one_lt_pow₀ hw two_ne_zero

lemma φ_strict {w : ℂ} (hw : 1 < ‖w‖) : ∃ d, d ≠ 0 ∧ HasStrictDerivAt φ d w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
  refine ⟨1 + -(w ^ 2)⁻¹, fun h => ?_, (hasStrictDerivAt_id w).add (hasStrictDerivAt_inv hw0)⟩
  have h1 : (w ^ 2)⁻¹ = 1 := by linear_combination -h
  have := one_lt_sq hw
  rw [inv_eq_one.1 h1, norm_one] at this
  exact lt_irrefl _ this

lemma φ_diff : DifferentiableOn ℂ φ {w | 1 < ‖w‖} := fun _ hw =>
  (φ_strict hw).choose_spec.2.hasDerivAt.differentiableAt.differentiableWithinAt

lemma φ_inf : Tendsto φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
  by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine
    tendsto_atTop_mono' _ ?_
      (tendsto_atTop_add_const_right _ (-1) (tendsto_norm_cobounded_atTop (E := ℂ)))
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with w hw
  have h1 := norm_sub_le (φ w) w⁻¹
  rw [show φ w - w⁻¹ = w by simp [φ], norm_inv] at h1
  have : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw
  linarith

/-- `exp (2πi/3)`. -/
noncomputable def ω : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- The ray of angle `1/3`, on which `F²` moves the parameter by `1`. -/
noncomputable def ρ (t : ℝ) : ℂ := φ ((Real.exp ((4 : ℝ) ^ (-t)) : ℝ) * ω)

end Chebyshev

end MLC.Bound
