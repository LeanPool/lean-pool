/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.Basic

/-!
# Almost sure convergence of right-continuous supermartingales indexed by `ℝ≥0`

J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer (1979), doi:10.1007/BFb0064907, Theorem 1.17 (p. 12): let `X` be a supermartingale with
`sup_t E(X_t⁻) < ∞`; then `X_t` converges almost surely, as `t ↑ ∞`, to an integrable terminal
variable `X_∞`. Jacod refers to Meyer, VI T 6 (P.-A. Meyer, *Probabilités et potentiel*).

Setting. Time is `ℝ≥0`, the filtration `𝓕` is arbitrary (no usual conditions), `μ` is a finite
measure, and the paths are almost surely right-continuous (`IsRightContinuous`); Jacod's
processes are càdlàg, but only right-continuity is used. The hypothesis `sup_t E(X_t⁻) < ∞` is
`BddAbove (range fun t ↦ ∫ ω, (X t ω)⁻ ∂μ)`, and `X_∞` is Mathlib's `𝓕.limitProcess X μ`, which is
`⨆ t, 𝓕 t`-measurable.

## Main results

* `MeasureTheory.Supermartingale.ae_tendsto_limitProcess_of_isRightContinuous` and
  `MeasureTheory.Supermartingale.integrable_limitProcess_of_isRightContinuous`:
  **Theorem 1.17**, `X_t → X_∞` almost surely, and `X_∞` is integrable.
* `MeasureTheory.Supermartingale.exists_ae_tendsto_of_isRightContinuous`: the same, with `X_∞`
  given as a `⨆ t, 𝓕 t`-measurable integrable function.
* `MeasureTheory.Submartingale.hasLimitProcess_of_isRightContinuous`,
  `MeasureTheory.Submartingale.ae_tendsto_limitProcess_of_isRightContinuous`,
  `MeasureTheory.Submartingale.integrable_limitProcess_of_isRightContinuous`: the submartingale
  form, for a submartingale bounded in `L¹` (`⨆ t, eLpNorm (X t) 1 μ < ∞`, the hypothesis of
  Mathlib's discrete-time `MeasureTheory.Submartingale.ae_tendsto_limitProcess`).
* `MeasureTheory.Submartingale.measure_iInter_iUnion_altSet_eq_zero`: almost surely, a
  submartingale with `E[(X_t - a)⁺]` bounded in `t` makes only finitely many alternations from
  at most `a` to at least `b > a` along a countable set of times, on the whole of `ℝ≥0`.
* `MeasureTheory.Supermartingale.iSup_eLpNorm_lt_top_of_bddAbove_negPart`: a supermartingale with
  `sup_t E(X_t⁻) < ∞` is bounded in `L¹`, since `E|X_t| = E X_t + 2 E X_t⁻ ≤ E X_0 + 2 E X_t⁻`.

## Proof

1. For a finite set `F` of times below `t`, sampled along its increasing enumeration (Tau Ceti's
   `MeasureTheory.Submartingale.comp`), Doob's upcrossing inequality for the `ℕ`-indexed
   submartingale (Mathlib's
   `MeasureTheory.Submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part`), and the
   fact that `m` alternations at times of `F` (the event `alternationEvent X F a b m`) force `m`
   upcrossings, give `(b - a) m P(alternationEvent X F a b m) ≤ E[(X_t - a)⁺] ≤ K`, uniformly in `F`
   and `t`.
2. The events increase with `F`, so their union over the finite subsets of a countable set `D`
   has measure at most `K / ((b - a) m)`; letting `m → ∞`, almost surely `X` does not oscillate
   at infinity along `D` across any rational interval.
3. Along the integers, Mathlib's discrete theorem gives an integrable limit `X_∞`.
4. Pathwise (`IsRightContinuous.tendsto_atTop_of_not_frequently`): if `X_t` did not tend to
   `X_∞`, it would be frequently beyond a rational level on one side of `X_∞`; right-continuity
   moves these times into `D = ℚ≥0`, while the integer times eventually stay on the other side,
   an oscillation excluded by 2.
5. For a supermartingale, apply 1–4 to the submartingale `-X`.

## Implementation notes

The alternation event `ProbabilityTheory.alternationEvent`, the private enumeration `finIdx` and
two private upcrossing lemmas restate `ProbabilityTheory.altSet` and its companions from
`LeanPool.KLS.BrownianMotion.StochasticIntegral.Quasimartingale.MaximalInequality` and
`LeanPool.KLS.BrownianMotion.Auxiliary.Upcrossing`: those modules cannot be imported next to
Tau Ceti's `TauCeti.Probability.Martingale.Crossings.Pathwise`, which declares the same
`MeasureTheory.upcrossingsBefore_congr`.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Theorem 1.17.
* P.-A. Meyer, *Probabilités et potentiel*, Hermann, VI T 6, the reference given by Jacod.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer (1991), Theorem 1.3.15 (the submartingale form, by the same route).
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

/-! ### Pathwise lemmas -/

namespace ProbabilityTheory

open MeasureTheory

section Alternations

variable {ι Ω : Type*} [LinearOrder ι] {X : ι → Ω → ℝ} {F G : Finset ι} {t : ι} {a b : ℝ}
  {m k l : ℕ} {ω : Ω}

variable (X) in
/-- The event that `X` makes `m` alternations from at most `a` to at least `b` at increasing
times of the finite set `F`. This is `ProbabilityTheory.altSet` of
`LeanPool.KLS.BrownianMotion.StochasticIntegral.Quasimartingale.MaximalInequality`. -/
def alternationEvent (F : Finset ι) (a b : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∃ c : ℕ → ι, (∀ i, i + 1 < 2 * m → c i < c (i + 1)) ∧ (∀ i < 2 * m, c i ∈ F)
    ∧ (∀ i < m, X (c (2 * i)) ω ≤ a) ∧ (∀ i < m, b ≤ X (c (2 * i + 1)) ω)}

private lemma altSet_mono (h : F ⊆ G) : alternationEvent X F a b m ⊆ alternationEvent X G a b m :=
  fun _ ⟨c, hc1, hc2, hca, hcb⟩ ↦ ⟨c, hc1, fun i hi ↦ h (hc2 i hi), hca, hcb⟩

/-- The increasing enumeration of `F`, extended by `t` beyond `#F`. -/
private noncomputable def finIdx (F : Finset ι) (t : ι) (k : ℕ) : ι :=
  if h : k < F.card then (F.orderIsoOfFin rfl ⟨k, h⟩ : ι) else t

private lemma finIdx_eq_of_card_le (h : F.card ≤ k) : finIdx F t k = t := by
  rw [finIdx, dite_eq_right (not_lt.2 h)]

private lemma finIdx_le (hF : ∀ s ∈ F, s ≤ t) (k : ℕ) : finIdx F t k ≤ t := by
  unfold finIdx
  split_ifs with h
  · exact hF _ (F.orderIsoOfFin rfl ⟨k, h⟩).property
  · exact le_rfl

private lemma finIdx_lt_finIdx_iff (hk : k < F.card) (hl : l < F.card) :
    finIdx F t k < finIdx F t l ↔ k < l := by
  rw [finIdx, finIdx, dite_eq_left hk, dite_eq_left hl, Subtype.coe_lt_coe,
    OrderIso.lt_iff_lt, Fin.mk_lt_mk]

private lemma finIdx_monotone (hF : ∀ s ∈ F, s ≤ t) : Monotone (finIdx F t) := by
  intro k l hkl
  rcases eq_or_lt_of_le hkl with rfl | hkl
  · exact le_rfl
  rcases lt_or_ge l F.card with h | h
  · exact ((finIdx_lt_finIdx_iff (hkl.trans h) h).2 hkl).le
  · rw [finIdx_eq_of_card_le h]
    exact finIdx_le hF k

private lemma exists_finIdx_eq {s : ι} (hs : s ∈ F) : ∃ k, k < F.card ∧ finIdx F t k = s := by
  obtain ⟨k, hk⟩ := (F.orderIsoOfFin rfl).surjective ⟨s, hs⟩
  exact ⟨k, k.isLt, by rw [finIdx, dite_eq_left k.isLt, Fin.eta, hk]⟩

/-- Mathlib's `MeasureTheory.upcrossingsBefore_lt_of_exists_upcrossing` with the levels reached
rather than crossed (after `LeanPool.KLS.BrownianMotion.Auxiliary.Upcrossing`). -/
private lemma upcrossingsBefore_lt_of_exists_upcrossing' {f : ℕ → Ω → ℝ} {N : ℕ} (hab : a < b)
    {N₁ N₂ : ℕ} (hN₁ : N ≤ N₁) (hN₁' : f N₁ ω ≤ a) (hN₂ : N₁ ≤ N₂) (hN₂' : b ≤ f N₂ ω) :
    upcrossingsBefore a b f N ω < upcrossingsBefore a b f (N₂ + 1) ω := by
  refine lt_of_lt_of_le (Nat.lt_succ_self _) (le_csSup (upperCrossingTime_lt_bddAbove hab) ?_)
  rw [Set.mem_ofPred_eq, upperCrossingTime_succ_eq, Function.hittingBtwn_lt_iff le_rfl]
  refine ⟨N₂, ⟨?_, Nat.lt_succ_self _⟩, hN₂'⟩
  rw [lowerCrossingTime, Function.hittingBtwn_le_iff_of_lt (Nat.lt_succ_self _)]
  refine ⟨N₁, ⟨le_trans ?_ hN₁, hN₂⟩, hN₁'⟩
  by_cases! hN : 0 < N
  · have : upperCrossingTime a b f N (upcrossingsBefore a b f N ω) ω < N :=
      Nat.sSup_mem (upperCrossingTime_lt_nonempty hN) (upperCrossingTime_lt_bddAbove hab)
    rw [upperCrossingTime_eq_upperCrossingTime_of_lt (hN₁.trans (hN₂.trans <| Nat.le_succ _))
      this]
    exact this.le
  · rw [Nat.le_zero] at hN
    rw [hN, upcrossingsBefore_zero, upperCrossingTime_zero, Pi.bot_apply, bot_eq_zero']

/-- `m` alternations at increasing times below `N` force `m` upcrossings before `N`
(after `LeanPool.KLS.BrownianMotion.Auxiliary.Upcrossing`). -/
private lemma le_upcrossingsBefore_of_alternating {f : ℕ → Ω → ℝ} {N : ℕ} (hab : a < b)
    {c : ℕ → ℕ} (hmono : ∀ i, i + 1 < 2 * m → c i < c (i + 1)) (hN : ∀ i < 2 * m, c i < N)
    (ha : ∀ i < m, f (c (2 * i)) ω ≤ a) (hb : ∀ i < m, b ≤ f (c (2 * i + 1)) ω) :
    m ≤ upcrossingsBefore a b f N ω := by
  rcases m with _ | m
  · simp
  have key i : i < m + 1 → i + 1 ≤ upcrossingsBefore a b f (c (2 * i + 1) + 1) ω := by
    induction i with
    | zero =>
      intro h0
      have := upcrossingsBefore_lt_of_exists_upcrossing' (f := f) (ω := ω) (N := 0) hab
        (Nat.zero_le _) (ha 0 h0) (hmono 0 (by omega)).le (hb 0 h0)
      simp only [Nat.mul_zero, Nat.zero_add] at this ⊢
      omega
    | succ i ih =>
      intro hi
      have h2 := upcrossingsBefore_lt_of_exists_upcrossing' (f := f) (ω := ω)
        (N := c (2 * i + 1) + 1) hab (hmono (2 * i + 1) (by omega)) (ha (i + 1) hi)
        (hmono (2 * (i + 1)) (by omega)).le (hb (i + 1) hi)
      have := ih (by omega)
      omega
  exact (key m (by omega)).trans (upcrossingsBefore_mono hab (hN (2 * m + 1) (by omega)) ω)

/-- `m` alternations at times of `F` force `m` upcrossings of the sampled process. -/
private lemma altSet_subset_upcrossingsBefore (hab : a < b) :
    alternationEvent X F a b m ⊆
      {ω | m ≤ upcrossingsBefore a b (fun k ↦ X (finIdx F t k)) F.card ω} := by
  rintro ω ⟨c, hc1, hc2, hca, hcb⟩
  have hex : ∀ i, i < 2 * m → ∃ k, k < F.card ∧ finIdx F t k = c i :=
    fun i hi ↦ exists_finIdx_eq (hc2 i hi)
  choose! c' hc'lt hc'eq using hex
  refine le_upcrossingsBefore_of_alternating hab (c := c') (fun i hi ↦ ?_) hc'lt
    (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rw [← finIdx_lt_finIdx_iff (t := t) (hc'lt i (by omega)) (hc'lt (i + 1) hi),
      hc'eq i (by omega), hc'eq (i + 1) hi]
    exact hc1 i hi
  · simp only [hc'eq (2 * i) (by omega)]
    exact hca i hi
  · simp only [hc'eq (2 * i + 1) (by omega)]
    exact hcb i hi

omit [LinearOrder ι] in
private lemma countable_setOf_finset_coe_subset {T : Set ι} (hT : T.Countable) :
    {F : Finset ι | ↑F ⊆ T}.Countable := by
  have h : {F : Finset ι | ↑F ⊆ T}
      ⊆ (fun F : Finset ι ↦ (F : Set ι)) ⁻¹' {u : Set ι | u.Finite ∧ u ⊆ T} :=
    fun F hF ↦ ⟨F.finite_toSet, hF⟩
  exact ((Set.countable_ofPred_finite_subset hT).preimage Finset.coe_injective).mono h

end Alternations

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- If the path `X · ω` is frequently below `a` and frequently above `b` at times of `D` going to
infinity, then for every `m` it makes `m` alternations from at most `a` to at least `b` at
increasing times of a finite subset of `D`. -/
lemma exists_finset_altSet_of_frequently_atTop {D : Set ℝ≥0} {a b : ℝ} {ω : Ω}
    (ha : ∃ᶠ s in atTop, s ∈ D ∧ X s ω < a) (hb : ∃ᶠ s in atTop, s ∈ D ∧ b < X s ω) (m : ℕ) :
    ∃ F : Finset ℝ≥0, ↑F ⊆ D ∧ ω ∈ alternationEvent X F a b m := by
  rw [frequently_atTop'] at ha hb
  choose fa hfa using ha
  choose fb hfb using hb
  -- Increasing times of `D`, below `a` at even indices and above `b` at odd ones.
  let c : ℕ → ℝ≥0 := fun k ↦ Nat.rec (fa 0) (fun j s ↦ if Even j then fb s else fa s) k
  have hc (k : ℕ) : c (k + 1) = if Even k then fb (c k) else fa (c k) := rfl
  have hstep (k : ℕ) : c k < c (k + 1) ∧ c (k + 1) ∈ D := by
    rw [hc]
    split_ifs
    exacts [⟨(hfb _).1, (hfb _).2.1⟩, ⟨(hfa _).1, (hfa _).2.1⟩]
  refine ⟨(Finset.range (2 * m)).image c, fun s hs ↦ ?_, c, fun i _ ↦ (hstep i).1,
    fun i hi ↦ Finset.mem_image_of_mem c (Finset.mem_range.2 hi), fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · obtain ⟨_ | i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
    exacts [(hfa 0).2.1, (hstep i).2]
  · cases i with
    | zero => exact (hfa 0).2.2.le
    | succ i =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, hc,
        ite_eq_right (Nat.not_even_two_mul_add_one i)]
      exact (hfa _).2.2.le
  · rw [hc, ite_eq_left (even_two_mul i)]
    exact (hfb _).2.2.le

end ProbabilityTheory

namespace IsRightContinuous

variable {f : ℝ≥0 → ℝ} {D : Set ℝ≥0}

/-- A right-continuous function which is frequently in an open set `U` at times going to infinity
is frequently in `U` at times of `D` going to infinity, if `D` meets every interval `(s, u)`. -/
lemma frequently_atTop_mem_and_mem (hf : IsRightContinuous f)
    (hD : ∀ s u, s < u → ∃ d ∈ D, s < d ∧ d < u) {U : Set ℝ} (hU : IsOpen U)
    (h : ∃ᶠ t in atTop, f t ∈ U) : ∃ᶠ s in atTop, s ∈ D ∧ f s ∈ U := by
  rw [frequently_atTop] at h ⊢
  intro T
  obtain ⟨t, htT, htU⟩ := h T
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hf t (hU.mem_nhds htU))
  obtain ⟨d, hdD, htd, hdu⟩ := hD t u htu
  exact ⟨d, htT.trans htd.le, hdD, hu ⟨htd, hdu⟩⟩

/-- **The pathwise step.** Let `f` be right-continuous, `D` a set of times meeting every interval
`(s, u)` and containing `ℕ`, and suppose that `f n → c` along the integers. If `f` does not
oscillate at infinity along `D` across any rational interval `[q, r]`, then `f t → c` as
`t → ∞`. -/
lemma tendsto_atTop_of_not_frequently (hf : IsRightContinuous f)
    (hD : ∀ s u, s < u → ∃ d ∈ D, s < d ∧ d < u) (hN : ∀ n : ℕ, (n : ℝ≥0) ∈ D) {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 c))
    (hosc : ∀ q r : ℚ, q < r →
      ¬ ((∃ᶠ s in atTop, s ∈ D ∧ f s < q) ∧ ∃ᶠ s in atTop, s ∈ D ∧ r < f s)) :
    Tendsto f atTop (𝓝 c) := by
  have hnat : ∀ U ∈ 𝓝 c, ∃ᶠ s in atTop, s ∈ D ∧ f s ∈ U := fun U hU ↦
    tendsto_natCast_atTop_atTop.frequently
      (((hc.eventually hU).mono fun n hn ↦ ⟨hN n, hn⟩).frequently)
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_contra h
    rw [not_eventually] at h
    obtain ⟨q, haq, hqc⟩ := exists_rat_btwn ha
    obtain ⟨r, hqr, hrc⟩ := exists_rat_btwn hqc
    refine hosc q r (mod_cast hqr) ⟨?_, hnat (Ioi (r : ℝ)) (Ioi_mem_nhds hrc)⟩
    exact hf.frequently_atTop_mem_and_mem hD isOpen_Iio
      (h.mono fun t ht ↦ (not_lt.1 ht).trans_lt haq)
  · by_contra h
    rw [not_eventually] at h
    obtain ⟨r, hcr, hrb⟩ := exists_rat_btwn hb
    obtain ⟨q, hcq, hqr⟩ := exists_rat_btwn hcr
    refine hosc q r (mod_cast hqr) ⟨hnat (Iio (q : ℝ)) (Iio_mem_nhds hcq), ?_⟩
    exact hf.frequently_atTop_mem_and_mem hD isOpen_Ioi
      (h.mono fun t ht ↦ hrb.trans_le (not_lt.1 ht))

end IsRightContinuous

namespace MeasureTheory

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-! ### Bounds in `L¹` -/

/-- A supermartingale with `sup_i E[X_i⁻] < ∞` is bounded in `L¹`:
`E|X_i| = E[X_i] + 2 E[X_i⁻] ≤ E[X_⊥] + 2 sup_j E[X_j⁻]`. -/
theorem Supermartingale.iSup_eLpNorm_lt_top_of_bddAbove_negPart {ι : Type*} [Preorder ι]
    [OrderBot ι] {𝓖 : Filtration ι mΩ} {Y : ι → Ω → ℝ} (hY : Supermartingale Y 𝓖 μ)
    (hbdd : BddAbove (range fun i ↦ ∫ ω, (Y i ω)⁻ ∂μ)) :
    ⨆ i, eLpNorm (Y i) 1 μ < ∞ := by
  obtain ⟨C, hC⟩ := hbdd
  refine (iSup_le fun i ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := ∫ ω, Y ⊥ ω ∂μ + 2 * C))
  have hi := hY.integrable i
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  refine ENNReal.ofReal_le_ofReal ?_
  have habs : ∫ ω, ‖Y i ω‖ ∂μ = ∫ ω, Y i ω ∂μ + 2 * ∫ ω, (Y i ω)⁻ ∂μ := by
    have hneg : Integrable (fun ω ↦ (Y i ω)⁻) μ := hi.neg_part
    rw [← integral_const_mul, ← integral_add hi (hneg.const_mul 2)]
    congr with ω
    rw [Real.norm_eq_abs]
    linarith [posPart_add_negPart (Y i ω), posPart_sub_negPart (Y i ω)]
  have h0 : ∫ ω, Y i ω ∂μ ≤ ∫ ω, Y ⊥ ω ∂μ := by
    simpa using hY.setIntegral_le (i := ⊥) (j := i) bot_le MeasurableSet.univ
  rw [habs]
  linarith [hC ⟨i, rfl⟩]

/-- For a family bounded in `L¹`, `E[(X_i - a)⁺] ≤ sup_j E|X_j| + |a| μ(Ω)`, uniformly in `i`. -/
theorem integral_posPart_sub_le_of_iSup_eLpNorm_lt_top {ι : Type*} {Y : ι → Ω → ℝ}
    (hint : ∀ i, Integrable (Y i) μ) (hbdd : ⨆ i, eLpNorm (Y i) 1 μ < ∞) (a : ℝ) (i : ι) :
    ∫ ω, (Y i ω - a)⁺ ∂μ ≤ (⨆ j, eLpNorm (Y j) 1 μ).toReal + μ.real univ * |a| := by
  have hi := hint i
  calc ∫ ω, (Y i ω - a)⁺ ∂μ ≤ ∫ ω, (‖Y i ω‖ + |a|) ∂μ := by
        refine integral_mono (hi.sub (integrable_const a)).pos_part
          (hi.norm.add (integrable_const _)) fun ω ↦ ?_
        rw [posPart_def, Real.norm_eq_abs]
        exact sup_le (by linarith [le_abs_self (Y i ω), neg_le_abs a])
          (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (eLpNorm (Y i) 1 μ).toReal + μ.real univ * |a| := by
        rw [integral_add hi.norm (integrable_const _), integral_const, smul_eq_mul,
          integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
    _ ≤ _ := by
        gcongr
        exacts [hbdd.ne, le_iSup (fun j ↦ eLpNorm (Y j) 1 μ) i]

/-! ### Upcrossings along a countable set of times -/

variable {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- Doob's upcrossing inequality along a finite set `F` of times bounded by `t`: the probability
of `m` alternations of a submartingale from at most `a` to at least `b` at increasing times of `F`
satisfies `(b - a) m P(alternationEvent X F a b m) ≤ E[(X_t - a)⁺]`. -/
theorem Submartingale.mul_measureReal_altSet_le (hX : Submartingale X 𝓕 μ) {F : Finset ℝ≥0}
    {t : ℝ≥0} (hF : ∀ s ∈ F, s ≤ t) {a b : ℝ} (hab : a < b) (m : ℕ) :
    (b - a) * (m * μ.real (alternationEvent X F a b m)) ≤ ∫ ω, (X t ω - a)⁺ ∂μ := by
  have hf := hX.comp (finIdx_monotone hF)
  have h1 := hf.mul_integral_upcrossingsBefore_le_integral_pos_part a b F.card
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω ↦ Nat.cast_nonneg' _)
    (hf.stronglyAdapted.integrable_upcrossingsBefore (N := F.card) hab) (m : ℝ)
  have h3 : μ.real (alternationEvent X F a b m) ≤ μ.real
      {ω | (m : ℝ) ≤ (upcrossingsBefore a b (fun k ↦ X (finIdx F t k)) F.card ω : ℝ)} :=
    measureReal_mono fun ω hω ↦ by exact_mod_cast altSet_subset_upcrossingsBefore (t := t) hab hω
  have hlast : ∀ ω, X (finIdx F t F.card) ω = X t ω := fun ω ↦ by
    rw [finIdx_eq_of_card_le le_rfl]
  simp only [hlast] at h1
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans h2)
    (sub_pos.2 hab).le).trans h1

/-- A submartingale indexed by `ℝ≥0` with `E[(X_t - a)⁺] ≤ K` for all `t` almost surely makes only
finitely many alternations from at most `a` to at least `b` at increasing times of a countable
set `D`, over the whole time axis. -/
theorem Submartingale.measure_iInter_iUnion_altSet_eq_zero (hX : Submartingale X 𝓕 μ)
    {D : Set ℝ≥0} (hD : D.Countable) {a b : ℝ} (hab : a < b) {K : ℝ}
    (hK : ∀ t, ∫ ω, (X t ω - a)⁺ ∂μ ≤ K) :
    μ (⋂ m : ℕ, ⋃ F ∈ {F : Finset ℝ≥0 | ↑F ⊆ D}, alternationEvent X F a b m) = 0 := by
  have hcnt : {F : Finset ℝ≥0 | ↑F ⊆ D}.Countable := countable_setOf_finset_coe_subset hD
  have hbound (n : ℕ) : μ (⋂ m : ℕ, ⋃ F ∈ {F : Finset ℝ≥0 | ↑F ⊆ D}, alternationEvent X F a b m)
      ≤ ENNReal.ofReal (K / (b - a) / ((n + 1 : ℕ) : ℝ)) := by
    refine (measure_mono (iInter_subset _ (n + 1))).trans ?_
    have hdir : DirectedOn
        (Function.onFun (· ⊆ ·) fun F : Finset ℝ≥0 ↦ alternationEvent X F a b (n + 1))
        {F : Finset ℝ≥0 | ↑F ⊆ D} := fun F₁ h₁ F₂ h₂ ↦
      ⟨F₁ ∪ F₂, by simpa [Finset.coe_union] using And.intro h₁ h₂,
        altSet_mono Finset.subset_union_left, altSet_mono Finset.subset_union_right⟩
    rw [measure_biUnion_eq_iSup hcnt hdir]
    refine iSup₂_le fun F _ ↦ ?_
    obtain ⟨t, ht⟩ := F.bddAbove
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hX.mul_measureReal_altSet_le (fun s hs ↦ ht hs) hab (n + 1)
    have hba : 0 < b - a := sub_pos.2 hab
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith [hK t]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K / (b - a) / ((n + 1 : ℕ) : ℝ))) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      ((tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1))
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

/-- A submartingale indexed by `ℝ≥0` with `E[(X_t - a)⁺]` bounded in `t` for every `a` almost
surely does not oscillate at infinity along a countable set `D` across any rational interval. -/
theorem Submartingale.ae_not_frequently_lt_and_frequently_gt (hX : Submartingale X 𝓕 μ)
    {D : Set ℝ≥0} (hD : D.Countable) (hK : ∀ a : ℝ, ∃ K, ∀ t, ∫ ω, (X t ω - a)⁺ ∂μ ≤ K) :
    ∀ᵐ ω ∂μ, ∀ q r : ℚ, q < r →
      ¬ ((∃ᶠ s in atTop, s ∈ D ∧ X s ω < q) ∧ ∃ᶠ s in atTop, s ∈ D ∧ r < X s ω) := by
  simp only [ae_all_iff]
  intro q r hqr
  obtain ⟨K, hK⟩ := hK q
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (hX.measure_iInter_iUnion_altSet_eq_zero hD (b := r) (mod_cast hqr) hK)] with ω hω h
  refine hω (mem_iInter.2 fun m ↦ mem_iUnion₂.2 ?_)
  obtain ⟨F, hFD, hF⟩ := exists_finset_altSet_of_frequently_atTop h.1 h.2 m
  exact ⟨F, hFD, hF⟩

/-! ### The convergence theorems -/

/-- The integer-sampled filtration `n ↦ 𝓕 n`. -/
private abbrev natFiltration (𝓕 : Filtration ℝ≥0 mΩ) : Filtration ℕ mΩ :=
  𝓕.comp (Nat.mono_cast (α := ℝ≥0))

omit [IsFiniteMeasure μ] in
private lemma iSup_eLpNorm_natCast_lt_top (hbdd : ⨆ t, eLpNorm (X t) 1 μ < ∞) :
    ⨆ n : ℕ, eLpNorm (X n) 1 μ < ∞ :=
  (iSup_comp_le (fun t ↦ eLpNorm (X t) 1 μ) Nat.cast).trans_lt hbdd

omit [IsFiniteMeasure μ] in
private lemma stronglyMeasurable_limitProcess_natFiltration :
    StronglyMeasurable[⨆ t, 𝓕 t] ((natFiltration 𝓕).limitProcess (fun n : ℕ ↦ X n) μ) :=
  (natFiltration 𝓕).stronglyMeasurable_limitProcess.mono
    (iSup_le fun n ↦ by
      rw [Filtration.comp_apply]
      exact le_iSup (fun t ↦ 𝓕 t) (n : ℝ≥0))

/-- The core of the proof: the path converges to the limit of the integer-sampled
submartingale. -/
private theorem Submartingale.ae_tendsto_limitProcess_natCast (hX : Submartingale X 𝓕 μ)
    (hbdd : ⨆ t, eLpNorm (X t) 1 μ < ∞) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂μ, Tendsto (X · ω) atTop
      (𝓝 ((natFiltration 𝓕).limitProcess (fun n : ℕ ↦ X n) μ ω)) := by
  have hlim := (hX.comp (Nat.mono_cast (α := ℝ≥0))).ae_tendsto_limitProcess
    (iSup_eLpNorm_natCast_lt_top hbdd)
  have hK (a : ℝ) : ∃ K, ∀ t, ∫ ω, (X t ω - a)⁺ ∂μ ≤ K :=
    ⟨_, integral_posPart_sub_le_of_iSup_eLpNorm_lt_top hX.integrable hbdd a⟩
  -- The countable set of times is `D = ℚ≥0`, which meets every interval and contains `ℕ`.
  set D : Set ℝ≥0 := range fun q : ℚ ↦ (q : ℝ).toNNReal
  have hDd : ∀ s u : ℝ≥0, s < u → ∃ d ∈ D, s < d ∧ d < u := by
    intro s u hsu
    obtain ⟨q, hsq, hqu⟩ := exists_rat_btwn (show (s : ℝ) < u from hsu)
    exact ⟨_, ⟨q, rfl⟩, Real.lt_toNNReal_iff_coe_lt.2 hsq,
      (Real.toNNReal_lt_iff_lt_coe (s.val_nonneg.trans hsq.le)).2 hqu⟩
  have hDN : ∀ n : ℕ, (n : ℝ≥0) ∈ D := fun n ↦ ⟨n, by simp⟩
  filter_upwards [hlim, hrc, hX.ae_not_frequently_lt_and_frequently_gt
    (countable_range fun q : ℚ ↦ (q : ℝ).toNNReal) hK] with ω h1 h2 h3
  exact h2.tendsto_atTop_of_not_frequently hDd hDN h1 h3

/-- A submartingale indexed by `ℝ≥0`, bounded in `L¹`, with almost surely right-continuous paths
converges almost surely, as `t → ∞`, to a `⨆ t, 𝓕 t`-measurable limit. -/
theorem Submartingale.hasLimitProcess_of_isRightContinuous (hX : Submartingale X 𝓕 μ)
    (hbdd : ⨆ t, eLpNorm (X t) 1 μ < ∞) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    𝓕.HasLimitProcess X μ :=
  ⟨_, stronglyMeasurable_limitProcess_natFiltration, hX.ae_tendsto_limitProcess_natCast hbdd hrc⟩

/-- **The submartingale convergence theorem in continuous time.** A submartingale indexed by
`ℝ≥0`, bounded in `L¹`, with almost surely right-continuous paths converges almost surely to its
limit process as `t → ∞`. -/
theorem Submartingale.ae_tendsto_limitProcess_of_isRightContinuous (hX : Submartingale X 𝓕 μ)
    (hbdd : ⨆ t, eLpNorm (X t) 1 μ < ∞) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂μ, Tendsto (X · ω) atTop (𝓝 (𝓕.limitProcess X μ ω)) :=
  (hX.hasLimitProcess_of_isRightContinuous hbdd hrc).ae_tendsto_limitProcess

/-- The limit process of a submartingale indexed by `ℝ≥0`, bounded in `L¹`, with almost surely
right-continuous paths is integrable. -/
theorem Submartingale.integrable_limitProcess_of_isRightContinuous (hX : Submartingale X 𝓕 μ)
    (hbdd : ⨆ t, eLpNorm (X t) 1 μ < ∞) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    Integrable (𝓕.limitProcess X μ) μ := by
  refine memLp_one_iff_integrable.1
    (((hX.comp (Nat.mono_cast (α := ℝ≥0))).memLp_limitProcess
      (iSup_eLpNorm_natCast_lt_top hbdd) one_ne_zero).ae_eq ?_)
  exact (Filtration.limitProcess_ae_eq stronglyMeasurable_limitProcess_natFiltration
    (hX.ae_tendsto_limitProcess_natCast hbdd hrc)).symm

/-- **Jacod (1979), Theorem 1.17.** A supermartingale `X` indexed by `ℝ≥0` with almost surely
right-continuous paths and `sup_t E[X_t⁻] < ∞` converges almost surely to its limit process as
`t → ∞`. -/
theorem Supermartingale.ae_tendsto_limitProcess_of_isRightContinuous
    (hX : Supermartingale X 𝓕 μ) (hbdd : BddAbove (range fun t ↦ ∫ ω, (X t ω)⁻ ∂μ))
    (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂μ, Tendsto (X · ω) atTop (𝓝 (𝓕.limitProcess X μ ω)) := by
  have hneg : ⨆ t, eLpNorm ((-X) t) 1 μ < ∞ := by
    simpa only [Pi.neg_apply, eLpNorm_neg] using hX.iSup_eLpNorm_lt_top_of_bddAbove_negPart hbdd
  have h := (hX.neg.hasLimitProcess_of_isRightContinuous hneg
    (hrc.mono fun ω hω ↦ hω.neg)).comp continuous_neg
  simp only [Pi.neg_apply, neg_neg] at h
  exact h.ae_tendsto_limitProcess

/-- **Jacod (1979), Theorem 1.17, integrability.** The limit process of a supermartingale indexed
by `ℝ≥0` with almost surely right-continuous paths and `sup_t E[X_t⁻] < ∞` is integrable. -/
theorem Supermartingale.integrable_limitProcess_of_isRightContinuous
    (hX : Supermartingale X 𝓕 μ) (hbdd : BddAbove (range fun t ↦ ∫ ω, (X t ω)⁻ ∂μ))
    (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    Integrable (𝓕.limitProcess X μ) μ := by
  have hneg : ⨆ t, eLpNorm ((-X) t) 1 μ < ∞ := by
    simpa only [Pi.neg_apply, eLpNorm_neg] using hX.iSup_eLpNorm_lt_top_of_bddAbove_negPart hbdd
  have hrc' : ∀ᵐ ω ∂μ, IsRightContinuous ((-X) · ω) := hrc.mono fun ω hω ↦ hω.neg
  have heq := (hX.neg.hasLimitProcess_of_isRightContinuous hneg hrc').limitProcess_comp
    continuous_neg
  simp only [Pi.neg_apply, neg_neg] at heq
  exact ((hX.neg.integrable_limitProcess_of_isRightContinuous hneg hrc').neg).congr heq.symm

/-- **Jacod (1979), Theorem 1.17**, with the terminal variable as an existential: a
supermartingale `X` indexed by `ℝ≥0` with almost surely right-continuous paths and
`sup_t E[X_t⁻] < ∞` converges almost surely, as `t → ∞`, to an integrable
`⨆ t, 𝓕 t`-measurable `X_∞`. -/
theorem Supermartingale.exists_ae_tendsto_of_isRightContinuous
    (hX : Supermartingale X 𝓕 μ) (hbdd : BddAbove (range fun t ↦ ∫ ω, (X t ω)⁻ ∂μ))
    (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    ∃ Y : Ω → ℝ, StronglyMeasurable[⨆ t, 𝓕 t] Y ∧ Integrable Y μ ∧
      ∀ᵐ ω ∂μ, Tendsto (X · ω) atTop (𝓝 (Y ω)) :=
  ⟨_, Filtration.stronglyMeasurable_limitProcess,
    hX.integrable_limitProcess_of_isRightContinuous hbdd hrc,
    hX.ae_tendsto_limitProcess_of_isRightContinuous hbdd hrc⟩

end MeasureTheory
