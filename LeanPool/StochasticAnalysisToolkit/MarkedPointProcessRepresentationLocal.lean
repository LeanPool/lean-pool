/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationIntegrable

/-!
# Martingale representation for marked point processes: bounded integrands, open martingales

Continuation of `MarkedPointProcessRepresentationIntegrable`, with the same setting: a marked
point process `(Tₙ, Zₙ)` with values in a standard Borel space `E`, increasing for every `ω`,
its natural filtration `𝓕`, counting measure `ξ`, compensator `ν`, and conditional laws
`Gₙ(Yₙ)` of the next point that have, almost surely, no atoms at finite times; the points do not
explode.

* **Bounded variables.** For `|h| ≤ C`, the integrand built in the bounded case is itself
  bounded by `2C` (each stratum integrand `h - m` is), so
  `E ∫_{[0, t] × E} |W| dν ≤ 2C E ν([0, t] × E) = 2C E ξ([0, t] × E)`; when the expected number
  of points in `[0, t]` is finite, `E ∫_{[0, t] × E} |W| dν < ∞`, which is the integrability
  condition under which the compensated integral is a true martingale.
* **Martingales indexed by finite times.** A martingale `(M_t)_{t ∈ [0, ∞)}` of the natural
  filtration need not be closed. For each horizon `u`, the closed case applied to `h = M_u`
  represents `M` on `[0, u]`; the integrands for the horizons `1, 2, 3, …` are glued along the
  intervals `(N, N + 1]`, and the representations telescope:
  `M_t = M_0 + ∫_{[0, t] × E} W d(ξ - ν)` for all finite `t`, with a single predictable `W`.

## Main results

* `abs_mppGluedIntegrand_le`, `exists_condExp_mppRepresentation_of_abs_le`: the bounded case
  with `|W| ≤ 2C` and `E ∫_{[0, t] × E} |W| dν ≤ 2C E ξ([0, t] × E)`.
* `exists_mppRepresentation_of_martingale_le`: representation of a martingale indexed by
  `[0, ∞)` on a finite horizon.
* `exists_mppRepresentation_of_martingale`: **every martingale of the natural filtration indexed
  by `[0, ∞)` is `M_0` plus a compensated integral**, with one predictable integrand for all
  finite times (non-explosive case, `T₀ = 0`).

Not treated: local martingales that are not martingales and the explosive case. The isometry
is treated on one stratum in `MarkedPointProcessRepresentationSquare`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Theorem 5.4).
* C. S. Chou, P.-A. Meyer, *Sur la représentation des martingales comme intégrales stochastiques
  dans les processus ponctuels*, Séminaire de Probabilités IX, Lecture Notes in Math. 465 (1975),
  226–236, doi:10.1007/BFb0102993.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Gluing integrands along the intervals `(N, N + 1]` -/

section Glue

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}

theorem Iic_inter_Ioc_eq_Ioc_min (t a b : ℝ≥0∞) :
    Iic t ∩ Ioc a b = Ioc (min t a) (min t b) := by
  ext s
  simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff, min_lt_iff]
  constructor
  · rintro ⟨hst, has, hsb⟩
    exact ⟨Or.inr has, hst, hsb⟩
  · rintro ⟨h | h, hst, hsb⟩
    · exact absurd h (not_lt.2 hst)
    · exact ⟨hst, h, hsb⟩

/-- `∫_{[0, t] × E} 1_{(a, b] × E} F dM = ∫_{[0, t ∧ b] × E} F dM - ∫_{[0, t ∧ a] × E} F dM`. -/
theorem setIntegral_Iic_indicator_Ioc_prod {M : Measure (ℝ≥0∞ × E)} {F : ℝ≥0∞ × E → ℝ}
    {a b : ℝ≥0∞} (hab : a ≤ b) (hF : IntegrableOn F (Iic b ×ˢ univ) M) (t : ℝ≥0∞) :
    ∫ q in Iic t ×ˢ univ, (Ioc a b ×ˢ univ).indicator F q ∂M =
      ∫ q in Iic (min t b) ×ˢ univ, F q ∂M - ∫ q in Iic (min t a) ×ˢ univ, F q ∂M := by
  rw [setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), prod_inter_prod,
    inter_self, Iic_inter_Ioc_eq_Ioc_min,
    setIntegral_Iic_prod_eq_add (min_le_min_left t hab)
      (hF.mono_set (prod_mono (Iic_subset_Iic.2 (min_le_right _ _)) subset_rfl)),
    add_sub_cancel_left]

/-- The integrand equal to `W_N` on `(N, N + 1] × E`, `N ∈ ℕ` (and `0` at times `0` and `∞`). -/
noncomputable def unitGluedIntegrand (Ws : ℕ → (ℝ≥0∞ × Ω) × E → ℝ) (x : (ℝ≥0∞ × Ω) × E) : ℝ :=
  ∑' N : ℕ, ((Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator (Ws N) x

theorem eq_of_mem_Ioc_natCast {s : ℝ≥0∞} {N K : ℕ} (hN : s ∈ Ioc (N : ℝ≥0∞) (N + 1))
    (hK : s ∈ Ioc (K : ℝ≥0∞) (K + 1)) : N = K := by
  have h1 : (N : ℝ≥0∞) < ((K + 1 : ℕ) : ℝ≥0∞) := by
    push_cast
    exact hN.1.trans_le hK.2
  have h2 : (K : ℝ≥0∞) < ((N + 1 : ℕ) : ℝ≥0∞) := by
    push_cast
    exact hK.1.trans_le hN.2
  have := Nat.cast_lt.1 h1
  have := Nat.cast_lt.1 h2
  omega

omit [MeasurableSpace E] in
theorem exists_unitGluedIntegrand_eq_zero_of_ne (Ws : ℕ → (ℝ≥0∞ × Ω) × E → ℝ)
    (x : (ℝ≥0∞ × Ω) × E) :
    ∃ K : ℕ, ∀ N : ℕ, N ≠ K →
      ((Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator (Ws N) x = 0 := by
  by_cases h : ∃ K : ℕ, x.1.1 ∈ Ioc (K : ℝ≥0∞) (K + 1)
  · obtain ⟨K, hK⟩ := h
    refine ⟨K, fun N hN => indicator_of_notMem (fun hx => hN ?_) _⟩
    exact eq_of_mem_Ioc_natCast hx.1.1 hK
  · refine ⟨0, fun N _ => indicator_of_notMem ?_ _⟩
    rintro ⟨⟨hs, -⟩, -⟩
    exact h ⟨N, hs⟩

omit [MeasurableSpace E] in
/-- On times `≤ K`, the glued integrand is the finite sum of its first `K` pieces. -/
theorem unitGluedIntegrand_eq_sum (Ws : ℕ → (ℝ≥0∞ × Ω) × E → ℝ) {K : ℕ}
    {x : (ℝ≥0∞ × Ω) × E} (hx : x.1.1 ≤ K) :
    unitGluedIntegrand Ws x = ∑ N ∈ Finset.range K,
      ((Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator (Ws N) x := by
  refine tsum_eq_sum fun N hN => indicator_of_notMem (fun h => ?_) _
  rw [Finset.mem_range, not_lt] at hN
  exact (h.1.1.1.trans_le hx).not_ge (Nat.cast_le.2 hN)

/-- **The glued integrand is predictable.** -/
theorem measurable_unitGluedIntegrand {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    {Ws : ℕ → (ℝ≥0∞ × Ω) × E → ℝ}
    (hWs : ∀ N, Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] (Ws N)) :
    Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] (unitGluedIntegrand Ws) := by
  have hp : ∀ N : ℕ, Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      (((Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator (Ws N)) :=
    fun N => measurable_indicator_timeSet (hWs N)
      (measurableSet_predictable_Ioc_prod (𝓕 := mppFiltration hT hZ) _ _ MeasurableSet.univ)
  have hf : ∀ K, Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      fun x => ∑ N ∈ Finset.range K,
        ((Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator (Ws N) x :=
    fun K => Finset.measurable_sum _ fun N _ => hp N
  refine @measurable_of_tendsto_metrizable _ _
    ((mppFiltration hT hZ).predictable.prod inferInstance) _ _ _ _ _ _ hf
    (tendsto_pi_nhds.2 fun x => ?_)
  obtain ⟨K, hK⟩ := exists_unitGluedIntegrand_eq_zero_of_ne Ws x
  rw [unitGluedIntegrand, (hasSum_single K hK).tsum_eq]
  exact (hasSum_single K hK).tendsto_sum_nat

omit [MeasurableSpace E] in
theorem unitGluedIntegrand_piece_apply (Ws : ℕ → (ℝ≥0∞ × Ω) × E → ℝ) (N : ℕ) (ω : Ω)
    (q : ℝ≥0∞ × E) :
    ((Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator (Ws N)
        ((q.1, ω), q.2) =
      (Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set E)).indicator
        (fun q => Ws N ((q.1, ω), q.2)) q := by
  rw [indicator_timeSet_apply, indicator_of_mem (mem_univ ω)]

/-- A piece is integrable on `[0, t] × E` as soon as `W_N` is on `[0, N + 1] × E`. -/
theorem integrableOn_unitGluedIntegrand_piece {Ws : ℕ → (ℝ≥0∞ × Ω) × E → ℝ} {N : ℕ} {ω : Ω}
    {M : Measure (ℝ≥0∞ × E)}
    (hN : IntegrableOn (fun q : ℝ≥0∞ × E => Ws N ((q.1, ω), q.2)) (Iic ((N : ℝ≥0∞) + 1) ×ˢ univ)
      M) (t : ℝ≥0∞) :
    IntegrableOn (fun q : ℝ≥0∞ × E =>
      ((Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator (Ws N)
        ((q.1, ω), q.2)) (Iic t ×ˢ univ) M := by
  simp_rw [unitGluedIntegrand_piece_apply]
  have hI : MeasurableSet (Iic ((N : ℝ≥0∞) + 1) ×ˢ (univ : Set E)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  have hsub : Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set E) ⊆ Iic ((N : ℝ≥0∞) + 1) ×ˢ univ :=
    prod_mono Ioc_subset_Iic_self subset_rfl
  have heq : (Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set E)).indicator
      (fun q : ℝ≥0∞ × E => Ws N ((q.1, ω), q.2)) =
      (Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set E)).indicator
        ((Iic ((N : ℝ≥0∞) + 1) ×ˢ univ).indicator fun q : ℝ≥0∞ × E => Ws N ((q.1, ω), q.2)) := by
    rw [indicator_indicator, inter_eq_left.2 hsub]
  rw [heq]
  exact (((integrable_indicator_iff hI).2 hN).indicator
    (measurableSet_Ioc.prod MeasurableSet.univ)).integrableOn

end Glue

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

/-! ### Bounded variables -/

section Bounded

/-- The glued integrand of functions bounded by `C` is bounded by `2C`. -/
theorem abs_mppGluedIntegrand_le (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} {C : ℝ}
    (hC : ∀ k x, |gs k x| ≤ C) (x : (ℝ≥0∞ × Ω) × E) :
    |mppGluedIntegrand T Z P gs x| ≤ 2 * C := by
  obtain ⟨k, hk⟩ := exists_mppStratumIntegrand_eq_zero_of_ne (P := P) hinc gs x
  rw [mppGluedIntegrand, (hasSum_single k hk).tsum_eq]
  exact abs_mppStratumIntegrand_le k (hC k) x

omit [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure P] in
/-- An integrand bounded by `K` has `∫_{[0, t] × E} |W| dM ≤ K M([0, t] × E)`. -/
theorem setLIntegral_enorm_le_of_abs_le {W : (ℝ≥0∞ × Ω) × E → ℝ} {K : ℝ}
    (hK : ∀ x, |W x| ≤ K) (M : Measure (ℝ≥0∞ × E)) (ω : Ω) (t : ℝ≥0∞) :
    ∫⁻ q in Iic t ×ˢ univ, ‖W ((q.1, ω), q.2)‖ₑ ∂M ≤
      ENNReal.ofReal K * M (Iic t ×ˢ univ) := by
  calc ∫⁻ q in Iic t ×ˢ univ, ‖W ((q.1, ω), q.2)‖ₑ ∂M
      ≤ ∫⁻ _ in Iic t ×ˢ univ, ENNReal.ofReal K ∂M := by
        refine lintegral_mono fun q => ?_
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hK _)
    _ = ENNReal.ofReal K * M (Iic t ×ˢ univ) := setLIntegral_const _ _

/-- **Martingale representation of a bounded variable with a bounded integrand** (Jacod 1975,
Theorem 5.4; Chou–Meyer 1975). Under the hypotheses of `exists_condExp_mppRepresentation`, if
`|h| ≤ C`, the integrand can be chosen with `|W| ≤ 2C`; hence
`E ∫_{[0, t] × E} |W| dν ≤ 2C E ξ([0, t] × E)` for every `t`, which is finite when the expected
number of points in `[0, t]` is. Besides, for every finite `t`, almost surely on `{T₀ ≤ t}`,
`E[h | 𝓕_t] = E[h | Y₀] + ∫_{[0, t] × E} W d(ξ - ν)`. -/
theorem exists_condExp_mppRepresentation_of_abs_le (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤))
    {h : Ω → ℝ} (hh : Measurable h) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ω, |h ω| ≤ C) :
    ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W ∧
      (∀ x, |W x| ≤ 2 * C) ∧
      (∀ t, ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ‖W ((q.1, ω), q.2)‖ₑ ∂(mppCompensator T Z P ω) ∂P ≤
        ENNReal.ofReal (2 * C) * ∫⁻ ω, mppCounting T Z ω (Iic t ×ˢ univ) ∂P) ∧
      (∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCounting T Z ω) ∧
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCompensator T Z P ω)) ∧
      ∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P, T 0 ω ≤ t →
        (P[h | mppFiltration hT hZ t]) ω =
          (P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω +
            mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω := by
  choose gs hgm hgC hgeq using fun k => exists_condExp_mppHist_succ_eq (T := T) (Z := Z) (P := P)
    hC k
  have hcons := ae_mppPrevIntegrand_eq_of_condExp hT hZ hgm hgC hgeq
  have hhi : Integrable h P := ⟨hh.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC x))⟩
  have hexists : ∀ ω, Tendsto (fun n => T n ω) atTop (𝓝 ⊤) → ∀ t, t ≠ ⊤ →
      ∃ n, t < T (n + 1) ω := fun ω hω t ht => by
    obtain ⟨N, hN⟩ := (hω.eventually_const_lt (lt_top_iff_ne_top.2 ht)).exists_forall_of_atTop
    exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩
  have hint := ae_all_iff.2 fun k =>
    ae_integrableOn_mppStratumIntegrand hT hZ hinc k (hgm k) (hgC k) (hatom k)
  have hW := abs_mppGluedIntegrand_le (Z := Z) (P := P) hinc
    (fun k x => (hgC k x).trans_eq (max_eq_left hC0))
  refine ⟨mppGluedIntegrand T Z P gs, measurable_mppGluedIntegrand hT hZ hinc hgm, hW,
    fun t => ?_, ?_, ?_⟩
  · calc ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ‖mppGluedIntegrand T Z P gs ((q.1, ω), q.2)‖ₑ
          ∂(mppCompensator T Z P ω) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (2 * C) * mppCompensator T Z P ω (Iic t ×ˢ univ) ∂P :=
          lintegral_mono fun ω => setLIntegral_enorm_le_of_abs_le hW _ ω t
      _ = ENNReal.ofReal (2 * C) * ∫⁻ ω, mppCompensator T Z P ω (Iic t ×ˢ univ) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (2 * C) * ∫⁻ ω, mppCounting T Z ω (Iic t ×ˢ univ) ∂P := by
          rw [lintegral_mppCounting_Iic_eq hT hZ (ae_of_all _ hinc) t MeasurableSet.univ]
  · filter_upwards [hexpl, hint] with ω hω hI t ht
    obtain ⟨n, hn⟩ := hexists ω hω t ht
    have hS : MeasurableSet (Iic t ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
    have hEq : EqOn
        (fun q => ∑ k ∈ Finset.range (n + 1), mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2))
        (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2)) (Iic t ×ˢ univ) :=
      fun q hq => (mppGluedIntegrand_eq_sum hinc gs (lt_of_le_of_lt hq.1 hn)).symm
    exact ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (hI k t ht).1) hEq hS,
      IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (hI k t ht).2) hEq hS⟩
  · intro t ht
    have hσ0 : ∀ n, MeasurableSpace.comap (mppHist T Z 0) inferInstance ≤
        MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance := fun n =>
      comap_mppHist_le_comap_mppHist (Nat.zero_le _)
    filter_upwards [hexpl, hint,
      ae_all_iff.2 fun n => condExp_mppRepresentation hT hZ hinc hatom n (hgm n) (hgC n) ht,
      ae_all_iff.2 fun n => ae_condExp_eq_condExp_condExp_mppHist_of_lt hT hZ hinc hhi t n,
      ae_all_iff.2 fun n => condExp_congr_ae (m := mppFiltration hT hZ t) (hgeq n),
      ae_all_iff.2 fun n => ae_mppCondExpProcess_mppTime_zero_eq_condExp hT hZ hinc n (hgm n)
        (hgC n),
      ae_all_iff.2 fun n => condExp_congr_ae
        (m := MeasurableSpace.comap (mppHist T Z 0) inferInstance) (hgeq n),
      ae_all_iff.2 fun n => condExp_condExp_of_le (μ := P) (f := h) (hσ0 n)
        (comap_mppHist_le hT hZ (n + 1)),
      ae_all_iff.2 fun n => ae_mppRepIntegral_eq_sum hT hZ hinc hgm hcons n]
      with ω hω hI hrep hB hF hM0 hσ hσσ hsum h0
    obtain ⟨n, hn⟩ := hexists ω hω t ht
    have hT0 : T 0 ω ≠ ⊤ := ne_top_of_le_ne_top ht h0
    rw [hB n hn, ← hF n, hrep n h0, hM0 n hT0, hσ n, hσσ n, hsum n t,
      mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs hn fun k _ => hI k t ht]

end Bounded


/-! ### Martingales indexed by finite times -/

section Martingale

/-- **Martingale representation on a finite horizon.** Under the hypotheses of
`exists_condExp_mppRepresentation_of_integrable`, if moreover `T₀ = 0` almost surely, for every
martingale `(M_t)_{t ∈ [0, ∞)}` of the natural filtration and every horizon `u`, there is a
predictable integrand `W` (integrable on `[0, t] × E` for `ξ` and `ν`, almost surely, for every
finite `t`) with `M_t = M_0 + ∫_{[0, t] × E} W d(ξ - ν)` almost surely for every `t ≤ u`. -/
theorem exists_mppRepresentation_of_martingale_le (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤)) (hT0 : ∀ᵐ ω ∂P, T 0 ω = 0)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M (mppFiltrationNNReal hT hZ) P) (u : ℝ≥0) :
    ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W ∧
      (∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCounting T Z ω) ∧
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCompensator T Z P ω)) ∧
      ∀ t ≤ u, ∀ᵐ ω ∂P,
        M t ω = M 0 ω + mppCompensatedIntegral T Z P W (Iic (t : ℝ≥0∞) ×ˢ univ) ω := by
  obtain ⟨W, hWm, hWi, hrep⟩ :=
    exists_condExp_mppRepresentation_of_integrable hT hZ hinc hatom hexpl (hM.integrable u)
  refine ⟨W, hWm, hWi, fun t htu => ?_⟩
  filter_upwards [hT0, hM.2 t u htu, hM.2 0 u zero_le, hrep t ENNReal.coe_ne_top,
    hrep 0 ENNReal.zero_ne_top] with ω h0 h1 h2 h3 h4
  have h1' : (P[M u | mppFiltration hT hZ t]) ω = M t ω := h1
  have h2' : (P[M u | mppFiltration hT hZ ((0 : ℝ≥0) : ℝ≥0∞)]) ω = M 0 ω := h2
  rw [ENNReal.coe_zero] at h2'
  rw [← h1', ← h2', h3 (h0 ▸ zero_le), h4 h0.le, mppCompensatedIntegral_Iic_zero (hinc ω),
    add_zero]

/-- **Martingale representation of every martingale of the natural filtration indexed by finite
times, non-explosive case** (Jacod 1975, Theorem 5.4; Chou–Meyer 1975). Let `(Tₙ, Zₙ)` be a
marked point process whose points are increasing, do not explode and start at `T₀ = 0`, and whose
conditional laws `Gₖ(Yₖ)` of the next point have, almost surely, no atoms at finite times. Every
martingale `(M_t)_{t ∈ [0, ∞)}` of the natural filtration (not necessarily closed at `∞`) is a
compensated integral: there is a single predictable integrand `W`, integrable on `[0, t] × E`
for `ξ` and `ν` (almost surely, for every finite `t`), with
`M_t = M_0 + ∫_{[0, t] × E} W d(ξ - ν)` almost surely, for every finite `t`. -/
theorem exists_mppRepresentation_of_martingale (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤)) (hT0 : ∀ᵐ ω ∂P, T 0 ω = 0)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M (mppFiltrationNNReal hT hZ) P) :
    ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W ∧
      (∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCounting T Z ω) ∧
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCompensator T Z P ω)) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
        M t ω = M 0 ω + mppCompensatedIntegral T Z P W (Iic (t : ℝ≥0∞) ×ˢ univ) ω := by
  choose Ws hWm hWi hWrep using fun N : ℕ =>
    exists_mppRepresentation_of_martingale_le hT hZ hinc hatom hexpl hT0 hM ((N : ℝ≥0) + 1)
  set piece : ℕ → (ℝ≥0∞ × Ω) × E → ℝ := fun N =>
    ((Ioc (N : ℝ≥0∞) (N + 1) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator (Ws N) with hpiece
  have hNtop : ∀ N : ℕ, (N : ℝ≥0∞) + 1 ≠ ⊤ := fun N => by
    exact_mod_cast ENNReal.natCast_ne_top (N + 1)
  -- integrability of the pieces on `[0, t] × E`
  have hpI : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ t : ℝ≥0∞,
      IntegrableOn (fun q : ℝ≥0∞ × E => piece N ((q.1, ω), q.2)) (Iic t ×ˢ univ)
        (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => piece N ((q.1, ω), q.2)) (Iic t ×ˢ univ)
        (mppCompensator T Z P ω) := by
    filter_upwards [ae_all_iff.2 hWi] with ω hI N t
    exact ⟨integrableOn_unitGluedIntegrand_piece ((hI N _ (hNtop N)).1) t,
      integrableOn_unitGluedIntegrand_piece ((hI N _ (hNtop N)).2) t⟩
  have hS : ∀ t : ℝ≥0∞, MeasurableSet (Iic t ×ˢ (univ : Set E)) := fun t =>
    measurableSet_Iic.prod MeasurableSet.univ
  -- on `[0, t]`, `t ≤ K`, the glued integrand is the sum of the first `K` pieces
  have hEq : ∀ (ω : Ω) (t : ℝ≥0∞) (K : ℕ), t ≤ K →
      EqOn (fun q => ∑ N ∈ Finset.range K, piece N ((q.1, ω), q.2))
        (fun q : ℝ≥0∞ × E => unitGluedIntegrand Ws ((q.1, ω), q.2)) (Iic t ×ˢ univ) :=
    fun ω t K htK q hq => (unitGluedIntegrand_eq_sum Ws (hq.1.trans htK)).symm
  refine ⟨unitGluedIntegrand Ws, measurable_unitGluedIntegrand hT hZ hWm, ?_, fun t => ?_⟩
  · filter_upwards [hpI] with ω hI t ht
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt ht
    exact ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun N _ => (hI N t).1)
        (hEq ω t K hK.le) (hS t),
      IntegrableOn.congr_fun (integrable_finsetSum _ fun N _ => (hI N t).2)
        (hEq ω t K hK.le) (hS t)⟩
  · set K : ℕ := ⌈t⌉₊ with hKdef
    have htK : t ≤ K := Nat.le_ceil t
    have htK' : (t : ℝ≥0∞) ≤ K := by exact_mod_cast htK
    have hle : ∀ N : ℕ, min t (N : ℝ≥0) ≤ (N : ℝ≥0) + 1 := fun N =>
      (min_le_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hle' : ∀ N : ℕ, min t ((N : ℝ≥0) + 1) ≤ (N : ℝ≥0) + 1 := fun N => min_le_right _ _
    filter_upwards [ae_all_iff.2 hWi, hpI, ae_all_iff.2 fun N => hWrep N _ (hle N),
      ae_all_iff.2 fun N => hWrep N _ (hle' N)] with ω hI hpI' hA hB
    -- the compensated integral of a piece
    have hpiece : ∀ N : ℕ, mppCompensatedIntegral T Z P (piece N) (Iic (t : ℝ≥0∞) ×ˢ univ) ω =
        M (min t ((N : ℝ≥0) + 1)) ω - M (min t (N : ℝ≥0)) ω := by
      intro N
      have hc : ((min t ((N : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) = min (t : ℝ≥0∞) ((N : ℝ≥0∞) + 1) := by
        push_cast
        rfl
      have hc' : ((min t (N : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = min (t : ℝ≥0∞) (N : ℝ≥0∞) := by
        push_cast
        rfl
      have hNle : (N : ℝ≥0∞) ≤ N + 1 := le_self_add
      simp only [mppCompensatedIntegral, hpiece, unitGluedIntegrand_piece_apply]
      rw [setIntegral_Iic_indicator_Ioc_prod hNle (hI N _ (hNtop N)).1,
        setIntegral_Iic_indicator_Ioc_prod hNle (hI N _ (hNtop N)).2, hA N, hB N]
      simp only [mppCompensatedIntegral, hc, hc']
      ring
    have hsum : mppCompensatedIntegral T Z P (unitGluedIntegrand Ws)
        (Iic (t : ℝ≥0∞) ×ˢ univ) ω = ∑ N ∈ Finset.range K,
          mppCompensatedIntegral T Z P (piece N) (Iic (t : ℝ≥0∞) ×ˢ univ) ω := by
      simp only [mppCompensatedIntegral]
      rw [← setIntegral_congr_fun (hS _) (hEq ω _ K htK'),
        ← setIntegral_congr_fun (hS _) (hEq ω _ K htK'),
        integral_finsetSum _ fun N _ => (hpI' N _).1,
        integral_finsetSum _ fun N _ => (hpI' N _).2, ← Finset.sum_sub_distrib]
    rw [hsum, Finset.sum_congr rfl fun N _ => hpiece N]
    have htel := Finset.sum_range_sub (fun N : ℕ => M (min t (N : ℝ≥0)) ω) K
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, min_eq_left htK] at htel
    rw [htel, min_eq_right (zero_le (a := t))]
    ring

end Martingale

end ProbabilityTheory.MarkedPointProcess
