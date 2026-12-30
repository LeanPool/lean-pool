/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessHellingerRandom

/-!
# Hellinger criteria for the Poisson process with a random predictable factor

Let `P` be the Poisson process with finite mark intensity `ν` on the canonical space and `Pʸ`
the law with compensator `φ(t, z) dt ν(dz)`, where `φ = mppPredFactor y` is a bounded random
predictable factor, `ε ≤ yₙ ≤ C`, `0 < ε`, `C < ∞`. Write
`H_t = ∫_{(T₀, t] × E} (√φ - 1)² ds ν(dz)` for the **Hellinger process** along the path
(`mppHellingerAt`) and `H_∞ = ∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)` for the **Hellinger integral**
(`mppHellinger`). The file `MarkedPointProcessHellingerRandom` proves `Pʸ ~ P` on
`𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t` when `H_∞ ≤ K` almost surely for a deterministic `K`. The following
criteria apply without a deterministic bound.

* if `H_∞ < ∞` both `P`-almost surely and `Pʸ`-almost surely, then `Pʸ ~ P` on `𝓕_∞`;
* if `H_∞ = ∞` `P`-almost surely, or `Pʸ`-almost surely, then `Pʸ ⟂ P` on `𝓕_∞`;
* `Pʸ ~ P` on `𝓕_∞` iff `H_∞ < ∞` both `P`-almost surely and `Pʸ`-almost surely.

Kabanov–Liptser–Shiryaev (1980, equation (155) and Theorem 20) give the general Hellinger
criteria for multivariate point processes. Applying their absolute-continuity criterion in both
directions gives the two-law equivalence criterion. The finite-time likelihood formula is the
one in Jacod (1975, equation (14) and Theorem 5.1). Kakutani (1948) gives the classical
equivalence and singularity criteria for infinite products.

**Equivalence.** The factor is stopped when the Hellinger process exceeds `K`: `y^K = y` on the
times where `H ≤ K`, and `1` afterwards (`hellingerStop`). It is again a bounded predictable
factor, written through the history `Yₙ` (`hellingerHist`), and its Hellinger integral is at most
`K` (`mppHellinger_hellingerStop_le`), so `P^{y^K} ~ P` on `𝓕_∞`. On the stratum
`{Tₘ ≤ t < Tₘ₊₁}` and on `{H_t ≤ K}` the explicit densities of `Pʸ` and `P^{y^K}` coincide, hence
`Pʸ` and `P^{y^K}` agree on the traces of `𝓕_t` on `{H_t ≤ K}`; letting `t → ∞` and using a
π-system argument, they agree on `𝓕_∞ ∩ {H_∞ ≤ K}`. Since `{H_∞ < ∞} = ⋃_K {H_∞ ≤ K}`, the
equivalence follows. The events `{H_t ≤ K}` are replaced by `𝓕_t`-measurable versions
(`exists_measurable_mppFiltration_eq_mppHellingerAt`), as on the canonical space the points
increase only almost surely.

**Singularity.** The density satisfies, pathwise on the strata,
`√(L^y_t) = L^{√y}_t · exp(-½ H_t)` (`poissonPredGirsanovDensityAt_rpow_half`), and
`E_P[L^{√y}_t] = 1`. With Cauchy–Schwarz on `{H_t < K}`, the Hellinger affinity satisfies
`E_P[√L_t] ≤ √(P(H_t < K)) √(Pʸ(H_t < K)) + e^{-K/2}`, which tends to `0` if `H_∞ = ∞` almost
surely under `P` or under `Pʸ`. The events `{Lₙ ≤ 1}` along a subsequence then give, by
Borel–Cantelli, a set of `𝓕_∞` that is `Pʸ`-null and `P`-conull. The same argument restricted to
an event on which `H_∞ = ∞` gives the converse of the characterisation.

## Main results

* `mppHellingerAt`, `mppHellinger`: the Hellinger process and the Hellinger integral along a
  path; `tendsto_mppHellingerAt_mppHellinger`: `Hₙ → H_∞`.
* `hellingerHist`, `hellingerHist_mppHist`: the Hellinger process in terms of the history.
* `hellingerStop`, `mppPredFactor_hellingerStop`, `mppHellinger_hellingerStop_le`: the factor
  stopped at level `K` and its Hellinger integral `≤ K`.
* `poissonPredGirsanovDensityAt_hellingerStop`,
  `mppLaw_girsanovKernel_inter_eq_hellingerStop_of_iSup`: `Pʸ = P^{y^K}` on `𝓕_∞ ∩ {H ≤ K}`.
* `trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_mppHellinger_lt_top`:
  **`Pʸ ~ P` on `𝓕_∞` when the Hellinger integral is finite almost surely under both laws**.
* `poissonPredGirsanovDensityAt_rpow_half`, `lintegral_rpow_half_poissonPredGirsanovDensityAt_le`,
  `tendsto_lintegral_rpow_half_poissonPredGirsanovDensityAt`: the Hellinger affinity.
* `trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_mutuallySingular_of_ae_mppHellinger`:
  **`Pʸ ⟂ P` on `𝓕_∞` when the Hellinger integral is infinite almost surely under one law**.
* `IsMPPHellingerFinite`: the class `𝔽¹₂` of random factors with an almost surely finite
  Hellinger integral;
  `girsanovKernel_poissonMPPKernel_equivalent_iff`: **`Pʸ ~ P` on `𝓕_∞` iff the
  factor is in `𝔽¹₂` under `P` and under `Pʸ`**.

Not done here: a zero-one law for `{H_∞ < ∞}`, which would turn the two halves into a dichotomy
(`Pʸ ~ P` or `Pʸ ⟂ P`); factors which are unbounded or not bounded away from `0`; marked point
processes other than the Poisson process.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
* Yu. M. Kabanov, R. Sh. Liptser, A. N. Shiryaev, *Absolute continuity and singularity of
  locally absolutely continuous probability distributions. II*, Math. USSR-Sb. 36 (1980),
  31–58, doi:10.1070/SM1980v036n01ABEH001760.
* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224,
  doi:10.2307/1969123.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} {ε C : ℝ≥0∞}

/-! ### The Hellinger process along a path -/

section Pathwise

variable (ν y) in
/-- **The Hellinger process** along the path `ω`:
`H_t(ω) = ∫_{(T₀, t] × E} (√φ - 1)² ds ν(dz)`, `φ = mppPredFactor y ω`. -/
noncomputable def mppHellingerAt (ω : ℕ → ℝ≥0∞ × E) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q in Ioc (seqTime 0 ω) t ×ˢ univ,
    ENNReal.ofReal ((√(mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν)

variable (ν y) in
/-- **The Hellinger integral** along the path `ω`:
`H_∞(ω) = ∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)`, `φ = mppPredFactor y ω`. -/
noncomputable def mppHellinger (ω : ℕ → ℝ≥0∞ × E) : ℝ≥0∞ :=
  ∫⁻ q in Ioi (seqTime 0 ω) ×ˢ univ,
    ENNReal.ofReal ((√(mppPredFactor y ω q).toReal - 1) ^ 2) ∂(ennvolume.prod ν)

theorem mppHellingerAt_mono (ω : ℕ → ℝ≥0∞ × E) {s t : ℝ≥0∞} (hst : s ≤ t) :
    mppHellingerAt ν y ω s ≤ mppHellingerAt ν y ω t :=
  lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right hst) subset_rfl)

theorem mppHellingerAt_le_mppHellinger (ω : ℕ → ℝ≥0∞ × E) (t : ℝ≥0∞) :
    mppHellingerAt ν y ω t ≤ mppHellinger ν y ω :=
  lintegral_mono_set (prod_mono Ioc_subset_Ioi_self subset_rfl)

/-- A set integral over `(a(x), b(x)] × E` of a jointly measurable integrand is measurable in the
parameter `x`. -/
theorem measurable_setLIntegral_Ioc_prod {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℝ≥0∞ × E)) [SFinite μ] {a b : α → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) {f : α × (ℝ≥0∞ × E) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x => ∫⁻ p in Ioc (a x) (b x) ×ˢ univ, f (x, p) ∂μ := by
  set S : Set (α × (ℝ≥0∞ × E)) := {x | a x.1 < x.2.1 ∧ x.2.1 ≤ b x.1} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_fst.comp measurable_snd) (hb.comp measurable_fst))
  have hg : Measurable (S.indicator f) := hf.indicator hSm
  convert hg.lintegral_prod_right' (ν := μ) using 1
  funext x
  rw [← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  refine lintegral_congr fun p => ?_
  by_cases hp : p.1 ∈ Ioc (a x) (b x)
  · rw [indicator_of_mem (show (x, p) ∈ S from hp), indicator_of_mem (mk_mem_prod hp (mem_univ _))]
  · rw [indicator_of_notMem (show (x, p) ∉ S from hp),
      indicator_of_notMem (fun h => hp (mem_prod.1 h).1)]

/-- The history truncated (or padded with its last entry) to length `k + 1`:
`(hᵢ)_{i ≤ k}` when `k ≤ n`. -/
def histTrunc {α : Type*} {n : ℕ} (h : Fin (n + 1) → α) (k : ℕ) : Fin (k + 1) → α :=
  fun i => h ⟨min i n, by omega⟩

theorem measurable_histTrunc {α : Type*} [MeasurableSpace α] (n k : ℕ) :
    Measurable fun h : Fin (n + 1) → α => histTrunc h k :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [MeasurableSpace E] in
theorem histTrunc_mppHist {ω : ℕ → ℝ≥0∞ × E} {n k : ℕ} (hk : k ≤ n) :
    histTrunc (mppHist seqTime seqMark n ω) k = mppHist seqTime seqMark k ω := by
  funext i
  have hi : min (i : ℕ) n = i := min_eq_left (by omega)
  simp only [histTrunc, mppHist, hi]

variable (ν y) in
/-- **The Hellinger process in terms of the history** `h = (tᵢ, zᵢ)_{i ≤ n}`, at a time `s` of
the stratum `(tₙ, tₙ₊₁]`: `∑_{k < n} ∫_{(tₖ, tₖ₊₁] × E} (√yₖ(hₖ, ·) - 1)² +
∫_{(tₙ, s] × E} (√yₙ(h, ·) - 1)²`, with `hₖ = (tᵢ, zᵢ)_{i ≤ k}`. -/
noncomputable def hellingerHist (n : ℕ) (h : Fin (n + 1) → ℝ≥0∞ × E) (s : ℝ≥0∞) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range n,
    ∫⁻ p in Ioc (histTrunc h k (Fin.last k)).1 (histTrunc h (k + 1) (Fin.last (k + 1))).1 ×ˢ univ,
      ENNReal.ofReal ((√(y k (histTrunc h k, p)).toReal - 1) ^ 2) ∂(ennvolume.prod ν)) +
    ∫⁻ p in Ioc (h (Fin.last n)).1 s ×ˢ univ,
      ENNReal.ofReal ((√(y n (h, p)).toReal - 1) ^ 2) ∂(ennvolume.prod ν)

theorem measurable_hellingerHist [SFinite ν] (hy : ∀ n, Measurable (y n)) (n : ℕ) :
    Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞ => hellingerHist ν y n x.1 x.2 := by
  have hH : ∀ m, Measurable fun q : (Fin (m + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      ENNReal.ofReal ((√(y m q).toReal - 1) ^ 2) := fun m =>
    (((hy m).ennreal_toReal.sqrt.sub_const 1).pow_const 2).ennreal_ofReal
  refine Measurable.add (Finset.measurable_sum _ fun k _ => ?_) ?_
  · exact measurable_setLIntegral_Ioc_prod (ennvolume.prod ν)
      (a := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞ => (histTrunc x.1 k (Fin.last k)).1)
      (b := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞ =>
        (histTrunc x.1 (k + 1) (Fin.last (k + 1))).1)
      (f := fun q => ENNReal.ofReal ((√(y k (histTrunc q.1.1 k, q.2)).toReal - 1) ^ 2))
      (measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp
        ((measurable_histTrunc n k).comp measurable_fst)))
      (measurable_fst.comp ((measurable_pi_apply (Fin.last (k + 1))).comp
        ((measurable_histTrunc n (k + 1)).comp measurable_fst)))
      ((hH k).comp (((measurable_histTrunc n k).comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd))
  · exact measurable_setLIntegral_Ioc_prod (ennvolume.prod ν)
      (a := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞ => (x.1 (Fin.last n)).1)
      (b := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞ => x.2)
      (f := fun q => ENNReal.ofReal ((√(y n (q.1.1, q.2)).toReal - 1) ^ 2))
      (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)) measurable_snd
      ((hH n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- **The history form of the Hellinger process**: for increasing points and
`Tₙ ≤ s ≤ Tₙ₊₁` (no lower bound when `n = 0`), `hellingerHist ν y n Yₙ s = H_s`. -/
theorem hellingerHist_mppHist {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) {n : ℕ}
    {s : ℝ≥0∞} (hn : n = 0 ∨ seqTime n ω ≤ s) (hs : s ≤ seqTime (n + 1) ω) :
    hellingerHist ν y n (mppHist seqTime seqMark n ω) s = mppHellingerAt ν y ω s := by
  have hm := monotone_of_mem_mppIncreasing hω
  have hlast : ∫⁻ p in Ioc (seqTime n ω) s ×ˢ univ,
      ENNReal.ofReal ((√(y n (mppHist seqTime seqMark n ω, p)).toReal - 1) ^ 2)
        ∂(ennvolume.prod ν) = ∫⁻ p in Ioc (seqTime n ω) s ×ˢ univ,
      ENNReal.ofReal ((√(mppPredFactor y ω p).toReal - 1) ^ 2) ∂(ennvolume.prod ν) := by
    refine setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
    rw [mppPredFactor_of_mem_Ioc hω hp.1.1 (hp.1.2.trans hs)]
  have hsum : (∑ k ∈ Finset.range n, ∫⁻ p in Ioc (histTrunc (mppHist seqTime seqMark n ω) k
      (Fin.last k)).1 (histTrunc (mppHist seqTime seqMark n ω) (k + 1) (Fin.last (k + 1))).1 ×ˢ
        univ, ENNReal.ofReal ((√(y k (histTrunc (mppHist seqTime seqMark n ω) k, p)).toReal -
          1) ^ 2) ∂(ennvolume.prod ν)) =
      ∑ k ∈ Finset.range n, ∫⁻ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
        ENNReal.ofReal ((√(y k (mppHist seqTime seqMark k ω, p)).toReal - 1) ^ 2)
          ∂(ennvolume.prod ν) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [histTrunc_mppHist hk'.le, histTrunc_mppHist (show k + 1 ≤ n by omega)]
    rfl
  rw [hellingerHist, hsum]
  rcases hn with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact hlast
  · rw [mppHellingerAt, ← Ioc_union_Ioc_eq_Ioc (hm (Nat.zero_le n)) hn, union_prod,
      lintegral_union (measurableSet_Ioc.prod MeasurableSet.univ)
        (disjoint_prod.2 (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl))),
      setLIntegral_mppPredFactor_eq_sum _
        (fun x => ENNReal.ofReal ((√x.toReal - 1) ^ 2)) hω n, ← hlast]
    rfl

variable (ν y) in
/-- **The factor stopped when the Hellinger process exceeds `K`**:
`y^K_n(h, s, z) = yₙ(h, s, z)` if the Hellinger process of the history `h` up to `s` is at most
`K`, and `1` otherwise. -/
noncomputable def hellingerStop (K : ℝ≥0∞) (n : ℕ)
    (x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) : ℝ≥0∞ :=
  if hellingerHist ν y n x.1 x.2.1 ≤ K then y n x else 1

theorem measurable_hellingerStop [SFinite ν] (hy : ∀ n, Measurable (y n)) (K : ℝ≥0∞) (n : ℕ) :
    Measurable (hellingerStop ν y K n) := by
  have h : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      hellingerHist ν y n x.1 x.2.1 :=
    (measurable_hellingerHist hy n).comp
      (f := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => (x.1, x.2.1)) (by fun_prop)
  exact Measurable.ite (measurableSet_le h measurable_const) (hy n) measurable_const

theorem le_hellingerStop (hyε : ∀ n p, ε ≤ y n p) (K : ℝ≥0∞) (n : ℕ) (x) :
    min ε 1 ≤ hellingerStop ν y K n x := by
  unfold hellingerStop
  split_ifs
  · exact min_le_of_left_le (hyε n x)
  · exact min_le_right _ _

theorem hellingerStop_le (hyC : ∀ n p, y n p ≤ C) (K : ℝ≥0∞) (n : ℕ) (x) :
    hellingerStop ν y K n x ≤ max C 1 := by
  unfold hellingerStop
  split_ifs
  · exact le_max_of_le_left (hyC n x)
  · exact le_max_right _ _

open Classical in
/-- **The stopped factor along the path**: for increasing points and a time `s ≤ Tₘ₊₁` for some
`m`, `φ^K(s, z) = φ(s, z)` if `H_s ≤ K` and `1` otherwise. -/
theorem mppPredFactor_hellingerStop {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime)
    (K : ℝ≥0∞) {p : ℝ≥0∞ × E} (hp : ∃ m, p.1 ≤ seqTime (m + 1) ω) :
    mppPredFactor (hellingerStop ν y K) ω p =
      if mppHellingerAt ν y ω p.1 ≤ K then mppPredFactor y ω p else 1 := by
  set m := mppIndex seqTime ω p.1 with hmdef
  have hspec := Nat.find_spec (exists_mppIndex (seqTime (E := E)) ω p.1)
  have h1 : p.1 ≤ seqTime (m + 1) ω := by
    refine hspec.resolve_right fun h => ?_
    obtain ⟨j, hj⟩ := hp
    exact absurd (h j) (not_lt.2 hj)
  have h0 : m = 0 ∨ seqTime m ω ≤ p.1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have hmin := Nat.find_min (exists_mppIndex (seqTime (E := E)) ω p.1)
        (show m - 1 < m by omega)
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at hmin
      exact (not_le.1 fun h' => hmin (Or.inl h')).le
  have hH := hellingerHist_mppHist (ν := ν) (y := y) hω h0 h1
  simp only [mppPredFactor, hellingerStop]
  rw [← hmdef, hH]

end Pathwise

/-! ### The Hellinger integral of the stopped factor -/

section Stopped

omit [MeasurableSpace E] in
/-- **Stopping an increasing integral at level `K`.** For a measure `μ` on `[0, ∞] × E`, a
function `f ≥ 0` and `F(u) = ∫_{(a, u] × E} f dμ`, the integral of `f` over the times `u > a`
with `F(u) ≤ K` is at most `K`. -/
theorem setLIntegral_Ioi_prod_ite_le {mE : MeasurableSpace E} (μ : Measure (ℝ≥0∞ × E))
    (f : ℝ≥0∞ × E → ℝ≥0∞) (a K : ℝ≥0∞) :
    ∫⁻ q in Ioi a ×ˢ univ, (if ∫⁻ p in Ioc a q.1 ×ˢ univ, f p ∂μ ≤ K then f q else 0) ∂μ ≤ K := by
  set F : ℝ≥0∞ → ℝ≥0∞ := fun u => ∫⁻ p in Ioc a u ×ˢ univ, f p ∂μ with hFdef
  have hF : Monotone F := fun u v huv =>
    lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right huv) subset_rfl)
  set S : Set ℝ≥0∞ := Ioi a ∩ F ⁻¹' Iic K with hSdef
  have hSm : MeasurableSet S := measurableSet_Ioi.inter (hF.measurable measurableSet_Iic)
  have hm : ∀ B : Set ℝ≥0∞, MeasurableSet B →
      ∫⁻ q in B ×ˢ univ, f q ∂μ = μ.withDensity f (B ×ˢ univ) := fun B hB =>
    (withDensity_apply f (hB.prod MeasurableSet.univ)).symm
  calc ∫⁻ q in Ioi a ×ˢ univ, (if F q.1 ≤ K then f q else 0) ∂μ
      ≤ ∫⁻ q in S ×ˢ univ, f q ∂μ := by
        rw [← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
          ← lintegral_indicator (hSm.prod MeasurableSet.univ)]
        refine lintegral_mono fun q => ?_
        by_cases hq : q ∈ Ioi a ×ˢ (univ : Set E)
        · rw [indicator_of_mem hq]
          split_ifs with hK
          · rw [indicator_of_mem
              (mk_mem_prod (show q.1 ∈ S from ⟨(mem_prod.1 hq).1, hK⟩) (mem_univ _))]
          · exact zero_le
        · rw [indicator_of_notMem hq]
          exact zero_le
    _ ≤ K := by
        rcases S.eq_empty_or_nonempty with hS | hS
        · rw [hS, empty_prod, Measure.restrict_empty, lintegral_zero_measure]
          exact zero_le
        by_cases hσ : sSup S ∈ S
        · refine (lintegral_mono_set (prod_mono (fun u (hu : u ∈ S) =>
            show u ∈ Ioc a (sSup S) from ⟨hu.1, le_sSup hu⟩) subset_rfl)).trans hσ.2
        · obtain ⟨u, hu_mono, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hS (OrderTop.bddAbove S)
          have hsub : S ⊆ ⋃ n, Ioc a (u n) := fun x hx => by
            have hlt : x < sSup S := lt_of_le_of_ne (le_sSup hx) fun h => hσ (h ▸ hx)
            obtain ⟨n, hn⟩ := (hu_tend.eventually (lt_mem_nhds hlt)).exists
            exact mem_iUnion.2 ⟨n, hx.1, hn.le⟩
          refine (lintegral_mono_set (prod_mono hsub subset_rfl)).trans ?_
          rw [hm _ (MeasurableSet.iUnion fun _ => measurableSet_Ioc), iUnion_prod_const]
          refine le_of_tendsto' (tendsto_measure_iUnion_atTop fun i j hij =>
            prod_mono (Ioc_subset_Ioc_right (hu_mono hij)) subset_rfl) fun n => ?_
          simp only [Function.comp_apply]
          rw [← hm _ measurableSet_Ioc]
          exact (hu_mem n).2

/-- **The stopped factor has Hellinger integral at most `K`**: for increasing points without
explosion, `∫_{(T₀, ∞] × E} (√φ^K - 1)² ds ν(dz) ≤ K`. -/
theorem mppHellinger_hellingerStop_le [SFinite ν]
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime)
    (hexpl : ∀ k : ℕ, ∃ n, (k : ℝ≥0∞) < seqTime n ω) (K : ℝ≥0∞) :
    mppHellinger ν (hellingerStop ν y K) ω ≤ K := by
  have hm := monotone_of_mem_mppIncreasing hω
  have htop : ∀ᵐ q ∂(ennvolume.prod ν), q.1 ≠ ⊤ := by
    rw [ae_iff]
    have : {q : ℝ≥0∞ × E | ¬q.1 ≠ ⊤} = {⊤} ×ˢ univ := by
      ext q
      simp
    rw [this, Measure.prod_prod, ennvolume_singleton, zero_mul]
  refine le_trans (lintegral_mono_ae (ae_restrict_of_ae ?_))
    (setLIntegral_Ioi_prod_ite_le (ennvolume.prod ν)
      (fun q => ENNReal.ofReal ((√(mppPredFactor y ω q).toReal - 1) ^ 2)) (seqTime 0 ω) K)
  filter_upwards [htop] with q hq
  have hp : ∃ m, q.1 ≤ seqTime (m + 1) ω := by
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hq
    obtain ⟨n, hn⟩ := hexpl k
    exact ⟨n, (hk.trans hn).le.trans (hm (Nat.le_succ n))⟩
  rw [mppPredFactor_hellingerStop hω K hp]
  change _ ≤ if mppHellingerAt ν y ω q.1 ≤ K then _ else _
  split_ifs <;> simp

end Stopped

/-! ### Localisation of the density -/

section Localisation

/-- **The densities agree before the Hellinger process exceeds `K`**: on the stratum
`{Tₘ ≤ t < Tₘ₊₁}` and on `{H_t ≤ K}`, the explicit densities of `Pʸ` and of `P^{y^K}` coincide. -/
theorem poissonPredGirsanovDensityAt_hellingerStop {K t : ℝ≥0∞} {m : ℕ}
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t) (hK : mppHellingerAt ν y ω t ≤ K) :
    poissonPredGirsanovDensityAt ν (hellingerStop ν y K) t ω =
      poissonPredGirsanovDensityAt ν y t ω := by
  have hm := monotone_of_mem_mppIncreasing hω.1
  rw [poissonPredGirsanovDensityAt_of_mem hω, poissonPredGirsanovDensityAt_of_mem hω]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have hT : seqTime (k + 1) ω ≤ t :=
      (hm (show k + 1 ≤ m by omega)).trans (hω.2.1.resolve_left (by omega))
    have hH := hellingerHist_mppHist (ν := ν) (y := y) hω.1 (Or.inr (hm (Nat.le_succ k)))
      le_rfl
    simp only [hellingerStop]
    exact ite_eq_left ((hH.trans_le (mppHellingerAt_mono ω hT)).trans hK)
  · congr 3
    refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
    rw [mppPredFactor_hellingerStop hω.1 K ⟨m, hp.1.2.trans hω.2.2.le⟩,
      ite_eq_left ((mppHellingerAt_mono ω hp.1.2).trans hK)]

/-- **An adapted version of the Hellinger process** at the integer times: `gₙ` is
`𝓕ₙ`-measurable, at most `Hₙ` on increasing paths, and equal to `Hₙ` on the strata at time `n`. -/
theorem exists_measurable_mppFiltration_eq_mppHellingerAt [SFinite ν]
    (hy : ∀ n, Measurable (y n)) :
    ∃ g : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞,
      (∀ n : ℕ, Measurable[mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark
        (n : ℝ≥0)] (g n)) ∧
      (∀ n : ℕ, ∀ ω ∈ mppIncreasing seqTime, g n ω ≤ mppHellingerAt ν y ω (n : ℝ≥0)) ∧
      (∀ (n m : ℕ) ω, ω ∈ mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) →
        g n ω = mppHellingerAt ν y ω (n : ℝ≥0)) := by
  choose g hg hgeq using fun n : ℕ => exists_measurable_mppFiltration_eq_tsum_indicator
    (f := fun m h => hellingerHist ν y m h ((n : ℝ≥0) : ℝ≥0∞))
    (fun m => (measurable_hellingerHist hy m).comp
      (f := fun h : Fin (m + 1) → ℝ≥0∞ × E => (h, ((n : ℝ≥0) : ℝ≥0∞))) (by fun_prop))
    ((n : ℝ≥0) : ℝ≥0∞)
  have hstr : ∀ (n m : ℕ) ω, ω ∈ mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) →
      g n ω = mppHellingerAt ν y ω (n : ℝ≥0) := fun n m ω hω => by
    rw [hgeq n ω hω.1, tsum_eq_single m, indicator_of_mem hω,
      hellingerHist_mppHist hω.1 hω.2.1 hω.2.2.le]
    intro k hk
    exact indicator_of_notMem (disjoint_left.1 (pairwise_disjoint_mppStratum _ hk.symm) hω) _
  refine ⟨g, hg, fun n ω hω => ?_, hstr⟩
  by_cases h : ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞)
  · obtain ⟨m, hm⟩ := mem_iUnion.1 h
    exact (hstr n m ω hm).le
  · rw [hgeq n ω hω, tsum_eq_zero_iff.2 fun m => indicator_of_notMem
      (fun h' => h (mem_iUnion.2 ⟨m, h'⟩)) _]
    exact zero_le

omit [MeasurableSpace E] in
/-- A set is null if its traces on a family of sets covering almost everything are null. -/
theorem measure_eq_zero_of_inter_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {A : Set Ω} {D : ℕ → Set Ω} (h : ∀ K, μ (A ∩ D K) = 0) (hD : ∀ᵐ ω ∂μ, ∃ K, ω ∈ D K) :
    μ A = 0 := by
  refine measure_mono_null (t := (⋃ K, A ∩ D K) ∪ {ω | ¬∃ K, ω ∈ D K}) (fun ω hω => ?_)
    (measure_union_null (measure_iUnion_null h) (ae_iff.1 hD))
  by_cases h' : ∃ K, ω ∈ D K
  · obtain ⟨K, hK⟩ := h'
    exact Or.inl (mem_iUnion.2 ⟨K, hω, hK⟩)
  · exact Or.inr h'

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

/-- **`Pʸ` and `P^{y^K}` agree on `{H ≤ K}`.** If `g` is an adapted version of the Hellinger
process (`exists_measurable_mppFiltration_eq_mppHellingerAt`) and `D = ⋂ₙ {gₙ ≤ K}`, then
`Pʸ(B ∩ D) = P^{y^K}(B ∩ D)` for every `B ∈ 𝓕_M`. -/
theorem mppLaw_girsanovKernel_inter_eq_hellingerStop (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] (K : ℝ≥0∞)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hellingerStop ν y K n))]
    {g : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞}
    (hg : ∀ n : ℕ, Measurable[mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark
      (n : ℝ≥0)] (g n))
    (hgeq : ∀ (n m : ℕ) ω, ω ∈ mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) →
      g n ω = mppHellingerAt ν y ω (n : ℝ≥0))
    {M : ℕ} {B : Set (ℕ → ℝ≥0∞ × E)}
    (hB : MeasurableSet[mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark
      (M : ℝ≥0)] B) :
    mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀
        (B ∩ ⋂ n, {ω | g n ω ≤ K}) =
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hellingerStop ν y K n)) μ₀
        (B ∩ ⋂ n, {ω | g n ω ≤ K}) := by
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set QK := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hellingerStop ν y K n))
    μ₀ with hQK
  have hε' : min ε 1 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hε) one_pos).ne'
  have hC' : max C 1 ≠ ⊤ := (max_lt hC.lt_top ENNReal.one_lt_top).ne
  set D : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun N => B ∩ ⋂ (n : ℕ) (_ : n ≤ N + M), {ω | g n ω ≤ K}
    with hDdef
  have hDm : ∀ N, MeasurableSet[𝒢 ((N + M : ℕ) : ℝ≥0)] (D N) := fun N => by
    refine MeasurableSet.inter (𝒢.mono (Nat.cast_le.2 (by omega)) _ hB) ?_
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn => ?_
    exact 𝒢.mono (Nat.cast_le.2 hn) _ (measurableSet_le (hg n) measurable_const)
  have hDanti : Antitone D := fun N N' hNN' ω hω =>
    ⟨hω.1, mem_iInter₂.2 fun n hn => mem_iInter₂.1 hω.2 n (by omega)⟩
  have hDinter : ⋂ N, D N = B ∩ ⋂ n, {ω | g n ω ≤ K} := by
    ext ω
    simp only [hDdef, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨(h 0).1, fun n => (h n).2 n (by omega)⟩,
      fun h N => ⟨h.1, fun n _ => h.2 n⟩⟩
  have heqN : ∀ N, Q (D N) = QK (D N) := fun N => by
    have ht : (((N + M : ℕ) : ℝ≥0) : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    rw [hQ, mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀ hy hε hC hyε hyC ht (hDm N),
      hQK, mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀
        (measurable_hellingerStop hy K) hε' hC' (le_hellingerStop hyε K)
        (hellingerStop_le hyC K) ht (hDm N)]
    refine setLIntegral_congr_fun_ae ((𝒢.le _) _ (hDm N)) ?_
    filter_upwards [ae_mem_iUnion_mppStratum_poissonMPPKernel (μ₀ := μ₀) z₀ ht.ne] with ω hω hD
    obtain ⟨m, hm⟩ := mem_iUnion.1 hω
    have hgK : g (N + M) ω ≤ K := mem_iInter₂.1 hD.2 (N + M) le_rfl
    rw [hgeq _ m ω hm] at hgK
    exact (poissonPredGirsanovDensityAt_hellingerStop hm hgK).symm
  have hmeas : ∀ N, MeasurableSet (D N) := fun N => (𝒢.le _) _ (hDm N)
  have h1 := tendsto_measure_iInter_atTop (μ := Q) (fun N => (hmeas N).nullMeasurableSet) hDanti
    ⟨0, measure_ne_top _ _⟩
  have h2 := tendsto_measure_iInter_atTop (μ := QK) (fun N => (hmeas N).nullMeasurableSet) hDanti
    ⟨0, measure_ne_top _ _⟩
  rw [← hDinter]
  refine tendsto_nhds_unique h1 ?_
  exact h2.congr fun N => (heqN N).symm

/-- **`Pʸ` and `P^{y^K}` agree on `𝓕_∞ ∩ {H ≤ K}`**: with `D = ⋂ₙ {gₙ ≤ K}` as in
`mppLaw_girsanovKernel_inter_eq_hellingerStop`, `Pʸ(A ∩ D) = P^{y^K}(A ∩ D)` for every
`A ∈ 𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. -/
theorem mppLaw_girsanovKernel_inter_eq_hellingerStop_of_iSup (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] (K : ℝ≥0∞)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (hellingerStop ν y K n))]
    {g : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞}
    (hg : ∀ n : ℕ, Measurable[mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark
      (n : ℝ≥0)] (g n))
    (hgeq : ∀ (n m : ℕ) ω, ω ∈ mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) →
      g n ω = mppHellingerAt ν y ω (n : ℝ≥0))
    {A : Set (ℕ → ℝ≥0∞ × E)}
    (hA : MeasurableSet[⨆ t, mppFiltrationNNReal (measurable_seqTime (E := E))
      measurable_seqMark t] A) :
    mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀
        (A ∩ ⋂ n, {ω | g n ω ≤ K}) =
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hellingerStop ν y K n)) μ₀
        (A ∩ ⋂ n, {ω | g n ω ≤ K}) := by
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set QK := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (hellingerStop ν y K n))
    μ₀ with hQK
  set D := ⋂ n, {ω | g n ω ≤ K} with hD
  have hle := iSup_le 𝒢.le
  set S : Set (Set (ℕ → ℝ≥0∞ × E)) :=
    ⋃ N : ℕ, {s | MeasurableSet[natFiltration 𝒢 N] s} with hS
  have hgen : (⨆ t, 𝒢 t) = MeasurableSpace.generateFrom S := by
    exact ((MeasurableSpace.generateFrom_iUnion_measurableSet
      (fun N => (natFiltration 𝒢 N : MeasurableSpace _))).trans
        (iSup_natFiltration_eq 𝒢)).symm
  have hpi : IsPiSystem S := isPiSystem_iUnion_of_monotone _
    (fun N => @MeasurableSpace.isPiSystem_measurableSet _ (natFiltration 𝒢 N))
    fun i j hij s hs => (natFiltration 𝒢).mono hij s hs
  have hext : (Q.restrict D).trim hle = (QK.restrict D).trim hle := by
    refine ext_of_generate_finite S hgen hpi (fun s hs => ?_) ?_
    · obtain ⟨N, hN⟩ := mem_iUnion.1 hs
      have hsm : MeasurableSet[⨆ t, 𝒢 t] s := le_iSup (fun t => (𝒢 t : MeasurableSpace _)) _ s hN
      rw [trim_measurableSet_eq _ hsm, trim_measurableSet_eq _ hsm,
        Measure.restrict_apply (hle s hsm), Measure.restrict_apply (hle s hsm)]
      exact mppLaw_girsanovKernel_inter_eq_hellingerStop z₀ hy hε hC hyε hyC K hg hgeq hN
    · rw [trim_measurableSet_eq _ MeasurableSet.univ, trim_measurableSet_eq _ MeasurableSet.univ,
        Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ]
      exact mppLaw_girsanovKernel_inter_eq_hellingerStop z₀ hy hε hC hyε hyC K hg hgeq (M := 0)
        MeasurableSet.univ
  have := congrArg (fun μ => μ A) hext
  simp only [trim_measurableSet_eq _ hA, Measure.restrict_apply (hle A hA)] at this
  exact this

/-- **Equivalence on `𝓕_∞` for the Poisson process with a random predictable factor, under an
almost surely finite Hellinger integral**. Let `P` be the Poisson process with finite mark
intensity `ν` and `Pʸ` its Girsanov transform with compensator
`φ(t, z) dt ν(dz)`, `φ = mppPredFactor y`, `ε ≤ y ≤ C` (`0 < ε`, `C < ∞`). If the Hellinger
integral `H_∞ = ∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)` is finite `P`-almost surely and
`Pʸ`-almost surely, then `Pʸ` and `P` are equivalent on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. See
Kabanov–Liptser–Shiryaev (1980, equation (155) and Theorem 20) for the general criterion.

The proof localises with the factor `y^K` stopped when the Hellinger process exceeds `K`
(`hellingerStop`), whose Hellinger integral is at most `K`, so that `P^{y^K} ~ P` on `𝓕_∞` by
`trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_hellinger_le`, and `Pʸ`
agrees with `P^{y^K}` on `𝓕_∞ ∩ {H_∞ ≤ K}`. -/
theorem trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_mppHellinger_lt_top
    (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hP : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), mppHellinger ν y ω < ⊤)
    (hQ : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      mppHellinger ν y ω < ⊤) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hPdef
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQdef
  have hle := iSup_le 𝒢.le
  have hε' : min ε 1 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hε) one_pos).ne'
  have hC' : max C 1 ≠ ⊤ := (max_lt hC.lt_top ENNReal.one_lt_top).ne
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_mppFiltration_eq_mppHellingerAt (ν := ν) hy
  set D : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun K => ⋂ n, {ω | g n ω ≤ (K : ℝ≥0∞)} with hD
  have hDm : ∀ K, MeasurableSet[⨆ t, 𝒢 t] (D K) := fun K => MeasurableSet.iInter fun n =>
    le_iSup (fun t => (𝒢 t : MeasurableSpace _)) _ _ (measurableSet_le (hg n) measurable_const)
  have hcover : ∀ ω ∈ mppIncreasing seqTime, mppHellinger ν y ω < ⊤ → ∃ K : ℕ, ω ∈ D K :=
    fun ω hω hH => by
      obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hH.ne
      exact ⟨K, mem_iInter.2 fun n => ((hgle n ω hω).trans
        (mppHellingerAt_le_mppHellinger ω _)).trans hK.le⟩
  have hincP : ∀ᵐ ω ∂P, ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top (fun n x => by
    rw [poissonMPPKernel_apply]; exact ae_poissonNextKernel_lt_or_eq_top z₀ _)
  have hincQ : ∀ᵐ ω ∂Q, ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (poissonMPPKernel ν z₀ n) (hy n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)
  have hcovP : ∀ᵐ ω ∂P, ∃ K : ℕ, ω ∈ D K := by
    filter_upwards [hincP, hP] with ω h1 h2 using hcover ω h1 h2
  have hcovQ : ∀ᵐ ω ∂Q, ∃ K : ℕ, ω ∈ D K := by
    filter_upwards [hincQ, hQ] with ω h1 h2 using hcover ω h1 h2
  have hexplP : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ n, (k : ℝ≥0∞) < seqTime n ω := ae_all_iff.2 fun k =>
    ae_exists_lt_seqTime_mppLaw_poissonMPPKernel z₀ (ENNReal.natCast_ne_top k)
  have hinst : ∀ (K : ℕ) (n : ℕ), IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n)
      (hellingerStop ν y (K : ℝ≥0∞) n)) := fun K n =>
    isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
      (measurable_hellingerStop (ν := ν) hy (K : ℝ≥0∞) n) fun x =>
        girsanovAdmissible_poissonNextKernel z₀ hε' hC'
          (fun q => le_hellingerStop (ν := ν) hyε (K : ℝ≥0∞) n (x, q))
          (fun q => hellingerStop_le (ν := ν) hyC (K : ℝ≥0∞) n (x, q)) (x (Fin.last n)).1
  have hstop : ∀ K : ℕ,
      ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
          (hellingerStop ν y (K : ℝ≥0∞) n)) μ₀).trim hle ≪ P.trim hle ∧
        P.trim hle ≪ (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
          (hellingerStop ν y (K : ℝ≥0∞) n)) μ₀).trim hle) ∧
      ∀ A, MeasurableSet[⨆ t, 𝒢 t] A → Q (A ∩ D K) =
        mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
          (hellingerStop ν y (K : ℝ≥0∞) n)) μ₀ (A ∩ D K) := fun K => by
    refine ⟨trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_hellinger_le z₀
      (measurable_hellingerStop hy (K : ℝ≥0∞)) hε' hC' (le_hellingerStop hyε (K : ℝ≥0∞))
      (hellingerStop_le hyC (K : ℝ≥0∞)) (ENNReal.natCast_ne_top K) ?_, fun A hA =>
        mppLaw_girsanovKernel_inter_eq_hellingerStop_of_iSup z₀ hy hε hC hyε hyC (K : ℝ≥0∞)
          hg hgeq hA⟩
    filter_upwards [hincP, hexplP] with ω h1 h2
    exact mppHellinger_hellingerStop_le h1 h2 (K : ℝ≥0∞)
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [trim_measurableSet_eq _ hA] at h0 ⊢
    refine measure_eq_zero_of_inter_eq_zero (fun K => ?_) hcovQ
    obtain ⟨⟨hac, -⟩, heq⟩ := hstop K
    have h1 := hac (show P.trim hle A = 0 by rw [trim_measurableSet_eq _ hA]; exact h0)
    rw [trim_measurableSet_eq _ hA] at h1
    rw [heq A hA]
    exact measure_mono_null inter_subset_left h1
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [trim_measurableSet_eq _ hA] at h0 ⊢
    refine measure_eq_zero_of_inter_eq_zero (fun K => ?_) hcovP
    obtain ⟨⟨-, hac⟩, heq⟩ := hstop K
    have hAD : MeasurableSet[⨆ t, 𝒢 t] (A ∩ D K) := hA.inter (hDm K)
    have h1 := heq A hA
    rw [measure_mono_null inter_subset_left h0] at h1
    have h2 := hac (show _ = 0 by rw [trim_measurableSet_eq _ hAD]; exact h1.symm)
    rwa [trim_measurableSet_eq _ hAD] at h2

end Localisation

/-! ### The Hellinger affinity -/

section Affinity

omit [MeasurableSpace E] in
/-- `(√a - 1)² = (a - 1) - 2 (√a - 1)` for `a ≥ 0`. -/
theorem sqrt_sub_one_sq_eq {a : ℝ} (ha : 0 ≤ a) : (√a - 1) ^ 2 = (a - 1) - 2 * (√a - 1) := by
  have := Real.sq_sqrt ha
  linear_combination this

/-- `t ↦ (√φ(t, z) - 1)²` is integrable on `(a, b] × E` for `b < ∞` and `φ` bounded, with
integral `∫ (φ - 1) - 2 ∫ (√φ - 1)`. -/
theorem integrableOn_sqrt_toReal_sub_one_sq [IsFiniteMeasure ν] {φ : ℝ≥0∞ × E → ℝ≥0∞}
    (hφ : Measurable φ) (hC : C ≠ ⊤) (hφC : ∀ q, φ q ≤ C) (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b < ⊤) :
    IntegrableOn (fun p => (√(φ p).toReal - 1) ^ 2) (Ioc a b ×ˢ univ) (ennvolume.prod ν) ∧
      ∫ p in Ioc a b ×ˢ univ, (√(φ p).toReal - 1) ^ 2 ∂(ennvolume.prod ν) =
        ∫ p in Ioc a b ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) -
          2 * ∫ p in Ioc a b ×ˢ univ, ((φ p ^ (1 / 2 : ℝ)).toReal - 1) ∂(ennvolume.prod ν) := by
  have h1 := integrableOn_toReal_sub_one (ν := ν) hφ hC hφC a hb
  have h2 := integrableOn_toReal_sub_one (ν := ν) (hφ.pow_const (1 / 2 : ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC)
    (fun q => ENNReal.rpow_le_rpow (hφC q) (by norm_num)) a hb
  have hpt : ∀ p, (√(φ p).toReal - 1) ^ 2 =
      ((φ p).toReal - 1) - 2 * ((φ p ^ (1 / 2 : ℝ)).toReal - 1) := fun p => by
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    exact sqrt_sub_one_sq_eq ENNReal.toReal_nonneg
  have hfun : (fun p => (√(φ p).toReal - 1) ^ 2) =
      fun p => ((φ p).toReal - 1) - 2 * ((φ p ^ (1 / 2 : ℝ)).toReal - 1) := funext hpt
  rw [hfun]
  exact ⟨h1.sub (h2.const_mul 2), by rw [integral_sub h1 (h2.const_mul 2), integral_const_mul]⟩

/-- **The square root of the density**: on the stratum `{Tₘ ≤ t < Tₘ₊₁}`, `t < ∞`,
`√(L^y_t) = L^{√y}_t · exp(-½ ∫_{(T₀, t] × E} (√φ - 1)² ds ν(dz))`. -/
theorem poissonPredGirsanovDensityAt_rpow_half [IsFiniteMeasure ν] (hy : ∀ n, Measurable (y n))
    (hC : C ≠ ⊤) (hyC : ∀ n p, y n p ≤ C) {t : ℝ≥0∞} (ht : t < ⊤) {m : ℕ}
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppStratum seqTime m t) :
    poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ) =
      poissonPredGirsanovDensityAt ν (fun n p => y n p ^ (1 / 2 : ℝ)) t ω *
        ENNReal.ofReal (Real.exp (-(1 / 2) * ∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
          (√(mppPredFactor y ω p).toReal - 1) ^ 2 ∂(ennvolume.prod ν))) := by
  rw [poissonPredGirsanovDensityAt_of_mem hω, poissonPredGirsanovDensityAt_of_mem hω]
  have hφ : Measurable (mppPredFactor y ω) := measurable_mppPredFactor hy ω
  obtain ⟨-, hJ⟩ := integrableOn_sqrt_toReal_sub_one_sq (ν := ν) hφ hC (fun q => hyC _ _)
    (seqTime 0 ω) ht
  have hs : mppPredFactor (fun n p => y n p ^ (1 / 2 : ℝ)) ω =
      fun p => mppPredFactor y ω p ^ (1 / 2 : ℝ) := rfl
  rw [hs, hJ, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.prod_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul, mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

/-- The Hellinger process is the real integral of the square: for `t < ∞` and a bounded factor,
`H_t = ∫_{(T₀, t] × E} (√φ - 1)² ds ν(dz)`. -/
theorem mppHellingerAt_eq_ofReal [IsFiniteMeasure ν] (hy : ∀ n, Measurable (y n)) (hC : C ≠ ⊤)
    (hyC : ∀ n p, y n p ≤ C) {t : ℝ≥0∞} (ht : t < ⊤) (ω : ℕ → ℝ≥0∞ × E) :
    mppHellingerAt ν y ω t = ENNReal.ofReal (∫ p in Ioc (seqTime 0 ω) t ×ˢ univ,
      (√(mppPredFactor y ω p).toReal - 1) ^ 2 ∂(ennvolume.prod ν)) :=
  (ofReal_integral_eq_lintegral_ofReal (integrableOn_sqrt_toReal_sub_one_sq (ν := ν)
    (measurable_mppPredFactor hy ω) hC (fun _ => hyC _ _) (seqTime 0 ω) ht).1
    (ae_of_all _ fun _ => sq_nonneg _)).symm

/-- **The Hellinger process increases to the Hellinger integral**: `H_n → H_∞` as `n → ∞`. -/
theorem tendsto_mppHellingerAt_mppHellinger [SFinite ν] (ω : ℕ → ℝ≥0∞ × E) :
    Tendsto (fun n : ℕ => mppHellingerAt ν y ω n) atTop (𝓝 (mppHellinger ν y ω)) := by
  set f : ℝ≥0∞ × E → ℝ≥0∞ := fun q => ENNReal.ofReal ((√(mppPredFactor y ω q).toReal - 1) ^ 2)
  set m := (ennvolume.prod ν).withDensity f with hm
  have hH : ∀ t : ℝ≥0∞, mppHellingerAt ν y ω t = m (Ioc (seqTime 0 ω) t ×ˢ univ) := fun t =>
    (withDensity_apply f (measurableSet_Ioc.prod MeasurableSet.univ)).symm
  have hnull : m ({⊤} ×ˢ univ) = 0 := withDensity_absolutelyContinuous _ _ (by
    rw [Measure.prod_prod, ennvolume_singleton, zero_mul])
  have hU : (⋃ n : ℕ, Ioc (seqTime 0 ω) n ×ˢ (univ : Set E)) =
      Ioi (seqTime 0 ω) ×ˢ univ \ {⊤} ×ˢ univ := by
    ext q
    simp only [mem_iUnion, mem_prod, mem_Ioc, mem_univ, and_true, Set.mem_sdiff, mem_Ioi,
      mem_singleton_iff]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨h1, ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h2
      exact ⟨n, h1, hn.le⟩
  have hInf : mppHellinger ν y ω = m (⋃ n : ℕ, Ioc (seqTime 0 ω) n ×ˢ (univ : Set E)) := by
    rw [hU, measure_sdiff_null hnull]
    exact (withDensity_apply f (measurableSet_Ioi.prod MeasurableSet.univ)).symm
  simp only [hH, hInf]
  exact tendsto_measure_iUnion_atTop fun i j hij =>
    prod_mono (Ioc_subset_Ioc_right (Nat.cast_le.2 hij)) subset_rfl

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

/-- **The Hellinger affinity where the Hellinger process is large.** For `t < ∞` and a measurable
`T` on which `H_t ≥ K` almost surely, `E_P[√L_t 1_T] ≤ e^{-K/2}`, by
`√L_t = L^{√y}_t e^{-H_t / 2}` and `E_P[L^{√y}_t] = 1`. -/
theorem setLIntegral_rpow_half_poissonPredGirsanovDensityAt_le (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C) {t : ℝ≥0∞}
    (ht : t < ⊤) {T : Set (ℕ → ℝ≥0∞ × E)} (hT : MeasurableSet T)
    {K : ℝ≥0∞} (hTK : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∈ T →
      K ≤ mppHellingerAt ν y ω t) :
    ∫⁻ ω in T, poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) ≤
      ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set L := poissonPredGirsanovDensityAt ν y t with hLdef
  have hεs : ε ^ (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hε) (by norm_num)).ne'
  have hCs : C ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  calc ∫⁻ ω in T, L ω ^ (1 / 2 : ℝ) ∂P
      ≤ ∫⁻ ω in T, poissonPredGirsanovDensityAt ν (fun n p => y n p ^ (1 / 2 : ℝ)) t ω *
          ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) ∂P := by
        refine lintegral_mono_ae ((ae_restrict_iff' hT).2 ?_)
        filter_upwards [hTK, ae_mem_iUnion_mppStratum_poissonMPPKernel (μ₀ := μ₀) z₀ ht.ne]
          with ω hK hω hωT
        obtain ⟨m, hm⟩ := mem_iUnion.1 hω
        rw [poissonPredGirsanovDensityAt_rpow_half hy hC hyC ht hm]
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        have h1 := hK hωT
        rw [mppHellingerAt_eq_ofReal hy hC hyC ht] at h1
        have h2 := ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => sq_nonneg _) h1
        linarith
    _ ≤ ∫⁻ ω, poissonPredGirsanovDensityAt ν (fun n p => y n p ^ (1 / 2 : ℝ)) t ω *
          ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) ∂P := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_poissonPredGirsanovDensityAt (y := fun n p => y n p ^ (1 / 2 : ℝ)) z₀
            (fun n => (hy n).pow_const _) hεs hCs
            (fun n p => ENNReal.rpow_le_rpow (hyε n p) (by norm_num))
            (fun n p => ENNReal.rpow_le_rpow (hyC n p) (by norm_num)) ht, one_mul]

/-- **Bound on the Hellinger affinity at a fixed time.** For `t < ∞`, `S ∈ 𝓕_t` and `K < ∞` with
`H_t ≥ K` almost surely off `S`, `E_P[√L_t] ≤ √(P(S)) √(Pʸ(S)) + e^{-K/2}`. -/
theorem lintegral_rpow_half_poissonPredGirsanovDensityAt_le (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] {t : ℝ≥0∞}
    (ht : t < ⊤) {S : Set (ℕ → ℝ≥0∞ × E)}
    (hS : MeasurableSet[mppFiltration (measurable_seqTime (E := E)) measurable_seqMark t] S)
    {K : ℝ≥0∞} (hSK : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∉ S →
      K ≤ mppHellingerAt ν y ω t)
    (hmeas : AEMeasurable (poissonPredGirsanovDensityAt ν y t)
      (mppLaw (poissonMPPKernel ν z₀) μ₀)) :
    ∫⁻ ω, poissonPredGirsanovDensityAt ν y t ω ^ (1 / 2 : ℝ)
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) ≤
      mppLaw (poissonMPPKernel ν z₀) μ₀ S ^ (1 / 2 : ℝ) *
        mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ S ^ (1 / 2 : ℝ) +
      ENNReal.ofReal (Real.exp (-(1 / 2) * K.toReal)) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set L := poissonPredGirsanovDensityAt ν y t with hLdef
  have hSm : MeasurableSet S := (mppFiltration (measurable_seqTime (E := E)) measurable_seqMark).le
    t S hS
  rw [← lintegral_add_compl _ hSm]
  refine add_le_add ?_ ?_
  · have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.restrict S) Real.HolderConjugate.two_two
      (f := fun _ => 1) (g := fun ω => L ω ^ (1 / 2 : ℝ)) aemeasurable_const
      (hmeas.restrict.pow_const _)
    have hg : ∀ ω, (L ω ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = L ω := fun ω => by
      rw [← ENNReal.rpow_mul]
      norm_num
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, hg] at h
    rw [← mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀ hy hε hC hyε hyC ht hS] at h
    exact h
  · exact setLIntegral_rpow_half_poissonPredGirsanovDensityAt_le z₀ hy hε hC hyε hyC ht
      hSm.compl hSK

omit [IsFiniteMeasure ν] [MeasurableSingletonClass E] [IsProbabilityMeasure μ₀] in
/-- If the Hellinger integral is infinite almost surely on a measurable set `A`, the events
`A ∩ {gₙ < K}` for an adapted version `g` of the Hellinger process have vanishing probability. -/
theorem tendsto_measure_inter_lt_of_ae_mppHellinger_eq_top [SFinite ν]
    {μ : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure μ] {g : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞}
    (hgm : ∀ n, Measurable (g n))
    (hgeq : ∀ (n m : ℕ) ω, ω ∈ mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) →
      g n ω = mppHellingerAt ν y ω (n : ℝ≥0))
    (hstr : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞))
    {A : Set (ℕ → ℝ≥0∞ × E)} (hA : MeasurableSet A)
    (htop : ∀ᵐ ω ∂μ, ω ∈ A → mppHellinger ν y ω = ⊤) (K : ℝ≥0∞) (hK : K ≠ ⊤) :
    Tendsto (fun n => μ (A ∩ {ω | g n ω < K})) atTop (𝓝 0) := by
  have hmeas : ∀ n, MeasurableSet (A ∩ {ω | g n ω < K}) := fun n =>
    hA.inter (measurableSet_lt (hgm n) measurable_const)
  simp_rw [← lintegral_indicator_one (hmeas _)]
  rw [← lintegral_zero (μ := μ)]
  refine tendsto_lintegral_of_dominated_convergence 1
    (fun n => measurable_one.indicator (hmeas n))
    (fun n => ae_of_all _ fun ω => indicator_le_self' (fun _ _ => zero_le) ω)
    (by simp) ?_
  filter_upwards [hstr, htop] with ω h1 h2
  by_cases hωA : ω ∈ A
  · have h3 := tendsto_mppHellingerAt_mppHellinger (ν := ν) (y := y) ω
    rw [h2 hωA] at h3
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually (lt_mem_nhds hK.lt_top))
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    obtain ⟨m, hm⟩ := mem_iUnion.1 (h1 n)
    refine indicator_of_notMem (fun h => ?_) _
    have h4 : g n ω < K := h.2
    rw [hgeq n m ω hm] at h4
    exact absurd (hN n hn) (not_lt.2 h4.le)
  · exact tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ =>
      indicator_of_notMem (fun (h : ω ∈ A ∩ {ω | g n ω < K}) => hωA h.1) _

omit [IsFiniteMeasure ν] [MeasurableSingletonClass E] [IsProbabilityMeasure μ₀] in
/-- If the Hellinger integral is infinite almost surely, the events `{gₙ < K}` for an adapted
version `g` of the Hellinger process have vanishing probability. -/
theorem tendsto_measure_lt_of_ae_mppHellinger_eq_top [SFinite ν] {μ : Measure (ℕ → ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ] {g : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞} (hgm : ∀ n, Measurable (g n))
    (hgeq : ∀ (n m : ℕ) ω, ω ∈ mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) →
      g n ω = mppHellingerAt ν y ω (n : ℝ≥0))
    (hstr : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞))
    (htop : ∀ᵐ ω ∂μ, mppHellinger ν y ω = ⊤) (K : ℝ≥0∞) (hK : K ≠ ⊤) :
    Tendsto (fun n => μ {ω | g n ω < K}) atTop (𝓝 0) := by
  have h := tendsto_measure_inter_lt_of_ae_mppHellinger_eq_top hgm hgeq hstr MeasurableSet.univ
    (by filter_upwards [htop] with ω h _ using h) K hK
  simpa only [univ_inter] using h

/-- **The Hellinger affinity tends to `0`** when the Hellinger integral is infinite almost surely,
under `P` or under `Pʸ`: `E_P[√Lₙ] → 0`. -/
theorem tendsto_lintegral_rpow_half_poissonPredGirsanovDensityAt (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (htop : (∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), mppHellinger ν y ω = ⊤) ∨
      ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
        mppHellinger ν y ω = ⊤)
    (hmeas : ∀ n : ℕ, AEMeasurable (poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞))
      (mppLaw (poissonMPPKernel ν z₀) μ₀)) :
    Tendsto (fun n : ℕ => ∫⁻ ω, poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞) ω ^
      (1 / 2 : ℝ) ∂(mppLaw (poissonMPPKernel ν z₀) μ₀)) atTop (𝓝 0) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  obtain ⟨g, hg, -, hgeq⟩ := exists_measurable_mppFiltration_eq_mppHellingerAt (ν := ν) hy
  have hgm : ∀ n, Measurable (g n) := fun n => (hg n).mono (𝒢.le _) le_rfl
  have hstrP : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_all_iff.2 fun n => ae_mem_iUnion_mppStratum_poissonMPPKernel z₀ ENNReal.coe_ne_top
  have hincQ : ∀ᵐ ω ∂Q, ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (poissonMPPKernel ν z₀ n) (hy n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)
  have hstrQ : ∀ᵐ ω ∂Q, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_all_iff.2 fun n => by
      filter_upwards [hincQ, ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred
        (μ₀ := μ₀) z₀ hy hε hC hyε hyC (ENNReal.coe_lt_top (r := (n : ℝ≥0)))] with ω h1 h2
      exact (mem_iUnion_mppStratum_iff h1 _).2 h2
  -- the product of the square roots tends to `0`
  have hprod : ∀ K : ℝ≥0∞, K ≠ ⊤ → Tendsto (fun n => P {ω | g n ω < K} ^ (1 / 2 : ℝ) *
      Q {ω | g n ω < K} ^ (1 / 2 : ℝ)) atTop (𝓝 0) := fun K hK => by
    have hsq : ∀ (μ : Measure (ℕ → ℝ≥0∞ × E)) [IsProbabilityMeasure μ],
        (∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞)) →
        (∀ᵐ ω ∂μ, mppHellinger ν y ω = ⊤) →
        Tendsto (fun n => μ {ω | g n ω < K} ^ (1 / 2 : ℝ)) atTop (𝓝 0) := fun μ _ h1 h2 => by
      have := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp
        (tendsto_measure_lt_of_ae_mppHellinger_eq_top hgm hgeq h1 h2 K hK)
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    have hle1 : ∀ (μ : Measure (ℕ → ℝ≥0∞ × E)) [IsProbabilityMeasure μ] (n : ℕ),
        μ {ω | g n ω < K} ^ (1 / 2 : ℝ) ≤ 1 := fun μ _ n =>
      ENNReal.rpow_le_one prob_le_one (by norm_num)
    rcases htop with h | h
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsq P hstrP h)
        (fun n => zero_le) fun n => ?_
      calc _ ≤ P {ω | g n ω < K} ^ (1 / 2 : ℝ) * 1 := mul_le_mul' le_rfl (hle1 Q n)
        _ = _ := mul_one _
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsq Q hstrQ h)
        (fun n => zero_le) fun n => ?_
      calc _ ≤ 1 * Q {ω | g n ω < K} ^ (1 / 2 : ℝ) := mul_le_mul' (hle1 P n) le_rfl
        _ = _ := one_mul _
  -- the exponential term tends to `0`
  have hexp : Tendsto (fun K : ℕ => ENNReal.ofReal (Real.exp (-(1 / 2) * (K : ℝ≥0∞).toReal)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
    simp only [ENNReal.toReal_natCast]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_nhds_zero.1 hexp _ hδ2).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hprod (K : ℝ≥0∞) (ENNReal.natCast_ne_top K)) _ hδ2]
    with n hn
  have hb := lintegral_rpow_half_poissonPredGirsanovDensityAt_le z₀ hy hε hC hyε hyC
    (t := ((n : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_lt_top (S := {ω | g n ω < K})
    (measurableSet_lt (hg n) measurable_const) (K := (K : ℝ≥0∞)) (by
      filter_upwards [hstrP] with ω h hω
      obtain ⟨m, hm⟩ := mem_iUnion.1 (h n)
      rw [← hgeq n m ω hm]
      exact not_lt.1 hω) (hmeas n)
  calc _ ≤ _ := hb
    _ ≤ δ / 2 + δ / 2 := add_le_add hn hK
    _ = δ := ENNReal.add_halves δ

/-- On a finite-time test set, the Hellinger affinity bounds the tilted probability where
the density is at most one and the original probability on its complement. -/
private theorem measure_density_threshold_inter_le (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    {t : ℝ≥0} {f : (ℕ → ℝ≥0∞ × E) → ℝ}
    (hf : Measurable[mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark t] f)
    (hL : f =ᵐ[mppLaw (poissonMPPKernel ν z₀) μ₀]
      fun ω => (poissonPredGirsanovDensityAt ν y t ω).toReal)
    {S : Set (ℕ → ℝ≥0∞ × E)}
    (hS : MeasurableSet[mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark t] S) :
    let P := mppLaw (poissonMPPKernel ν z₀) μ₀
    let Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀
    let L := poissonPredGirsanovDensityAt ν y t
    let B := {ω | f ω ≤ 1}
    Q (B ∩ S) ≤ ∫⁻ ω in S, L ω ^ (1 / 2 : ℝ) ∂P ∧
      P (Bᶜ ∩ S) ≤ ∫⁻ ω in S, L ω ^ (1 / 2 : ℝ) ∂P := by
  let 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark
  let L := poissonPredGirsanovDensityAt ν y t
  let B := {ω | f ω ≤ 1}
  have hB : MeasurableSet[𝒢 t] B := measurableSet_le hf measurable_const
  have hfin (ω) : L ω ≠ ⊤ := poissonPredGirsanovDensityAt_ne_top_of_le hC hyC _ ω
  constructor
  · rw [mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral z₀ hy hε hC hyε hyC
      (ENNReal.coe_lt_top (r := t)) (hB.inter hS)]
    refine le_trans ?_ (lintegral_mono_set (inter_subset_right (s := B)))
    refine lintegral_mono_ae ((ae_restrict_iff' (𝒢.le t _ (hB.inter hS))).2 ?_)
    filter_upwards [hL] with ω h hω
    have h1 : L ω ≤ 1 := by
      have h2 : (L ω).toReal ≤ 1 := h ▸ hω.1
      rw [← ENNReal.ofReal_toReal (hfin ω)]
      exact ENNReal.ofReal_le_one.2 h2
    calc L ω = L ω ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ L ω ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge h1 (by norm_num)
  · rw [← setLIntegral_one]
    refine le_trans ?_ (lintegral_mono_set (inter_subset_right (s := Bᶜ)))
    refine lintegral_mono_ae ((ae_restrict_iff' (𝒢.le t _ (hB.compl.inter hS))).2 ?_)
    filter_upwards [hL] with ω h hω
    have h2 : 1 < (L ω).toReal := h ▸ not_le.1 hω.1
    have h3 : 1 ≤ L ω := by
      rw [← ENNReal.ofReal_toReal (hfin ω), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h2.le
    exact ENNReal.one_le_rpow h3 (by norm_num)

/-- **Mutual singularity on `𝓕_∞` for the Poisson process with a random predictable factor**.
Let `P` be the Poisson process with finite mark intensity `ν` and
`Pʸ` its Girsanov transform with compensator `φ(t, z) dt ν(dz)`, `φ = mppPredFactor y`,
`ε ≤ y ≤ C` (`0 < ε`, `C < ∞`). If the Hellinger integral
`H_∞ = ∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)` is infinite `P`-almost surely, or `Pʸ`-almost surely,
then `Pʸ` and `P` are mutually singular on `𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t`. See
Kabanov–Liptser–Shiryaev (1980, equation (155) and Theorem 20) for the general criterion.

The Hellinger affinity `E_P[√Lₙ]` tends to `0` (`√Lₙ = L^{√y}ₙ e^{-Hₙ / 2}`), and the events
`{Lₙ ≤ 1}` along a subsequence give, by Borel–Cantelli, a set of `𝓕_∞` that is `Pʸ`-null and
`P`-conull. -/
theorem trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_mutuallySingular_of_ae_mppHellinger
    (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (htop : (∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), mppHellinger ν y ω = ⊤) ∨
      ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
        mppHellinger ν y ω = ⊤) :
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ⟂ₘ
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set L : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ :=
    fun n => poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞) with hLdef
  obtain ⟨L', hL', hmart⟩ := exists_martingale_mppGirsanovDensityAt (G := poissonMPPKernel ν z₀)
    (y := y) (μ₀ := μ₀) hy (ae_poissonMPPKernel_lt_or_eq_top z₀) fun t =>
      ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred z₀ hy hε hC hyε hyC
        ENNReal.coe_lt_top
  have hLL' : ∀ n : ℕ, L' n =ᵐ[P] L n := fun n => by
    change L' n =ᵐ[P] poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞)
    rw [← mppGirsanovDensityAt_poissonMPPKernel z₀ hy hε hC hyε hyC ENNReal.coe_lt_top]
    exact hL' n
  have hfin : ∀ n ω, L n ω ≠ ⊤ := fun n ω => poissonPredGirsanovDensityAt_ne_top_of_le hC hyC _ ω
  have hmL' : ∀ n : ℕ, Measurable[𝒢 (n : ℝ≥0)] fun ω => (L' n ω).toReal := fun n =>
    (hmart.stronglyAdapted n).measurable
  have hmeas : ∀ n : ℕ, AEMeasurable (L n) P := fun n => by
    refine ((hmL' n).mono (𝒢.le _) le_rfl).ennreal_ofReal.aemeasurable.congr ?_
    filter_upwards [hLL' n] with ω h
    rw [h, ENNReal.ofReal_toReal (hfin n ω)]
  have hlim := tendsto_lintegral_rpow_half_poissonPredGirsanovDensityAt z₀ hy hε hC hyε hyC htop
    hmeas
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k
  choose nk hnk using fun k : ℕ => (ENNReal.tendsto_nhds_zero.1 hlim _ (hpos k)).exists
  set B : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k => {ω | (L' (nk k) ω).toReal ≤ 1} with hB
  have hBm : ∀ k, MeasurableSet[𝒢 (nk k : ℝ≥0)] (B k) := fun k =>
    measurableSet_le (hmL' (nk k)) measurable_const
  have hbounds (k : ℕ) :
      Q (B k) ≤ ∫⁻ ω, L (nk k) ω ^ (1 / 2 : ℝ) ∂P ∧
        P (B k)ᶜ ≤ ∫⁻ ω, L (nk k) ω ^ (1 / 2 : ℝ) ∂P := by
    simpa only [inter_univ, setLIntegral_univ] using
      measure_density_threshold_inter_le z₀ hy hε hC hyε hyC (hmL' (nk k))
        ((hLL' (nk k)).mono fun _ h => congrArg ENNReal.toReal h) (S := univ) MeasurableSet.univ
  have hQB : ∀ k, Q (B k) ≤ 2⁻¹ ^ k := fun k => (hbounds k).1.trans (hnk k)
  have hPB : ∀ k, P (B k)ᶜ ≤ 2⁻¹ ^ k := fun k => (hbounds k).2.trans (hnk k)
  have hsum : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).ne'
  have hA : MeasurableSet[⨆ t, 𝒢 t] (limsup B atTop) :=
    @MeasurableSet.measurableSet_limsup _ (⨆ t, 𝒢 t) B fun k =>
      le_iSup (fun t => (𝒢 t : MeasurableSpace _)) _ _ (hBm k)
  have hQA : Q (limsup B atTop) = 0 :=
    measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum hQB))
  have hPA : P (limsup B atTop)ᶜ = 0 := by
    refine measure_mono_null ?_ (measure_limsup_atTop_eq_zero (s := fun k => (B k)ᶜ)
      (ne_top_of_le_ne_top hsum (tsum_le_tsum hPB)))
    rw [limsup_compl]
    exact liminf_le_limsup
  exact ⟨limsup B atTop, hA, by rw [trim_measurableSet_eq _ hA]; exact hQA,
    by rw [trim_measurableSet_eq _ hA.compl]; exact hPA⟩

/-- **Local singularity on the event of an infinite Hellinger integral.** If `A` is a measurable
set on which the Hellinger integral is infinite almost surely under `P` and under `Pʸ`, there is
`S ∈ 𝓕_∞` with `Pʸ(S ∩ A) = 0` and `P(Sᶜ ∩ A) = 0`. -/
theorem exists_measurableSet_iSup_mppLaw_girsanovKernel_inter_eq_zero (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    {A : Set (ℕ → ℝ≥0∞ × E)} (hA : MeasurableSet A)
    (hAP : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), ω ∈ A → mppHellinger ν y ω = ⊤)
    (hAQ : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ω ∈ A → mppHellinger ν y ω = ⊤) :
    ∃ S, MeasurableSet[⨆ t, mppFiltrationNNReal (measurable_seqTime (E := E))
        measurable_seqMark t] S ∧
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ (S ∩ A) = 0 ∧
      mppLaw (poissonMPPKernel ν z₀) μ₀ (Sᶜ ∩ A) = 0 := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  set L : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ :=
    fun n => poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞) with hLdef
  obtain ⟨g, hg, -, hgeq⟩ := exists_measurable_mppFiltration_eq_mppHellingerAt (ν := ν) hy
  have hgm : ∀ n, Measurable (g n) := fun n => (hg n).mono (𝒢.le _) le_rfl
  have hstrP : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_all_iff.2 fun n => ae_mem_iUnion_mppStratum_poissonMPPKernel z₀ ENNReal.coe_ne_top
  have hincQ : ∀ᵐ ω ∂Q, ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (poissonMPPKernel ν z₀ n) (hy n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)
  have hstrQ : ∀ᵐ ω ∂Q, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_all_iff.2 fun n => by
      filter_upwards [hincQ, ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred
        (μ₀ := μ₀) z₀ hy hε hC hyε hyC (ENNReal.coe_lt_top (r := (n : ℝ≥0)))] with ω h1 h2
      exact (mem_iUnion_mppStratum_iff h1 _).2 h2
  obtain ⟨L', hL', hmart⟩ := exists_martingale_mppGirsanovDensityAt (G := poissonMPPKernel ν z₀)
    (y := y) (μ₀ := μ₀) hy (ae_poissonMPPKernel_lt_or_eq_top z₀) fun t =>
      ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred z₀ hy hε hC hyε hyC
        ENNReal.coe_lt_top
  have hLL' : ∀ n : ℕ, L' n =ᵐ[P] L n := fun n => by
    change L' n =ᵐ[P] poissonPredGirsanovDensityAt ν y ((n : ℝ≥0) : ℝ≥0∞)
    rw [← mppGirsanovDensityAt_poissonMPPKernel z₀ hy hε hC hyε hyC ENNReal.coe_lt_top]
    exact hL' n
  have hmL' : ∀ n : ℕ, Measurable[𝒢 (n : ℝ≥0)] fun ω => (L' n ω).toReal := fun n =>
    (hmart.stronglyAdapted n).measurable
  have hexp : Tendsto (fun K : ℕ => ENNReal.ofReal (Real.exp (-(1 / 2) * (K : ℝ≥0∞).toReal)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
    simp only [ENNReal.toReal_natCast]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num)
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k
  choose K hK using fun k : ℕ => (ENNReal.tendsto_nhds_zero.1 hexp _ (hpos k)).exists
  choose nk hnk using fun k : ℕ =>
    ((ENNReal.tendsto_nhds_zero.1 (tendsto_measure_inter_lt_of_ae_mppHellinger_eq_top (μ := P)
      hgm hgeq hstrP hA hAP (K k : ℝ≥0∞) (ENNReal.natCast_ne_top _)) _ (hpos k)).and
    (ENNReal.tendsto_nhds_zero.1 (tendsto_measure_inter_lt_of_ae_mppHellinger_eq_top (μ := Q)
      hgm hgeq hstrQ hA hAQ (K k : ℝ≥0∞) (ENNReal.natCast_ne_top _)) _ (hpos k))).exists
  set B : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k => {ω | (L' (nk k) ω).toReal ≤ 1} with hB
  set G : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k => {ω | (K k : ℝ≥0∞) ≤ g (nk k) ω} with hG
  set R : ℕ → Set (ℕ → ℝ≥0∞ × E) := fun k => A ∩ {ω | g (nk k) ω < K k} with hR
  have hBm : ∀ k, MeasurableSet[𝒢 (nk k : ℝ≥0)] (B k) := fun k =>
    measurableSet_le (hmL' (nk k)) measurable_const
  have hGm : ∀ k, MeasurableSet[𝒢 (nk k : ℝ≥0)] (G k) := fun k =>
    measurableSet_le measurable_const (hg (nk k))
  have hGm' : ∀ k, MeasurableSet (G k) := fun k => (𝒢.le _) _ (hGm k)
  have htail : ∀ k, ∫⁻ ω in G k, L (nk k) ω ^ (1 / 2 : ℝ) ∂P ≤ 2⁻¹ ^ k := fun k =>
    (setLIntegral_rpow_half_poissonPredGirsanovDensityAt_le z₀ hy hε hC hyε hyC
      ENNReal.coe_lt_top (hGm' k) (K := (K k : ℝ≥0∞)) (by
        filter_upwards [hstrP] with ω h hω
        obtain ⟨m, hm⟩ := mem_iUnion.1 (h (nk k))
        rw [← hgeq (nk k) m ω hm]
        exact hω)).trans (hK k)
  have hbounds (k : ℕ) :=
    measure_density_threshold_inter_le z₀ hy hε hC hyε hyC (hmL' (nk k))
      ((hLL' (nk k)).mono fun _ h => congrArg ENNReal.toReal h) (hGm k)
  have hQ1 : ∀ k, Q (B k ∩ G k) ≤ 2⁻¹ ^ k := fun k => (hbounds k).1.trans (htail k)
  have hP1 : ∀ k, P ((B k)ᶜ ∩ G k) ≤ 2⁻¹ ^ k := fun k => (hbounds k).2.trans (htail k)
  have hsum : ∑' k : ℕ, ((2⁻¹ : ℝ≥0∞) ^ k + 2⁻¹ ^ k) ≠ ⊤ := by
    have h : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := by
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).ne'
    rw [tsum_add]
    exact ENNReal.add_ne_top.2 ⟨h, h⟩
  have hsplit : ∀ k ω, ω ∈ A → ω ∈ G k ∨ ω ∈ R k := fun k ω hω => by
    by_cases h : (K k : ℝ≥0∞) ≤ g (nk k) ω
    · exact Or.inl h
    · exact Or.inr ⟨hω, not_le.1 h⟩
  refine ⟨limsup B atTop, @MeasurableSet.measurableSet_limsup _ (⨆ t, 𝒢 t) B fun k =>
    le_iSup (fun t => (𝒢 t : MeasurableSpace _)) _ _ (hBm k), ?_, ?_⟩
  · refine measure_mono_null (t := limsup (fun k => B k ∩ G k ∪ R k) atTop) (fun ω hω => ?_)
      (measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum fun k =>
        (measure_union_le _ _).trans (add_le_add (hQ1 k) (hnk k).2))))
    have h1 := hω.1
    rw [mem_limsup_iff_frequently_mem] at h1 ⊢
    refine h1.mono fun k hk => ?_
    rcases hsplit k ω hω.2 with h | h
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr h
  · refine measure_mono_null (t := limsup (fun k => (B k)ᶜ ∩ G k ∪ R k) atTop) (fun ω hω => ?_)
      (measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum fun k =>
        (measure_union_le _ _).trans (add_le_add (hP1 k) (hnk k).1))))
    have h1 : ∀ᶠ k in atTop, ω ∉ B k := by
      have := hω.1
      rw [mem_compl_iff, mem_limsup_iff_frequently_mem, not_frequently] at this
      exact this
    rw [mem_limsup_iff_frequently_mem]
    refine h1.frequently.mono fun k hk => ?_
    rcases hsplit k ω hω.2 with h | h
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr h

end Affinity

/-! ### The class `𝔽¹₂` with a random factor -/

section Class

variable (ν y) in
/-- **The class `𝔽¹₂` of random factors with a finite Hellinger integral**, relative to a law `μ` on
the canonical space: the Hellinger integral `∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)` of the predictable
factor `φ = mppPredFactor y` is finite `μ`-almost surely. -/
def IsMPPHellingerFinite (μ : Measure (ℕ → ℝ≥0∞ × E)) : Prop :=
  ∀ᵐ ω ∂μ, mppHellinger ν y ω < ⊤

variable [IsFiniteMeasure ν] [MeasurableSingletonClass E] {μ₀ : Measure (ℝ≥0∞ × E)}
  [IsProbabilityMeasure μ₀]

/-- **Hellinger characterization of Poisson equivalence for a random predictable factor**.
Let `P` be the Poisson process
with finite mark intensity `ν` and `Pʸ` its Girsanov transform with compensator `φ(t, z) dt ν(dz)`,
`φ = mppPredFactor y`, `ε ≤ y ≤ C` (`0 < ε`, `C < ∞`). Then `Pʸ` and `P` are equivalent on
`𝓕_∞ = ⨆_{t ≥ 0} 𝓕_t` iff the Hellinger integral `∫_{(T₀, ∞] × E} (√φ - 1)² ds ν(dz)` is finite
`P`-almost surely and `Pʸ`-almost surely. The two-law criterion corresponds to applying
Kabanov–Liptser–Shiryaev (1980, equation (155) and Theorem 20) in both directions. -/
theorem girsanovKernel_poissonMPPKernel_equivalent_iff (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] :
    ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ∧
    (mppLaw (poissonMPPKernel ν z₀) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le) ≪
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).trim
        (iSup_le (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark).le)) ↔
    IsMPPHellingerFinite ν y (mppLaw (poissonMPPKernel ν z₀) μ₀) ∧
      IsMPPHellingerFinite ν y (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
        μ₀) := by
  refine ⟨fun ⟨hQP, hPQ⟩ => ?_, fun ⟨hP, hQ⟩ =>
    trim_iSup_mppLaw_girsanovKernel_poissonMPPKernel_equivalent_of_ae_mppHellinger_lt_top z₀ hy
      hε hC hyε hyC hP hQ⟩
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  set Q := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hQ
  set 𝒢 := mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark with h𝒢
  have hle := iSup_le 𝒢.le
  obtain ⟨g, hg, -, hgeq⟩ := exists_measurable_mppFiltration_eq_mppHellingerAt (ν := ν) hy
  have hstrP : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_all_iff.2 fun n => ae_mem_iUnion_mppStratum_poissonMPPKernel z₀ ENNReal.coe_ne_top
  have hincQ : ∀ᵐ ω ∂Q, ω ∈ mppIncreasing seqTime := ae_mppLaw_lt_or_eq_top fun n x =>
    (girsanovKernel_apply_absolutelyContinuous (poissonMPPKernel ν z₀ n) (hy n) x).ae_le
      (ae_poissonMPPKernel_lt_or_eq_top z₀ n x)
  have hstrQ : ∀ᵐ ω ∂Q, ∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞) :=
    ae_all_iff.2 fun n => by
      filter_upwards [hincQ, ae_exists_lt_seqTime_mppLaw_girsanovKernel_poissonMPPKernel_pred
        (μ₀ := μ₀) z₀ hy hε hC hyε hyC (ENNReal.coe_lt_top (r := (n : ℝ≥0)))] with ω h1 h2
      exact (mem_iUnion_mppStratum_iff h1 _).2 h2
  set A : Set (ℕ → ℝ≥0∞ × E) := ⋂ K : ℕ, ⋃ n : ℕ, {ω | (K : ℝ≥0∞) ≤ g n ω} with hAdef
  have hAm : MeasurableSet[⨆ t, 𝒢 t] A := MeasurableSet.iInter fun K =>
    MeasurableSet.iUnion fun n => le_iSup (fun t => (𝒢 t : MeasurableSpace _)) _ _
      (measurableSet_le measurable_const (hg n))
  have hA1 : ∀ ω, (∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞)) →
      ω ∈ A → mppHellinger ν y ω = ⊤ := fun ω h hω => by
    by_contra hne
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hne
    obtain ⟨n, hn⟩ := mem_iUnion.1 (mem_iInter.1 hω K)
    obtain ⟨m, hm⟩ := mem_iUnion.1 (h n)
    have h1 : (K : ℝ≥0∞) ≤ g n ω := hn
    rw [hgeq n m ω hm] at h1
    exact absurd (h1.trans (mppHellingerAt_le_mppHellinger ω _)) (not_le.2 hK)
  have hA2 : ∀ ω, (∀ n : ℕ, ω ∈ ⋃ m, mppStratum seqTime m ((n : ℝ≥0) : ℝ≥0∞)) →
      mppHellinger ν y ω = ⊤ → ω ∈ A := fun ω h hω => by
    refine mem_iInter.2 fun K => ?_
    have h3 := tendsto_mppHellingerAt_mppHellinger (ν := ν) (y := y) ω
    rw [hω] at h3
    obtain ⟨n, hn⟩ := (h3.eventually (lt_mem_nhds (ENNReal.natCast_lt_top K))).exists
    obtain ⟨m, hm⟩ := mem_iUnion.1 (h n)
    refine mem_iUnion.2 ⟨n, ?_⟩
    change (K : ℝ≥0∞) ≤ g n ω
    rw [hgeq n m ω hm]
    exact hn.le
  obtain ⟨S, hSm, hQS, hPS⟩ := exists_measurableSet_iSup_mppLaw_girsanovKernel_inter_eq_zero z₀
    hy hε hC hyε hyC (hle A hAm) (by filter_upwards [hstrP] with ω h using hA1 ω h)
    (by filter_upwards [hstrQ] with ω h using hA1 ω h)
  have hQA : Q A = 0 := by
    have h1 : Q (Sᶜ ∩ A) = 0 := by
      have h := hQP (show P.trim hle (Sᶜ ∩ A) = 0 by
        rw [trim_measurableSet_eq _ (hSm.compl.inter hAm)]; exact hPS)
      rwa [trim_measurableSet_eq _ (hSm.compl.inter hAm)] at h
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null hQS h1)
    by_cases h : ω ∈ S
    · exact Or.inl ⟨h, hω⟩
    · exact Or.inr ⟨h, hω⟩
  have hPA : P A = 0 := by
    have h1 : P (S ∩ A) = 0 := by
      have h := hPQ (show Q.trim hle (S ∩ A) = 0 by
        rw [trim_measurableSet_eq _ (hSm.inter hAm)]; exact hQS)
      rwa [trim_measurableSet_eq _ (hSm.inter hAm)] at h
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null h1 hPS)
    by_cases h : ω ∈ S
    · exact Or.inl ⟨h, hω⟩
    · exact Or.inr ⟨h, hω⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hstrP, measure_eq_zero_iff_ae_notMem.1 hPA] with ω h1 h2
    exact lt_top_iff_ne_top.2 fun h => h2 (hA2 ω h1 h)
  · filter_upwards [hstrQ, measure_eq_zero_iff_ae_notMem.1 hQA] with ω h1 h2
    exact lt_top_iff_ne_top.2 fun h => h2 (hA2 ω h1 h)

end Class

end ProbabilityTheory.MarkedPointProcess
