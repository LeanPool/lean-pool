/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import LeanPool.SolaUnique.Paper.Excess.Trunc

/-!
# Sink measures `s_ℓ^±` (`eq:sinks`)

After Lemma `lem:level`, in the setting of Section 7
under Assumption (T), for an integer `ℓ ≥ 1`.

The data fixed before are arguments, in the form of `lem_level`: (T) with its constant `M₀`; the
measures `m_k`; the real Borel `ū̃` (`ut`); `Dū` (`G`); `m_*` ((ts2)). Then:
* `ς_ℓ^+ = ς_ℓ` is the measure of Lemma `lem:level`, given with the conclusion of `lem_level`
  about it: nonnegative, `ς_ℓ^+(𝓜) ≤ M₀`, not charging polar sets, `ς_ℓ^+({ū̃ < ℓ}) = 0`, and
  `(eq:Y-eq)` for every real `k > ℓ`, every class of `Y_{ℓ,k}` and every `φ ∈ C_c^∞(ℝⁿ)`;
* `ς_ℓ^-` is the corresponding measure for the pair `(a⁻, -ū)` (`conjugateField a`), whose
  measures, representative and `m_*` are `-m_k`, `-ū̃`, `-m_*` (`lem_trunc` (ts5)); it is given
  with the same conclusion of `lem_level` for that pair.

`(eq:sinks)`: `s_ℓ^+ = m_*^- ⌞ {ū̃ > ℓ} + ς_ℓ^+` and `s_ℓ^- = m_*^+ ⌞ {ū̃ < -ℓ} + ς_ℓ^-`, with
`m_*^±` the Jordan parts of `m_*`. The conclusion, in the manuscript's order:
* `s_ℓ^±` are nonnegative measures on `𝓜` with masses at most `2M₀` and do not charge polar
  sets; `s_ℓ^+` is carried by `{ū̃ ≥ ℓ}` and `s_ℓ^-` by `{ū̃ ≤ -ℓ}` (the complements are null);
* `s_ℓ^-` is the measure `s_ℓ^+` of the pair `(a⁻, -ū)`: `(-m_*)^- ⌞ {-ū̃ > ℓ} + ς_ℓ^-`;
* "In view of (eq:Y-eq), `s_ℓ^+` dominates all sinks of the functions `Y_{ℓ,k}`, `k > ℓ`, while
  `β_k^+` is one of their sources": the right side of `(eq:Y-eq)`,
  `𝒯_k = m_* ⌞ {ℓ < ū̃ < k} + β_k^+ - ς_ℓ^+` (the measure `-div a(x, DY_{ℓ,k})`), satisfies, for
  every real `k > ℓ` and every Borel `E ⊆ 𝓜`, `𝒯_k^-(E) ≤ s_ℓ^+(E)` and
  `β_k^+(E) ≤ 𝒯_k(E) + s_ℓ^+(E)`. The bound `s_ℓ^+` does not depend on `k`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

private theorem signedMeasure_eq_of_band_restrictions {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) {μ ν : SignedMeasure X}
    (h : ∀ k : ℝ, 0 < k → μ.restrict {x | |f x| < k} = ν.restrict {x | |f x| < k}) :
    μ = ν := by
  refine VectorMeasure.ext fun E hE => ?_
  let band (j : ℕ) : Set X := {x | |f x| < (j.succ : ℝ)}
  have hband (j : ℕ) : MeasurableSet (band j) := by
    simp only [band, abs_lt]
    exact (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)
  have hmono : Monotone (fun j => E ∩ band j) := by
    intro i j hij x hx
    refine ⟨hx.1, ?_⟩
    change |f x| < (j.succ : ℝ)
    exact (show |f x| < (i.succ : ℝ) from hx.2).trans_le
      (Nat.cast_le.mpr (Nat.succ_le_succ hij))
  have hcover : (⋃ j, E ∩ band j) = E := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun _ => Set.inter_subset_left
    · intro x hx
      obtain ⟨j, hj⟩ := exists_nat_gt |f x|
      refine Set.mem_iUnion.mpr ⟨j, hx, ?_⟩
      change |f x| < (j.succ : ℝ)
      exact hj.trans_le (Nat.cast_le.mpr (Nat.le_succ j))
  have heq : (fun j => μ (E ∩ band j)) = fun j => ν (E ∩ band j) := by
    funext j
    have hj : (0 : ℝ) < (j.succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hrestrict : μ.restrict (band j) = ν.restrict (band j) := h (j.succ : ℝ) hj
    rw [← VectorMeasure.restrict_apply μ (hband j) hE,
      ← VectorMeasure.restrict_apply ν (hband j) hE, hrestrict]
  have hμ := μ.tendsto_vectorMeasure_iUnion_atTop_nat hmono (fun j => hE.inter (hband j))
  have hν := ν.tendsto_vectorMeasure_iUnion_atTop_nat hmono (fun j => hE.inter (hband j))
  rw [hcover, heq] at hμ
  rw [hcover] at hν
  exact tendsto_nhds_unique hμ hν

private theorem negPart_le_of_neg_apply_le {X : Type*} [MeasurableSpace X]
    {τ : SignedMeasure X} {s : Measure X} [IsFiniteMeasure s]
    (h : ∀ E : Set X, MeasurableSet E → -τ E ≤ s.real E)
    {E : Set X} (hE : MeasurableSet E) : τ.toJordanDecomposition.negPart E ≤ s E := by
  obtain ⟨A, hA, _, hAneg, _, hneg⟩ := τ.toJordanDecomposition_spec
  have hreal : τ.toJordanDecomposition.negPart.real E ≤ s.real E := by
    rw [hneg, SignedMeasure.toMeasureOfLEZero_real_apply _ hAneg hA.compl hE]
    exact (h _ (hA.compl.inter hE)).trans (measureReal_mono Set.inter_subset_right)
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

private theorem restrict_add_mass_le {X : Type*} [MeasurableSpace X]
    {μ ς : Measure X} {M : ℝ} (hμ : μ Set.univ ≤ ENNReal.ofReal M)
    (hς : ς Set.univ ≤ ENNReal.ofReal M) (A : Set X) :
    (μ.restrict A + ς) Set.univ ≤ ENNReal.ofReal (2 * M) := by
  rw [add_apply, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show ENNReal.ofReal 2 = 2 by norm_num, two_mul]
  exact add_le_add ((Measure.restrict_le_self Set.univ).trans hμ) hς

/-- `eq:sinks`: the sink measures `s_ℓ^±`. -/
theorem eq_sinks {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(P.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    -- `ū̃`
    (ut : (Fin n → ℝ) → ℝ) (_hutm : Measurable ut)
    (_hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    -- `m_*` (lem:trunc, (ts2))
    (mstar : SignedMeasure ↥(P.carrier Ω))
    (_hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k})
    (ℓ : ℕ) (_hℓ : 1 ≤ ℓ)
    -- `ς_ℓ^+`: the measure of `lem_level` for `(a, ū)`
    (ςp : Measure ↥(P.carrier Ω)) [IsFiniteMeasure ςp]
    (_hςp : ςp Set.univ ≤ ENNReal.ofReal M₀ ∧
      (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) → ςp E = 0) ∧
      ςp {x | ut (x : Fin n → ℝ) < ℓ} = 0 ∧
      ∀ k : ℝ, (ℓ : ℝ) < k → ∀ Y : SobolevSpace Ω p,
        Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => max (min (u x) k - ℓ) 0) →
        ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(mstar.restrict
                {x | (ℓ : ℝ) < ut (x : Fin n → ℝ) ∧ ut (x : Fin n → ℝ) < k})) +
              (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)})) -
              ∫ x, φ (x : Fin n → ℝ) ∂ςp)
    -- `ς_ℓ^-`: the measure of `lem_level` for `(a⁻, -ū)`, with `-m_k`, `-ū̃`, `-m_*`
    (ςm : Measure ↥(P.carrier Ω)) [IsFiniteMeasure ςm]
    (_hςm : ςm Set.univ ≤ ENNReal.ofReal M₀ ∧
      (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) → ςm E = 0) ∧
      ςm {x | -ut (x : Fin n → ℝ) < ℓ} = 0 ∧
      ∀ k : ℝ, (ℓ : ℝ) < k → ∀ Y : SobolevSpace Ω p,
        Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => max (min (-u x) k - ℓ) 0) →
        ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x => dot (conjugateField a x (WithLp.ofLp (Y.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (conjugateField a x (WithLp.ofLp (Y.grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((-mstar).restrict
                {x | (ℓ : ℝ) < -ut (x : Fin n → ℝ) ∧ -ut (x : Fin n → ℝ) < k})) +
              (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((-(m k)).restrict {x | k ≤ -ut (x : Fin n → ℝ)})) -
              ∫ x, φ (x : Fin n → ℝ) ∂ςm) :
    -- (eq:sinks)
    let sp : Measure ↥(P.carrier Ω) :=
      mstar.toJordanDecomposition.negPart.restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)} + ςp
    let sm : Measure ↥(P.carrier Ω) :=
      mstar.toJordanDecomposition.posPart.restrict {x | ut (x : Fin n → ℝ) < -(ℓ : ℝ)} + ςm
    -- masses at most `2M₀`
    (sp Set.univ ≤ ENNReal.ofReal (2 * M₀) ∧ sm Set.univ ≤ ENNReal.ofReal (2 * M₀)) ∧
    -- no charge on polar sets
    (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
      sp E = 0 ∧ sm E = 0) ∧
    -- `s_ℓ^+` is carried by `{ū̃ ≥ ℓ}`, `s_ℓ^-` by `{ū̃ ≤ -ℓ}`
    (sp {x | ut (x : Fin n → ℝ) < ℓ} = 0 ∧ sm {x | -(ℓ : ℝ) < ut (x : Fin n → ℝ)} = 0) ∧
    -- `s_ℓ^-` is the measure `s_ℓ^+` of the pair `(a⁻, -ū)`
    sm = (-mstar).toJordanDecomposition.negPart.restrict
        {x | (ℓ : ℝ) < -ut (x : Fin n → ℝ)} + ςm ∧
    -- `s_ℓ^+` dominates the sinks of `Y_{ℓ,k}`, and `β_k^+` is one of their sources
    ∀ k : ℝ, (ℓ : ℝ) < k → ∀ E : Set ↥(P.carrier Ω), MeasurableSet E →
      (SignedMeasure.toJordanDecomposition
          (mstar.restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ) ∧ ut (x : Fin n → ℝ) < k} +
            (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} -
            ςp.toSignedMeasure)).negPart E ≤ sp E ∧
      (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} E ≤
        (mstar.restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ) ∧ ut (x : Fin n → ℝ) < k} +
          (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} -
          ςp.toSignedMeasure) E + sp.real E := by
  intro sp sm
  let f : P.carrier Ω → ℝ := fun x => ut (x : Fin n → ℝ)
  have hf : Measurable f := _hutm.comp measurable_subtype_coe
  -- The truncation identity determines the supplied `mstar` on all of the carrier.
  obtain ⟨_, _, _, _, _, _, _, μ, hμmass, hμpolar, hμtrunc, _⟩ :=
    lem_trunc P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0 u _hu M₀ _hT m _hm
  obtain ⟨hμrestrict, hβ⟩ := hμtrunc ut _hutm _hut
  have hstar : mstar = μ :=
    signedMeasure_eq_of_band_restrictions hf
      (fun k hk => (_hmstar k hk).symm.trans (hμrestrict k hk))
  rw [← hstar] at hμmass hμpolar
  have hneg : mstar.toJordanDecomposition.negPart ≤ mstar.totalVariation := by
    intro E
    rw [SignedMeasure.totalVariation, add_apply]
    exact le_add_of_nonneg_left bot_le
  have hpos : mstar.toJordanDecomposition.posPart ≤ mstar.totalVariation := by
    intro E
    rw [SignedMeasure.totalVariation, add_apply]
    exact le_add_of_nonneg_right bot_le
  refine ⟨⟨restrict_add_mass_le ((hneg Set.univ).trans hμmass) _hςp.1 _,
      restrict_add_mass_le ((hpos Set.univ).trans hμmass) _hςm.1 _⟩, ?_, ?_, ?_, ?_⟩
  · intro E hE hpolar
    have hpnull := _hςp.2.1 E hE hpolar
    have hmnull := _hςm.2.1 E hE hpolar
    have hnull := hμpolar E hE hpolar
    have hp0 : mstar.toJordanDecomposition.negPart E = 0 :=
      nonpos_iff_eq_zero.mp ((hneg E).trans_eq hnull)
    have hm0 : mstar.toJordanDecomposition.posPart E = 0 :=
      nonpos_iff_eq_zero.mp ((hpos E).trans_eq hnull)
    dsimp only [sp, sm]
    rw [add_apply, add_apply, hpnull, hmnull, add_zero, add_zero]
    exact ⟨nonpos_iff_eq_zero.mp ((Measure.restrict_le_self E).trans_eq hp0),
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self E).trans_eq hm0)⟩
  · have hlt : MeasurableSet {x | f x < (ℓ : ℝ)} := measurableSet_lt hf measurable_const
    have hgt : MeasurableSet {x | -(ℓ : ℝ) < f x} := measurableSet_lt measurable_const hf
    have hpempty : {x | f x < (ℓ : ℝ)} ∩ {x | (ℓ : ℝ) < f x} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      exact (lt_asymm (show f x < (ℓ : ℝ) from hx.1)) hx.2
    have hmempty : {x | -(ℓ : ℝ) < f x} ∩ {x | f x < -(ℓ : ℝ)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      exact (lt_asymm (show -(ℓ : ℝ) < f x from hx.1)) hx.2
    have hmset : {x | -(ℓ : ℝ) < f x} = {x | -f x < (ℓ : ℝ)} := by
      ext x
      exact neg_lt.symm
    have hmnull : ςm {x | -(ℓ : ℝ) < f x} = 0 := hmset ▸ _hςm.2.2.1
    constructor
    · change (mstar.toJordanDecomposition.negPart.restrict _ + ςp)
        {x | f x < (ℓ : ℝ)} = 0
      rw [add_apply, Measure.restrict_apply hlt, hpempty, measure_empty, zero_add]
      exact _hςp.2.2.1
    · change (mstar.toJordanDecomposition.posPart.restrict _ + ςm)
        {x | -(ℓ : ℝ) < f x} = 0
      rw [add_apply, Measure.restrict_apply hgt, hmempty, measure_empty, zero_add, hmnull]
  · have hset : {x | f x < -(ℓ : ℝ)} = {x | (ℓ : ℝ) < -f x} := by
      ext x
      exact lt_neg.symm
    change mstar.toJordanDecomposition.posPart.restrict {x | f x < -(ℓ : ℝ)} + ςm = _
    rw [SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_negPart, hset]
  · intro k hk E hE
    let A : Set (P.carrier Ω) := {x | (ℓ : ℝ) < f x ∧ f x < k}
    let B : Set (P.carrier Ω) := {x | (ℓ : ℝ) < f x}
    let β := (m k).restrict {x | k ≤ f x}
    let τ := mstar.restrict A + β - ςp.toSignedMeasure
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)
    have hAB : A ⊆ B := fun _ hx => hx.1
    -- The negative Jordan part on the band is bounded by its restriction to the upper set.
    have hsource (F : Set (P.carrier Ω)) (hF : MeasurableSet F) : β F ≤ τ F + sp.real F := by
      change β F ≤ (mstar.restrict A + β - ςp.toSignedMeasure) F +
        (mstar.toJordanDecomposition.negPart.restrict B + ςp).real F
      rw [sub_apply, add_apply,
        VectorMeasure.restrict_apply _ hA hF, Measure.toSignedMeasure_apply_measurable hF,
        mstar.apply_eq_posPart_real_sub_negPart_real (hF.inter hA), measureReal_add_apply,
        measureReal_restrict_apply hF]
      have hmono : mstar.toJordanDecomposition.negPart.real (F ∩ A) ≤
          mstar.toJordanDecomposition.negPart.real (F ∩ B) :=
        measureReal_mono (Set.inter_subset_inter_right F hAB)
      linarith [measureReal_nonneg (μ := mstar.toJordanDecomposition.posPart) (s := F ∩ A)]
    have hkpos : 0 < k := (Nat.cast_nonneg ℓ).trans_lt hk
    have hτ (F : Set (P.carrier Ω)) (hF : MeasurableSet F) : -τ F ≤ sp.real F := by
      have hnonneg : 0 ≤ β F := ((hβ k hkpos).1 F hF).1
      linarith [hsource F hF]
    exact ⟨negPart_le_of_neg_apply_le hτ hE, hsource E hE⟩

end PLaplace.Paper

end
