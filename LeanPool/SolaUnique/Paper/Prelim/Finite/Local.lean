/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import Mathlib.Data.EReal.Basic

import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
import LeanPool.SolaUnique.Library.Sobolev.Product.Local
import LeanPool.SolaUnique.Paper.Appendix.A1
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.QeSubsequence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Consistency and finiteness on an open set (`lem:finite#local`)

From the paper's proof: the local statement of `lem:finite`, taken over
word for word from `PLaplace.Paper.lem_finite`. A quasi continuous representative on `Q` of
`T_k u ∈ W^{1,p}_loc(Q)` is a function quasi continuous on `Q` and equal to `T_k u` a.e. in `Q`.
The consistency needs no growth bound; under the local linear bounds (with `C_K` depending on `K`
and `u`, uniform in `k ≥ 1`) the normalized truncations vanish in `W^{1,p}_loc(Q)` (functions and
gradients in `L^p(V)` for every open `V` with compact closure in `Q`, along real `k → ∞`, for every
choice of the gradients) and `ut` is finite q.e. in `Q`. The domain `Ω` does not enter.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

open DMOP

private theorem finite_local_qc_congr {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Q B : Set (Fin n → ℝ)} (hB : IsPolar p B) {f g : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousOn p Q f) (hfg : Set.EqOn f g (Q \ B)) :
    IsQuasiContinuousOn p Q g := by
  intro ε hε
  obtain ⟨O, hO, hOb, hfc⟩ := hf (ε / 2) (by positivity)
  have hc : capacity p B < ENNReal.ofReal (ε / 2) := hB.trans_lt (by positivity)
  rw [Capacity.wholeCap_eq_iInf_open hp B] at hc
  obtain ⟨U, hU⟩ := iInf_lt_iff.mp hc
  obtain ⟨hUo, hU⟩ := iInf_lt_iff.mp hU
  obtain ⟨hBU, hUc⟩ := iInf_lt_iff.mp hU
  refine ⟨O ∪ U, hO.union hUo, ?_,
    (hfc.mono (Set.sdiff_subset_sdiff_right Set.subset_union_left)).congr ?_⟩
  · calc
      capacity p (O ∪ U) ≤ capacity p O + capacity p U := capacity_union_le hp O U
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hOb hUc
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  · intro x hx
    exact (hfg ⟨hx.1, fun h => hx.2 (Or.inr (hBU h))⟩).symm

private theorem finite_local_tendsto_eLpNorm {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι} {p : ℝ} (hp : 0 < p)
    {f : ι → α → E} (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ)
    {b : ι → ℝ} (hb : Tendsto b l (𝓝 0))
    (hfb : ∀ᶠ i in l, ∫ x, ‖f i x‖ ^ p ∂μ ≤ b i) :
    Tendsto (fun i => eLpNorm (f i) (ENNReal.ofReal p) μ) l (𝓝 0) := by
  have ht : Tendsto (fun i => eLpNorm (f i) (ENNReal.ofReal p) μ ^ p) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb)
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hfb] with i hi
    have hI := (hf i).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at hI
    rw [← lintegral_ofReal_norm_rpow_eq hp (hf i).aestronglyMeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ => Real.rpow_nonneg
          (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hi
  have h := (ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto (0 : ENNReal) |>.comp ht
  rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] at h
  exact h.congr fun i => ENNReal.rpow_rpow_inv hp.ne' _

private theorem finite_local_cutoff_finite {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (Q : TopologicalSpace.Opens (Fin n → ℝ))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ)))
    {ut : (Fin n → ℝ) → EReal} {v a : ℕ → (Fin n → ℝ) → ℝ}
    {G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hjet : ∀ j, MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (v j) (G j))
    (hqc : ∀ j, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (a j))
    (hae : ∀ j, a j =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] v j)
    (hunit : ∀ j x, (ut x = ⊤ ∨ ut x = ⊥) → |a j x| = 1)
    (hlim : ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Q →
      Tendsto (fun j => eLpNorm (v j) (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ))))
        atTop (𝓝 0) ∧ Tendsto
        (fun j => eLpNorm (G j) (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ))))
        atTop (𝓝 0)) :
    QuasiEverywhereOn p K (fun x => ut x ≠ ⊤ ∧ ut x ≠ ⊥) := by
  obtain ⟨U, hKU, hUc, _⟩ := exists_open_between_compact_and_open hK hKQ
  obtain ⟨ζ, hζ, hζrange, hζsup, hζK⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) U.isOpen hK.isClosed hKU
  have hζc : HasCompactSupport ζ := by
    rw [HasCompactSupport, tsupport, hζsup]
    exact hUc
  let Dζ (x : Fin n → ℝ) (i : Fin n) := fderiv ℝ ζ x (Pi.single i 1)
  have hDc : Continuous Dζ :=
    continuous_pi fun i => (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : HasCompactSupport Dζ := by
    refine (hζc.fderiv ℝ).mono ?_
    intro x hx
    by_contra hn
    apply hx
    ext i
    simp [Dζ, Function.notMem_support.mp hn]
  obtain ⟨C, hC⟩ := hDc.bounded_above_of_compact_support hDs
  have hzero : MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp))
      (fun _ => 0) (fun _ => 0) := by
    exact ⟨fun _ _ _ => MemLp.zero', fun _ _ _ => MemLp.zero', by simp [HasWeakGradient]⟩
  -- The product rule leaves a term for the derivative of the cutoff.
  let z (j : ℕ) (x : Fin n → ℝ) := ζ x * v j x
  let H (j : ℕ) (x : Fin n → ℝ) := ζ x • G j x + v j x • Dζ x
  have hjetζ (j : ℕ) : MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (z j) (H j) :=
    smooth_mul_locJet (hjet j) hζ hζc
  have hlimζ (V : TopologicalSpace.Opens (Fin n → ℝ))
      (hVc : IsCompact (closure (V : Set (Fin n → ℝ)))) (hVQ : closure (V : Set (Fin n → ℝ)) ⊆ Q) :
      Tendsto (fun j => eLpNorm (z j - (fun _ => 0)) (ENNReal.ofReal p)
        (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (H j - (fun _ => 0)) (ENNReal.ofReal p)
        (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    let μ : Measure (Fin n → ℝ) := volume.restrict (V : Set (Fin n → ℝ))
    let q := ENNReal.ofReal p
    have hq : 1 ≤ q := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_lt_two.trans hp).le
    obtain ⟨hv, hg⟩ := hlim V hVc hVQ
    have hζnorm (x : Fin n → ℝ) : ‖ζ x‖ ≤ 1 :=
      have h := hζrange (Set.mem_range_self x)
      (Real.norm_of_nonneg h.1).trans_le h.2
    have hmax : Tendsto (fun j => eLpNorm (G j) q μ +
        ENNReal.ofReal C * eLpNorm (v j) q μ) atTop (𝓝 0) := by
      have hh := ENNReal.Tendsto.const_mul hv (a := ENNReal.ofReal C) (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at hh
      simpa only [add_zero] using hg.add hh
    simp only [show (fun _ : Fin n → ℝ => (0 : ℝ)) = 0 from rfl,
      show (fun _ : Fin n → ℝ => (0 : Fin n → ℝ)) = 0 from rfl, sub_zero]
    constructor
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
        (fun _ => zero_le) (fun j => ?_)
      exact eLpNorm_mono ((hjetζ j).1 V hVc hVQ).aestronglyMeasurable fun x => by
        dsimp only [z]
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hζnorm x)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
        (fun _ => zero_le) (fun j => ?_)
      let H₁ (x : Fin n → ℝ) := ζ x • G j x
      let H₂ (x : Fin n → ℝ) := v j x • Dζ x
      have hm₁ : AEStronglyMeasurable H₁ μ :=
        hζ.continuous.aestronglyMeasurable.smul ((hjet j).2.1 V hVc hVQ).aestronglyMeasurable
      have hm₂ : AEStronglyMeasurable H₂ μ :=
        ((hjet j).1 V hVc hVQ).aestronglyMeasurable.smul hDc.aestronglyMeasurable
      calc
        eLpNorm (H j) q μ ≤ eLpNorm H₁ q μ + eLpNorm H₂ q μ :=
          eLpNorm_add_le (f := H₁) (g := H₂) hq
        _ ≤ _ := add_le_add (eLpNorm_mono hm₁ fun x => by
            dsimp only [H₁]
            rw [norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hζnorm x))
          (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm₂ (.of_forall fun x => by
            dsimp only [H₂]
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)) q)
  obtain ⟨σ, -, hσ⟩ := (lem_qc.qe_subsequence p hp hpn).2 Q (fun _ => 0) (fun _ => 0)
    z H hzero hjetζ hlimζ
  let b (j : ℕ) (x : Fin n → ℝ) := ζ x * a j x
  have hb (j : ℕ) : IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (b j) := by
    intro ε hε
    obtain ⟨O, hO, hOc, hcont⟩ := hqc j ε hε
    exact ⟨O, hO, hOc, hζ.continuous.continuousOn.mul hcont⟩
  have hba (j : ℕ) : b j =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z j := by
    filter_upwards [hae j] with x hx
    exact congrArg (ζ x * ·) hx
  have hzqc := isQuasiContinuousOn_of_continuous (one_lt_two.trans hp)
    (Q : Set (Fin n → ℝ)) (continuous_const (y := (0 : ℝ)))
  have ht := hσ (fun _ => 0) b hzqc Filter.EventuallyEq.rfl hb hba
  unfold QuasiEverywhereOn at ht ⊢
  refine isPolar_mono ?_ ht
  rintro x ⟨hxK, hx⟩
  refine ⟨hKQ hxK, fun hxlim => ?_⟩
  have hbad : ut x = ⊤ ∨ ut x = ⊥ := by simpa only [not_and_or, not_ne_iff] using hx
  have habs : Tendsto (fun j => |b (σ j) x|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hxlim.abs
  have he (j : ℕ) : |b (σ j) x| = 1 := by
    dsimp only [b]
    rw [(hζK x).mp hxK, one_mul]
    exact hunit _ _ hbad
  exact zero_ne_one (tendsto_nhds_unique (habs.congr he) tendsto_const_nhds)

/-- `lem:finite#local`: the consistent extended-real representative on an
open set `Q`, and, under the local linear bounds, vanishing of `T_k u / k` in `W^{1,p}_loc(Q)` and
finiteness q.e. in `Q`. -/
theorem lem_finite.local {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ),
      MemLpLoc Q 1 le_rfl u →
      (∀ (k : ℝ) (hk : 0 < k), ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
        MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => trunc k hk (u x)) G) →
      ∃ ut : (Fin n → ℝ) → EReal,
        (∀ (k : ℝ) (hk : 0 < k),
          IsQuasiContinuousOn p (Q : Set (Fin n → ℝ))
            (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal) ∧
          (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal)
            =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => trunc k hk (u x))) ∧
        ((∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) →
            ∃ C_K : ℝ, ∀ (k : ℝ) (hk : 0 < k), 1 ≤ k → ∀ G : (Fin n → ℝ) → (Fin n → ℝ),
              MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp))
                (fun x => trunc k hk (u x)) G →
              ∫ x in K, len (G x) ^ p ≤ C_K * (1 + k)) →
          (∀ G : ℝ → (Fin n → ℝ) → (Fin n → ℝ),
            (∀ (k : ℝ) (hk : 0 < k),
              MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp))
                (fun x => trunc k hk (u x)) (G k)) →
            ∀ V : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
              closure (V : Set (Fin n → ℝ)) ⊆ Q →
              Tendsto (fun k : Set.Ioi (0 : ℝ) =>
                  eLpNorm (fun x => (k : ℝ)⁻¹ * trunc k k.property (u x)) (ENNReal.ofReal p)
                    (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
              Tendsto (fun k : Set.Ioi (0 : ℝ) =>
                  eLpNorm ((k : ℝ)⁻¹ • G k) (ENNReal.ofReal p)
                    (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0)) ∧
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => ut x ≠ ⊤ ∧ ut x ≠ ⊥)) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  intro Q u hu hT
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  let μ : Measure (Fin n → ℝ) := volume.restrict (Q : Set (Fin n → ℝ))
  have hpos (j : ℕ) : 0 < (j : ℝ) + 1 := Nat.cast_add_one_pos j
  choose grad hgrad using hT
  have hrep := (lem_qc.closure_representative p hp hpn).2
  choose f hf hfae _ using
    fun j : ℕ => hrep Q _ _ (hgrad ((j : ℝ) + 1) (hpos j))
  let B : Set (Fin n → ℝ) := ⋃ i : ℕ, ⋃ j : ℕ,
    {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ i ≤ j ∧
      f i x ≠ trunc ((i : ℝ) + 1) (hpos i) (f j x)}
  have hB : IsPolar p B := by
    refine isPolar_iUnion hp₁ fun i => isPolar_iUnion hp₁ fun j => ?_
    by_cases hij : i ≤ j
    · have hcont := DP1_qc_comp (hf j) Set.Subset.rfl (DP1_continuous_trunc (hpos i))
      have hae : f i =ᵐ[μ] fun x => trunc ((i : ℝ) + 1) (hpos i) (f j x) := by
        filter_upwards [hfae i, hfae j] with x hxi hxj
        rw [hxi, hxj, DP1_trunc_trunc _ _ (add_le_add_left (Nat.cast_le.mpr hij) 1)]
      have hq := (A1.{0} hp hpn).2.2.1 Q _ _ (hf i) hcont hae
      unfold QuasiEverywhereOn at hq
      refine isPolar_mono ?_ hq
      rintro x ⟨hx, -, hne⟩
      exact ⟨hx, hne⟩
    · exact isPolar_mono (fun _ hx => (hij hx.2.1).elim) (isPolar_empty hp₁)
  let ut (x : Fin n → ℝ) := limsup (fun j => (f j x : EReal)) atTop
  -- Almost everywhere, all sufficiently high integer truncations equal the original value.
  have hut_ae : ut =ᵐ[μ] fun x => (u x : EReal) := by
    filter_upwards [ae_all_iff.2 hfae] with x hx
    obtain ⟨N, hN⟩ := exists_nat_gt |u x|
    have he : ∀ᶠ j : ℕ in atTop, (f j x : EReal) = (u x : EReal) := by
      filter_upwards [eventually_ge_atTop N] with j hj
      have hj' : (N : ℝ) ≤ j := Nat.cast_le.mpr hj
      rw [hx j, DP1_trunc_eq_self (hpos j) (by linarith)]
    exact (limsup_congr he).trans (limsup_const _)
  let a (k : ℝ) (x : Fin n → ℝ) :=
    (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal
  have hqa (k : ℝ) (hk : 0 < k) : IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (a k) := by
    obtain ⟨m, hm⟩ := exists_nat_ge k
    have hkm : k ≤ (m : ℝ) + 1 := by linarith
    refine finite_local_qc_congr hp₁ hB
      (DP1_qc_comp (hf m) Set.Subset.rfl (DP1_continuous_trunc hk)) ?_
    intro x hx
    have hc (i j : ℕ) (hij : i ≤ j) :
        trunc ((i : ℝ) + 1) (hpos i) (f j x) = f i x := by
      by_contra hn
      exact hx.2 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, hx.1, hij, Ne.symm hn⟩⟩)
    exact (DP1_clip_limsup hc hk hkm).symm
  have ha (k : ℝ) (hk : 0 < k) : a k =ᵐ[μ] fun x => trunc k hk (u x) := by
    filter_upwards [hut_ae] with x hx
    dsimp only [a]
    rw [hx, DP1_clip_coe hk, EReal.toReal_coe]
  refine ⟨ut, fun k hk => ⟨hqa k hk, ha k hk⟩, fun hC => ?_⟩
  have hstrong (G : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
      (hG : ∀ (k : ℝ) (hk : 0 < k),
        MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => trunc k hk (u x)) (G k))
      (V : TopologicalSpace.Opens (Fin n → ℝ)) (hVc : IsCompact (closure (V : Set (Fin n → ℝ))))
      (hVQ : closure (V : Set (Fin n → ℝ)) ⊆ Q) :
      Tendsto (fun k : Set.Ioi (0 : ℝ) => eLpNorm (fun x => (k : ℝ)⁻¹ * trunc k k.property (u x))
        (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun k : Set.Ioi (0 : ℝ) => eLpNorm ((k : ℝ)⁻¹ • G k)
        (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    -- The growth hypothesis applies to the compact closure of the open test set.
    let μV : Measure (Fin n → ℝ) := volume.restrict (V : Set (Fin n → ℝ))
    let μK : Measure (Fin n → ℝ) := volume.restrict (closure (V : Set (Fin n → ℝ)))
    have hμ : μV ≤ μK := Measure.restrict_mono subset_closure le_rfl
    have hL1 : Integrable u μV :=
      memLp_one_iff_integrable.mp (by simpa only [ENNReal.ofReal_one] using hu V hVc hVQ)
    have hcoe : Tendsto (fun k : Set.Ioi (0 : ℝ) => (k : ℝ)) atTop atTop :=
      map_val_Ioi_atTop 0 |>.le
    constructor
    · refine finite_local_tendsto_eLpNorm hp₀
        (fun k => ((hG k k.property).1 V hVc hVQ).const_mul _) (b := fun k =>
          (k : ℝ)⁻¹ * ∫ x, |u x| ∂μV) ?_ ?_
      · simpa only [zero_mul, Function.comp_apply] using
          (tendsto_inv_atTop_zero.comp hcoe).mul_const (∫ x, |u x| ∂μV)
      · refine .of_forall fun k => ?_
        have hI := (((hG k k.property).1 V hVc hVQ).const_mul (k : ℝ)⁻¹).integrable_norm_rpow
          (ENNReal.ofReal_pos.2 hp₀).ne' ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hp₀.le] at hI
        rw [← integral_const_mul]
        refine integral_mono hI (hL1.abs.const_mul _) fun x => ?_
        have hkinv := inv_nonneg.mpr k.property.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr k.property)]
        have h1 : (k : ℝ)⁻¹ * |trunc k k.property (u x)| ≤ 1 := by
          calc
            (k : ℝ)⁻¹ * |trunc k k.property (u x)| ≤ (k : ℝ)⁻¹ * k :=
              mul_le_mul_of_nonneg_left (abs_trunc_le_height k k.property _) hkinv
            _ = 1 := inv_mul_cancel₀ k.property.ne'
        exact (Real.rpow_le_self_of_le_one (mul_nonneg hkinv (abs_nonneg _)) h1 hp₁.le).trans
          (mul_le_mul_of_nonneg_left (abs_trunc_le k k.property _) hkinv)
    · obtain ⟨C, hC⟩ := hC _ hVc hVQ
      refine finite_local_tendsto_eLpNorm hp₀
        (fun k => ((hG k k.property).2.1 V hVc hVQ).const_smul _) (b := fun k =>
          C * ((k : ℝ) ^ (-p) + (k : ℝ) ^ (-(p - 1)))) ?_ ?_
      · have ht := (tendsto_rpow_neg_atTop hp₀).add (tendsto_rpow_neg_atTop (sub_pos.mpr hp₁))
        simpa only [add_zero, mul_zero, Function.comp_def] using (ht.const_mul C).comp hcoe
      · filter_upwards [hcoe.eventually (eventually_ge_atTop (1 : ℝ))] with k hk
        have hkpow := Real.rpow_nonneg (inv_nonneg.mpr k.property.le) p
        have hlen :=
          (memLp_len (memLp_of_isCompact (hG k k.property).2.1 hVc hVQ)).integrable_norm_rpow
            (ENNReal.ofReal_pos.2 hp₀).ne' ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hp₀.le] at hlen
        simp only [norm_len] at hlen
        have hI := (((hG k k.property).2.1 V hVc hVQ).const_smul (k : ℝ)⁻¹).integrable_norm_rpow
          (ENNReal.ofReal_pos.2 hp₀).ne' ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hp₀.le] at hI
        calc
          ∫ x, ‖((k : ℝ)⁻¹ • G k) x‖ ^ p ∂μV
              ≤ ∫ x, (k : ℝ)⁻¹ ^ p * len (G k x) ^ p ∂μV := by
            refine integral_mono hI ((hlen.mono_measure hμ).const_mul _) fun x => ?_
            rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr k.property.le),
              Real.mul_rpow (inv_nonneg.mpr k.property.le) (norm_nonneg _)]
            gcongr
            exact norm_le_len _
          _ ≤ ∫ x, (k : ℝ)⁻¹ ^ p * len (G k x) ^ p ∂μK :=
            integral_mono_measure hμ (.of_forall fun _ => mul_nonneg hkpow
              (Real.rpow_nonneg (len_nonneg _) p)) (hlen.const_mul _)
          _ ≤ (k : ℝ)⁻¹ ^ p * (C * (1 + k)) := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hC k k.property hk (G k) (hG k k.property)) hkpow
          _ = _ := by
            rw [← Real.rpow_neg_eq_inv_rpow, show -(p - 1) = -p + 1 by ring,
              Real.rpow_add_one k.property.ne']
            ring
  refine ⟨hstrong, ?_⟩
  classical
  let G (k : ℝ) : (Fin n → ℝ) → (Fin n → ℝ) := if hk : 0 < k then grad k hk else 0
  have hG (k : ℝ) (hk : 0 < k) :
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => trunc k hk (u x)) (G k) := by
    simpa only [G, dite_eq_left hk] using hgrad k hk
  let levels (j : ℕ) : Set.Ioi (0 : ℝ) := ⟨(j : ℝ) + 1, hpos j⟩
  have hlevels : Tendsto levels atTop atTop := by
    rw [tendsto_Ioi_atTop]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let v (j : ℕ) (x : Fin n → ℝ) := (levels j : ℝ)⁻¹ * trunc (levels j) (levels j).property (u x)
  let g (j : ℕ) (x : Fin n → ℝ) := (levels j : ℝ)⁻¹ • G (levels j) x
  let b (j : ℕ) (x : Fin n → ℝ) := (levels j : ℝ)⁻¹ * a (levels j) x
  have hjet (j : ℕ) : MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (v j) (g j) := by
    simpa only [v, g, zero_mul, add_zero, zero_smul] using
      P1_lincomb_locJet (hG (levels j) (levels j).property) (hG (levels j) (levels j).property)
          (levels j : ℝ)⁻¹ 0
  have hb (j : ℕ) : IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (b j) :=
    DP1_qc_comp (hqa (levels j) (levels j).property) Set.Subset.rfl
        (continuous_const.mul continuous_id)
  have hba (j : ℕ) : b j =ᵐ[μ] v j := by
    filter_upwards [ha (levels j) (levels j).property] with x hx
    exact congrArg ((levels j : ℝ)⁻¹ * ·) hx
  have hunit (j : ℕ) (x : Fin n → ℝ) (hx : ut x = ⊤ ∨ ut x = ⊥) : |b j x| = 1 := by
    have hj : 0 < (levels j : ℝ) := (levels j).property
    have he : ((-(levels j : ℝ) : ℝ) : EReal) ≤ (levels j : ℝ) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    rcases hx with hx | hx
    · dsimp only [b, a]
      rw [hx, min_eq_left le_top, max_eq_right he, EReal.toReal_coe,
        inv_mul_cancel₀ hj.ne', abs_one]
    · simp [b, a, hx, hj.ne']
  have hloc (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) :
      QuasiEverywhereOn p K (fun x => ut x ≠ ⊤ ∧ ut x ≠ ⊥) := by
    refine finite_local_cutoff_finite hp hpn Q hK hKQ hjet hb hba hunit fun V hVc hVQ => ?_
    obtain ⟨hv, hg⟩ := hstrong G hG V hVc hVQ
    exact ⟨hv.comp hlevels, hg.comp hlevels⟩
  -- A countable compact exhaustion turns the local polar sets into one polar set on Q.
  let : LocallyCompactSpace (Q : Set (Fin n → ℝ)) := Q.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice (Q : Set (Fin n → ℝ))
  let L (j : ℕ) : Set (Fin n → ℝ) := Subtype.val '' K j
  have hL (j : ℕ) : IsCompact (L j) := (K.isCompact j).image continuous_subtypeVal
  have hLQ (j : ℕ) : L j ⊆ (Q : Set (Fin n → ℝ)) := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
  have hpQ (j : ℕ) := hloc (L j) (hL j) (hLQ j)
  unfold QuasiEverywhereOn at hpQ ⊢
  refine isPolar_mono ?_ (isPolar_iUnion hp₁ hpQ)
  rintro x ⟨hxQ, hbad⟩
  obtain ⟨j, hj⟩ := K.exists_mem ⟨x, hxQ⟩
  exact Set.mem_iUnion.2 ⟨j, ⟨⟨⟨x, hxQ⟩, hj, rfl⟩, hbad⟩⟩

end PLaplace.Paper

end
