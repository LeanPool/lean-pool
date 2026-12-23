/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step2Estimates
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Reflection
public import LeanPool.SolaUnique.Paper.Prelim.CapEquiv.SmallSmoothCutoff
public import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import Mathlib.MeasureTheory.Measure.Regular
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Step2Estimates
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Reflection

/-!
# Energy near the concentrated part

`lem:trunc-stab#step2`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper.lem_trunc_stab

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "E₂" => (EuclideanSpace ℝ (Fin n))
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "MΩ" => (Subtype (· ∈ Problem.neumann.carrier Ω))
local notation "VΩ" => (Subtype (· ∈ Problem.neumann.testSubmodule Ω p))

open scoped ContDiff

private theorem compact_core (hΩb : Bornology.IsBounded (Ω : Set X)) {C : Set MΩ} (hC :
    MeasurableSet C)
    {m : Measure MΩ} [IsFiniteMeasure m] (hm : m Cᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ Subtype.val '' C ∧
      m (Subtype.val ⁻¹' K)ᶜ ≤ ENNReal.ofReal ε := by
  let : CompactSpace MΩ := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  obtain ⟨K, hKC, hK, hsmall⟩ := hC.exists_isCompact_sdiff_lt (μ := m)
    (measure_ne_top m C) (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨Subtype.val '' K, hK.image continuous_subtype_val, Set.image_mono hKC, ?_⟩
  rw [Set.preimage_image_eq _ Subtype.val_injective]
  have hsub : Kᶜ ⊆ (C \ K) ∪ Cᶜ := by
    intro x hx
    by_cases h : x ∈ C
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hm, add_zero]; exact
      hsmall.le))

private theorem outer_open {A C : Set MΩ} (hdis : Disjoint A C)
    {d : SignedMeasure MΩ} (hd : ∀ E : Set MΩ, MeasurableSet E →
      IsPolar p (Subtype.val '' E) → d.totalVariation E = 0)
    {m : Measure MΩ} [IsFiniteMeasure m] (hm : m Cᶜ = 0)
    {K : Set X} (hK : IsCompact K) (hKA : K ⊆ Subtype.val '' A) (hpK : IsPolar p K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set X, IsOpen G ∧ K ⊆ G ∧
      (d.totalVariation + m) (Subtype.val ⁻¹' G) ≤ ENNReal.ofReal ε := by
  have hmK : m (Subtype.val ⁻¹' K) = 0 := by
    refine measure_mono_null (Set.Subset.trans (Set.preimage_mono hKA) ?_) hm
    rw [Set.preimage_image_eq _ Subtype.val_injective]
    exact Set.disjoint_left.mp hdis
  let ρ := d.totalVariation + m
  have hz : (ρ.map Subtype.val) K = 0 := by
    rw [Measure.map_apply measurable_subtype_coe hK.measurableSet, add_apply,
      hd _ (hK.measurableSet.preimage measurable_subtype_coe)
        (isPolar_mono (Set.image_preimage_subset _ _) hpK), hmK, add_zero]
  obtain ⟨G, hG, ho, he⟩ := K.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (hz.trans_lt (ENNReal.ofReal_pos.mpr hε))
  rw [Measure.map_apply measurable_subtype_coe ho.measurableSet] at he
  exact ⟨G, ho, hG, he.le⟩

private theorem separate_open {A B U V : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hd : Disjoint A B) (ho : IsOpen U) (hv : IsOpen V) (hu : A ⊆ U) (hw : B ⊆ V) :
    ∃ G H : Set X, IsOpen G ∧ A ⊆ G ∧ G ⊆ U ∧ IsOpen H ∧ B ⊆ H ∧ H ⊆ V ∧
      Disjoint (closure G) (closure H) := by
  obtain ⟨G, hG, ha, hc, -⟩ := exists_open_between_and_isCompact_closure hA
    (ho.inter hB.isClosed.isOpen_compl) (Set.subset_inter hu (Set.disjoint_left.mp hd))
  have hbc : B ⊆ (closure G)ᶜ := fun x hx hx' => (hc hx').2 hx
  obtain ⟨H, hH, hb, he, -⟩ := exists_open_between_and_isCompact_closure hB
    (hv.inter isClosed_closure.isOpen_compl) (Set.subset_inter hw hbc)
  exact ⟨G, H, hG, ha, subset_closure.trans (hc.trans Set.inter_subset_left),
    hH, hb, subset_closure.trans (he.trans Set.inter_subset_left),
    Set.disjoint_left.mpr fun _ hx hy => (he hy).2 hx⟩

private theorem inner_sequence
    (hp : 2 < p) (hpn : p < n) {K : Set X} (hK : IsCompact K) (hpol : IsPolar p K)
    {φ : X → ℝ} (hφ : ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Set.EqOn φ (fun _ => 1) U) :
    ∃ (ψ : ℕ → X → ℝ) (w : ℕ → SobolevSpace Ω p),
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ {x | φ x = 1} ∧
        (∀ x, 0 ≤ ψ j x ∧ ψ j x ≤ 1) ∧
        (∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Set.EqOn (ψ j) (fun _ => 1) U)) ∧
      (∀ j, (w j).value =ᵐ[mΩ] ψ j) ∧ Tendsto w atTop (𝓝 0) := by
  obtain ⟨U, hU, hKU, hφU⟩ := hφ
  choose ψ hψ hc hs hb he z hz hsmall using fun j : ℕ =>
    lem_cap_equiv.small_smooth_cutoff hp hpn hK hpol hU hKU
      (show 0 < 1 / ((j : ℝ) + 1) by positivity)
  obtain ⟨ρ, hρ⟩ := exists_sobolev_restrict (U := ⊤) (V := Ω) (Set.subset_univ _) p
  refine ⟨ψ, fun j => ρ (z j), fun j => ⟨hψ j, hc j, (hs j).trans (fun _ hx => hφU hx),
    hb j, he j⟩, fun j => (hρ _).trans (ae_restrict_of_ae (hz j)), ?_⟩
  have h0 := squeeze_zero_norm hsmall tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [map_zero, Function.comp_def] using (ρ.continuous.tendsto 0).comp h0


private theorem uniform_comparison
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {B : ℝ} (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    {k H : ℝ} (hk : 0 < k) (hkH : k ≤ H) {ε : ℝ} (hε : 0 < ε)
    {w : ℕ → SobolevSpace Ω p} (hw : Tendsto w atTop (𝓝 0)) {ψ : ℕ → X → ℝ}
    (hw' : ∀ j, (w j).value =ᵐ[mΩ] ψ j) (hψ : ∀ j x, |ψ j x| ≤ 1) :
    ∃ j, ∀ i, (∫ x, core b (v i) (D i) (ψ j) k x ∂mΩ) ≤
      2 * k * (H⁻¹ * ∫ x, band b (v i) (D i) (ψ j) H H (-1) x ∂mΩ) + k * ε := by
  by_contra hn
  push Not at hn
  choose i hi using hn
  have ht := comparison_limit hΩc hb hd (L := L ∘ i) (v := v ∘ i) (D := D ∘ i)
    (fun j => hs (i j)) (fun j => hv (i j)) hK (fun j => hL (i j))
    (fun j => hstrip (i j)) hk hkH (hk.trans_le hkH) k hw hw' hψ
  simp only [Function.comp_apply, sub_self, zero_mul, zero_add, ← two_mul] at ht
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (mul_pos hk hε))).exists
  exact (hi j).not_ge (by linarith only [hj])

private theorem select_inner
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {B : ℝ} (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    {k H : ℝ} (hk : 0 < k) (hkH : k ≤ H) {ε : ℝ} (hε : 0 < ε)
    {A : Set X} (hA : IsCompact A) (hpol : IsPolar p A)
    {φ : X → ℝ} (hφ : ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ Set.EqOn φ (fun _ => 1) U)
    (hφ0 : ∀ x, 0 ≤ φ x)
    (hi : ∀ i, Integrable (band b (v i) (D i) φ H H (-1)) mΩ)
    (hbound : ∀ᶠ i in atTop,
      H⁻¹ * (∫ x, band b (v i) (D i) φ H H (-1) x ∂mΩ) ≤ 3 / 2 * ε) :
    ∃ ψ : X → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ {x | φ x = 1} ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ Set.EqOn ψ (fun _ => 1) U) ∧
      ∀ᶠ i in atTop, (∫ x, core b (v i) (D i) ψ k x ∂mΩ) ≤ 7 * k * ε := by
  obtain ⟨ψ, w, hψ, hw, hw0⟩ := inner_sequence (Ω := Ω) hp hpn hA hpol hφ
  obtain ⟨j, hj⟩ := uniform_comparison hΩc hb hd hs hv hK hL hstrip hk hkH hε hw0 hw
    (fun j x => by
      obtain ⟨ha, hb⟩ := (hψ j).2.2.2.1 x
      rwa [abs_of_nonneg ha])
  obtain ⟨hc, hcs, hsub, hψb, hψe⟩ := hψ j
  refine ⟨ψ j, hc, hcs, hsub, hψb, hψe, ?_⟩
  have hle (x : X) : 0 ≤ ψ j x ∧ ψ j x ≤ φ x := by
    refine ⟨(hψb x).1, ?_⟩
    by_cases h : x ∈ tsupport (ψ j)
    · rw [show φ x = 1 from hsub h]
      exact (hψb x).2
    rw [image_eq_zero_of_notMem_tsupport h]
    exact hφ0 x
  filter_upwards [hbound] with i hi'
  have hu := (mul_le_mul_of_nonneg_left (band_mono hb hle (hi i))
    (inv_nonneg.mpr (hk.le.trans hkH))).trans hi'
  refine (hj i).trans ?_
  have h' := mul_le_mul_of_nonneg_left hu hk.le
  linarith only [h', mul_pos hk hε]


private theorem near_of_core {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {v : ℕ → X → ℝ} {D : ℕ → X → X} (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {k ε : ℝ} (hk : 0 < k) {ψ : X → ℝ} (hc : Continuous ψ) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (he : ∀ᶠ i in atTop, (∫ x, core b (v i) (D i) ψ k x ∂mΩ) ≤ 7 * k * ε) :
      ∀ T : ℕ → SobolevSpace Ω p,
        (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
        (∀ i, Integrable (fun x => ψ x * ‖(T i).grad x‖ ^ p) mΩ) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
          (∫ x, ψ x * ‖(T i).grad x‖ ^ p ∂mΩ) ≤ 7 * k / ν * ε + δ := by
  intro T hT
  have hi (i : ℕ) : Integrable (fun x => ψ x * ‖(T i).grad x‖ ^ p) mΩ := by
    have hh := integrable_norm_rpow (T i).grad
    refine hh.mono' (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hψ x).1, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (hψ x).2
  refine ⟨hi, fun δ hδ => ?_⟩
  filter_upwards [he] with i hi'
  have hI : Integrable (core b (v i) (D i) ψ k) mΩ :=
    (local_energy hb (hv i) hk (hT i) (S := {x | |v i x| < k})
      (nullMeasurableSet_lt (continuous_abs.measurable.comp_aemeasurable (hv i).1.aemeasurable)
        aemeasurable_const) (fun _ hx => hx) hc.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [abs_of_nonneg (hψ x).1]; exact (hψ x).2)).1
  refine le_trans ?_ (le_add_of_nonneg_right hδ.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hb.2.1, mul_comm _ ν, ← integral_const_mul]
  refine (integral_mono_ae ((hi i).const_mul ν) hI ?_).trans hi'
  filter_upwards [trunc_jet (hv i) hk (hT i), (fieldlem Ω p hp hpn ν Λ b hb).1] with x hx h
  simp only [core, Set.indicator, Set.mem_ofPred_eq, hx, norm_toLp_eq_len]
  split
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.2 _) (hψ x).1
  · simp [len_zero, Real.zero_rpow (by linarith : p ≠ 0)]

private theorem outer_bound
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {ut : ℕ → X → ℝ}
    (hr : ∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut i x)))
    {u : X → ℝ} {G : X → X}
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)))
    (hf : ∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) 1 mΩ)
    (hg : MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ)
    (ht : Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (b x (D i x))) -
      (fun x => WithLp.toLp 2 (b x (G x)))) 1 mΩ) atTop (𝓝 0))
    (hdecay : ∀ (i : ℕ → ℕ) (κ ℓ : ℕ → ℝ) (σ : ℝ), (∀ j, 0 ≤ κ j) →
      ∀ hℓ : ∀ j, 0 < ℓ j, Tendsto ℓ atTop atTop → σ = 1 ∨ σ = -1 →
      (∀ w : ℕ → SobolevSpace Ω p,
        (∀ j, (w j).value =ᵐ[mΩ] fun x => ramp (κ j) (ℓ j) (hℓ j) (σ * v (i j) x)) →
        Tendsto w atTop (𝓝 0)) ∧
      Tendsto (fun j => ∫ x : MΩ, ramp (κ j) (ℓ j) (hℓ j) (σ * ut (i j) x)
        ∂d.totalVariation) atTop (𝓝 0))
    {φ : X → ℝ} (hc : ContDiff ℝ ∞ φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ε : ℝ} (hε : 0 < ε)
    (he : (∫ x : MΩ, φ x ∂(if σ = 1 then (a : Measure MΩ) else (c : Measure MΩ))) ≤ ε) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ i in atTop,
      H⁻¹ * (∫ x, band b (v i) (D i) φ H H σ x ∂mΩ) ≤ 3 / 2 * ε := by
  refine iterated_upper ?_ (he.trans_lt (by linarith))
  intro ℓ hℓ htℓ i hi
  exact scaled_limit hΩc hb hd hs hv hK hL hr ha hf hg ht hdecay
    (φ := φ) ⟨Set.univ, isOpen_univ, Set.subset_univ _, (hc.of_le (by simp)).contDiffOn⟩
    (fun x => by rw [abs_of_nonneg (hφ x).1]; exact (hφ x).2) hi (fun j => (hℓ j).le) hℓ htℓ hσ

private theorem compact_neg_load {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (E →L[ℝ] ℝ)} (hK : IsCompact K) : IsCompact ((fun A => -A) '' K) :=
  hK.image continuous_neg


/-- `lem:trunc-stab#step2`. For the given disjoint polar carriers,
choose the cores and separated neighborhoods, the outer cutoffs, a common fixed height
controlling the opposite bands, and finally the inner cutoffs. The last bounds hold for
every choice of truncation classes. -/
theorem step2
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {B : ℝ} (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    {ut : ℕ → X → ℝ}
    (hr : ∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut i x)))
    {u : X → ℝ} {G : X → X}
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)))
    (hf : ∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) 1 mΩ)
    (hg : MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ)
    (ht : Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (b x (D i x))) -
      (fun x => WithLp.toLp 2 (b x (G x)))) 1 mΩ) atTop (𝓝 0))
    (hdecay : ∀ (i : ℕ → ℕ) (κ ℓ : ℕ → ℝ) (σ : ℝ), (∀ j, 0 ≤ κ j) →
      ∀ hℓ : ∀ j, 0 < ℓ j, Tendsto ℓ atTop atTop → σ = 1 ∨ σ = -1 →
      (∀ w : ℕ → SobolevSpace Ω p,
        (∀ j, (w j).value =ᵐ[mΩ] fun x => ramp (κ j) (ℓ j) (hℓ j) (σ * v (i j) x)) →
        Tendsto w atTop (𝓝 0)) ∧
      Tendsto (fun j => ∫ x : MΩ, ramp (κ j) (ℓ j) (hℓ j) (σ * ut (i j) x)
        ∂d.totalVariation) atTop (𝓝 0))
    (Cp Cm : Set MΩ) (hCp : MeasurableSet Cp) (hCm : MeasurableSet Cm)
    (hdis : Disjoint Cp Cm) (hpC : IsPolar p (Subtype.val '' Cp)) (hmC : IsPolar p (Subtype.val
        '' Cm))
    (hpa : (a : Measure MΩ) Cpᶜ = 0) (hmc : (c : Measure MΩ) Cmᶜ = 0)
    (k : ℝ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ Kp Km : Set X, IsCompact Kp ∧ Kp ⊆ Subtype.val '' Cp ∧
      (a : Measure MΩ) (Subtype.val ⁻¹' Kp)ᶜ ≤ ENNReal.ofReal ε ∧
      IsCompact Km ∧ Km ⊆ Subtype.val '' Cm ∧
      (c : Measure MΩ) (Subtype.val ⁻¹' Km)ᶜ ≤ ENNReal.ofReal ε ∧
    ∃ Gp Gm : Set X, IsOpen Gp ∧ Kp ⊆ Gp ∧
      (d.totalVariation + (c : Measure MΩ)) (Subtype.val ⁻¹' Gp) ≤ ENNReal.ofReal ε ∧
      IsOpen Gm ∧ Km ⊆ Gm ∧
      (d.totalVariation + (a : Measure MΩ)) (Subtype.val ⁻¹' Gm) ≤ ENNReal.ofReal ε ∧
      Disjoint (closure Gp) (closure Gm) ∧
    ∃ φp φm : X → ℝ,
      (ContDiff ℝ ∞ φp ∧ HasCompactSupport φp ∧ tsupport φp ⊆ Gp ∧
        (∀ x, 0 ≤ φp x ∧ φp x ≤ 1) ∧ (∃ U : Set X, IsOpen U ∧ Kp ⊆ U ∧ Set.EqOn φp (fun _ => 1)
            U)) ∧
      (ContDiff ℝ ∞ φm ∧ HasCompactSupport φm ∧ tsupport φm ⊆ Gm ∧
        (∀ x, 0 ≤ φm x ∧ φm x ≤ 1) ∧ (∃ U : Set X, IsOpen U ∧ Km ⊆ U ∧ Set.EqOn φm (fun _ => 1)
            U)) ∧
    ∃ H : ℝ, max 1 k ≤ H ∧
      (∀ i, Integrable ({y | H < -1 * v i y ∧ -1 * v i y < H + H}.indicator
        (fun y => φp y * dot (b y (D i y)) (D i y))) mΩ) ∧
      (∀ i, Integrable ({y | H < 1 * v i y ∧ 1 * v i y < H + H}.indicator
        (fun y => φm y * dot (b y (D i y)) (D i y))) mΩ) ∧
      (∀ᶠ i in atTop, H⁻¹ * (∫ x, {y | H < -1 * v i y ∧ -1 * v i y < H + H}.indicator
        (fun y => φp y * dot (b y (D i y)) (D i y)) x ∂mΩ) ≤ 3 / 2 * ε) ∧
      (∀ᶠ i in atTop, H⁻¹ * (∫ x, {y | H < 1 * v i y ∧ 1 * v i y < H + H}.indicator
        (fun y => φm y * dot (b y (D i y)) (D i y)) x ∂mΩ) ≤ 3 / 2 * ε) ∧
    ∃ ψp ψm : X → ℝ,
      (ContDiff ℝ ∞ ψp ∧ HasCompactSupport ψp ∧ tsupport ψp ⊆ {x | φp x = 1} ∧
        (∀ x, 0 ≤ ψp x ∧ ψp x ≤ 1) ∧ (∃ U : Set X, IsOpen U ∧ Kp ⊆ U ∧ Set.EqOn ψp (fun _ => 1)
            U)) ∧
      (ContDiff ℝ ∞ ψm ∧ HasCompactSupport ψm ∧ tsupport ψm ⊆ {x | φm x = 1} ∧
        (∀ x, 0 ≤ ψm x ∧ ψm x ≤ 1) ∧ (∃ U : Set X, IsOpen U ∧ Km ⊆ U ∧ Set.EqOn ψm (fun _ => 1)
            U)) ∧
      ∀ ψ : X → ℝ, ψ = ψp ∨ ψ = ψm →
      ∀ T : ℕ → SobolevSpace Ω p,
        (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
        (∀ i, Integrable (fun x => ψ x * ‖(T i).grad x‖ ^ p) mΩ) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
          (∫ x, ψ x * ‖(T i).grad x‖ ^ p ∂mΩ) ≤ 7 * k / ν * ε + δ := by
  obtain ⟨Kp, hpK, hkp, hap⟩ := compact_core hΩb hCp hpa hε
  obtain ⟨Km, hmK, hkm, hcm⟩ := compact_core hΩb hCm hmc hε
  have hpolp := isPolar_mono hkp hpC
  have hpolm := isPolar_mono hkm hmC
  obtain ⟨Up, hop, hUp, hcp⟩ := outer_open hdis hd.2.1 hmc hpK hkp hpolp hε
  obtain ⟨Um, hom, hUm, ham⟩ := outer_open hdis.symm hd.2.1 hpa hmK hkm hpolm hε
  obtain ⟨Gp, Gm, hGp, hKGp, hGU, hGm, hKGm, hGV, hsep⟩ :=
    separate_open hpK hmK ((Set.disjoint_image_of_injective Subtype.val_injective hdis).mono hkp
        hkm)
      hop hom hUp hUm
  have hcp' := (measure_mono (Set.preimage_mono hGU)).trans hcp
  have ham' := (measure_mono (Set.preimage_mono hGV)).trans ham
  refine ⟨Kp, Km, hpK, hkp, hap, hmK, hkm, hcm, Gp, Gm, hGp, hKGp, hcp',
    hGm, hKGm, ham', hsep, ?_⟩
  obtain ⟨φp, hfp, hcsp, hsp, hbp, U, hu, hku, -, heu⟩ := exists_smooth_cutoff_eq_one hGp hpK hKGp
  obtain ⟨φm, hfm, hcsm, hsm, hbm, V, hv', hkv, -, hev⟩ := exists_smooth_cutoff_eq_one hGm hmK hKGm
  have hep : ∃ U : Set X, IsOpen U ∧ Kp ⊆ U ∧ Set.EqOn φp (fun _ => 1) U :=
    ⟨U, hu, hku, fun _ hx => heu _ hx⟩
  have hem : ∃ U : Set X, IsOpen U ∧ Km ⊆ U ∧ Set.EqOn φm (fun _ => 1) U :=
    ⟨V, hv', hkv, fun _ hx => hev _ hx⟩
  refine ⟨φp, φm, ⟨hfp, hcsp, hsp, hbp, hep⟩, ⟨hfm, hcsm, hsm, hbm, hem⟩, ?_⟩
  rw [add_apply] at hcp' ham'
  have hub := outer_bound hΩc hb hd hs hv hK hL hr ha hf hg ht hdecay hfp hbp
    (Or.inr rfl) hε (by
      rw [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
      exact mass_bound (φ := fun x : MΩ => φp x)
        (hfp.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (fun x => hbp x) (hGp.measurableSet.preimage measurable_subtype_coe)
        (fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsp h)))
        ((le_add_self).trans hcp') hε)
  have hvb := outer_bound hΩc hb hd hs hv hK hL hr ha hf hg ht hdecay hfm hbm
    (Or.inl rfl) hε (by
      rw [ite_eq_left (rfl : (1 : ℝ) = 1)]
      exact mass_bound (φ := fun x : MΩ => φm x)
        (hfm.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (fun x => hbm x) (hGm.measurableSet.preimage measurable_subtype_coe)
        (fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsm h)))
        ((le_add_self).trans ham') hε)
  obtain ⟨H, hH, huH, hvH⟩ := ((eventually_ge_atTop (max 1 k)).and (hub.and hvb)).exists
  have hkH := (le_max_right _ _).trans hH
  have hH0 := hk.trans_le hkH
  have hip := weighted_band hΩc hb hd hs hv hr (φ := φp)
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, (hfp.of_le (by simp)).contDiffOn⟩
    hH0.le hH0 (Or.inr rfl)
  have him := weighted_band hΩc hb hd hs hv hr (φ := φm)
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, (hfm.of_le (by simp)).contDiffOn⟩
    hH0.le hH0 (Or.inl rfl)
  refine ⟨H, hH, hip, him, huH, hvH, ?_⟩
  obtain ⟨ψp, hp₁, hp₂, hp₃, hp₄, hp₅, hnear⟩ := select_inner hΩc hb hd hs hv hK hL hstrip
    hk hkH hε hpK hpolp hep (fun x => (hbp x).1) hip huH

  have hs' (i : ℕ) := reflection Ω hΩb hΩc hΩL p hp hpn b ⟨ν, Λ, hb⟩ μ (L i) (v i) (hs i)
  have hc' := (fieldlem Ω p hp hpn ν Λ b hb).2.1.1
  have hstrip' (i : ℕ) (r : ℝ) (hr : 0 < r) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      let Y := {y | 0 < σ * -v i y ∧ σ * -v i y < 0 + r}.indicator (fun y => len (-D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + r) := by
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    simpa only [neg_mul, mul_neg, len_neg] using hstrip i r hr (-σ) hσ'
  have heq (i : ℕ) : band (conjugateField b) (fun x => -v i x) (fun x => -D i x) φm H H (-1) =
      band b (v i) (D i) φm H H 1 := by
    simp only [band, neg_one_mul, neg_neg, one_mul, reflected_energy]
  let ambient : NormedSpace ℝ (SobolevSpace Ω p) := inferInstance
  let test : NormedSpace ℝ VΩ := Submodule.normedSpace (Problem.neumann.testSubmodule Ω p)
  have hneg : IsCompact ((fun A : VΩ →L[ℝ] ℝ => -A) '' K) :=
    @compact_neg_load VΩ _ test K hK
  obtain ⟨ψm, hm₁, hm₂, hm₃, hm₄, hm₅, hnear'⟩ := select_inner hΩc hc' (neg_decomposition hd)
    hs' (fun i => neg_sobolev (hv i)) hneg (fun i => Set.mem_image_of_mem _ (hL i)) hstrip'
    hk hkH hε hmK hpolm hem (fun x => (hbm x).1)
    (fun i => by rw [heq]; exact him i) (by simp only [heq]; exact hvH)
  simp only [core, abs_neg, reflected_energy] at hnear'
  refine ⟨ψp, ψm, ⟨hp₁, hp₂, hp₃, hp₄, hp₅⟩, ⟨hm₁, hm₂, hm₃, hm₄, hm₅⟩, ?_⟩
  rintro ψ (rfl | rfl)
  · exact near_of_core hb hv hk hp₁.continuous hp₄ hnear
  · exact near_of_core hb hv hk hm₁.continuous hm₄ hnear'


end PLaplace.Paper.lem_trunc_stab

end
