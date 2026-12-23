/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step4
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step2Estimates
public import LeanPool.SolaUnique.Paper.Prelim.Finite
public import LeanPool.SolaUnique.Paper.Intro.Defsol.CompactTest
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.TruncationCompactness
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Classical.DominatedSubsequence
public import Mathlib.MeasureTheory.Function.Holder
public import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Representation
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Dual
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Step2Estimates
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Step1

/-!
# Quasi-everywhere convergence and compact-value tests

`lem:trunc-stab#step5`.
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


private theorem class_ext {z z' : SobolevSpace Ω p} (h : z.value =ᵐ[mΩ] z'.value) : z = z' :=
  T4_ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))

private theorem change_rep (hp : 1 < p) {w : SobolevSpace Ω p} {f g : X → ℝ}
    (hf : IsQuasiRepOn p .neumann Ω hΩb hΩL w f)
    (he : QuasiEverywhereOn p (closure (Ω : Set X)) (fun x => f x = g x)) :
    IsQuasiRepOn p .neumann Ω hΩb hΩL w g := by
  let S := closure (Ω : Set X)
  let E := {x | x ∈ S ∧ ¬ f x = g x}
  have hE : IsPolar p E := he
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨G, ho, hc, hcont⟩ := hf.1 ε hε
    have hu := (capacity_union_polar_le hp G hE).trans_lt hc
    rw [Capacity.wholeCap_eq_iInf_open hp] at hu
    simp only [iInf_lt_iff] at hu
    obtain ⟨V, hV, hs, hv⟩ := hu
    refine ⟨V, hV, hv, (hcont.mono (Set.sdiff_subset_sdiff_right
      (Set.subset_union_left.trans hs))).congr ?_⟩
    intro x hx
    exact (not_not.mp fun h => hx.2 (hs (Or.inr ⟨hx.1, h⟩))).symm
  · have hn : volume E = 0 := le_zero_iff.mp ((Capacity.volume_le_wholeCap hp E).trans_eq hE)
    refine EventuallyEq.trans ?_ hf.2.1
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      ae_restrict_of_ae (ae_iff.mpr (show volume {x | ¬ x ∉ E} = 0 by simpa using hn))]
      with x hx hx'
    exact (not_not.mp fun h => hx' ⟨subset_closure hx, h⟩).symm
  · intro W F hW hF
    refine isPolar_mono ?_ (isPolar_union hp hE (hf.2.2 W F hW hF))
    rintro x ⟨hx, hne⟩
    by_cases h : f x = g x
    · exact Or.inr ⟨hx, fun hh => hne (h.symm.trans hh)⟩
    · exact Or.inl ⟨hx, h⟩

private theorem finite_rep (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {u : X → ℝ} {v : ℕ → X → ℝ} (hu : Integrable u mΩ)
    {C : ℝ} (hconv : ∀ (k : ℝ) (hk : 0 < k), ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧
      (∀ T : ℕ → SobolevSpace Ω p, (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
        Tendsto T atTop (𝓝 U)) ∧
      (∫ x, ‖U.grad x‖ ^ p ∂mΩ) ≤ C * (1 + k)) :
    ∃ ut : X → ℝ, (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x))) := by
  obtain ⟨f, hf, he⟩ := (lem_finite p hp hpn).1 Ω hΩb hΩc hΩL u hu (fun k hk =>
    (hconv k hk).imp fun _ h => h.1)
  have he' := (he ⟨C, fun k hk _ w hw => by
    obtain ⟨U, hU, -, hg⟩ := hconv k hk
    rwa [class_ext (hw.trans hU.symm)]⟩).2
  refine ⟨fun x => (f x).toReal, fun k hk w hw => change_rep (one_lt_two.trans hp)
    (hf k hk w hw) ?_⟩
  refine isPolar_mono ?_ he'
  rintro x ⟨hx, hne⟩
  refine ⟨hx, fun h => hne ?_⟩
  have hh := EReal.coe_toReal h.1 h.2
  change (max ((-k : ℝ) : EReal) (min (k : EReal) (f x))).toReal = trunc k hk (f x).toReal
  conv_lhs => rw [← hh]
  have hm : Monotone ((↑) : ℝ → EReal) := fun _ _ h => EReal.coe_le_coe_iff.mpr h
  rw [← hm.map_min, ← hm.map_max, EReal.toReal_coe]
  rw [trunc, min_comm]


private theorem of_truncated_limits {v : ℕ → ℝ} {a : ℝ}
    (h : ∀ m : ℕ, Tendsto (fun j => trunc (m + 1) (by positivity) (v j)) atTop
        (𝓝 (trunc (m + 1) (by positivity) a))) : Tendsto v atTop (𝓝 a) := by
  obtain ⟨m, hm⟩ := exists_nat_gt |a|
  have ha : |a| < (m : ℝ) + 1 := by linarith
  have ht := h m
  rw [truncate_inside _ ha] at ht
  refine ht.congr' ?_
  filter_upwards [ht.abs.eventually (gt_mem_nhds ha)] with j hj
  by_cases h' : |v j| < (m : ℝ) + 1
  · exact truncate_inside _ h'
  · exact False.elim (hj.ne (truncate_outside _ h'))

private theorem diagonal (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {u : X → ℝ} {v : ℕ → X → ℝ}
    (htr : ∀ i (k : ℝ) (hk : 0 < k), ∃ T : SobolevSpace Ω p,
      T.value =ᵐ[mΩ] fun x => trunc k hk (v i x))
    {C : ℝ} (hconv : ∀ (k : ℝ) (hk : 0 < k), ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧
      (∀ T : ℕ → SobolevSpace Ω p, (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
        Tendsto T atTop (𝓝 U)) ∧
      (∫ x, ‖U.grad x‖ ^ p ∂mΩ) ≤ C * (1 + k)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ (ut : X → ℝ) (vt : ℕ → X → ℝ),
    (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
    (∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (vt i x))) →
    QuasiEverywhereOn p (closure (Ω : Set X)) (fun x =>
      (∀ m : ℕ, Tendsto (fun j => trunc (m + 1) (by positivity) (vt (σ j) x)) atTop
        (𝓝 (trunc (m + 1) (by positivity) (ut x)))) ∧
      Tendsto (fun j => vt (σ j) x) atTop (𝓝 (ut x))) := by
  let P := fun (m : ℕ) (σ : ℕ → ℕ) => ∀ (ut : X → ℝ) (vt : ℕ → X → ℝ),
    (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
    (∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (vt i x))) →
    QuasiEverywhereOn p (closure (Ω : Set X)) (fun x =>
      Tendsto (fun j => trunc (m + 1) (by positivity) (vt (σ j) x)) atTop
        (𝓝 (trunc (m + 1) (by positivity) (ut x))))
  have hP (m : ℕ) (φ : ℕ → ℕ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (StrictMono φ → P m (φ ∘ ψ)) := by
    by_cases hφ : StrictMono φ
    · have hpos : 0 < (m : ℝ) + 1 := by positivity
      obtain ⟨U, hU, hlim, -⟩ := hconv _ hpos
      choose T hT using fun i => htr i _ hpos
      obtain ⟨ψ, hψ, hq⟩ := (lem_qc p hp hpn).2.2.2.1 Ω hΩb hΩc hΩL U (T ∘ φ)
        ((hlim T hT).comp hφ.tendsto_atTop)
      exact ⟨ψ, hψ, fun _ ut vt hu hv =>
        hq (fun x => trunc _ hpos (ut x)) (fun j x => trunc _ hpos (vt (φ j) x))
          (hu _ hpos U hU) (fun j => hv (φ j) _ hpos (T (φ j)) (hT (φ j)))⟩
    exact ⟨id, strictMono_id, fun h => False.elim (hφ h)⟩
  have hsub (m : ℕ) (φ ψ : ℕ → ℕ) (hh : P m φ) (hψ : StrictMono ψ) : P m (φ ∘ ψ) := by
    intro ut vt hu hv
    refine isPolar_mono ?_ (hh ut vt hu hv)
    rintro x ⟨hx, hne⟩
    exact ⟨hx, fun ht => hne (ht.comp hψ.tendsto_atTop)⟩
  have htail (m : ℕ) (φ : ℕ → ℕ) (N : ℕ) (hh : P m (fun j => φ (j + N))) : P m φ := by
    intro ut vt hu hv
    refine isPolar_mono ?_ (hh ut vt hu hv)
    rintro x ⟨hx, hne⟩
    exact ⟨hx, fun ht => hne ((tendsto_add_atTop_iff_nat N).mp ht)⟩
  obtain ⟨σ, hσ, ht⟩ := DMOP.DE1_exists_diag hP hsub htail
  refine ⟨σ, hσ, fun ut vt hu hv => ?_⟩
  refine isPolar_mono ?_ (isPolar_iUnion (one_lt_two.trans hp) (fun m => ht m ut vt hu hv))
  rintro x ⟨hx, hne⟩
  by_contra hn
  have H (m : ℕ) : Tendsto (fun j => trunc (m + 1) (by positivity) (vt (σ j) x)) atTop
        (𝓝 (trunc (m + 1) (by positivity) (ut x))) := by
    by_contra h
    exact hn (Set.mem_iUnion.mpr ⟨m, hx, h⟩)
  exact hne ⟨H, of_truncated_limits H⟩


private theorem weak_evaluation (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {A : ℕ → StrongDual ℝ (SobolevSpace Ω p)}
    {A₀ : StrongDual ℝ (SobolevSpace Ω p)} (ht : Tendsto A atTop (𝓝 A₀))
    {z : ℕ → SobolevSpace Ω p} {Z : SobolevSpace Ω p}
    (hb : ∃ M : ℝ, ∀ i, ‖z i‖ ≤ M)
    (hz : Tendsto (fun i => (z i).value) atTop (𝓝 Z.value)) :
    Tendsto (fun i => A i (z i)) atTop (𝓝 (A₀ Z)) := by
  obtain ⟨M, hM⟩ := hb
  have h0 : Tendsto (fun i => (z i - Z).value) atTop (𝓝 0) := by
    have hh := hz.sub_const Z.value
    rw [sub_self] at hh
    exact hh
  have h := compact_loads Ω hΩb hΩc hΩL p hp hpn _ ht.isCompact_insert_range
    (fun i => z i - Z) ⟨M + ‖Z‖, fun i => (norm_sub_le _ _).trans (add_le_add (hM i) le_rfl)⟩
    (by simpa using h0.norm) A (fun i => Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have hc : Continuous (fun L : StrongDual ℝ (SobolevSpace Ω p) => L Z) :=
    continuous_id.clm_apply continuous_const
  have hl := h.add ((hc.tendsto _).comp ht)
  simpa only [Function.comp_def, map_sub, sub_add_cancel, zero_add] using hl

private theorem load_evaluation (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {L : ℕ → VΩ →L[ℝ] ℝ} {L₀ : VΩ →L[ℝ] ℝ}
    (ht : Tendsto L atTop (𝓝 L₀))
    {z : ℕ → SobolevSpace Ω p} {Z : SobolevSpace Ω p}
    (hb : ∃ M : ℝ, ∀ i, ‖z i‖ ≤ M)
    (hz : Tendsto (fun i => (z i).value) atTop (𝓝 Z.value)) :
    Tendsto (fun i => L i ⟨z i, Submodule.mem_top⟩) atTop (𝓝 (L₀ ⟨Z, Submodule.mem_top⟩)) := by
  let ι : SobolevSpace Ω p →L[ℝ] VΩ :=
    (ContinuousLinearMap.id ℝ (SobolevSpace Ω p)).codRestrict
      (Problem.neumann.testSubmodule Ω p) (fun _ => Submodule.mem_top)
  let ambient : NormedSpace ℝ (SobolevSpace Ω p) := inferInstance
  let test : NormedSpace ℝ VΩ := Submodule.normedSpace (Problem.neumann.testSubmodule Ω p)
  have hc := @continuous_precomp (SobolevSpace Ω p) VΩ _ ambient _ test ι
  exact weak_evaluation hΩb hΩc hΩL hp hpn ((hc.tendsto L₀).comp ht) hb hz

private theorem flux_evaluation (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {b : X → X → X} (hb : IsCenteredField Ω p hp hpn b)
    {T : ℕ → SobolevSpace Ω p} {U : SobolevSpace Ω p} (ht : Tendsto T atTop (𝓝 U))
    {z : ℕ → SobolevSpace Ω p} {Z : SobolevSpace Ω p}
    (hbd : ∃ M : ℝ, ∀ i, ‖z i‖ ≤ M)
    (hz : Tendsto (fun i => (z i).value) atTop (𝓝 Z.value)) :
    Tendsto (fun i => ∫ x, dot (b x (WithLp.ofLp ((T i).grad x)))
      (WithLp.ofLp ((z i).grad x)) ∂mΩ) atTop
      (𝓝 (∫ x, dot (b x (WithLp.ofLp (U.grad x))) (WithLp.ofLp (Z.grad x)) ∂mΩ)) := by
  let q := ENNReal.ofReal (p / (p - 1))
  have hq : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr ((one_le_div (by linarith : 0 < p -
      1)).mpr (by linarith))⟩
  have : q.HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent (one_lt_two.trans hp)).symm.ennrealOfReal
  let B := fun (w : SobolevSpace Ω p) x => WithLp.toLp 2 (b x (WithLp.ofLp (w.grad x)))
  have ht' : Tendsto (fun i => (T i).grad) atTop (𝓝 U.grad) :=
    (continuous_sobolev_grad.tendsto U).comp ht
  obtain ⟨hF, hG, hL⟩ := fieldlem.flux_continuity p hp hpn Ω b hb p (by linarith)
    Ω Set.Subset.rfl Ω.isOpen.measurableSet.nullMeasurableSet
    (fun i x => WithLp.ofLp ((T i).grad x)) (fun x => WithLp.ofLp (U.grad x))
    (fun i => Lp.memLp (T i).grad) (Lp.memLp U.grad)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ht')
  let F : ℕ → Lp E₂ q mΩ := fun i => (hF i).toLp (B (T i))
  let G : Lp E₂ q mΩ := hG.toLp (B U)
  have hFG : Tendsto F atTop (𝓝 G) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hF _ hG).mpr hL
  let J := (innerSL ℝ (E := E₂)).lpPairing mΩ q (ENNReal.ofReal p)
  let ι := DMOP.DL2_gradCLM Ω p
  let A : Lp E₂ q mΩ → StrongDual ℝ (SobolevSpace Ω p) := fun f => (J f).comp ι
  have hc : Continuous A := (continuous_precomp ι).comp J.continuous
  have he (t w : SobolevSpace Ω p) (f : Lp E₂ q mΩ) (hf : ⇑f =ᵐ[mΩ] B t) :
      A f w = ∫ x, dot (b x (WithLp.ofLp (t.grad x))) (WithLp.ofLp (w.grad x)) ∂mΩ := by
    change J f w.grad = _
    unfold J
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx, innerSL_apply_apply, DMOP.DD3_inner_eq_dot]
  have hl := weak_evaluation hΩb hΩc hΩL hp hpn ((hc.tendsto G).comp hFG) hbd hz
  rw [he U Z G hG.coeFn_toLp] at hl
  exact hl.congr fun i => he (T i) (z i) (F i) (hF i).coeFn_toLp


private theorem product_convergence (hΩb : Bornology.IsBounded (Ω : Set X))
    {f : ℝ → ℝ} {M : NNReal} {C : ℝ} (hl : LipschitzWith M f) (hf : ∀ t, |f t| ≤ C)
    (η : SobolevSpace Ω p) (hη : MemLp η.value ⊤ mΩ)
    {T : ℕ → SobolevSpace Ω p} {U : SobolevSpace Ω p} (ht : Tendsto T atTop (𝓝 U))
    (Z : SobolevSpace Ω p) (hZ : Z.value =ᵐ[mΩ] fun x => f (U.value x) * η.value x) :
    ∃ z : ℕ → SobolevSpace Ω p,
      (∀ i, (z i).value =ᵐ[mΩ] fun x => f ((T i).value x) * η.value x) ∧
      (∃ A : ℝ, ∀ i, ‖z i‖ ≤ A) ∧ Tendsto (fun i => (z i).value) atTop (𝓝 Z.value) := by
  choose z hz hg using fun i => DMOP.DE1_comp_mul_jet hΩb hl hf
    (memSobolev_of_sobolevSpace η) hη (T i)
  obtain ⟨a, c, hb⟩ := DMOP.DE1_comp_mul_norm_le hΩb hl hf (memSobolev_of_sobolevSpace η) hη
  refine ⟨z, hz, ?_, ?_⟩
  · have hlim : Tendsto (fun i => (T i).grad) atTop (𝓝 U.grad) :=
      (continuous_sobolev_grad.tendsto U).comp ht
    obtain ⟨A, hA⟩ := ((hlim.norm.const_mul c).const_add a).bddAbove_range
    exact ⟨A, fun i => (hb _ _ (hz i) (hg i)).trans (hA (Set.mem_range_self i))⟩
  have hv : Tendsto (fun i => (T i).value) atTop (𝓝 U.value) :=
    (continuous_sobolev_value.tendsto U).comp ht
  have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul ((M : ℝ) * lpNorm η.value ⊤ mΩ)
  rw [mul_zero] at h0
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun i => Lp.norm_le_mul_norm_of_ae_le_mul ?_) h0)
  filter_upwards [Lp.coeFn_sub (z i).value Z.value, Lp.coeFn_sub (T i).value U.value,
    hz i, hZ, ae_le_lpNorm_exponent_top hη] with x hx hy hi hu he
  rw [hx, hy, Pi.sub_apply, Pi.sub_apply, hi, hu, ← sub_mul, norm_mul]
  have h := hl.dist_le_mul ((T i).value x) (U.value x)
  rw [dist_eq_norm, dist_eq_norm] at h
  exact (mul_le_mul h he (norm_nonneg _) (by positivity)).trans_eq (by ring)


private theorem diffuse_dct {α : Type*} [MeasurableSpace α] {d : SignedMeasure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} (hi : ∀ i, d.Integrable (f i))
    {C : ℝ} (hb : ∀ i, ∀ᵐ x ∂d.totalVariation, |f i x| ≤ C)
    (ht : ∀ᵐ x ∂d.totalVariation, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    d.Integrable g ∧ Tendsto (fun i => ∫ᵛ x, f i x ∂<•d) atTop (𝓝 (∫ᵛ x, g x ∂<•d)) := by
  rw [SignedMeasure.totalVariation_eq_variation] at ht
  have hm (i : ℕ) : AEStronglyMeasurable (f i) d.variation := (hi i).aestronglyMeasurable
  have hC : Integrable (fun _ : α => C) d.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; exact integrable_const _
  have hb' (i : ℕ) : ∀ᵐ x ∂d.variation, ‖f i x‖ ≤ C := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    simpa only [Real.norm_eq_abs] using hb i
  refine ⟨hC.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C) hm hC hb' ht⟩
  filter_upwards [ht, ae_all_iff.mpr hb'] with x hx hx'
  exact le_of_tendsto (hx.norm) (Eventually.of_forall hx')

private theorem compact_radius {f : ℝ → ℝ} (hc : Continuous f) (hf : HasCompactSupport f) :
    ∃ k : ℝ, ∃ hk : 0 < k, tsupport f ⊆ Set.Icc (-k) k ∧
      (∀ s, f (trunc k hk s) = f s) ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ t, |f t| ≤ A := by
  obtain ⟨r, hr⟩ := hf.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let k := |r| + 1
  have hk : 0 < k := by unfold k; positivity
  have H (t : ℝ) (ht : t ∈ tsupport f) : |t| < k := by
    have hu : ‖t‖ ≤ r := hr t ht
    rw [Real.norm_eq_abs] at hu
    exact hu.trans_lt ((le_abs_self r).trans_lt (lt_add_one _))
  have hz (t : ℝ) (ht : k ≤ |t|) : f t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht.not_gt (H t h))
  have he (t : ℝ) : f (trunc k hk t) = f t := by
    by_cases h : |t| < k
    · rw [truncate_inside hk h]
    rw [hz _ (truncate_outside hk h).ge, hz t (le_of_not_gt h)]
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := -k) (b := k)).exists_bound_of_continuousOn hc.continuousOn
  have hb (t : ℝ) : |f t| ≤ A := by
    rw [← he t, ← Real.norm_eq_abs]
    exact hA _ (abs_le.mp (abs_trunc_le_height k hk t))
  exact ⟨k, hk, fun t ht => abs_le.mp (H t ht).le, he, A, (abs_nonneg _).trans (hb 0), hb⟩

private theorem tested_flux {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hΩb : Bornology.IsBounded (Ω : Set X)) (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {u : X → ℝ} {G : X → X} (hu : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolev Ω s hs u G)
    (htr : ∀ (t : ℝ) (ht : 0 < t), ∃ T : SobolevSpace Ω p,
      T.value =ᵐ[mΩ] fun x => trunc t ht (u x))
    {k : ℝ} {hk : 0 < k} {T : SobolevSpace Ω p}
    (hT : T.value =ᵐ[mΩ] fun x => trunc k hk (u x))
    (f : ℝ → ℝ) (hl : ∃ K, LipschitzWith K f) (hs : tsupport f ⊆ Set.Icc (-k) k)
    (η : SobolevSpace Ω p) (hη : MemLp η.value ⊤ mΩ)
    (Z : SobolevSpace Ω p) (hZ : Z.value =ᵐ[mΩ] fun x => f (u x) * η.value x) :
    Integrable (fun x => dot (b x (G x)) (WithLp.ofLp (Z.grad x))) mΩ ∧
    (∫ x, dot (b x (WithLp.ofLp (T.grad x))) (WithLp.ofLp (Z.grad x)) ∂mΩ) =
      ∫ x, dot (b x (G x)) (WithLp.ofLp (Z.grad x)) ∂mΩ := by
  obtain ⟨hz, hi⟩ := (defsol.compact_test Ω hΩb p hp hpn ν (Λ + 1) hb.2.1 _
    b hb.1 (centered_growth hb) u G hu htr f hl η hη k hk hs).2.2 Z hZ
  have h1 : 1 < sStar n p hp hpn := lt_trans (by linarith) (sStar_spec n p hp hpn).1
  refine ⟨hi, integral_congr_ae ?_⟩
  filter_upwards [hz, trunc_jet (hu 1 le_rfl h1) hk hT] with x hx ht
  by_cases h : |u x| < k
  · rw [ht, ite_eq_left h, WithLp.ofLp_toLp]
  · simp [hx (le_of_not_gt h), dot]


private theorem pass_compact
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    {L₀ : VΩ →L[ℝ] ℝ} (hL : Tendsto L atTop (𝓝 L₀))
    {u : X → ℝ} {G : X → X}
    (hv : ∀ i (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs (v i) (D i))
    (hu : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G)
    {C : ℝ} (hconv : ∀ (k : ℝ) (hk : 0 < k), ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧
      (∀ T : ℕ → SobolevSpace Ω p, (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
        Tendsto T atTop (𝓝 U)) ∧
      (∫ x, ‖U.grad x‖ ^ p ∂mΩ) ≤ C * (1 + k))
    {ut : X → ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hqe : ∀ vt : ℕ → X → ℝ, (∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (vt i x))) →
      QuasiEverywhereOn p (closure (Ω : Set X)) (fun x =>
        Tendsto (fun j => vt (σ j) x) atTop (𝓝 (ut x)))) :
    ∀ f : ℝ → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      ∀ η : SobolevSpace Ω p, MemLp η.value ⊤ mΩ →
      ∀ z : VΩ, (z : SobolevSpace Ω p).value =ᵐ[mΩ] (fun x => f (u x) * η.value x) →
      ∀ r : X → ℝ, IsQuasiRepOn p .neumann Ω hΩb hΩL η r →
        Integrable (fun x => dot (b x (G x)) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x))) mΩ ∧
        d.Integrable (fun x : MΩ => f (ut x) * r x) ∧
        (∫ x, dot (b x (G x)) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) ∂mΩ) =
          (∫ᵛ x : MΩ, f (ut x) * r x ∂<•d) + L₀ z := by
  intro f hLf hfc η hη Z hZ r hqr
  obtain ⟨M, hM⟩ := hLf
  obtain ⟨k, hk, hsupp, hcomp, A, hA, hf⟩ := compact_radius hM.continuous hfc
  obtain ⟨U, hU, hlim, -⟩ := hconv k hk
  choose T hT using fun i => has_trunc (hs i) hk
  have ht := hlim T hT
  have hZ' : (Z : SobolevSpace Ω p).value =ᵐ[mΩ] fun x => f (U.value x) * η.value x := by
    filter_upwards [hZ, hU] with x hx hx'
    rw [hx, hx', hcomp]
  obtain ⟨z, hz, hbd, hz0⟩ := product_convergence hΩb hM hf η hη ht _ hZ'
  have hz' (i : ℕ) : (z i).value =ᵐ[mΩ] fun x => f (v i x) * η.value x := by
    filter_upwards [hz i, hT i] with x hx hx'
    rw [hx, hx', hcomp]
  have h1 : 1 < sStar n p hp hpn := lt_trans (by linarith) (sStar_spec n p hp hpn).1
  choose vt hvt h4 using fun i => r4_witness hd (hs i) (hv i 1 le_rfl h1)
  have he (i : ℕ) := h4 i f ⟨M, hM⟩ hfc η hη ⟨z i, Submodule.mem_top⟩ (hz' i) r hqr
  let R := (eLpNorm η.value ⊤ mΩ).toReal
  have hr : ∀ᵐ x : MΩ ∂d.totalVariation, |r x| ≤ R := ae_diffuse hd.2.1
    (((lem_qc p hp hpn).2.2.2.2.2.1 Ω hΩb hΩc hΩL η η r r hqr hqr).2.2.2.1 hη)
  have hbd' (i : ℕ) : ∀ᵐ x : MΩ ∂d.totalVariation, |f (vt i x) * r x| ≤ A * R := by
    filter_upwards [hr] with x hx
    rw [abs_mul]
    exact mul_le_mul (hf _) hx (abs_nonneg _) hA
  have ht' := ae_diffuse hd.2.1 (hqe vt hvt)
  obtain ⟨hi, hdif⟩ := diffuse_dct (d := d) (f := fun j x => f (vt (σ j) x) * r x)
    (g := fun x => f (ut x) * r x) (fun j => (he (σ j)).2.1) (fun j => hbd' (σ j))
    (ht'.mono fun x hx => ((hM.continuous.tendsto _).comp hx).mul_const (r x))
  have htr (t : ℝ) (ht : 0 < t) := (hconv t ht).imp (fun _ h => h.1)
  obtain ⟨hiZ, hflux⟩ := tested_flux hΩb hb hu htr hU f ⟨M, hM⟩ hsupp η hη _ hZ
  have hflux' (i : ℕ) := (tested_flux hΩb hb (hv i)
    (fun _ hr => has_trunc (hs i) hr) (hT i) f ⟨M, hM⟩ hsupp η hη _ (hz' i)).2
  have hleft := (flux_evaluation hΩb hΩc hΩL ⟨ν, Λ, hb⟩ ht hbd hz0).comp hσ.tendsto_atTop
  have hright := hdif.add ((load_evaluation hΩb hΩc hΩL hp hpn hL hbd hz0).comp hσ.tendsto_atTop)
  refine ⟨hiZ, hi, hflux.symm.trans (tendsto_nhds_unique (hleft.congr ?_) hright)⟩
  intro j
  exact (hflux' (σ j)).trans (he (σ j)).2.2


private theorem dominated_integrals {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hi : ∀ i, AEStronglyMeasurable (f i) m)
    (ht : ∀ᵐ x ∂m, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    {Z : ℕ → Lp E (ENNReal.ofReal p) m} {z : Lp E (ENNReal.ofReal p) m}
    (hz : Tendsto Z atTop (𝓝 z)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ∀ᵐ x ∂m, ‖f i x‖ ≤ C * ‖Z i x‖ ^ p) :
    Tendsto (fun i => ∫ x, f i x ∂m) atTop (𝓝 (∫ x, g x ∂m)) := by
  refine Filter.tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ, H, hτ, hH, -⟩ := exists_dominated_subsubsequence _ _ (hz.comp hσ) id strictMono_id
  refine ⟨τ, tendsto_integral_of_dominated_convergence (fun x => C * ‖H x‖ ^ p)
    (fun j => hi (σ (τ j))) ((integrable_norm_rpow H).const_mul _) ?_ ?_⟩
  · intro j
    filter_upwards [hH, hb (σ (τ j))] with x hx h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      ((hx.2.2.1 j).trans (Real.le_norm_self _)) (zero_le_one.trans Fact.out)) hC)
  · exact ht.mono fun _ hx => (hx.comp hσ).comp hτ.tendsto_atTop

private theorem indicator_limit {s e : ℕ → ℝ} {s₀ e₀ a c : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) (he : Tendsto e atTop (𝓝 e₀))
    (hz : s₀ = a ∨ s₀ = c → e₀ = 0) :
    Tendsto (fun i => if a < s i ∧ s i < c then e i else 0) atTop
      (𝓝 (if a < s₀ ∧ s₀ < c then e₀ else 0)) := by
  by_cases h : s₀ = a ∨ s₀ = c
  · rw [hz h] at he ⊢
    rw [ite_self]
    refine squeeze_zero_norm (a := fun i => ‖e i‖) (fun i => ?_) (by simpa using he.norm)
    split <;> simp
  by_cases hh : a < s₀ ∧ s₀ < c
  · rw [ite_eq_left hh]
    refine he.congr' ?_
    filter_upwards [hs.eventually (Ioo_mem_nhds hh.1 hh.2)] with i hi
    exact (ite_eq_left (show a < s i ∧ s i < c from hi)).symm
  rw [ite_eq_right hh]
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_ge s₀ a with h' | h'
  · filter_upwards [hs.eventually (gt_mem_nhds h')] with i hi
    exact (ite_eq_right (fun h : a < s i ∧ s i < c => hi.not_gt h.1)).symm
  have hh' : c < s₀ := lt_of_le_of_ne (le_of_not_gt (fun e =>
    hh ⟨lt_of_le_of_ne h' (fun he => h (Or.inl he.symm)), e⟩)) (fun e => h (Or.inr e.symm))
  filter_upwards [hs.eventually (lt_mem_nhds hh')] with i hi
  exact (ite_eq_right (fun h : a < s i ∧ s i < c => hi.not_gt h.2)).symm

private theorem abs_on_strip {κ R σ t : ℝ} (hκ : 0 ≤ κ) (hσ : σ = 1 ∨ σ = -1)
    (h : κ < σ * t ∧ σ * t < κ + R) : |t| < κ + R := by
  have ha : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hh := abs_of_pos (hκ.trans_lt h.1)
  rw [abs_mul, ha, one_mul] at hh
  exact hh.trans_lt h.2

private theorem band_estimate {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {u : X → ℝ} {G : X → X} (hu : MemSobolev Ω 1 le_rfl u G)
    {κ R σ : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1)
    {U : SobolevSpace Ω p} (hU : U.value =ᵐ[mΩ] fun x => trunc (κ + R) (by linarith) (u x))
    {φ : X → ℝ} (hm : AEStronglyMeasurable φ mΩ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ᵐ x ∂mΩ, |φ x| ≤ C) :
    Integrable (band b u G φ κ R σ) mΩ ∧
    ∀ᵐ x ∂mΩ, ‖band b u G φ κ R σ x‖ ≤ C * Λ * ‖U.grad x‖ ^ p := by
  have hΛ := zero_le_one.trans hb.2.2.2.1
  have hg := hu.2.1.aestronglyMeasurable
  have hv := hu.1.aemeasurable.const_mul σ
  have hme : AEStronglyMeasurable (band b u G φ κ R σ) mΩ := (hm.mul
    (continuous_dot.comp_aestronglyMeasurable ((aestronglyMeasurable_flux hb.1 hg).prodMk
        hg))).indicator₀
      ((nullMeasurableSet_lt aemeasurable_const hv).inter (nullMeasurableSet_lt hv
          aemeasurable_const))
  suffices h : ∀ᵐ x ∂mΩ, ‖band b u G φ κ R σ x‖ ≤ C * Λ * ‖U.grad x‖ ^ p from
    ⟨((integrable_norm_rpow U.grad).const_mul (C * Λ)).mono' hme h, h⟩
  filter_upwards [trunc_jet hu _ hU, hφ, hb.2.2.2.2] with x hx hψ h
  simp only [band, Set.indicator, Set.mem_ofPred_eq]
  split_ifs with hs
  · rw [hx, ite_eq_left (abs_on_strip hκ hσ hs), norm_toLp_eq_len, Real.norm_eq_abs, abs_mul,
      mul_assoc]
    exact mul_le_mul hψ (energy_le hp (h _ 0 0).1) (abs_nonneg _) hC
  · rw [norm_zero]; positivity

private theorem band_limit {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {u : X → ℝ} {G : X → X} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => D i x) atTop (𝓝 (G x)))
    {κ R σ : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1)
    {T : ℕ → SobolevSpace Ω p} {U : SobolevSpace Ω p}
    (hT : ∀ i, (T i).value =ᵐ[mΩ] fun x => trunc (κ + R) (by linarith) (v i x))
    (ht : Tendsto T atTop (𝓝 U))
    {φ : X → ℝ} (hm : AEStronglyMeasurable φ mΩ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ᵐ x ∂mΩ, |φ x| ≤ C) :
    Tendsto (fun i => ∫ x, band b (v i) (D i) φ κ R σ x ∂mΩ) atTop
      (𝓝 (∫ x, band b u G φ κ R σ x ∂mΩ)) := by
  have H (i : ℕ) := band_estimate hb (hv i) hκ hR hσ (hT i) hm hC hφ
  have hgrad : Tendsto (fun i => (T i).grad) atTop (𝓝 U.grad) :=
    (continuous_sobolev_grad.tendsto U).comp ht
  refine dominated_integrals (fun i => (H i).1.aestronglyMeasurable) ?_ hgrad
    (mul_nonneg hC (zero_le_one.trans hb.2.2.2.1)) (fun i => (H i).2)
  filter_upwards [ha, hb.1.2, level_zero hu κ, level_zero hu (κ + R)] with x hx hc hz hz'
  have he := (continuous_dot.tendsto (b x (G x), G x)).comp
    ((((hc.tendsto _).comp hx.2)).prodMk_nhds hx.2)
  simp only [band, Set.indicator, Set.mem_ofPred_eq]
  refine indicator_limit (a := κ) (c := κ + R) (hx.1.const_mul σ) (he.const_mul (φ x)) ?_
  intro h
  have ha' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have h0 : G x = 0 := by
    rcases h with h | h
    · apply hz
      simpa only [abs_mul, ha', one_mul, abs_of_nonneg hκ] using congrArg abs h
    · apply hz'
      simpa only [abs_mul, ha', one_mul, abs_of_nonneg (add_nonneg hκ hR.le)] using congrArg abs h
  simp [h0, dot]


private theorem c1_bounds (hΩb : Bornology.IsBounded (Ω : Set X)) {φ : X → ℝ}
    (hφ : IsC1OnClosure Ω φ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : MΩ, |φ x| ≤ C) ∧ AEStronglyMeasurable φ mΩ ∧
    (∃ η : SobolevSpace Ω p, η.value =ᵐ[mΩ] φ ∧ MemLp η.value ⊤ mΩ) ∧
    AEStronglyMeasurable (fun x i => fderiv ℝ φ x (Pi.single i 1)) mΩ := by
  obtain ⟨O, ho, hs, hc⟩ := hφ
  let G := fun x i => fderiv ℝ φ x (Pi.single i 1)
  have hG : ContinuousOn G (closure (Ω : Set X)) := continuousOn_pi.mpr fun i =>
    ((hc.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const).mono hs
  have hK := hΩb.isCompact_closure
  have hmem {E : Type} [NormedAddCommGroup E] {f : X → E}
      (hf : ContinuousOn f (closure (Ω : Set X))) : MemLp f ⊤ mΩ := by
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf
    exact memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
      A ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hA x (subset_closure hx))
  have h := hmem (hc.continuousOn.mono hs)
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨η, hη, -⟩ := exists_sobolev_of_memSobolev_fact
    (show MemSobolev Ω p Fact.out φ G from ⟨h.mono_exponent le_top,
      (hmem hG).mono_exponent le_top, weak_c1 (hc.mono (subset_closure.trans hs))⟩)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hc.continuousOn.mono hs)
  refine ⟨⟨max A 0, le_max_right _ _, fun x => ?_⟩, h.aestronglyMeasurable,
    ⟨η, hη, h.ae_eq hη.symm⟩, (hmem hG).aestronglyMeasurable⟩
  rw [← Real.norm_eq_abs]
  exact (hA x x.property).trans (le_max_left _ _)

private theorem ramp_class (hΩb : Bornology.IsBounded (Ω : Set X))
    {κ R s : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) (hs : s = 1 ∨ s = -1)
    {u : X → ℝ} {U : SobolevSpace Ω p}
    (hU : U.value =ᵐ[mΩ] fun x => trunc (κ + R) (by linarith) (u x)) :
    ∃ w : SobolevSpace Ω p, w.value =ᵐ[mΩ] fun x => ramp κ R hR (s * u x) := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hL := ramp_lip (κ := κ) hR hs
  have hm := hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U.value)
  have ht := MemLp.of_bound (p := ENNReal.ofReal p) hm 1 (Eventually.of_forall fun x => by
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (ramp_bounds hR κ _).1]
    exact (ramp_bounds hR κ _).2)
  obtain ⟨w, hw, -⟩ := exists_sobolev_of_memSobolev_fact
    (lipschitz_comp_jet Fact.out (memSobolev_of_sobolevSpace U) hL ht)
  refine ⟨w, ?_⟩
  filter_upwards [hw, hU] with x hx hy
  rw [hx, Function.comp_apply, hy, ramp_trunc hκ hR hs]

private theorem ramp_load (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {L : ℕ → VΩ →L[ℝ] ℝ} {L₀ : VΩ →L[ℝ] ℝ}
    (ht : Tendsto L atTop (𝓝 L₀))
    {κ R s : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) (hs : s = 1 ∨ s = -1)
    {v : ℕ → X → ℝ} {u : X → ℝ} {T : ℕ → SobolevSpace Ω p} {U : SobolevSpace Ω p}
    (hT : ∀ i, (T i).value =ᵐ[mΩ] fun x => trunc (κ + R) (by linarith) (v i x))
    (hU : U.value =ᵐ[mΩ] fun x => trunc (κ + R) (by linarith) (u x))
    (hTU : Tendsto T atTop (𝓝 U))
    {φ : X → ℝ} (hφ : IsC1OnClosure Ω φ) {Z : VΩ}
    (hZ : (Z : SobolevSpace Ω p).value =ᵐ[mΩ] fun x => ramp κ R hR (s * u x) * φ x) :
    ∃ z : ℕ → VΩ, (∀ i, (z i : SobolevSpace Ω p).value =ᵐ[mΩ]
      fun x => ramp κ R hR (s * v i x) * φ x) ∧ Tendsto (fun i => L i (z i)) atTop (𝓝 (L₀ Z)) := by
  obtain ⟨-, -, ⟨η, hη, htop⟩, -⟩ := c1_bounds (p := p) hΩb hφ
  have hZ' : (Z : SobolevSpace Ω p).value =ᵐ[mΩ] fun x =>
      ramp κ R hR (s * U.value x) * η.value x := by
    filter_upwards [hZ, hU, hη] with x hx hh he
    rw [hx, hh, he, ramp_trunc hκ hR hs]
  obtain ⟨z, hz, hbd, hz0⟩ := product_convergence hΩb (ramp_lip (κ := κ) hR hs)
    (fun t => (abs_of_nonneg (ramp_bounds hR κ (s * t)).1).le.trans (ramp_bounds hR κ _).2)
    η htop hTU _ hZ'
  refine ⟨fun i => ⟨z i, Submodule.mem_top⟩, ?_, load_evaluation hΩb hΩc hΩL hp hpn ht hbd hz0⟩
  intro i
  filter_upwards [hz i, hT i, hη] with x hx hh he
  exact hx.trans (by rw [hh, he, ramp_trunc hκ hR hs])


private theorem fixed_flux {v : ℕ → X → ℝ} {D : ℕ → X → X} {u : X → ℝ} {G : X → X}
    {b : X → X → X} (hb : IsCaratheodory Ω b)
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => D i x) atTop (𝓝 (G x)))
    (hf : ∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) 1 mΩ)
    (hg : MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ)
    (ht : Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (b x (D i x))) -
      (fun x => WithLp.toLp 2 (b x (G x)))) 1 mΩ) atTop (𝓝 0))
    {κ R s : ℝ} (hR : 0 < R) (hs : s = 1 ∨ s = -1)
    {H : X → X} {C : ℝ} (hC : 0 ≤ C) (hH : ∀ᵐ x ∂mΩ, len (H x) ≤ C)
    (hi : ∀ i, Integrable (fun x => ramp κ R hR (s * v i x) * dot (b x (D i x)) (H x)) mΩ) :
    Tendsto (fun i => ∫ x, ramp κ R hR (s * v i x) * dot (b x (D i x)) (H x) ∂mΩ)
      atTop (𝓝 (∫ x, ramp κ R hR (s * u x) * dot (b x (G x)) (H x) ∂mΩ)) := by
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have hf' : ∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) (ENNReal.ofReal 1) mΩ := by
    simpa using hf
  have hg' : MemLp (fun x => WithLp.toLp 2 (b x (G x))) (ENNReal.ofReal 1) mΩ := by
    simpa using hg
  have Ht' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf' _ hg').mpr (by simpa using ht)
  have hlim : ∀ᵐ x ∂mΩ, Tendsto
      (fun i => ramp κ R hR (s * v i x) * dot (b x (D i x)) (H x)) atTop
      (𝓝 (ramp κ R hR (s * u x) * dot (b x (G x)) (H x))) := by
    filter_upwards [ha, hb.2] with x hx hc
    exact (((ramp_lip (κ := κ) hR hs).continuous.tendsto _).comp hx.1).mul
      ((continuous_dot.tendsto _).comp (((hc.tendsto _).comp hx.2).prodMk_nhds tendsto_const_nhds))
  exact dominated_integrals (p := 1) (fun i => (hi i).aestronglyMeasurable) hlim Ht' hC
    (fun i => by
      filter_upwards [hH, (hf' i).coeFn_toLp] with x hx he'
      rw [he', Real.rpow_one, norm_toLp_eq_len, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (ramp_bounds hR κ _).1, mul_comm C]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ramp_bounds hR κ _).2).trans
        ((abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left hx (len_nonneg _))))


private theorem pass_strip
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    {L₀ : VΩ →L[ℝ] ℝ} (hL : Tendsto L atTop (𝓝 L₀))
    {u : X → ℝ} {G : X → X}
    (hv : ∀ i (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs (v i) (D i))
    (hu : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G)
    {C : ℝ} (hconv : ∀ (k : ℝ) (hk : 0 < k), ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧
      (∀ T : ℕ → SobolevSpace Ω p, (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
        Tendsto T atTop (𝓝 U)) ∧
      (∫ x, ‖U.grad x‖ ^ p ∂mΩ) ≤ C * (1 + k))
    {ut : X → ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hqe : ∀ vt : ℕ → X → ℝ, (∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (vt i x))) →
      QuasiEverywhereOn p (closure (Ω : Set X)) (fun x =>
        Tendsto (fun j => vt (σ j) x) atTop (𝓝 (ut x))))
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => D i x) atTop (𝓝 (G x)))
    (hf : ∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) 1 mΩ)
    (hg : MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ)
    (ht : Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (b x (D i x))) -
      (fun x => WithLp.toLp 2 (b x (G x)))) 1 mΩ) atTop (𝓝 0)) :
    ∀ φ : X → ℝ, IsC1OnClosure Ω φ → ∀ (κ R : ℝ) (hR : 0 < R), 0 ≤ κ →
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        Integrable ({y | κ < s * u y ∧ s * u y < κ + R}.indicator
          (fun y => φ y * dot (b y (G y)) (G y))) mΩ ∧
        Integrable (fun x => ramp κ R hR (s * u x) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) mΩ ∧
        d.Integrable (fun x : MΩ => ramp κ R hR (s * ut x) * φ x) ∧
        (∃ w : VΩ, (w : SobolevSpace Ω p).value =ᵐ[mΩ]
          (fun x => ramp κ R hR (s * u x) * φ x)) ∧
        ∀ w : VΩ, (w : SobolevSpace Ω p).value =ᵐ[mΩ]
          (fun x => ramp κ R hR (s * u x) * φ x) →
          R⁻¹ * (∫ x, {y | κ < s * u y ∧ s * u y < κ + R}.indicator
            (fun y => φ y * dot (b y (G y)) (G y)) x ∂mΩ) =
          (∫ x : MΩ, φ x ∂(if s = 1 then (a : Measure MΩ) else (c : Measure MΩ))) +
            s * (∫ᵛ x : MΩ, ramp κ R hR (s * ut x) * φ x ∂<•d) + s * L₀ w -
            s * (∫ x, ramp κ R hR (s * u x) *
              dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂mΩ) := by
  intro φ hφ κ R hR hκ s hs'
  have h1 : 1 < sStar n p hp hpn := lt_trans (by linarith) (sStar_spec n p hp hpn).1
  have hG := hu 1 le_rfl h1
  have hD (i : ℕ) := hv i 1 le_rfl h1
  choose vt hvt _ using fun i => r4_witness hd (hs i) (hD i)
  have tail (i : ℕ) := ((lem_tail .neumann Ω hΩb hΩc hΩL p hp hpn ν (Λ + 1) hb.2.1 _
    b hb.1 (centered_growth hb) μ (L i) (v i) (hs i)).2.2.1 _
    (hD i) _ (hvt i) d a c hd φ hφ).2.2 κ R hR hκ s hs'
  obtain ⟨⟨A, hA, hφA⟩, hm, -, hm'⟩ := c1_bounds (p := p) hΩb hφ
  obtain ⟨⟨M, hM⟩, C', hC', hDφ⟩ := smooth_factor (p := p) hΩb hφ
  have hA' : ∀ᵐ x ∂mΩ, |φ x| ≤ A := (ae_restrict_mem Ω.isOpen.measurableSet).mono
    fun x hx => hφA ⟨x, subset_closure hx⟩
  have hpos := add_pos_of_nonneg_of_pos hκ hR
  obtain ⟨U, hU, hlim, -⟩ := hconv _ hpos
  choose T hT using fun i => has_trunc (hs i) hpos
  obtain ⟨z, hz⟩ := ramp_class hΩb hκ hR hs' hU
  have hZ : (M z).value =ᵐ[mΩ] fun x => ramp κ R hR (s * u x) * φ x := by
    filter_upwards [hM z, hz] with x hx hy
    exact hx.trans (congrArg (· * φ x) hy)
  have hLHS := band_limit hb hG hD ha hκ hR hs' hT (hlim T hT) hm hA hA'
  have hflux := fixed_flux hb.1 ha hf hg ht (κ := κ) hR hs' hC' hDφ (fun i => (tail i).2.1)
  have hdif (i : ℕ) := (tail i).2.2.1
  have hqe' := ae_diffuse hd.2.1 (hqe vt hvt)
  obtain ⟨hi, hdiff⟩ := diffuse_dct (d := d)
    (f := fun j x => ramp κ R hR (s * vt (σ j) x) * φ x)
    (g := fun x => ramp κ R hR (s * ut x) * φ x) (fun j => hdif (σ j)) (C := A)
    (fun j => Eventually.of_forall fun x => by
      rw [abs_mul, abs_of_nonneg (ramp_bounds hR κ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ramp_bounds hR κ _).2).trans (hφA x))
    (hqe'.mono fun x hx => (((ramp_lip (κ := κ) hR hs').continuous.tendsto _).comp hx).mul_const
        (φ x))
  refine ⟨(band_estimate hb hG hκ hR hs' hU hm hA hA').1, ?_, hi,
    ⟨⟨M z, Submodule.mem_top⟩, hZ⟩, ?_⟩
  · have hmF := aestronglyMeasurable_flux hb.1 hG.2.1.aestronglyMeasurable
    have hmR := (ramp_lip (κ := κ) hR hs').continuous.comp_aestronglyMeasurable
      hG.1.aestronglyMeasurable
    refine ((memLp_one_iff_integrable.mp hg).norm.mul_const C').mono'
      (hmR.mul (continuous_dot.comp_aestronglyMeasurable (hmF.prodMk hm'))) ?_
    filter_upwards [hDφ] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ramp_bounds hR κ _).1, norm_toLp_eq_len]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ramp_bounds hR κ _).2).trans
      ((abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left hx (len_nonneg _)))
  intro W hW
  obtain ⟨w, hw, hwlim⟩ := ramp_load hΩb hΩc hΩL hp hpn hL hκ hR hs' hT hU (hlim T hT) hφ hW
  have hl := (hLHS.const_mul R⁻¹).comp hσ.tendsto_atTop
  have hr := ((tendsto_const_nhds (x := ∫ x : MΩ, φ x ∂(if s = 1 then (a : Measure MΩ)
    else (c : Measure MΩ)))).add (hdiff.const_mul s) |>.add
      ((hwlim.comp hσ.tendsto_atTop).const_mul s)).sub ((hflux.comp hσ.tendsto_atTop).const_mul s)
  exact tendsto_nhds_unique (hl.congr fun j => (tail (σ j)).2.2.2.2 (w _) (hw _)) hr


private theorem large_ramp (hp : 2 < p) (hpn : p < n) {u : X → ℝ} {G : X → X}
    (hu : MemSobolev Ω 1 le_rfl u G) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {N : ℕ → ℝ} (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    {U : ℕ → SobolevSpace Ω p}
    (hU : ∀ j, (U j).value =ᵐ[mΩ] fun x => trunc (N j + N j) (by have := hN j; positivity) (u x))
    {C : ℝ} (he : ∀ j, (∫ x, ‖(U j).grad x‖ ^ p ∂mΩ) ≤ C * (1 + (N j + N j)))
    {w : ℕ → SobolevSpace Ω p}
    (hw : ∀ j, (w j).value =ᵐ[mΩ] fun x => ramp (N j) (N j) (hN j) (s * u x)) :
    Tendsto w atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hg (j : ℕ) : (N j * ‖(w j).grad‖) ^ p ≤ (2 * |C| + 1) * (1 + N j) := by
    obtain ⟨hi, hpow⟩ := strip_power hp hpn hu (hN j) hs (w j) (hw j)
    rw [← hpow]
    refine le_trans (integral_mono_ae hi (integrable_norm_rpow (U j).grad) ?_)
      ((he j).trans ?_)
    · filter_upwards [trunc_jet hu _ (hU j)] with x hx
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs with h
      · rw [hx, ite_eq_left (abs_on_strip (hN j).le hs h), norm_toLp_eq_len]
      · positivity
    · have h := mul_le_mul_of_nonneg_right (le_abs_self C)
        (show 0 ≤ 1 + (N j + N j) from by have := hN j; positivity)
      linarith only [h, abs_nonneg C, hN j]
  exact squeeze_zero_norm (fun j => sobolev_norm_le_add (w j)) (ramp_decay hp (by positivity)
    hN ht (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun j => value_power (v := u) (by simpa using hu.1) (hN j).le (hN j) hs (w j) (hw j)) hg)


private theorem smooth_band
    (hΩb : Bornology.IsBounded (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {b : X → X → X}
    {d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ} {L₀ : VΩ →L[ℝ] ℝ}
    {u ut : X → ℝ} {G : X → X}
    (hu : MemSobolev Ω 1 le_rfl u G)
    (hg : MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ)
    {C : ℝ} (he : ∀ (k : ℝ) (hk : 0 < k), ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧ (∫ x, ‖U.grad x‖ ^ p ∂mΩ) ≤ C * (1 + k))
    (hid : ∀ φ : X → ℝ, IsC1OnClosure Ω φ → ∀ (κ R : ℝ) (hR : 0 < R), 0 ≤ κ →
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        Integrable ({y | κ < s * u y ∧ s * u y < κ + R}.indicator
          (fun y => φ y * dot (b y (G y)) (G y))) mΩ ∧
        Integrable (fun x => ramp κ R hR (s * u x) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) mΩ ∧
        d.Integrable (fun x : MΩ => ramp κ R hR (s * ut x) * φ x) ∧
        (∃ w : VΩ, (w : SobolevSpace Ω p).value =ᵐ[mΩ]
          (fun x => ramp κ R hR (s * u x) * φ x)) ∧
        ∀ w : VΩ, (w : SobolevSpace Ω p).value =ᵐ[mΩ]
          (fun x => ramp κ R hR (s * u x) * φ x) →
          R⁻¹ * (∫ x, {y | κ < s * u y ∧ s * u y < κ + R}.indicator
            (fun y => φ y * dot (b y (G y)) (G y)) x ∂mΩ) =
          (∫ x : MΩ, φ x ∂(if s = 1 then (a : Measure MΩ) else (c : Measure MΩ))) +
            s * (∫ᵛ x : MΩ, ramp κ R hR (s * ut x) * φ x ∂<•d) + s * L₀ w -
            s * (∫ x, ramp κ R hR (s * u x) *
              dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂mΩ))
    {φ : X → ℝ} (hφ : IsC1OnClosure Ω φ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun N : ℝ => N⁻¹ * ∫ x, band b u G φ N N s x ∂mΩ) atTop
      (𝓝 (∫ x : MΩ, φ x ∂(if s = 1 then (a : Measure MΩ) else (c : Measure MΩ)))) := by
  refine tendsto_of_seq_tendsto fun seq hseq => ?_
  obtain ⟨j₀, hj⟩ := eventually_atTop.mp (hseq.eventually (eventually_gt_atTop 0))
  apply (tendsto_add_atTop_iff_nat j₀).mp
  let N := fun j => seq (j + j₀)
  have hN (j : ℕ) : 0 < N j := hj _ (Nat.le_add_left _ _)
  have ht : Tendsto N atTop atTop := (tendsto_add_atTop_iff_nat j₀).mpr hseq
  choose U hU hE using fun j => he (N j + N j) (add_pos (hN j) (hN j))
  choose w hw using fun j => ramp_class hΩb (hN j).le (hN j) hs (hU j)
  have hw0 := large_ramp hp hpn hu hs hN ht hU hE hw
  obtain ⟨⟨M, hM⟩, A, hA, hD⟩ := smooth_factor (p := p) hΩb hφ
  obtain ⟨⟨B, -, hB⟩, -⟩ := c1_bounds (p := p) hΩb hφ
  let W := fun j => (⟨M (w j), Submodule.mem_top⟩ : VΩ)
  have hW (j : ℕ) : (W j : SobolevSpace Ω p).value =ᵐ[mΩ] fun x =>
      ramp (N j) (N j) (hN j) (s * u x) * φ x := by
    filter_upwards [hM (w j), hw j] with x hx hy
    exact hx.trans (congrArg (· * φ x) hy)
  have hl : Tendsto (fun j => L₀ (W j)) atTop (𝓝 0) := by
    have hm : Tendsto (fun j => M (w j)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (M.continuous.tendsto 0).comp hw0
    exact squeeze_zero_norm (fun j => (Real.norm_eq_abs _).le.trans (load_abs L₀ (W j)))
      (by simpa using hm.norm.const_mul ‖L₀‖)
  have H (j : ℕ) := hid φ hφ (N j) (N j) (hN j) (hN j).le s hs
  let r (j : ℕ) (t : ℝ) := ramp (N j) (N j) (hN j) (s * t)
  have hzero (t : ℝ) : Tendsto (fun j => r j t) atTop (𝓝 0) :=
    ramp_vanish (fun j => (hN j).le) hN ht tendsto_const_nhds
  have hb (j : ℕ) (t : ℝ) : |r j t| ≤ 1 :=
    (abs_of_nonneg (ramp_bounds (hN j) _ _).1).le.trans (ramp_bounds (hN j) _ _).2
  have hd := (diffuse_dct (d := d) (f := fun j x => r j (ut x) * φ x)
    (g := fun _ => 0) (fun j => (H j).2.2.1) (C := B) (fun j => Eventually.of_forall fun x => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb _ _)).trans (hB x))
    (Eventually.of_forall fun x => by simpa using (hzero (ut x)).mul_const (φ x))).2
  rw [VectorMeasure.integral_zero] at hd
  let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
  have hF : Tendsto (fun j => ∫ x, r j (u x) * dot (b x (G x)) (Dφ x) ∂mΩ) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂mΩ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖WithLp.toLp 2 (b x (G x))‖ * A)
      (fun j => (H j).2.1.aestronglyMeasurable) ((memLp_one_iff_integrable.mp hg).norm.mul_const _)
      ?_ (Eventually.of_forall fun x => by simpa using (hzero (u x)).mul_const (dot (b x (G x))
          (Dφ x)))
    intro j
    filter_upwards [hD] with x hx
    rw [Real.norm_eq_abs, abs_mul, norm_toLp_eq_len]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb _ _)).trans
      ((abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left hx (len_nonneg _)))
  rw [integral_zero] at hF
  have hlim := ((tendsto_const_nhds (x := ∫ x : MΩ, φ x ∂(if s = 1 then (a : Measure MΩ)
    else (c : Measure MΩ)))).add (hd.const_mul s) |>.add (hl.const_mul s)).sub (hF.const_mul s)
  simp only [mul_zero, add_zero, sub_zero] at hlim
  exact hlim.congr fun j => ((H j).2.2.2.2 (W j) (hW j)).symm


end PLaplace.Paper.lem_trunc_stab

end
