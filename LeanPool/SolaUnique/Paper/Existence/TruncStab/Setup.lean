/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Paper.Prelim.Fieldlem.FluxContinuity
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevLattice
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Reduction to almost everywhere convergence

`lem:trunc-stab#setup`. We choose the subsequence
from the two components of the differences before quantifying over the gradients.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper.lem_trunc_stab

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "V₂" => (fun G : X → X => fun x => WithLp.toLp 2 (G x))

private theorem theta_limit (w : ℕ → SobolevSpace Ω p) (hw : Tendsto w atTop (𝓝 0)) :
    ∃ θ : ℕ → SobolevSpace Ω p,
      (∀ i, (θ i).value =ᵐ[mΩ] fun x => min 1 |(w i).value x|) ∧ Tendsto θ atTop (𝓝 0) := by
  let F : ℝ → ℝ := fun t => min 1 |t|
  have hL : LipschitzWith 1 (fun t : ℝ => |t|) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      exact abs_abs_sub_abs_le_abs_sub x y
  have hF : LipschitzWith 1 F := hL.const_min 1
  have hle (t : ℝ) : |F t| ≤ |t| := by
    rw [abs_of_nonneg (show 0 ≤ F t from le_min zero_le_one (abs_nonneg _))]
    exact min_le_right _ _
  choose θ hv hg using fun i => exists_sobolev_lipschitz_comp (w i) hF hle
  refine ⟨θ, hv, ?_⟩
  have hv0 : Tendsto (fun i => (w i).value) atTop (𝓝 0) :=
    (continuous_sobolev_value.tendsto 0).comp hw
  have hg0 : Tendsto (fun i => (w i).grad) atTop (𝓝 0) :=
    (continuous_sobolev_grad.tendsto 0).comp hw
  refine squeeze_zero_norm (a := fun i => ‖(w i).value‖ + ‖(w i).grad‖) (fun i => ?_) ?_
  · refine (sobolev_norm_le_add _).trans (add_le_add (Lp.norm_le_norm_of_ae_le ?_)
      (Lp.norm_le_norm_of_ae_le ?_))
    · filter_upwards [hv i] with x hx
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hle _
    · filter_upwards [hg i] with x hx
      rw [hx, norm_smul]
      have h : ‖deriv F ((w i).value x)‖ ≤ 1 := by
        simpa using norm_deriv_le_of_lipschitz hF
      exact mul_le_of_le_one_left (norm_nonneg _) h
  · simpa using hv0.norm.add hg0.norm

private theorem lower_limit {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {m : Measure α} [IsFiniteMeasure m] {s : ℝ} (hs : 1 ≤ s) (hsp : s ≤ p)
    {z : ℕ → Lp E (ENNReal.ofReal p) m} (hz : Tendsto z atTop (𝓝 0))
    {f : ℕ → α → E} (hf : ∀ i, f i =ᵐ[m] z i) :
    Tendsto (fun i => eLpNorm (f i) (ENNReal.ofReal s) m) atTop (𝓝 0) := by
  have hp : 1 ≤ p := Fact.out
  have hz' : Tendsto (fun i => eLpNorm (z i) (ENNReal.ofReal p) m) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hz
    refine h.congr fun i => eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_zero E (ENNReal.ofReal p) m] with x hx
    simp only [Pi.sub_apply, hx, Pi.zero_apply, sub_zero]
  have hC : m Set.univ ^ (1 / (ENNReal.ofReal s).toReal - 1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ s), ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hsp)
  have h := ENNReal.Tendsto.mul_const hz' (Or.inr hC)
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro i
  dsimp only
  rw [eLpNorm_congr_ae (hf i)]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hsp)
    (Lp.aestronglyMeasurable _)

private theorem local_jet {s : ℝ} {hs : 1 ≤ s} {v : X → ℝ} {G : X → X}
    (h : MemSobolev Ω s hs v G) : MemSobolevLoc Ω s hs v G :=
  ⟨fun _ _ hV => h.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun _ _ hV => h.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    h.2.2⟩

private theorem diff_grad {v u : X → ℝ} {G H : X → X} {w : SobolevSpace Ω p}
    (hv : MemSobolev Ω 1 le_rfl v G) (hu : MemSobolev Ω 1 le_rfl u H)
    (hw : w.value =ᵐ[mΩ] fun x => v x - u x) :
    (fun x => G x - H x) =ᵐ[mΩ] fun x => WithLp.ofLp (w.grad x) := by
  have h : MemSobolev Ω 1 le_rfl (⇑w.value) (fun x => G x - H x) :=
    ⟨(hv.1.sub hu.1).ae_eq hw.symm, hv.2.1.sub hu.2.1,
      hasWeakGradient_congr_ae (hasWeakGradient_sub hv.2.2 hu.2.2) hw.symm .rfl⟩
  exact weakGradient_ae_eq_of_memLpLoc (local_jet h) (local_jet (memSobolev_of_sobolevSpace w))

private theorem extract_diff {w : ℕ → SobolevSpace Ω p} (hw : Tendsto w atTop (𝓝 0))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ᵐ x ∂mΩ,
      Tendsto (fun j => (w (σ (τ j))).value x) atTop (𝓝 0) ∧
      Tendsto (fun j => WithLp.ofLp ((w (σ (τ j))).grad x)) atTop (𝓝 (0 : X)) := by
  have hv : Tendsto (fun i => (w (σ i)).value) atTop (𝓝 0) :=
    (continuous_sobolev_value.tendsto 0).comp (hw.comp hσ.tendsto_atTop)
  obtain ⟨a, ha, Hva⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hg : Tendsto (fun i => (w (σ (a i))).grad) atTop (𝓝 0) :=
    (continuous_sobolev_grad.tendsto 0).comp (hw.comp (hσ.comp ha).tendsto_atTop)
  obtain ⟨b, hb, Hgb⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  refine ⟨a ∘ b, ha.comp hb, ?_⟩
  filter_upwards [Hva, Hgb, Lp.coeFn_zero ℝ (ENNReal.ofReal p) mΩ,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) mΩ] with x hx hy hv0 hg0
  rw [hv0, Pi.zero_apply] at hx
  rw [hg0, Pi.zero_apply] at hy
  exact ⟨hx.comp hb.tendsto_atTop, ((PiLp.continuous_ofLp 2 _).tendsto _).comp hy⟩

private theorem inherit_jet [IsFiniteMeasure mΩ] {s : ℝ} (hs : 1 ≤ s) (hsp : s ≤ p)
    {v u : X → ℝ} {G : X → X} {w : SobolevSpace Ω p}
    (hv : MemSobolev Ω s hs v G) (hw : w.value =ᵐ[mΩ] fun x => v x - u x) :
    MemSobolev Ω s hs u (fun x => G x - WithLp.ofLp (w.grad x)) := by
  have he : (fun x => v x - w.value x) =ᵐ[mΩ] u := by
    filter_upwards [hw] with x hx
    rw [hx, sub_sub_cancel]
  have hw' := memSobolev_of_sobolevSpace w
  have h := ENNReal.ofReal_le_ofReal hsp
  exact ⟨(hv.1.sub (hw'.1.mono_exponent h)).ae_eq he,
    hv.2.1.sub (hw'.2.1.mono_exponent h),
    hasWeakGradient_congr_ae (hasWeakGradient_sub hv.2.2 hw'.2.2) he .rfl⟩

private theorem upgrade {s : ℝ} {hs : 1 ≤ s} {v : X → ℝ} {G H : X → X}
    (h : MemSobolev Ω s hs v G) (h' : MemSobolev Ω 1 le_rfl v H) : MemSobolev Ω s hs v H :=
  ⟨h.1, h.2.1.ae_eq (weakGradient_ae_eq_of_memLpLoc (local_jet h) (local_jet h')), h'.2.2⟩

omit [Fact (1 ≤ p)] in
private theorem flux_limit {hp : 2 < p} {hpn : p < n}
    {b : X → X → X} (hb : IsCenteredField Ω p hp hpn b)
    {Gs : ℕ → X → X} {G : X → X}
    (hs : ∀ i, MemLp (Gs i) (ENNReal.ofReal (p - 1)) mΩ)
    (h : MemLp G (ENNReal.ofReal (p - 1)) mΩ)
    (hc : Tendsto (fun i => eLpNorm (V₂ (Gs i) - V₂ G) (ENNReal.ofReal (p - 1)) mΩ)
      atTop (𝓝 0)) :
    (∀ i, MemLp (V₂ (fun x => b x (Gs i x))) 1 mΩ) ∧
    MemLp (V₂ (fun x => b x (G x))) 1 mΩ ∧
    Tendsto (fun i => eLpNorm (V₂ (fun x => b x (Gs i x)) - V₂ (fun x => b x (G x))) 1 mΩ)
      atTop (𝓝 0) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hf := fieldlem.flux_continuity p hp hpn Ω b hb (p - 1) le_rfl Ω
    Set.Subset.rfl Ω.isOpen.measurableSet.nullMeasurableSet Gs G
    (fun i => e.comp_memLp' (hs i)) (e.comp_memLp' h) hc
  simpa only [div_self (by linarith : p - 1 ≠ 0), ENNReal.ofReal_one] using hf

private theorem bounded_loads {L : ℝ} {Ls : ℕ → ℝ} (hL : Tendsto Ls atTop (𝓝 L)) (A : ℝ)
    {us : ℕ → X → ℝ} {u : X → ℝ}
    (hus : ∀ i, MemLp (us i) 1 mΩ) (hu : MemLp u 1 mΩ)
    (hc : Tendsto (fun i => eLpNorm (us i - u) 1 mΩ) atTop (𝓝 0)) :
    BddAbove (Set.range fun i => A + (Ls i + (eLpNorm (us i) 1 mΩ).toReal)) := by
  have hl := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hus _ hu).mpr hc).norm
  have h : Tendsto (fun i => A + (Ls i + (eLpNorm (us i) 1 mΩ).toReal)) atTop
      (𝓝 (A + (L + ‖hu.toLp u‖))) := by
    refine (tendsto_const_nhds.add (hL.add hl)).congr fun i => ?_
    rw [Lp.norm_def, eLpNorm_congr_ae (hus i).coeFn_toLp]
  exact (Metric.isBounded_range_of_tendsto _ h).bddAbove

private theorem load_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℒs : ℕ → E →L[ℝ] ℝ} {ℒ : E →L[ℝ] ℝ} (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (A : ℝ) {us : ℕ → X → ℝ} (u : X → ℝ) (hus : ∀ i, MemLp (us i) 1 mΩ) (hu : MemLp u 1 mΩ)
    (hc : Tendsto (fun i => eLpNorm (us i - u) 1 mΩ) atTop (𝓝 0)) :
    BddAbove (Set.range fun i => A + (‖ℒs i‖ + (eLpNorm (us i) 1 mΩ).toReal)) := by
  have hn : Tendsto (fun i => ‖ℒs i‖) atTop (𝓝 ‖ℒ‖) := hℒ.norm
  exact bounded_loads hn A hus hu hc

private theorem extract_all {us : ℕ → X → ℝ} {u : X → ℝ}
    {w : ℕ → SobolevSpace Ω p}
    (hw : ∀ i, (w i).value =ᵐ[mΩ] fun x => us i x - u x)
    (hw0 : Tendsto w atTop (𝓝 0)) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ (Gs : ℕ → X → X) (G : X → X), (∀ i, MemSobolev Ω 1 le_rfl (us i) (Gs i)) →
      MemSobolev Ω 1 le_rfl u G →
      ∀ᵐ x ∂mΩ, Tendsto (fun j => us (σ (τ j)) x) atTop (𝓝 (u x)) ∧
        Tendsto (fun j => Gs (σ (τ j)) x) atTop (𝓝 (G x)) := by
  intro σ hσ
  obtain ⟨τ, hτ, ht⟩ := extract_diff hw0 σ hσ
  refine ⟨τ, hτ, ?_⟩
  intro Gs G hs hu
  filter_upwards [ht, ae_all_iff.mpr hw,
    ae_all_iff.mpr (fun i => diff_grad (hs i) hu (hw i))] with x hx hxv hxg
  constructor
  · have h := hx.1.add_const (u x)
    rw [zero_add] at h
    exact h.congr fun j => by rw [hxv, sub_add_cancel]
  · have h := hx.2.add_const (G x)
    rw [zero_add] at h
    exact h.congr fun j => by rw [← hxg, sub_add_cancel]

/-- `lem:trunc-stab#setup`. The clipped differences vanish in the
energy space. The values and gradients converge in every subcritical exponent and the
fluxes converge in L¹. The last two assertions give compactness of the load family and
finiteness of the supremum defining `C_*`. -/
theorem setup (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set X))
    (_hΩc : IsConnected (Ω : Set X))
    (hΩL : IsLipschitzDomain (Ω : Set X))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : X → X → X) (hb : IsCenteredField Ω p hp hpn b)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (us : ℕ → X → ℝ)
    (hus : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (ℒs i) (us i))
    (u : X → ℝ) (w : ℕ → SobolevSpace Ω p)
    (hw : ∀ i, (w i).value =ᵐ[(volume.restrict (Ω : Set X))] fun x => us i x - u x)
    (hw0 : Tendsto w atTop (𝓝 0)) :
    (∃ θ : ℕ → SobolevSpace Ω p,
      (∀ i, (θ i).value =ᵐ[(volume.restrict (Ω : Set X))] fun x => min 1 |us i x - u x|) ∧
      (∀ i x, 0 ≤ min 1 |us i x - u x| ∧ min 1 |us i x - u x| ≤ 1) ∧
      Tendsto θ atTop (𝓝 0)) ∧
    (∃ G : X → X, ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G) ∧
    (∀ (Gs : ℕ → X → X) (G : X → X), (∀ i, MemSobolev Ω 1 le_rfl (us i) (Gs i)) →
      MemSobolev Ω 1 le_rfl u G →
      (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
        (∀ i, MemSobolev Ω s hs (us i) (Gs i)) ∧ MemSobolev Ω s hs u G ∧
        Tendsto (fun i => eLpNorm (us i - u) (ENNReal.ofReal s) (volume.restrict (Ω : Set X)))
            atTop (𝓝 0) ∧
        Tendsto (fun i => eLpNorm (V₂ (Gs i) - V₂ G) (ENNReal.ofReal s) (volume.restrict (Ω :
            Set X))) atTop (𝓝 0)) ∧
      (∀ i, MemLp (V₂ (fun x => b x (Gs i x))) 1 (volume.restrict (Ω : Set X))) ∧
      MemLp (V₂ (fun x => b x (G x))) 1 (volume.restrict (Ω : Set X)) ∧
      Tendsto (fun i => eLpNorm (V₂ (fun x => b x (Gs i x)) - V₂ (fun x => b x (G x))) 1
          (volume.restrict (Ω : Set X)))
        atTop (𝓝 0)) ∧
    (∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ (Gs : ℕ → X → X) (G : X → X), (∀ i, MemSobolev Ω 1 le_rfl (us i) (Gs i)) →
      MemSobolev Ω 1 le_rfl u G →
      ∀ᵐ x ∂(volume.restrict (Ω : Set X)), Tendsto (fun j => us (σ (τ j)) x) atTop (𝓝 (u x)) ∧
        Tendsto (fun j => Gs (σ (τ j)) x) atTop (𝓝 (G x))) ∧
    IsCompact (insert ℒ (Set.range ℒs)) ∧
    BddAbove (Set.range fun i => (μ.totalVariation Set.univ).toReal +
      (‖ℒs i‖ + (eLpNorm (us i) 1 (volume.restrict (Ω : Set X))).toReal)) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) := isFiniteMeasure_restrict.2
      hΩb.measure_lt_top.ne
  obtain ⟨hlo, hhi⟩ := sStar_spec n p hp hpn
  have h1 : 1 < sStar n p hp hpn := lt_trans (by linarith) hlo
  have hdata (i : ℕ) : ∃ G : X → X, ∀ (s : ℝ) (hs : 1 ≤ s),
      s < sStar n p hp hpn → MemSobolev Ω s hs (us i) G := by
    obtain ⟨-, G, -, -, -, -, -, h, -⟩ := hus i
    exact ⟨G, h⟩
  choose D hD using hdata
  have hU (s : ℝ) (hs : 1 ≤ s) (hlt : s < sStar n p hp hpn) :=
    inherit_jet hs (hlt.trans hhi).le (hD 0 s hs hlt) (hw 0)
  have hv : Tendsto (fun i => (w i).value) atTop (𝓝 0) :=
    (continuous_sobolev_value.tendsto 0).comp hw0
  have hg : Tendsto (fun i => (w i).grad) atTop (𝓝 0) :=
    (continuous_sobolev_grad.tendsto 0).comp hw0
  have hv' (s : ℝ) (hs : 1 ≤ s) (hlt : s < sStar n p hp hpn) :
      Tendsto (fun i => eLpNorm (us i - u) (ENNReal.ofReal s) (volume.restrict (Ω : Set X)))
          atTop (𝓝 0) :=
    lower_limit hs (hlt.trans hhi).le hv (fun i => (hw i).symm)
  refine ⟨?_, ⟨_, hU⟩, ?_, extract_all hw hw0, hℒ.isCompact_insert_range, ?_⟩
  · obtain ⟨θ, hθ, ht⟩ := theta_limit w hw0
    refine ⟨θ, ?_, fun _ _ => ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩, ht⟩
    intro i
    filter_upwards [hθ i, hw i] with x hx hy
    rw [hx, hy]
  · intro Gs G hs hu
    have hg' (s : ℝ) (hs1 : 1 ≤ s) (hlt : s < sStar n p hp hpn) :
        Tendsto (fun i => eLpNorm (V₂ (Gs i) - V₂ G) (ENNReal.ofReal s) (volume.restrict (Ω :
            Set X))) atTop (𝓝 0) := by
      refine lower_limit hs1 (hlt.trans hhi).le hg ?_
      intro i
      filter_upwards [diff_grad (hs i) hu (hw i)] with x hx
      exact congrArg (WithLp.toLp 2) hx
    refine ⟨fun s hsl hlt => ⟨fun i => upgrade (hD i s hsl hlt) (hs i),
      upgrade (hU s hsl hlt) hu, hv' s hsl hlt, hg' s hsl hlt⟩, ?_⟩
    have hr : 1 ≤ p - 1 := by linarith
    exact flux_limit hb (fun i => (upgrade (hD i _ hr hlo) (hs i)).2.1)
      (upgrade (hU _ hr hlo) hu).2.1 (hg' _ hr hlo)
  · let ambientNormedSpace : NormedSpace ℝ (SobolevSpace Ω p) := inferInstance
    let V := Problem.neumann.testSubmodule Ω p
    let testNormedSpace : NormedSpace ℝ ↥V := Submodule.normedSpace V
    refine @load_bound n Ω ↥V _ testNormedSpace ℒs ℒ hℒ
      (μ.totalVariation Set.univ).toReal us u ?_ ?_ ?_
    · intro i
      simpa only [ENNReal.ofReal_one] using (hD i 1 le_rfl h1).1
    · simpa only [ENNReal.ofReal_one] using (hU 1 le_rfl h1).1
    · simpa only [ENNReal.ofReal_one] using hv' 1 le_rfl h1

end PLaplace.Paper.lem_trunc_stab

end
