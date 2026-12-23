/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Compact
public import LeanPool.SolaUnique.Paper.Pure.Pureprop.Step1
public import LeanPool.SolaUnique.Paper.Pure.Reduction
public import LeanPool.SolaUnique.Paper.Pure.Separated
public import LeanPool.SolaUnique.Paper.Pure.Separation
public import LeanPool.SolaUnique.Paper.Pure.S1.RetainedAdapted
public import LeanPool.SolaUnique.Paper.Pure.Stablem
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Pureprop: Step2 -/

public section

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal

namespace PLaplace.Paper

local notation "m[" Ω "]" => Measure.restrict volume (SetLike.coe Ω)
local notation "density[" P ", " Ω "]" =>
  fun f => Measure.withDensityᵥ (Measure.comap (Subtype.val : Set.Elem (Problem.carrier P Ω) →
      _) volume)
    (f ∘ Subtype.val)
local notation "D[" U "]" => fun x => WithLp.ofLp (SobolevSpace.grad U x)
local notation "E[" G "]" => fun x => WithLp.toLp 2 (G x)
local notation "jet[" U "]" => (fun x => SobolevSpace.value U x, fun x => SobolevSpace.grad U x)
local notation "distW[" m ", " t "](" a ", " b ")" =>
  eLpNorm (Prod.fst a - Prod.fst b) t m + eLpNorm (Prod.snd a - Prod.snd b) t m

private theorem wdist_symm {X : Type*} {F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    (m : Measure X) (t : ℝ≥0∞) (a b : (X → ℝ) × (X → F)) :
    distW[m, t](a, b) = distW[m, t](b, a) := by
  rw [← eLpNorm_neg (a.1 - b.1), neg_sub, ← eLpNorm_neg (a.2 - b.2), neg_sub]

private theorem wdist_triangle {X : Type*} {F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    {m : Measure X} {t : ℝ≥0∞} (ht : 1 ≤ t) (a b c : (X → ℝ) × (X → F)) :
    distW[m, t](a, c) ≤ distW[m, t](a, b) + distW[m, t](b, c) := by
  have split {E : Type} [NormedAddCommGroup E] (f g h : X → E) :
      eLpNorm (f - h) t m ≤ eLpNorm (f - g) t m + eLpNorm (g - h) t m := by
    rw [show f - h = (f - g) + (g - h) by abel]
    exact eLpNorm_add_le ht
  simpa only [add_add_add_comm] using add_le_add (split a.1 b.1 c.1) (split a.2 b.2 c.2)

private theorem wdist_congr {X : Type*} {F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    {m : Measure X} {t : ℝ≥0∞} {a b c d : (X → ℝ) × (X → F)}
    (h₁ : a.1 =ᵐ[m] c.1) (h₂ : a.2 =ᵐ[m] c.2) (h₃ : b.1 =ᵐ[m] d.1)
    (h₄ : b.2 =ᵐ[m] d.2) :
    distW[m, t](a, b) = distW[m, t](c, d) :=
  congrArg₂ (· + ·) (eLpNorm_congr_ae (h₁.sub h₃)) (eLpNorm_congr_ae (h₂.sub h₄))

private theorem wdist_sobolev {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (t : ℝ≥0∞) (U V : SobolevSpace Ω p) :
    distW[m[Ω], t](jet[U], jet[V]) =
      eLpNorm (⇑(U - V).value) t m[Ω] + eLpNorm (⇑(U - V).grad) t m[Ω] := by
  exact congrArg₂ (· + ·)
    (eLpNorm_congr_ae (Lp.coeFn_sub U.value V.value).symm)
    (eLpNorm_congr_ae (Lp.coeFn_sub U.grad V.grad).symm)

private theorem tendsto_wdist_of_tendsto_norm {n : ℕ}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p s : ℝ} [Fact (1 ≤ p)]
    (hs : 1 ≤ s) (hsp : s ≤ p) {U V : ℕ → SobolevSpace Ω p}
    (hUV : Tendsto (fun j => ‖U j - V j‖) atTop (𝓝 0)) :
    Tendsto (fun j => distW[m[Ω], ENNReal.ofReal s](jet[U j], jet[V j])) atTop (𝓝 0) := by
  let C := (m[Ω] Set.univ) ^ (1 / s - 1 / p)
  have hc : C ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (zero_lt_one.trans_le hs) hsp)
    · rw [Measure.restrict_apply_univ]
      exact hΩb.measure_lt_top.ne
  have hlim : Tendsto (fun j => ENNReal.ofReal ‖U j - V j‖ * C) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, zero_mul] using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal hUV) (Or.inr hc)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa only [zero_add] using hlim.add hlim)
    (fun _ => zero_le)
  intro j
  dsimp only
  rw [wdist_sobolev]
  let w := U j - V j
  have bound {F : Type} [NormedAddCommGroup F]
      (z : Lp F (ENNReal.ofReal p) m[Ω]) (hz : ‖z‖ ≤ ‖w‖) :
      eLpNorm (⇑z) (ENNReal.ofReal s) m[Ω] ≤ ENNReal.ofReal ‖w‖ * C := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := ENNReal.ofReal s)
      (q := ENNReal.ofReal p) (ENNReal.ofReal_le_ofReal hsp) (Lp.aestronglyMeasurable z)
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hs),
      ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] at h
    have hz' : eLpNorm (⇑z) (ENNReal.ofReal p) m[Ω] ≤ ENNReal.ofReal ‖w‖ := by
      rw [← Lp.eNorm_def, ofReal_norm]
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz
    exact h.trans (mul_le_mul' hz' le_rfl)
  exact add_le_add (bound w.value (sobolev_norm_value_le _))
    (bound w.grad (WithLp.norm_snd_le (x := w.1)))

private theorem wdist_tendsto_transfer {X : Type*} {F : Type} [MeasurableSpace X]
    [NormedAddCommGroup F]
    {m : Measure X} {t : ℝ≥0∞} (ht : 1 ≤ t) (a b : ℕ → (X → ℝ) × (X → F))
    (c : (X → ℝ) × (X → F))
    (hab : Tendsto (fun j => distW[m, t](a j, b j)) atTop (𝓝 0))
    (hac : Tendsto (fun j => distW[m, t](a j, c)) atTop (𝓝 0)) :
    Tendsto (fun j => distW[m, t](b j, c)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa only [zero_add] using hab.add hac)
    (fun _ => zero_le) (fun j => ?_)
  dsimp only
  rw [wdist_symm m t (a j) (b j)]
  exact wdist_triangle ht (b j) (a j) c

private theorem wdist_eq_zero_ae {X : Type*} {F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    {m : Measure X} {t : ℝ≥0∞} (ht : t ≠ 0) (a b : (X → ℝ) × (X → F))
    (h : distW[m, t](a, b) = 0) :
    a.1 =ᵐ[m] b.1 := by
  have hz : eLpNorm (a.1 - b.1) t m = 0 := (add_eq_zero.mp h).1
  have hsub := (eLpNorm_eq_zero_iff ht).1 hz
  exact hsub.mono fun x hx => sub_eq_zero.mp hx

private theorem carrier_map_eq {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (P : Problem) :
    MeasurableEmbedding (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ)) ∧
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).map Subtype.val = m[Ω] := by
  have hm : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  refine ⟨MeasurableEmbedding.subtype_coe hm, (map_comap_subtype_coe hm _).trans ?_⟩
  cases P with
  | dirichlet => rfl
  | neumann =>
    apply Measure.restrict_congr_set
    have hfr : volume (frontier (Ω : Set (Fin n → ℝ))) = 0 := by
      cases n with
      | zero => rw [X8_frontier_zero, measure_empty]
      | succ k =>
        obtain ⟨m, Ψ, A, hcov, hchart⟩ := exists_boundary_charts Ω hΩb hΩL
        have hnull (j : Fin m) :=
          X8_geom_frontier (hchart j).2.1 (by rw [(hchart j).1]; exact (hchart j).2.2.2.1)
        refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hnull)
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
        exact mem_iUnion.2 ⟨j, hj, hx⟩
    have hae : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), x ∉ frontier (Ω : Set (Fin n → ℝ)) :=
      ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using hfr)
    filter_upwards [hae] with x hx
    apply propext
    exact ⟨fun h => by
      by_contra hn
      exact hx ⟨h, by rwa [Ω.isOpen.interior_eq]⟩, fun h => subset_closure h⟩

private theorem density_mass {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (P : Problem)
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f m[Ω]) :
    (density[P, Ω] f) Set.univ = ∫ x, f x ∂m[Ω] := by
  obtain ⟨he, hmap⟩ := carrier_map_eq Ω hΩb hΩL P
  have hi := he.integrable_map_iff.mp (hmap.symm ▸ hf)
  dsimp only
  rw [withDensityᵥ_apply hi MeasurableSet.univ, Measure.restrict_univ]
  change (∫ x : ↥(P.carrier Ω), f (x : Fin n → ℝ) ∂volume.comap Subtype.val) = _
  rw [← he.integral_map, hmap]

private theorem density_diff_tv {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (P : Problem)
    {f g : (Fin n → ℝ) → ℝ} (hf : Integrable f m[Ω]) (hg : Integrable g m[Ω]) :
    SignedMeasure.totalVariation (density[P, Ω] f - density[P, Ω] g) Set.univ =
      eLpNorm (f - g) 1 m[Ω] := by
  obtain ⟨he, hmap⟩ := carrier_map_eq Ω hΩb hΩL P
  have hfi := he.integrable_map_iff.mp (hmap.symm ▸ hf)
  have hgi := he.integrable_map_iff.mp (hmap.symm ▸ hg)
  dsimp only
  rw [← withDensityᵥ_sub hfi hgi, SignedMeasure.totalVariation_eq_variation,
    Measure.variation_withDensityᵥ (hfi.sub hgi), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, eLpNorm_one_eq_lintegral_eNorm (hf.sub hg).aestronglyMeasurable,
    ← hmap, he.lintegral_map]
  rfl

private theorem tv_bounded {X : Type*} [MeasurableSpace X] (μs : ℕ → SignedMeasure X)
    (μ : SignedMeasure X)
    (h : Tendsto (fun j => (μs j).totalVariation Set.univ) atTop (𝓝 (μ.totalVariation Set.univ))) :
    (⨆ j, (μs j).totalVariation Set.univ) < ⊤ := by
  let a (j : ℕ) := (μs j).totalVariation Set.univ
  let x := μ.totalVariation Set.univ
  have hx : x < ⊤ := measure_lt_top _ _
  have hs := h.isCompact_insert_range.sSup_mem (insert_nonempty x (range a))
  have hf : sSup (insert x (range a)) < ⊤ := by
    rcases hs with he | ⟨j, hj⟩
    · exact he ▸ hx
    · rw [← hj]
      exact measure_lt_top _ _
  exact lt_of_le_of_lt (iSup_le fun j => le_sSup (mem_insert_of_mem _ (mem_range_self j))) hf

private theorem strict_tv_tendsto {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {P : Problem} {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {μ : SignedMeasure ↥(P.carrier Ω)}
    (h : IsStrictlyConvergent P Ω hΩb μs μ) :
    Tendsto (fun j => (μs j).totalVariation Set.univ) atTop (𝓝 (μ.totalVariation Set.univ)) := by
  cases P
  · exact h.2
  · exact h.2

private theorem growth_of_centered {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n} (hν : 0 < ν) (hνΛ : ν < Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b) :
    SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
  filter_upwards [hb.2.2.2.2] with x hx z z₁ z₂
  exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (zero_le_one.trans hb.2.2.2.1)), (hx z z₁ z₂).2⟩

private theorem grad_norm_edist {n : ℕ} {m : Measure (Fin n → ℝ)}
    {t : ℝ≥0∞} (G H : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : AEStronglyMeasurable E[G] m) (hH : AEStronglyMeasurable E[H] m) :
    eLpNorm (fun x => len (G x - H x)) t m = eLpNorm (E[G] - E[H]) t m := by
  have he : (fun x => len (G x - H x)) = fun x => ‖(E[G] - E[H]) x‖ := by
    funext x
    rw [Pi.sub_apply, ← WithLp.toLp_sub, norm_toLp_eq_len]
  rw [he, eLpNorm_norm _ (hG.sub hH)]

private theorem wdist_limit_le {X : Type*} {F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    {m : Measure X} {t : ℝ≥0∞} (ht : 1 ≤ t) (a b : ℕ → (X → ℝ) × (X → F))
    (u v : (X → ℝ) × (X → F))
    (hau : Tendsto (fun j => distW[m, t](a j, u)) atTop (𝓝 0))
    (hbv : Tendsto (fun j => distW[m, t](b j, v)) atTop (𝓝 0))
    (L : ℕ → ℝ≥0∞) {B c r : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hr : 0 < r)
    (hL : atTop.limsup L ≤ ENNReal.ofReal B)
    (hab : ∀ j, distW[m, t](a j, b j) ≤ ENNReal.ofReal (c * (L j).toReal ^ r)) :
    distW[m, t](u, v) ≤ ENNReal.ofReal (c * B ^ r) := by
  let bound (d : ℝ) := ENNReal.ofReal (c * d ^ r)
  have heach (δ : ℝ) (hδ : 0 < δ) : distW[m, t](u, v) ≤ bound (B + δ) := by
    have hL' := eventually_lt_of_limsup_lt
      (hL.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hδ)))
    have hlim : Tendsto
        (fun j => distW[m, t](a j, u) + (bound (B + δ) + distW[m, t](b j, v)))
        atTop (𝓝 (bound (B + δ))) := by
      simpa only [zero_add, add_zero] using hau.add (tendsto_const_nhds.add hbv)
    apply ge_of_tendsto hlim
    filter_upwards [hL'] with j hj
    have hj' : (L j).toReal ≤ B + δ := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hj.le
      rwa [ENNReal.toReal_ofReal (by positivity)] at hh
    have hmid := (hab j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hj' hr.le) hc))
    calc
      _ ≤ distW[m, t](u, a j) + distW[m, t](a j, v) :=
        wdist_triangle ht u (a j) v
      _ ≤ distW[m, t](a j, u) + (bound (B + δ) + distW[m, t](b j, v)) := by
        rw [wdist_symm m t u (a j)]
        exact add_le_add le_rfl
          ((wdist_triangle ht (a j) (b j) v).trans (add_le_add hmid le_rfl))
  have hbcont : Continuous bound :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hr.le))
  have hseq : Tendsto (fun j : ℕ => B + 1 / ((j : ℝ) + 1)) atTop (𝓝 B) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := B)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto' ((hbcont.tendsto B).comp hseq) (fun j => heach _ (by positivity))

private theorem solve_bounded_density {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f ⊤ m[Ω])
    (hfenergy : IsEnergyMeasure P Ω hΩb p (density[P, Ω] f))
    (hfmean : P = .neumann → ∫ x, f x ∂m[Ω] = 0)
    (g : PrescribedTrace P Ω hΩb hΩL p) :
    ∃ U : SobolevSpace Ω p,
      SatisfiesEnergyEquation P Ω hΩb hΩL p b (density[P, Ω] f) 0 U ∧
        match P, g with
        | .dirichlet, g => Submodule.Quotient.mk U = g
        | .neumann, _ => ∫ x, U.value x ∂m[Ω] = 0 := by
  have hgrow := growth_of_centered hν hνΛ hb
  have hwell := energy_sol.well_posedness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ b hb.1 hgrow
  cases P with
  | dirichlet => exact (hwell.1 _ hfenergy 0 g).exists
  | neumann =>
    have : IsFiniteMeasure m[Ω] := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hbal : IsNeumannBalanced Ω hΩb p (density[Problem.neumann, Ω] f) 0 := by
      rw [IsNeumannBalanced, zero_apply, add_zero,
        density_mass Ω hΩb hΩL _ (hf.integrable le_top)]
      exact hfmean rfl
    obtain ⟨U, hU⟩ := ((hwell.2 _ hfenergy 0).2 hbal).1.exists
    exact ⟨U, hU.2, hU.1⟩

private theorem compact_energy_limits {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    (μ : SignedMeasure ↥(P.carrier Ω)) (f : ℕ → (Fin n → ℝ) → ℝ)
    (hf : ∀ j, MemLp (f j) ⊤ m[Ω])
    (hfenergy : ∀ j, IsEnergyMeasure P Ω hΩb p (density[P, Ω] (f j)))
    (hfstrict : IsStrictlyConvergent P Ω hΩb (fun j => density[P, Ω] (f j)) μ)
    (hfmean : P = .neumann → ∀ j, ∫ x, f j x ∂m[Ω] = 0)
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b (density[P, Ω] (f j)) 0 (U j))
    (g : PrescribedTrace P Ω hΩb hΩL p)
    (hbdry : match P, g with
      | .dirichlet, g => Tendsto (fun j => (Submodule.Quotient.mk (U j) :
          TraceSpace Ω hΩb hΩL p)) atTop (𝓝 g)
      | .neumann, _ => ∀ j, ∫ x, (U j).value x ∂m[Ω] = 0) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
          MemSobolev Ω s hs u G ∧
          Tendsto (fun j => distW[m[Ω], ENNReal.ofReal s](jet[U (τ j)], (u, E[G])))
            atTop (𝓝 0) := by
  let μs (j : ℕ) := density[P, Ω] (f j)
  have hc := lem_compact Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ P b hb.1
    (growth_of_centered hν hνΛ hb) 0 0 μs hfenergy U hU
    (tv_bounded μs μ (strict_tv_tendsto hfstrict)) tendsto_const_nhds
  have hc' := hc (by
    cases P with
    | dirichlet =>
      obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hbdry).exists_norm_le
      exact ⟨M, fun j => hM _ (mem_range_self j)⟩
    | neumann =>
      have : IsFiniteMeasure m[Ω] := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
      refine ⟨fun j => ?_, hbdry⟩
      change μs j Set.univ + (0 : (Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) _ = 0
      rw [zero_apply, add_zero, density_mass Ω hΩb hΩL _ ((hf j).integrable le_top)]
      exact hfmean rfl j)
  obtain ⟨τ, hτ, u, G, _, _, hconv, _⟩ := hc'.2.1 id strictMono_id
  refine ⟨τ, hτ, u, G, fun s hs hss => ?_⟩
  obtain ⟨hu, hstrong⟩ := hconv s hs hss
  refine ⟨hu, ?_⟩
  have hG := (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_aestronglyMeasurable
    hu.2.1.aestronglyMeasurable
  have hj (j : ℕ) := grad_norm_edist (t := ENNReal.ofReal s) D[U (τ j)] G
      (Lp.aestronglyMeasurable (U (τ j)).grad) hG
  have he (j : ℕ) :
      eLpNorm (fun x => (U (τ j)).value x - u x) (ENNReal.ofReal s) m[Ω] +
        eLpNorm (fun x => len (WithLp.ofLp ((U (τ j)).grad x) - G x)) (ENNReal.ofReal s) m[Ω] =
      distW[m[Ω], ENNReal.ofReal s](jet[U (τ j)], (u, E[G])) := by
    rw [hj j]
    rfl
  exact hstrong.congr (fun j => he j)

private theorem adapted_subsequence {n : ℕ} {p : ℝ} {hp : 2 < p} {hpn : p < n} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b}
    {K : Fin 4 → Set ↥(P.carrier Ω)} {μ : Fin 4 → FiniteMeasure ↥(P.carrier Ω)}
    {hsep : IsSeparatedMeasure p hp P Ω hΩb K μ}
    {f : ℕ → (Fin n → ℝ) → ℝ} (hf : IsAdaptedSequence p hp hpn P Ω hΩb b hb K μ hsep f)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    IsAdaptedSequence p hp hpn P Ω hΩb b hb K μ hsep (f ∘ τ) := by
  refine ⟨fun j => hf.memLp (τ j), fun j => hf.compactSupport (τ j), ?_,
    fun h j => hf.zeroMean h (τ j), fun i j => hf.sign i (τ j), ?_,
    fun i φ => (hf.convergence i φ).comp hτ.tendsto_atTop⟩
  · exact lt_of_le_of_lt (iSup_le (fun j =>
      le_iSup (fun k => eLpNorm (f k) 1 m[Ω]) (τ j))) hf.bounded
  · intro δ hδ
    obtain ⟨N, hN⟩ := hf.support δ hδ
    exact ⟨N, fun j hj => hN (τ j) (hj.trans (hτ.id_le j))⟩

private theorem gradient_eq_of_value_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : MemSobolev Ω 1 le_rfl v H)
    (huv : u =ᵐ[m[Ω]] v) : G =ᵐ[m[Ω]] H := by
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  obtain ⟨U, hU, hDG⟩ := exists_sobolev_of_memSobolev le_rfl hu
  obtain ⟨V, hV, hDH⟩ := exists_sobolev_of_memSobolev le_rfl hv
  exact hDG.symm.trans ((sobolev_ofLp_grad_ae_eq (hU.trans (huv.trans hV.symm))).trans hDH)

private theorem component_convergence {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {s : ℝ} {U : ℕ → SobolevSpace Ω p}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGs : AEStronglyMeasurable G m[Ω])
    (h : Tendsto (fun j => distW[m[Ω], ENNReal.ofReal s](jet[U j], (u, E[G])))
      atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s) m[Ω])
        atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x)
        (ENNReal.ofReal s) m[Ω]) atTop (𝓝 0) := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun _ => self_le_add_right _ _), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun j => ?_)
  have hj : AEStronglyMeasurable D[U j] m[Ω] :=
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (U j).grad)
  have hle : eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x) (ENNReal.ofReal s) m[Ω] ≤
      eLpNorm ((⇑(U j).grad) - E[G]) (ENNReal.ofReal s) m[Ω] := by
    refine eLpNorm_mono_ae (hj.sub hGs) (ae_of_all _ fun x => ?_)
    rw [Pi.sub_apply, ← WithLp.toLp_sub, norm_toLp_eq_len]
    exact norm_le_len _
  exact hle.trans (self_le_add_left _ _)

/-- `pureprop#step2`: one separated target serves both strict
approximations. The subcritical Sobolev distance of their limits satisfies the stated bound
for every positive separation error, so the limits agree almost everywhere. -/
theorem pureprop.step2 {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) (hν : 0 < ν) :
    ∃ c : (s : ℝ) → 1 ≤ s → s < sStar n p hp hpn → ℝ,
      (∀ s hs hss, 0 < c s hs hss) ∧
      ∀ (P : Problem) (lam : SignedMeasure ↥(P.carrier Ω)),
        (P = .neumann → lam Set.univ = 0) →
        let IsApprox (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
            (g : PrescribedTrace P Ω hΩb hΩL p)
            (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (U : ℕ → SobolevSpace Ω p) : Prop :=
          match P, lam, g, μs with
          | .dirichlet, lam, g, μs =>
            ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
              IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam 0 g μs 0 gs U
          | .neumann, lam, _, μs =>
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam 0 μs 0 U
        let Converges (U : ℕ → SobolevSpace Ω p) (u : (Fin n → ℝ) → ℝ)
            (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
          ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
            MemSobolev Ω s hs u G ∧
            Tendsto (fun j => distW[m[Ω], ENNReal.ofReal s](jet[U j], (u, E[G]))) atTop (𝓝 0)
        let Compare (ε : ℝ) : Prop :=
          ∃ (K : Fin 4 → Set ↥(P.carrier Ω)) (d : ↥(P.carrier Ω) → ℝ)
            (lamHat : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
            (hsep : IsSeparatedMeasure p hp P Ω hΩb K lamHat),
            let lamD := lam.toJordanDecomposition.posPart.withDensityᵥ d -
              lam.toJordanDecomposition.negPart.withDensityᵥ d
            (Measurable d ∧ ∀ x, d x ∈ Set.Icc (0 : ℝ) 1) ∧
            SignedMeasure.totalVariation (lam - lamD) Set.univ ≤ ENNReal.ofReal (2 * ε) ∧
            (P = .neumann → lamD Set.univ = 0) ∧
            separatedCombination P Ω lamHat = lamD ∧
            ∀ (Λ : ℝ), ν < Λ →
              ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
                SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
                ∀ hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b,
                  ∀ (g : PrescribedTrace P Ω hΩb hΩL p)
                    (μs : Fin 2 → ℕ → SignedMeasure ↥(P.carrier Ω))
                    (U : Fin 2 → ℕ → SobolevSpace Ω p),
                    (∀ i, IsApprox b g (μs i) (U i)) →
                    ∃ fHat : Fin 2 → ℕ → (Fin n → ℝ) → ℝ,
                      (∀ i, IsAdaptedSequence p hp hpn P Ω hΩb b hb K lamHat hsep (fHat i)) ∧
                      ∀ (u : Fin 2 → (Fin n → ℝ) → ℝ)
                        (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ)),
                        (∀ i, Converges (U i) (u i) (G i)) →
                        ∀ s hs hss, distW[m[Ω], ENNReal.ofReal s]((u 0, E[G 0]), (u 1, E[G 1])) ≤
                          ENNReal.ofReal (2 * c s hs hss * (2 * ε) ^ (1 / (p - 1)))
        (∀ ε : ℝ, 0 < ε → Compare ε) ∧
        ∀ (Λ : ℝ), ν < Λ →
          ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
            SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
            IsCenteredFieldWithRecessionRate Ω p hp hpn b →
            ∀ (g : PrescribedTrace P Ω hΩb hΩL p)
              (μs : Fin 2 → ℕ → SignedMeasure ↥(P.carrier Ω))
              (U : Fin 2 → ℕ → SobolevSpace Ω p), (∀ i, IsApprox b g (μs i) (U i)) →
              ∀ (u : Fin 2 → (Fin n → ℝ) → ℝ) (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ)),
                (∀ i, Converges (U i) (u i) (G i)) → u 0 =ᵐ[m[Ω]] u 1 := by
  classical
  choose c hc hstable using fun s hs hss => stablem Ω hΩb hΩc hΩL p hp hpn ν hν s hs hss
  refine ⟨c, hc, ?_⟩
  intro P lam hbal IsApprox Converges Compare
  have hs₁ := (show 1 < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  have hpow : 0 < 1 / (p - 1) := one_div_pos.mpr (by linarith)
  have hcompare (ε : ℝ) (hε : 0 < ε) : Compare ε := by
    obtain ⟨K, d, lamHat, hsep, hd, _, ⟨hnear, hbalD, hcomb, _⟩, hretain⟩ :=
      lem_separation Ω hΩb hΩc hΩL p hp hpn P lam hbal ε hε
    refine ⟨K, d, lamHat, hsep, hd, hnear, hbalD, hcomb, ?_⟩
    intro Λ hνΛ b hbstruct hb g μs U hU
    have hgrow := growth_of_centered hν hνΛ hbstruct
    have hbc : IsCenteredField Ω p hp hpn b := ⟨ν, Λ, hbstruct⟩
    have hbounded := (pureprop.step1 P Ω hΩb hΩc hΩL p hp hpn b hb lam hbal g).1
    let datum : ((Fin n → ℝ) → ℝ) → SignedMeasure ↥(P.carrier Ω) := density[P, Ω]
    let gAt (i : Fin 2) (j : ℕ) : PrescribedTrace P Ω hΩb hΩL p :=
      match P, U i j with
      | .dirichlet, W => Submodule.Quotient.mk W
      | .neumann, _ => PUnit.unit
    have hred_in (i : Fin 2) : match P, lam, μs i with
      | .dirichlet, lam, μs => ∃ (g' : TraceSpace Ω hΩb hΩL p) (gs : ℕ → TraceSpace Ω hΩb hΩL p),
          IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam 0 g' μs 0 gs (U i)
      | .neumann, lam, μs =>
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam 0 μs 0 (U i) := by
      cases P with
      | dirichlet => exact ⟨g, hU i⟩
      | neumann => exact hU i
    choose f hfs hfstrict hfmean hred using fun i =>
      lem_reduction Ω hΩb hΩc hΩL p hp hpn P b hbc lam (μs i) (U i) (hred_in i)
    have : IsFiniteMeasure m[Ω] := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hf (i : Fin 2) (j : ℕ) : MemLp (f i j) ⊤ m[Ω] := by
      obtain ⟨C, hC⟩ := (hfs i j).1.continuous.bounded_above_of_compact_support (hfs i j).2.1
      exact MemLp.of_bound (hfs i j).1.continuous.aestronglyMeasurable C (ae_of_all _ hC)
    have hfsupp (i : Fin 2) (j : ℕ) :
        ∃ C : Set (Fin n → ℝ), IsCompact C ∧ C ⊆ Ω ∧
          ∀ᵐ x ∂m[Ω], x ∉ C → f i j x = 0 :=
      ⟨tsupport (f i j), (hfs i j).2.1, (hfs i j).2.2,
        ae_of_all _ fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
    choose fHat hfHat hfHatsupp hretain_a hretain_b hretain_c using fun i =>
      hretain (f i) (hf i) (hfsupp i) (hfmean i) (hfstrict i)
    have hAdapt (i : Fin 2) : IsAdaptedSequence p hp hpn P Ω hΩb b hb K lamHat hsep (fHat i) :=
      S1.retained_adapted Ω hΩb p hp hpn P b hb K lamHat hsep (fHat i) (hfHat i) (hfHatsupp i)
        (hretain_a i).2.2 (hretain_b i).1 (hretain_b i).2 (hretain_c i).1
    refine ⟨fHat, hAdapt, ?_⟩
    intro u G hconv
    have solve (f₀ : Fin 2 → ℕ → (Fin n → ℝ) → ℝ) (hf₀ : ∀ i j, MemLp (f₀ i j) ⊤ m[Ω])
        (hm : ∀ i, P = .neumann → ∀ j, ∫ x, f₀ i j x ∂m[Ω] = 0) :=
      fun (i : Fin 2) (j : ℕ) => solve_bounded_density P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
        b hbstruct (f₀ i j) (hf₀ i j) (hbounded _ (hf₀ i j)) (fun h => hm i h j) (gAt i j)
    choose Ubar hUbar using solve f hf hfmean
    choose UHat hUHat using solve fHat hfHat (fun i => (hretain_a i).2.2)
    have hbar_norm (i : Fin 2) : Tendsto (fun j => ‖U i j - Ubar i j‖) atTop (𝓝 0) := by
      apply hred i
      intro j
      refine ⟨(hUbar i j).1, ?_⟩
      cases P <;> exact (hUbar i j).2
    have hHatBdy (i : Fin 2) : match P, g with
      | .dirichlet, g => Tendsto (fun j => (Submodule.Quotient.mk (UHat i j) :
          TraceSpace Ω hΩb hΩL p)) atTop (𝓝 g)
      | .neumann, _ => ∀ j, ∫ x, (UHat i j).value x ∂m[Ω] = 0 := by
      cases P with
      | dirichlet =>
        obtain ⟨gs, hgs⟩ := hU i
        exact hgs.2.2.2.2.congr (fun j => ((hUHat i j).2.trans (hgs.2.1 j).2).symm)
      | neumann => exact fun j => (hUHat i j).2
    choose τ hτ uHat GHat hHatConv using fun i =>
      compact_energy_limits P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ b hbstruct _ (fHat i)
        (hfHat i) (fun j => hbounded _ (hfHat i j)) (hretain_c i).2 (hretain_a i).2.2
        (UHat i) (fun j => (hUHat i j).1) g (hHatBdy i)
    have hueq : uHat 0 =ᵐ[m[Ω]] uHat 1 := by
      refine prop_separated P Ω hΩb hΩc hΩL p hp hpn b hb K lamHat hsep
        (fun i => fHat i ∘ τ i) (fun i => adapted_subsequence (hAdapt i) (hτ i))
        (fun i => UHat i ∘ τ i) (fun i j => (hUHat i (τ i j)).1) g ?_ uHat GHat ?_
      · cases P with
        | dirichlet => exact fun i => (hHatBdy i).comp (hτ i).tendsto_atTop
        | neumann => exact fun i j => hHatBdy i (τ i j)
      · intro i s hs hss
        obtain ⟨hm, hl⟩ := hHatConv i s hs hss
        exact ⟨hm, component_convergence hm.2.1.aestronglyMeasurable hl⟩
    have hGeq := gradient_eq_of_value_eq (hHatConv 0 1 le_rfl hs₁).1 (hHatConv 1 1 le_rfl hs₁).1
        hueq
    intro s hs hss
    let t := ENNReal.ofReal s
    have ht : 1 ≤ t := ENNReal.one_le_ofReal.2 hs
    have hsp : s ≤ p := (hss.trans (sStar_spec n p hp hpn).2).le
    have hBarConv (i : Fin 2) :
        Tendsto (fun j => distW[m[Ω], t](jet[Ubar i j], (u i, E[G i]))) atTop (𝓝 0) :=
      wdist_tendsto_transfer ht _ _ _ (tendsto_wdist_of_tendsto_norm hΩb hs hsp (hbar_norm i))
        (hconv i s hs hss).2
    have hbd (i : Fin 2) (j : ℕ) :
        distW[m[Ω], t](jet[Ubar i j], jet[UHat i j]) ≤
          ENNReal.ofReal (c s hs hss * (eLpNorm (f i j - fHat i j) 1 m[Ω]).toReal ^ (1 / (p -
              1))) := by
      have hmatch : match P with
        | .dirichlet =>
          (Submodule.Quotient.mk (Ubar i j) : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk
              (UHat i j)
        | .neumann => (∫ x, (Ubar i j).value x ∂m[Ω]) = 0 ∧ ∫ x, (UHat i j).value x ∂m[Ω] = 0 := by
        cases P with
        | dirichlet => exact (hUbar i j).2.trans (hUHat i j).2.symm
        | neumann => exact ⟨(hUbar i j).2, (hUHat i j).2⟩
      have hst := (hstable s hs hss P Λ hνΛ b hbstruct.1 hgrow 0 (datum (f i j)) (datum (fHat i j))
        (hbounded _ (hf i j)) (hbounded _ (hfHat i j)) (Ubar i j) (UHat i j)
        (hUbar i j).1 (hUHat i j).1 (by cases P <;> exact hmatch)).2
      rw [density_diff_tv Ω hΩb hΩL P ((hf i j).integrable le_top) ((hfHat i j).integrable
          le_top)] at hst
      rw [wdist_sobolev]
      exact (le_add_of_nonneg_left zero_le).trans hst
    let A : ℝ := c s hs hss * (2 * ε) ^ (1 / (p - 1))
    have hA : 0 ≤ A := mul_nonneg (hc s hs hss).le (Real.rpow_nonneg (by positivity) _)
    have hLimit (i : Fin 2) :
        distW[m[Ω], t]((u i, E[G i]), (uHat i, E[GHat i])) ≤ ENNReal.ofReal A :=
      wdist_limit_le ht (fun j => jet[Ubar i (τ i j)]) (fun j => jet[UHat i (τ i j)]) _ _
        ((hBarConv i).comp (hτ i).tendsto_atTop) (hHatConv i s hs hss).2
        (fun j => eLpNorm (f i (τ i j) - fHat i (τ i j)) 1 m[Ω]) (by positivity) (hc s hs hss).le
        hpow (((hτ i).tendsto_atTop.limsup_comp_le_limsup).trans (hretain_a i).2.1)
        (fun j => hbd i (τ i j))
    calc
      _ ≤ distW[m[Ω], t]((u 0, E[G 0]), (uHat 0, E[GHat 0])) +
          distW[m[Ω], t]((uHat 0, E[GHat 0]), (u 1, E[G 1])) :=
        wdist_triangle ht _ _ _
      _ ≤ ENNReal.ofReal A + ENNReal.ofReal A := by
        have he : distW[m[Ω], t]((uHat 0, E[GHat 0]), (u 1, E[G 1])) =
            distW[m[Ω], t]((uHat 1, E[GHat 1]), (u 1, E[G 1])) :=
          wdist_congr hueq (hGeq.fun_comp (WithLp.toLp 2)) EventuallyEq.rfl EventuallyEq.rfl
        rw [he, wdist_symm m[Ω] t (uHat 1, E[GHat 1]) (u 1, E[G 1])]
        exact add_le_add (hLimit 0) (hLimit 1)
      _ = _ := by
        rw [← ENNReal.ofReal_add hA hA]
        congr 1
        dsimp only [A]
        ring
  refine ⟨hcompare, ?_⟩
  intro Λ hνΛ b hbstruct hb g μs U hU u G hconv
  have hz : distW[m[Ω], ENNReal.ofReal (1 : ℝ)]((u 0, E[G 0]), (u 1, E[G 1])) ≤ 0 := by
    let ε (j : ℕ) := 1 / ((j : ℝ) + 1)
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun j => ENNReal.ofReal
        (2 * c 1 le_rfl hs₁ * (2 * ε j) ^ (1 / (p - 1)))) atTop (𝓝 0) := by
      have h := (Real.continuous_rpow_const hpow.le).tendsto (0 : ℝ)
      have hd : Tendsto (fun j => 2 * ε j) atTop (𝓝 0) := by
        simpa only [mul_zero] using hε.const_mul (2 : ℝ)
      have he := ((h.comp hd).const_mul (2 * c 1 le_rfl hs₁))
      simpa only [Function.comp_apply, Real.zero_rpow hpow.ne', mul_zero, ENNReal.ofReal_zero]
          using ENNReal.tendsto_ofReal he
    apply ge_of_tendsto' hlim
    intro j
    obtain ⟨_, _, _, _, _, _, _, _, hboth⟩ := hcompare (ε j) (by dsimp only [ε]; positivity)
    obtain ⟨_, hdist⟩ := hboth Λ hνΛ b hbstruct hb g μs U hU
    exact hdist.2 u G hconv 1 le_rfl hs₁
  exact wdist_eq_zero_ae (by norm_num) _ _ (le_antisymm hz zero_le)

end PLaplace.Paper

end
