/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Approximations.ScR.IdentifyDirichlet
public import LeanPool.SolaUnique.Paper.Approximations.ScR.StrictDiagonal
public import LeanPool.SolaUnique.Paper.Approximations.ScR.PureLimits
public import LeanPool.SolaUnique.Paper.Approximations.ScR.LoadDensity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import Mathlib.Topology.ContinuousMap.Compact

/-! # Provider: Selects Of Vague Dirichlet -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal

namespace PLaplace.Provider

open Paper

/-- Zero extension puts the tests in a separable uniform norm space on the compact closure. -/
private theorem dense_dirichlet_tests {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    ∃ tests : ℕ → ↥(Problem.dirichlet.carrier Ω) → ℝ,
      (∀ i, Continuous (tests i) ∧ (Problem.dirichlet = .dirichlet → HasCompactSupport (tests i))) ∧
      ∀ φ : ↥(Problem.dirichlet.carrier Ω) → ℝ,
        (Continuous φ ∧ (Problem.dirichlet = .dirichlet → HasCompactSupport φ)) →
        ∀ ε > 0, ∃ i, ∀ x, |tests i x - φ x| ≤ ε := by
  classical
  let K := closure (Ω : Set (Fin n → ℝ))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  let extend (φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ)) : C(K, ℝ) :=
    ⟨fun x => Function.extend Subtype.val (⇑φ) 0 x,
      (HasCompactSupport.continuous_extend_zero Ω.isOpen φ.continuous
        φ.hasCompactSupport).comp continuous_subtypeVal⟩
  let xK (x : ↥(Problem.dirichlet.carrier Ω)) : K := ⟨x, subset_closure x.property⟩
  have hextend (φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ))
      (x : ↥(Problem.dirichlet.carrier Ω)) :
      extend φ (xK x) = φ x := Subtype.val_injective.extend_apply _ _ x
  have : Nonempty (Set.range extend) := ⟨⟨extend 0, ⟨0, rfl⟩⟩⟩
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq (Set.range extend)
  choose tests htests using fun i => (seq i).property
  refine ⟨fun i => tests i, fun i => ⟨(tests i).continuous, fun _ => (tests i).hasCompactSupport⟩,
    fun φ hφ ε hε => ?_⟩
  let test : C_c(↥(Problem.dirichlet.carrier Ω), ℝ) := ⟨⟨φ, hφ.1⟩, hφ.2 rfl⟩
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hseq ⟨extend test, ⟨test, rfl⟩⟩ ε hε
  refine ⟨i, fun x => ?_⟩
  have hdist := (ContinuousMap.dist_apply_le_dist (f := extend (tests i))
    (g := extend test) (xK x))
  rw [hextend, hextend, Real.dist_eq] at hdist
  exact hdist.trans (by simpa only [Subtype.dist_eq, htests i, dist_comm] using hi.le)

private theorem norm_tendsto_zero_of_rpow_le {E : Type*} [NormedAddCommGroup E]
    {d : ℕ → E} {r : ℝ} (hr : 0 < r) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ l, ‖d l‖ ^ r ≤ ε l) :
    Tendsto d atTop (𝓝 0) := by
  have hp := squeeze_zero (fun l => Real.rpow_nonneg (norm_nonneg (d l)) _) h hε
  have ht := (Real.continuous_rpow_const (by positivity : 0 ≤ r⁻¹)).continuousAt.tendsto.comp hp
  rw [Real.zero_rpow (inv_ne_zero hr.ne')] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine ht.congr (fun l => ?_)
  rw [Function.comp_apply, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr.ne',
    Real.rpow_one]

/-- Centering takes pointwise bounds on the shifts. Use bounded representatives of the
gradients to apply it and recover the original gradients in the a.e. identities. -/
private theorem center_trace_shifts {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (G : SobolevSpace Ω p) (Gs : ℕ → SobolevSpace Ω p) (H : (Fin n → ℝ) → ℝ)
    (hH : AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ᵐ x ∂μΩ, 1 ≤ H x ∧ len (WithLp.ofLp (G.grad x)) ≤ H x ∧
      (∀ j, len (WithLp.ofLp ((Gs j).grad x)) ≤ H x) ∧
      Tendsto (fun j => WithLp.ofLp ((Gs j).grad x)) atTop (𝓝 (WithLp.ofLp (G.grad x)))) →
    ∃ (ν₁ Λ₁ C_P : ℝ)
      (b Q : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
      (bs Qs : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      0 < ν₁ ∧ 1 ≤ C_P ∧
      let cent (X : SobolevSpace Ω p) (b₀ Q₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
        IsCaratheodory Ω Q₀ ∧ SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b₀ ∧
        ∀ᵐ x ∂μΩ, ∀ z, a x (WithLp.ofLp (X.grad x) + z) = b₀ x z + Q₀ x z ∧
          len (Q₀ x z) ≤ C_P * H x ^ (p - 1)
      cent G b Q ∧ (∀ j, cent (Gs j) (bs j) (Qs j)) ∧
      ∀ᵐ x ∂μΩ, ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ),
        Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => bs j x (zs j)) atTop (𝓝 (b x z)) ∧
        Tendsto (fun j => Qs j x (zs j)) atTop (𝓝 (Q x z)) := by
  classical
  intro μΩ hshift
  let H₁ := fun x => max (H x) 1
  let ξ (X : SobolevSpace Ω p) (x : Fin n → ℝ) : Fin n → ℝ :=
    if len (WithLp.ofLp (X.grad x)) ≤ H₁ x then WithLp.ofLp (X.grad x) else 0
  have hξbound (X : SobolevSpace Ω p) (x : Fin n → ℝ) : len (ξ X x) ≤ H₁ x := by
    dsimp only [ξ]
    split_ifs with hx
    · exact hx
    · exact len_zero ▸ zero_le_one.trans (le_max_right _ _)
  have heq (X : SobolevSpace Ω p) (hX : ∀ᵐ x ∂μΩ, len (WithLp.ofLp (X.grad x)) ≤ H x) :
      ξ X =ᵐ[μΩ] fun x => WithLp.ofLp (X.grad x) := by
    filter_upwards [hX] with x hx
    exact ite_eq_left (hx.trans (le_max_left _ _))
  have hξm (X : SobolevSpace Ω p) (hX : ∀ᵐ x ∂μΩ, len (WithLp.ofLp (X.grad x)) ≤ H x) :
      AEMeasurable (ξ X) μΩ :=
    (memLp_gradField X).aemeasurable.congr (heq X hX).symm
  obtain ⟨ν₁, Λ₁, C_P, hν₁, hν₁le, hΛ₁, hCP, ν₂, Λ₂, hν₂, hν₂Λ₂, hcenter⟩ :=
    centerlem p hp ν Λ hν hνΛ
  obtain ⟨b, Q, hfields, hpoint, -⟩ := hcenter hpn Ω hΩb hΩc hΩL a ha hgrowth H₁
    (hH.max aemeasurable_const) (fun x _ => le_max_right (H x) 1)
  have hG := hshift.mono fun _ hx => hx.2.1
  have hGs (j : ℕ) := hshift.mono fun _ hx => hx.2.2.1 j
  have hfields' (X : SobolevSpace Ω p) (hX : ∀ᵐ x ∂μΩ, len (WithLp.ofLp (X.grad x)) ≤ H x) :
      IsCaratheodory Ω (Q (ξ X)) ∧ SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ (b (ξ X)) ∧
      ∀ᵐ x ∂μΩ, ∀ z, a x (WithLp.ofLp (X.grad x) + z) = b (ξ X) x z + Q (ξ X) x z ∧
        len (Q (ξ X) x z) ≤ C_P * H x ^ (p - 1) := by
    obtain ⟨hb, hQ, hfield⟩ := hfields (ξ X) (hξm X hX) (fun x _ => hξbound X x)
    refine ⟨hQ, ⟨hb, hν₁, hν₁le, hΛ₁, hfield.mono fun x hx z z₁ z₂ =>
      ⟨(hx z z₁ z₂).2.1, (hx z z₁ z₂).2.2.1⟩⟩, ?_⟩
    filter_upwards [hfield, heq X hX, hshift] with x hf hx hs
    intro z
    exact ⟨by simpa only [hx] using (hf z 0 0).1,
      by simpa only [H₁, max_eq_left hs.1] using (hf z 0 0).2.2.2⟩
  refine ⟨ν₁, Λ₁, C_P, b (ξ G), Q (ξ G), fun j => b (ξ (Gs j)), fun j => Q (ξ (Gs j)),
    hν₁, hCP, hfields' G hG, fun j => hfields' (Gs j) (hGs j), ?_⟩
  refine hpoint (ξ G) (fun j => ξ (Gs j)) (hξm G hG) (fun x _ => hξbound G x)
    (fun j => hξm (Gs j) (hGs j)) (fun j x _ => hξbound (Gs j) x) ?_
  filter_upwards [hshift, heq G hG, (ae_all_iff (μ := μΩ)).2 fun j => heq (Gs j) (hGs j)]
    with x hsh hx hxs
  simpa only [hx, hxs] using hsh.2.2.2

private theorem integrable_of_memSobolev_one {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev Ω 1 le_rfl u D) : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ h.1)

/-- The properties of a fixed-load limit used in the Dirichlet diagonal. -/
private structure DirichletPureLimit {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)]
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (f : (Fin n → ℝ) → ℝ)
    (v₀ : (Fin n → ℝ) → ℝ) (ε : ℝ)
    (w : (Fin n → ℝ) → ℝ) (Dw : (Fin n → ℝ) → (Fin n → ℝ))
    (m : ℝ → SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (d : SobolevSpace Ω p) : Prop where
  sobolev : MemSobolev Ω 1 le_rfl w Dw
  difference : d.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => w x - v₀ x)
  bound : ‖d‖ ^ (p - 1) ≤ ε
  truncations : ∀ (k : ℝ) (hk : 0 < k),
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∃ T : SobolevSpace Ω p, T.value =ᵐ[μΩ] fun x => trunc k hk (w x)) ∧
    ∀ T : SobolevSpace Ω p, (T.value =ᵐ[μΩ] fun x => trunc k hk (w x)) →
      T ∈ Problem.dirichlet.testSubmodule Ω p ∧
        SatisfiesEnergyEquation .dirichlet Ω hΩb hΩL p b (m k) 0 T
  strict : ∀ ks : ℕ → ℝ, (∀ j, 0 < ks j) → Tendsto ks atTop atTop →
    IsStrictlyConvergent .dirichlet Ω hΩb (fun j => m (ks j) -
      (volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f x)) μ

private theorem pure_limit_with_difference {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (f : (Fin n → ℝ) → ℝ)
    (v₀ : (Fin n → ℝ) → ℝ) (W : ℕ → SobolevSpace Ω p) (ε : ℝ)
    (hW : IsFixedLoadPureLimit .dirichlet Ω hΩb hΩL p hp hpn b μ f W) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ τ : ℕ → ℕ, StrictMono τ → ∀ w : (Fin n → ℝ) → ℝ, Integrable w μΩ →
      Tendsto (fun j => eLpNorm (fun x => (W (τ j)).value x - w x) 1 μΩ) atTop (𝓝 0) →
      ∃ d : ↥(Problem.dirichlet.testSubmodule Ω p),
        (d : SobolevSpace Ω p).value =ᵐ[μΩ] (fun x => w x - v₀ x) ∧ ‖d‖ ^ (p - 1) ≤ ε) →
    ∃ (w : (Fin n → ℝ) → ℝ) (Dw : (Fin n → ℝ) → (Fin n → ℝ))
      (m : ℝ → SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (d : SobolevSpace Ω p),
      DirichletPureLimit Ω hΩb hΩL p b μ f v₀ ε w Dw m d := by
  intro μΩ hclose
  have hs₁ : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  obtain ⟨σ, hσ, w, Dw, hw, m, hm, hmstrict⟩ := hW
  have hw₁ := hw 1 le_rfl hs₁
  obtain ⟨d, hd, hn⟩ := hclose σ hσ w (integrable_of_memSobolev_one hw₁.1)
    (ENNReal.ofReal_one ▸ hw₁.2.1)
  exact ⟨w, Dw, m, d, ⟨hw₁.1, hd, hn, fun k hk => (hm k hk).2.2, hmstrict⟩⟩

/-- Smooth load approximation gives pure limits with truncation measures and a uniform
estimate for the difference from the trace-removed cluster point. -/
private theorem choose_pure_limits {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν₁ Λ₁ : ℝ) (hν₁ : 0 < ν₁)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (bs : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hbs : ∀ j, SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ (bs j))
    (hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => bs j x (zs j)) atTop (𝓝 (b x z)))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hμs : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (μs j))
    (hTV : (⨆ j, (μs j).totalVariation Set.univ) < ⊤)
    (hμconv : CarrierMeasureConverges .dirichlet Ω μs μ)
    (v : ℕ → SobolevSpace Ω p) (v₀ : (Fin n → ℝ) → ℝ)
    (ℒc : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒc))
    (hveq : ∀ j, v j ∈ Problem.dirichlet.testSubmodule Ω p ∧
      SatisfiesEnergyEquation .dirichlet Ω hΩb hΩL p (bs j) (μs j) (ℒs j) (v j)) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    Integrable v₀ μΩ →
    Tendsto (fun j => eLpNorm (fun x => (v j).value x - v₀ x) 1 μΩ) atTop (𝓝 0) →
    ∃ (c : ℝ) (f : ℕ → (Fin n → ℝ) → ℝ)
      (F : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
      (w : ℕ → (Fin n → ℝ) → ℝ) (Dw : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
      (m : ℕ → ℝ → SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (d : ℕ → SobolevSpace Ω p),
      (∀ l, Problem.dirichlet.IsSmoothTest Ω (f l)) ∧
      (∀ l (φ : Problem.dirichlet.testSubmodule Ω p),
        F l φ = ∫ x, f l x * (φ : SobolevSpace Ω p).value x ∂μΩ) ∧
      Tendsto (fun l => ‖F l - ℒc‖) atTop (𝓝 0) ∧
      ∀ l, DirichletPureLimit Ω hΩb hΩL p b μ (f l) v₀ (c * ‖F l - ℒc‖)
        (w l) (Dw l) (m l) (d l) := by
  intro μΩ hv₀int hvconv
  obtain ⟨f, F, fs, Fs, hf, hfs, hF, -, hload⟩ :=
    (eq_sc_R.load_density .dirichlet Ω hΩb p hp hpn).2 ℒc
      ℒs hℒ
  obtain ⟨c, -, hpure⟩ := eq_sc_R.pure_limits Ω hΩb hΩc hΩL p hp hpn ν₁ hν₁
  have hpure' := hpure .dirichlet Λ₁ b bs hb hbs hpoint μ μs hμs hTV hμconv v v₀ ℒc ℒs hveq
    (fun h => by cases h) hv₀int hvconv
  have hfixed (l : ℕ) :
      ∃ (w : (Fin n → ℝ) → ℝ) (Dw : (Fin n → ℝ) → (Fin n → ℝ))
        (m : ℝ → SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (d : SobolevSpace Ω p),
        DirichletPureLimit Ω hΩb hΩL p b μ (f l) v₀ (c * ‖F l - ℒc‖) w Dw m d := by
    obtain ⟨W, -, -, -, hW, hclose⟩ := hpure' (f l) (fs l) (F l) (Fs l) (hf l).1
      (fun j => (hfs l j).1) (fun φ => ((hf l).2 φ).2) (fun j φ => ((hfs l j).2 φ).2)
      (hload l).1 (fun h => by cases h) (fun δ hδ => by
        exact ((hload l).2.1.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).mono
          fun _ hj => hj.le)
    exact pure_limit_with_difference Ω hΩb hΩL p hp hpn b μ (f l) v₀ W
      (c * ‖F l - ℒc‖) hW hclose
  choose w Dw m d hlimit using hfixed
  exact ⟨c, f, F, w, Dw, m, d, (fun l => (hf l).1), (fun l φ => ((hf l).2 φ).2),
    hF, hlimit⟩

private theorem choose_dirichlet_truncations {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (w : ℕ → (Fin n → ℝ) → ℝ) (m : ℕ → ℝ → SignedMeasure ↥(Problem.dirichlet.carrier Ω)) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ l (k : ℝ) (hk : 0 < k),
      (∃ T : SobolevSpace Ω p, T.value =ᵐ[μΩ] fun x => trunc k hk (w l x)) ∧
      ∀ T : SobolevSpace Ω p, (T.value =ᵐ[μΩ] fun x => trunc k hk (w l x)) →
        T ∈ Problem.dirichlet.testSubmodule Ω p ∧
          SatisfiesEnergyEquation .dirichlet Ω hΩb hΩL p b (m l k) 0 T) →
    ∃ T : ℕ → ℕ → SobolevSpace Ω p,
      (∀ l k, (T l k).value =ᵐ[μΩ] fun x => trunc ((k : ℝ) + 1) (by positivity) (w l x)) ∧
      (∀ l k, T l k ∈ Problem.dirichlet.testSubmodule Ω p ∧
        SatisfiesEnergyEquation .dirichlet Ω hΩb hΩL p b (m l ((k : ℝ) + 1)) 0 (T l k) ∧
        (Problem.dirichlet = .neumann → m l ((k : ℝ) + 1) Set.univ = 0)) := by
  intro μΩ htrunc
  choose T hT using fun (l k : ℕ) => (htrunc l ((k : ℝ) + 1) (by positivity)).1
  refine ⟨T, hT, fun l k => ?_⟩
  obtain ⟨ht, heq⟩ := (htrunc l ((k : ℝ) + 1) (by positivity)).2 (T l k) (hT l k)
  exact ⟨ht, heq, fun h => by cases h⟩

private theorem diagonal_truncations_tendsto {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (w : ℕ → (Fin n → ℝ) → ℝ) (v₀ : (Fin n → ℝ) → ℝ) (k : ℕ → ℕ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (c : ℝ)
    (d T : ℕ → SobolevSpace Ω p) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    Integrable v₀ μΩ → (∀ l, Integrable (w l) μΩ) →
    (∀ l, (d l).value =ᵐ[μΩ] fun x => w l x - v₀ x) →
    (∀ l, ‖d l‖ ^ (p - 1) ≤ c * ε l) →
    (∀ l, ∫ x, |trunc ((k l : ℝ) + 1) (by positivity) (w l x) - w l x| ∂μΩ ≤
      1 / ((l : ℝ) + 1)) →
    (∀ l, (T l).value =ᵐ[μΩ] fun x => trunc ((k l : ℝ) + 1) (by positivity) (w l x)) →
    Tendsto (fun l => eLpNorm (fun x => (T l).value x - v₀ x) 1 μΩ) atTop (𝓝 0) := by
  intro μΩ hv₀ hw hd hclose hdiag hT
  have hdiagval := (eq_sc_R.diagonal_values Ω hΩb p hp w v₀ k ε hε c d hv₀ hw hd hclose hdiag).2
  exact hdiagval.congr fun l =>
    eLpNorm_congr_ae ((hT l).mono fun x hx => congrArg (· - v₀ x) hx.symm)

/-- Choose truncation heights and return a strict approximation with the required value limit. -/
private theorem reassemble_dirichlet_diagonal {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p)
    (G : SobolevSpace Ω p) (hG : Submodule.Quotient.mk G = g)
    (b Q : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hQ : IsCaratheodory Ω Q)
    (H : (Fin n → ℝ) → ℝ) (C_P : ℝ)
    (v₀ : (Fin n → ℝ) → ℝ) (Dv₀ : (Fin n → ℝ) → (Fin n → ℝ))
    (R : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (c : ℝ) (f : ℕ → (Fin n → ℝ) → ℝ)
    (F : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (w : ℕ → (Fin n → ℝ) → ℝ) (Dw : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (m : ℕ → ℝ → SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (d : ℕ → SobolevSpace Ω p) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    MemLp (fun x => C_P * H x ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μΩ →
    (∀ᵐ x ∂μΩ, ∀ z, a x (WithLp.ofLp (G.grad x) + z) = b x z + Q x z ∧
      len (Q x z) ≤ C_P * H x ^ (p - 1)) →
    (∀ φ : Problem.dirichlet.testSubmodule Ω p,
      R φ = ∫ x, dot (Q x (Dv₀ x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μΩ) →
    (∀ D : (Fin n → ℝ) → (Fin n → ℝ), AEMeasurable D μΩ →
      ∃ S : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ,
        ∀ φ : Problem.dirichlet.testSubmodule Ω p,
          Integrable (fun x => dot (Q x (D x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) μΩ ∧
          S φ = ∫ x, dot (Q x (D x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μΩ) →
    (∀ l, Problem.dirichlet.IsSmoothTest Ω (f l)) →
    (∀ l (φ : Problem.dirichlet.testSubmodule Ω p),
      F l φ = ∫ x, f l x * (φ : SobolevSpace Ω p).value x ∂μΩ) →
    Tendsto (fun l => ‖F l - (ℒ - R)‖) atTop (𝓝 0) →
    (∀ l, DirichletPureLimit Ω hΩb hΩL p b μ (f l) v₀ (c * ‖F l - (ℒ - R)‖)
      (w l) (Dw l) (m l) (d l)) →
    MemSobolev Ω 1 le_rfl v₀ Dv₀ →
    ∃ (T : ℕ → SobolevSpace Ω p)
      (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ),
      IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μs ℒs (fun _ => g)
        (fun l => G + T l) ∧
      Tendsto (fun l => eLpNorm (fun x => (T l).value x - v₀ x) 1 μΩ) atTop (𝓝 0) := by
  intro μΩ hM hsplit hR haction hf hFrep hF hlimit hv₀
  obtain ⟨T, hT, hTeq⟩ := choose_dirichlet_truncations Ω hΩb hΩL p b w m
    (fun l => (hlimit l).truncations)
  choose Rw hRw using fun l => haction (Dw l) (hlimit l).sobolev.2.1.aemeasurable
  choose Rt hRt using fun (l k : ℕ) =>
    haction (fun x => WithLp.ofLp ((T l k).grad x)) (memLp_gradField (T l k)).aemeasurable
  have hd0 : Tendsto d atTop (𝓝 0) :=
    norm_tendsto_zero_of_rpow_le (by linarith : 0 < p - 1)
      (by simpa only [mul_zero] using hF.const_mul c) (fun l => (hlimit l).bound)
  have hFconv : Tendsto F atTop (𝓝 (ℒ - R)) :=
    (tendsto_iff_norm_sub_tendsto_zero (f := F) (b := ℒ - R)).mpr hF
  obtain ⟨tests, htests, hdense⟩ := dense_dirichlet_tests Ω hΩb
  obtain ⟨k, hdiag, hstrict⟩ := eq_sc_R.strict_diagonal .dirichlet Ω hΩb hΩc hΩL p hp hpn
    a b Q hQ G (fun h => by cases h) H C_P μ ℒ (ℒ - R) m f F w Dw v₀ Dv₀ d T R Rw Rt tests
    htests hdense hM hsplit hf hFrep
    hFconv (sub_add_cancel ℒ R).symm (fun l => (hlimit l).sobolev) hv₀
    (fun l => (hlimit l).difference) hd0 hT hTeq (fun l => (hlimit l).strict) hR
    (fun l φ => (hRw l φ).2) hRt
  let μdiag (l : ℕ) := m l ((k l : ℝ) + 1) -
    (volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
      (fun x => f l x)
  let ℒdiag := fun l => F l + Rt l (k l)
  have hstrict' : IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μdiag ℒdiag
      (fun _ => g) (fun l => G + T l (k l)) := hstrict g hG
  refine ⟨fun l => T l (k l), μdiag, ℒdiag, hstrict', ?_⟩
  exact diagonal_truncations_tendsto Ω hΩb p hp w v₀ k
    (fun l => ‖F l - (ℒ - R)‖) hF c d (fun l => T l (k l)) (integrable_of_memSobolev_one hv₀)
    (fun l => integrable_of_memSobolev_one (hlimit l).sobolev)
    (fun l => (hlimit l).difference) (fun l => (hlimit l).bound)
    (fun l => (hdiag l).2.2.2) (fun l => hT l (k l))

/-- Identify a compactness limit by removing its trace, approximating the corrected load,
and applying the strict-approximation theorem to the reassembled diagonal. -/
private theorem identify_compact_limit {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p)
    (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hμs : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (μs j))
    (hTV : (⨆ j, (μs j).totalVariation Set.univ) < ⊤)
    (hμconv : CarrierMeasureConverges .dirichlet Ω μs μ)
    (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (gs : ℕ → TraceSpace Ω hΩb hΩL p)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ)) (hg : Tendsto gs atTop (𝓝 g))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a (μs j) (ℒs j) (gs j) (U j))
    (u u₀ : (Fin n → ℝ) → ℝ) (Du₀ : (Fin n → ℝ) → (Fin n → ℝ))
    (hu : IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ᵐ x ∂μΩ, Tendsto (fun j => (U j).value x) atTop (𝓝 (u₀ x))) →
    (∀ᵐ x ∂μΩ, Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (Du₀ x))) →
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolev Ω s hs u₀ Du₀ ∧
      Tendsto (fun j => eLpNorm (fun x => (U j).value x - u₀ x) (ENNReal.ofReal s) μΩ +
        eLpNorm (fun x => len (WithLp.ofLp ((U j).grad x) - Du₀ x)) (ENNReal.ofReal s) μΩ)
        atTop (𝓝 0)) →
    u₀ =ᵐ[μΩ] u := by
  classical
  intro μΩ hUval hUgrad hconv
  have hs₁ : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  obtain ⟨G, hG⟩ := (Submodule.Quotient.mk_surjective (p := zeroTraceSubspace Ω p)) g
  obtain ⟨Gs, -, -, τ, H, hτ, hH, hv, hshift, -, hDv, hremove⟩ :=
    eq_sc_R.trace_removal .dirichlet Ω hΩb hΩL p hp hpn U u₀ Du₀ hUval hUgrad hconv
      g gs (fun j => (hU j).2) hg G hG
  let v := fun j => U (τ j) - Gs (τ j)
  let v₀ := fun x => u₀ x - G.value x
  let Dv₀ := fun x => Du₀ x - WithLp.ofLp (G.grad x)
  obtain ⟨ν₁, Λ₁, C_P, b, Q, bs, Qs, hν₁, hCP, hb, hbs, hpoint⟩ :=
    center_trace_shifts Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth G (Gs ∘ τ) H
      hH.aemeasurable hshift
  obtain ⟨hv₀, hvconv, -⟩ := hremove 1 le_rfl hs₁
  have hv₀int : Integrable v₀ μΩ := integrable_of_memSobolev_one hv₀
  have hu₀int : Integrable u₀ μΩ :=
    integrable_of_memSobolev_one (hconv 1 le_rfl hs₁).1
  obtain ⟨hM, -, -, -, R, Rs, hR, -, hcorr, hveq, -⟩ :=
    eq_sc_R.corrected_equations .dirichlet Ω hΩb hΩL p hp hpn ν₁ Λ₁ C_P a b Q bs Qs
      H G (Gs ∘ τ) (U ∘ τ) Dv₀ (μs ∘ τ) ℒ (ℒs ∘ τ) (hℒ.comp hτ.tendsto_atTop)
      (fun j => (hU (τ j)).1) hH (hshift.mono fun _ hx => hx.1) hv₀.2.1.aemeasurable hv hDv
      trivial hb hbs (hpoint.mono fun _ hx zs z hz => (hx zs z hz).2)
  have hTVτ : (⨆ j, (μs (τ j)).totalVariation Set.univ) < ⊤ :=
    (iSup_le fun j => le_iSup (fun i => (μs i).totalVariation Set.univ) (τ j)).trans_lt hTV
  have hμconvτ : CarrierMeasureConverges .dirichlet Ω (μs ∘ τ) μ :=
    fun φ => (hμconv φ).comp hτ.tendsto_atTop
  obtain ⟨c, f, F, w, Dw, m, d, hf, hFrep, hF, hlimit⟩ :=
    choose_pure_limits Ω hΩb hΩc hΩL p hp hpn ν₁ Λ₁ hν₁ b bs hb.2.1 (fun j => (hbs j).2.1)
      (hpoint.mono fun _ hx zs z hz => (hx zs z hz).1) μ (μs ∘ τ) (fun j => hμs (τ j)) hTVτ
      hμconvτ v v₀ (ℒ - R) (fun j => ℒs (τ j) - Rs j) hcorr hveq hv₀int
      (by simpa only [ENNReal.ofReal_one] using hvconv)
  have haction (D : (Fin n → ℝ) → (Fin n → ℝ)) (hD : AEMeasurable D μΩ) :
      ∃ S : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ,
        ∀ φ : Problem.dirichlet.testSubmodule Ω p,
          Integrable (fun x => dot (Q x (D x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) μΩ ∧
          S φ = ∫ x, dot (Q x (D x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μΩ := by
    obtain ⟨S, hS, -, hI⟩ := eq_sc_R.bounded Ω hΩb p hp hpn ν Λ hν hνΛ a ha hgrowth H
      (fun x => WithLp.ofLp (G.grad x)) hH.aemeasurable (memLp_gradField G).aemeasurable
      (hshift.mono fun _ hx => ⟨hx.1, hx.2.1⟩) hH b Q ν₁ Λ₁ C_P
      ⟨hb.1, hCP, hb.2.1, hb.2.2⟩ D hD
    exact ⟨S.comp (Problem.dirichlet.testSubmodule Ω p).subtypeL,
      fun φ => ⟨hI φ, hS φ⟩⟩
  obtain ⟨T, μdiag, ℒdiag, hstrict, hTval⟩ :=
    reassemble_dirichlet_diagonal Ω hΩb hΩc hΩL p hp hpn a μ ℒ g G hG b Q hb.1 H C_P
      v₀ Dv₀ R c f F w Dw m d hM hb.2.2 hR haction hf hFrep hF hlimit hv₀
  exact (eq_sc_R.identify_dirichlet Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom
    hrate μ g ℒ u u₀ hu G hG μdiag ℒdiag T (fun l => G + T l) (fun _ => rfl)
    hstrict hu₀int hTval).2.2

private theorem memSobolev_congr {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} {hs : 1 ≤ s} {u w : (Fin n → ℝ) → ℝ} {G D : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : MemSobolev Ω s hs w D)
    (hu : w =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u)
    (hG : D =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G) :
    MemSobolev Ω s hs u G :=
  ⟨hw.1.ae_eq hu, hw.2.1.ae_eq hG, hasWeakGradient_congr_ae hw.2.2 hu hG⟩

private theorem gradient_eq_of_ae_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u w : (Fin n → ℝ) → ℝ} {G D : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u G) (hw : MemSobolev Ω 1 le_rfl w D)
    (hEq : w =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) :
    D =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G := by
  have toLocal {v : (Fin n → ℝ) → ℝ} {Dv : (Fin n → ℝ) → (Fin n → ℝ)}
      (hv : MemSobolev Ω 1 le_rfl v Dv) : MemSobolevLoc Ω 1 le_rfl v Dv :=
    ⟨fun _ _ hV => hv.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      fun _ _ hV => hv.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      hv.2.2⟩
  exact weakGradient_ae_eq_of_memLpLoc (toLocal (memSobolev_congr hw hEq (EventuallyEq.rfl)))
    (toLocal hu)

private theorem tendsto_of_strict_subsequences {α : Type*} [TopologicalSpace α]
    {f : ℕ → α} {x : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, Tendsto (fun j => f (φ (ψ j))) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨φ, -, hφ⟩ := strictMono_subseq_of_tendsto_atTop hσ
  obtain ⟨ψ, hψ⟩ := h (σ ∘ φ) hφ
  exact ⟨φ ∘ ψ, hψ⟩

private theorem eLpNorm_le_eLpNorm_len {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → (Fin n → ℝ)} (hf : AEStronglyMeasurable f μ) (r : ENNReal) :
    eLpNorm f r μ ≤ eLpNorm (fun x => len (f x)) r μ :=
  eLpNorm_mono_ae_real hf (ae_of_all _ fun x => norm_le_len (f x))

/-- The subcritical limits of all further subsequences give convergence of the whole sequence. -/
private theorem selects_of_identified_subsequences {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (U : ℕ → SobolevSpace Ω p) (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    let flux j x := a x (WithLp.ofLp ((U j).grad x))
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G) →
    (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      (⨆ j, eLpNorm (fun x => len (flux j x)) (ENNReal.ofReal q) μΩ) < ⊤) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ,
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
        Tendsto (fun j =>
          eLpNorm (fun x => (U (φ (ψ j))).value x - u x) (ENNReal.ofReal s) μΩ +
          eLpNorm (fun x => len (WithLp.ofLp ((U (φ (ψ j))).grad x) - G x))
            (ENNReal.ofReal s) μΩ) atTop (𝓝 0)) ∧
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        Tendsto (fun j => eLpNorm (fun x => len (flux (φ (ψ j)) x - a x (G x)))
          (ENNReal.ofReal q) μΩ) atTop (𝓝 0))) →
    Selects Ω hΩb p hp hpn a U u := by
  intro μΩ flux hu hflux hsub
  have hs₁ : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  have hG := (hu 1 le_rfl hs₁).2.1.aestronglyMeasurable
  have hfluxm (j : ℕ) : AEStronglyMeasurable (flux j) μΩ :=
    aestronglyMeasurable_caratheodory_comp ha (memLp_gradField (U j)).aestronglyMeasurable
  have hlimFluxm := aestronglyMeasurable_caratheodory_comp ha hG
  refine ⟨G, ?_, ?_⟩
  · intro s hs hsStar
    refine ⟨hu s hs hsStar, tendsto_of_strict_subsequences (fun φ hφ => ?_),
      tendsto_of_strict_subsequences (fun φ hφ => ?_)⟩
    · obtain ⟨ψ, hW, -⟩ := hsub φ hφ
      exact ⟨ψ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW s hs hsStar)
        (fun _ => zero_le) (fun _ => le_add_of_nonneg_right zero_le)⟩
    · obtain ⟨ψ, hW, -⟩ := hsub φ hφ
      refine ⟨ψ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW s hs hsStar)
        (fun _ => zero_le) (fun j => ?_)⟩
      exact (eLpNorm_le_eLpNorm_len ((memLp_gradField (U (φ (ψ j)))).aestronglyMeasurable.sub hG)
        (ENNReal.ofReal s)).trans (le_add_of_nonneg_left zero_le)
  · intro q hq hqn
    have hseq (j : ℕ) : MemLp (flux j) (ENNReal.ofReal q) μΩ :=
      (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (by linarith))).2 <|
        ((eLpNorm_le_eLpNorm_len (hfluxm j) (ENNReal.ofReal q)).trans
          (le_iSup (fun i => eLpNorm (fun x => len (flux i x)) (ENNReal.ofReal q) μΩ) j)).trans_lt
          (hflux q hq hqn)
    have hconv : Tendsto (fun j =>
        eLpNorm (fun x => flux j x - a x (G x)) (ENNReal.ofReal q) μΩ) atTop (𝓝 0) := by
      apply tendsto_of_strict_subsequences
      intro φ hφ
      obtain ⟨ψ, -, hW⟩ := hsub φ hφ
      exact ⟨ψ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW q hq hqn)
        (fun _ => zero_le) (fun j =>
          eLpNorm_le_eLpNorm_len ((hfluxm (φ (ψ j))).sub hlimFluxm) (ENNReal.ofReal q))⟩
    obtain ⟨j, hj⟩ := (hconv.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have hdiff : MemLp (fun x => flux j x - a x (G x)) (ENNReal.ofReal q) μΩ :=
      (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (by linarith))).2 hj
    exact ⟨hseq, (hseq j |>.sub hdiff).ae_eq (ae_of_all _ fun x => sub_sub_cancel _ _), hconv⟩

/-- Theorem `thm3.d` (arbitrary approximations: traces and loads). -/
theorem selects_of_vague_dirichlet {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p)
    (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hμs : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (μs j))
    (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (gs : ℕ → TraceSpace Ω hΩb hΩL p)
    (hμbd : ∃ M : NNReal, ∀ j, (μs j).totalVariation Set.univ ≤ (M : ENNReal))
    (hμconv : ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ)) (hg : Tendsto gs atTop (𝓝 g))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a (μs j) (ℒs j) (gs j) (U j)) :
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      Selects Ω hΩb p hp hpn a U u := by
  let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
  obtain ⟨u, hu, huniq, -⟩ := absoluteRenormalized_dirichlet_wellPosed Ω hΩb hΩc hΩL
    p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ g ℒ
  have hTV : (⨆ j, (μs j).totalVariation Set.univ) < ⊤ := by
    obtain ⟨M, hM⟩ := hμbd
    exact (iSup_le hM).trans_lt ENNReal.coe_lt_top
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto gs hg).exists_norm_le
  have htrace : ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M :=
    ⟨M, fun j => (hU j).2 ▸ hM _ (Set.mem_range_self j)⟩
  obtain ⟨⟨-, hflux⟩, hcompact, -⟩ := lem_compact Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ .dirichlet
    a ha hgrowth ℒ ℒs μs hμs U (fun j => (hU j).1) hTV hℒ htrace
  have identify (σ : ℕ → ℕ) (hσ : StrictMono σ)
      (w : (Fin n → ℝ) → ℝ) (Dw : (Fin n → ℝ) → (Fin n → ℝ)) :=
    identify_compact_limit Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ ℒ g
      (μs ∘ σ) (fun j => hμs (σ j))
      ((iSup_le fun j => le_iSup (fun i => (μs i).totalVariation Set.univ) (σ j)).trans_lt hTV)
      (fun φ => (hμconv φ).comp hσ.tendsto_atTop) (ℒs ∘ σ) (gs ∘ σ)
      (hℒ.comp hσ.tendsto_atTop) (hg.comp hσ.tendsto_atTop) (U ∘ σ)
      (fun j => hU (σ j)) u w Dw hu
  obtain ⟨σ, hσ, w, G, hwval, hwgrad, hws, -⟩ := hcompact id strictMono_id
  have hw_eq := identify σ hσ w G hwval hwgrad hws
  have hu_s (s : ℝ) (hs : 1 ≤ s) (hsStar : s < sStar n p hp hpn) : MemSobolev Ω s hs u G :=
    memSobolev_congr (hws s hs hsStar).1 hw_eq EventuallyEq.rfl
  have hs₁ : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  refine ⟨u, hu, huniq, selects_of_identified_subsequences Ω hΩb p hp hpn a ha U u G hu_s hflux ?_⟩
  intro φ hφ
  obtain ⟨ψ, hψ, v, D, hvval, hvgrad, hvs, hvflux⟩ := hcompact φ hφ
  have hv_eq := identify (φ ∘ ψ) (hφ.comp hψ) v D hvval hvgrad hvs
  have hD_eq := gradient_eq_of_ae_eq (hu_s 1 le_rfl hs₁) (hvs 1 le_rfl hs₁).1 hv_eq
  refine ⟨ψ, ?_, ?_⟩
  · intro s hs hsStar
    refine (hvs s hs hsStar).2.congr fun j => congrArg₂ (· + ·)
      (eLpNorm_congr_ae ?_) (eLpNorm_congr_ae ?_)
    · filter_upwards [hv_eq] with x hx using congrArg ((U (φ (ψ j))).value x - ·) hx
    · filter_upwards [hD_eq] with x hx using congrArg
        (fun z => len (WithLp.ofLp ((U (φ (ψ j))).grad x) - z)) hx
  · intro q hq hqn
    refine (hvflux q hq hqn).congr fun j => eLpNorm_congr_ae ?_
    filter_upwards [hD_eq] with x hx using congrArg
      (fun z => len (a x (WithLp.ofLp ((U (φ (ψ j))).grad x)) - a x z)) hx

end PLaplace.Provider

end
