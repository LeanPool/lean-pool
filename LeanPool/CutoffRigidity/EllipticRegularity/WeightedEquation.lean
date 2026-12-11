/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool to use the interior regularity theorem in Tau Ceti.

module

public import LeanPool.CutoffRigidity.EllipticRegularity.LocalWeakFormulation
public import LeanPool.CutoffRigidity.EllipticRegularity.BallRegularity
import LeanPool.CutoffRigidity.EllipticRegularity.CompactEllipticity
import LeanPool.CutoffRigidity.EllipticRegularity.CoordinateChange
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-! # Interior regularity for weighted divergence-form equations -/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace CutoffRigidity.Riemann.Diff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι

/-- The weighted weak equation against all compactly supported smooth tests in the domain. -/
@[expose] def WeightedWeakEquation (b : OrthonormalBasis ι ℝ E) (Ω : Set E) (A : ι → ι → E → ℝ)
    (density : E → ℝ) (parameter : ℝ) (forcing u : E → ℝ) (du : ι → E → ℝ) : Prop :=
  ∀ φ, IsTest Ω φ →
    (∑ i, ∑ j, ∫ x, A i j x * du j x * pd (b i) φ x * density x) +
      parameter * ∫ x, u x * φ x * density x =
      ∫ x, forcing x * φ x * density x

/-- Transport the weighted weak equation to orthonormal coordinates. -/
theorem coordinate_equation (b : OrthonormalBasis ι ℝ E) {Ω : Set E} {U : Opens V}
    (hU : b.repr ⁻¹' (U : Set V) ⊆ Ω)
    {A : ι → ι → E → ℝ} {density forcing u : E → ℝ} {du : ι → E → ℝ} {parameter : ℝ}
    (hweak : WeightedWeakEquation b Ω A density parameter forcing u du) :
    CoordinateWeakEquation U (fun y i j => density (b.repr.symm y) * A i j (b.repr.symm y))
      (fun y => parameter * density (b.repr.symm y))
      (fun y => density (b.repr.symm y) * forcing (b.repr.symm y))
      (u ∘ b.repr.symm) (fun i => du i ∘ b.repr.symm) := by
  classical
  intro φ
  let ψ : E → ℝ := (φ : V → ℝ) ∘ b.repr
  have htest : IsTest (b.repr ⁻¹' (U : Set V)) ψ :=
    IsTest.comp_repr b ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  have hψ (x : E) (hx : x ∉ b.repr ⁻¹' (U : Set V)) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (htest.2.2 h))
  have hpd (x : E) (hx : x ∉ b.repr ⁻¹' (U : Set V)) (i : ι) : pd (b i) ψ x = 0 := by
    unfold pd
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (htest.2.2 h)), zero_apply]
  have hprime (i j : ι) :
      ∫ y in (U : Set V), density (b.repr.symm y) * A i j (b.repr.symm y) *
          du j (b.repr.symm y) * pd (EuclideanSpace.basisFun ι ℝ i) φ y =
        ∫ x, A i j x * du j x * pd (b i) ψ x * density x := by
    rw [← (b.measurePreserving_repr.restrict_preimage U.isOpen.measurableSet).integral_comp
      b.repr.toHomeomorph.measurableEmbedding]
    calc
      _ = ∫ x in b.repr ⁻¹' (U : Set V), A i j x * du j x * pd (b i) ψ x * density x := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [LinearIsometryEquiv.symm_apply_apply, ψ]
        rw [pd_comp_repr b φ.contDiff i x]
        ac_rfl
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hpd x hx i]
        simp
  have hmass :
      ∫ y in (U : Set V), (parameter * density (b.repr.symm y)) * u (b.repr.symm y) * φ y =
        parameter * ∫ x, u x * ψ x * density x := by
    rw [← integral_const_mul]
    rw [← (b.measurePreserving_repr.restrict_preimage U.isOpen.measurableSet).integral_comp
      b.repr.toHomeomorph.measurableEmbedding]
    calc
      _ = ∫ x in b.repr ⁻¹' (U : Set V), parameter * (u x * ψ x * density x) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [LinearIsometryEquiv.symm_apply_apply, ψ, Function.comp_apply]
        ac_rfl
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hψ x hx]
  have hforce :
      ∫ y in (U : Set V), (density (b.repr.symm y) * forcing (b.repr.symm y)) * φ y =
        ∫ x, forcing x * ψ x * density x := by
    rw [← (b.measurePreserving_repr.restrict_preimage U.isOpen.measurableSet).integral_comp
      b.repr.toHomeomorph.measurableEmbedding]
    calc
      _ = ∫ x in b.repr ⁻¹' (U : Set V), forcing x * ψ x * density x := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [LinearIsometryEquiv.symm_apply_apply, ψ, Function.comp_apply]
        ac_rfl
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hψ x hx]
  simp only [Function.comp_apply]
  rw [hmass, hforce]
  simp_rw [hprime]
  exact hweak ψ ⟨htest.1, htest.2.1, htest.2.2.trans hU⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Positive weighting preserves pointwise ellipticity in orthonormal coordinates. -/
theorem weighted_pointwise_ellipticity (b : OrthonormalBasis ι ℝ E) {Ω : Set E}
    {A : ι → ι → E → ℝ} {density : E → ℝ}
    (hA : ∀ x ∈ Ω, ∃ c > 0, ∀ ξ : ι → ℝ,
      c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ j * ξ i)
    (hpositive : ∀ x ∈ Ω, 0 < density x)
    (y : V) (hy : y ∈ b.repr.symm ⁻¹' Ω) : ∃ c > 0, ∀ ξ : ι → ℝ,
      c * ∑ i, ξ i ^ 2 ≤
        ∑ i, ∑ j, (density (b.repr.symm y) * A i j (b.repr.symm y)) * ξ j * ξ i := by
  let x := b.repr.symm y
  obtain ⟨c, hc, hquad⟩ := hA x hy
  refine ⟨density x * c, mul_pos (hpositive x hy) hc, fun ξ => ?_⟩
  calc
    _ = density x * (c * ∑ i, ξ i ^ 2) := mul_assoc _ _ _
    _ ≤ density x * ∑ i, ∑ j, A i j x * ξ j * ξ i :=
      mul_le_mul_of_nonneg_left (hquad ξ) (hpositive x hy).le
    _ = _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ac_rfl

/-- Local H¹ weak solutions of a weighted divergence-form elliptic equation with smooth
coefficients, positive smooth density and smooth forcing have a smooth representative. -/
theorem weak_solution_smooth (b : OrthonormalBasis ι ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    {A : ι → ι → E → ℝ} (hAs : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hAell : ∀ x ∈ Ω, ∃ c > 0, ∀ ξ : ι → ℝ,
      c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ j * ξ i)
    {ϱ : E → ℝ} (hϱ : ContDiffOn ℝ ∞ ϱ Ω) (hϱpos : ∀ x ∈ Ω, 0 < ϱ x) (lam : ℝ)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) {u : E → ℝ} {u' : ι → E → ℝ}
    (hu : LocH1 b Ω u u') (hweak : WeightedWeakEquation b Ω A ϱ lam g u u') :
    ∃ ū : E → ℝ, ContDiffOn ℝ ∞ ū Ω ∧ u =ᵐ[volume.restrict Ω] ū := by
  classical
  let repr := b.repr
  let Ω' : Set V := repr.symm ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage repr.symm.continuous
  refine TauCeti.exists_contDiffOn_ae_eq_of_locally fun x hx => ?_
  have hx' : repr x ∈ Ω' := by simpa [Ω'] using hx
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ'.mem_nhds hx')
  let U : Opens V := ⟨ball (repr x) r, isOpen_ball⟩
  let K : Set V := closedBall (repr x) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hUK : (U : Set V) ⊆ K := ball_subset_closedBall
  let W : Opens E := ⟨repr ⁻¹' (U : Set V), U.isOpen.preimage repr.continuous⟩
  have hKΩ : repr ⁻¹' K ⊆ Ω := fun z hz => by simpa [Ω'] using hrΩ hz
  have hW : (W : Set E) ⊆ Ω := (preimage_mono hUK).trans hKΩ
  have hU : (U : Set V) = repr.symm ⁻¹' (W : Set E) := by
    ext y
    simp [W]
  obtain ⟨w, hw, hw'⟩ := hu.exists_sobolev b (U := W)
    (repr.toHomeomorph.isCompact_preimage.2 hK) (preimage_mono hUK) hKΩ
  obtain ⟨v, hv, hv'⟩ := exists_sobolev_repr b hU w hw hw'
  let a : V → Matrix ι ι ℝ := fun y i j => ϱ (repr.symm y) * A i j (repr.symm y)
  have hcoord : ContDiffOn ℝ ∞ repr.symm Ω' :=
    repr.symm.toContinuousLinearEquiv.contDiff.contDiffOn
  have hmaps : MapsTo repr.symm Ω' Ω := mapsTo_preimage repr.symm Ω
  have ha (i j : ι) : ContDiffOn ℝ ∞ (fun y => a y i j) Ω' :=
    (hϱ.comp hcoord hmaps).mul ((hAs i j).comp hcoord hmaps)
  obtain ⟨lower, upper, hell⟩ :=
    uniformlyEllipticOn_of_isCompact (fun i j => (ha i j).continuousOn)
      (weighted_pointwise_ellipticity b hAell hϱpos) hK hrΩ
  have hmass : ContDiffOn ℝ ∞ (fun y => lam * ϱ (repr.symm y)) Ω' :=
    contDiffOn_const.mul (hϱ.comp hcoord hmaps)
  have hforce : ContDiffOn ℝ ∞ (fun y => ϱ (repr.symm y) * g (repr.symm y)) Ω' :=
    (hϱ.comp hcoord hmaps).mul (hg.comp hcoord hmaps)
  obtain ⟨vSmooth, hsmooth, haew⟩ := smooth_of_coordinate_weakEquation hΩ' hK hUK hrΩ
    (hell.mono_set hUK) ha hmass hforce v hv hv' (coordinate_equation b hW hweak)
  refine ⟨W, W.isOpen.mem_nhds (mem_ball_self hr), vSmooth ∘ repr,
    hsmooth.comp repr.toContinuousLinearEquiv.contDiff.contDiffOn
      (mapsTo_preimage repr (U : Set V)), ?_⟩
  have hm := b.measurePreserving_repr.restrict_preimage U.isOpen.measurableSet
  filter_upwards [hm.quasiMeasurePreserving.ae haew] with y hy
  simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, repr] using hy

section FiniteOrder

open TauCeti TauCeti.PDE

/-- A function has local Sobolev order `m` in orthonormal coordinates if on every relatively
compact open subset it agrees almost everywhere with a Sobolev function of order `m`. -/
@[expose] def LocSob (b : OrthonormalBasis ι ℝ E) (Ω : Set E) (m : ℕ) (u : E → ℝ) : Prop :=
  ∀ U : Opens V, IsCompact (closure (U : Set V)) → closure (U : Set V) ⊆ b.repr.symm ⁻¹' Ω →
    ∃ w : Wkp volume U 2 m,
      (Wkp.value m w : V → ℝ) =ᵐ[volume.restrict (U : Set V)] u ∘ b.repr.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Higher local Sobolev order implies lower local Sobolev order. -/
theorem LocSob.mono {b : OrthonormalBasis ι ℝ E} {Ω : Set E} {m n : ℕ} {u : E → ℝ}
    (h : LocSob b Ω n u) (hmn : m ≤ n) : LocSob b Ω m u := by
  intro U hU hsub
  obtain ⟨w, hw⟩ := h U hU hsub
  exact ⟨Wkp.toOrderL hmn w, by simpa only [Wkp.value_toOrderL] using hw⟩

/-- A locally square-integrable function has local Sobolev order zero. -/
theorem LocL2.locSob_zero {b : OrthonormalBasis ι ℝ E} {Ω : Set E} {u : E → ℝ}
    (hu : LocL2 Ω u) : LocSob b Ω 0 u := by
  intro U hU hsub
  have hK : IsCompact (b.repr ⁻¹' closure (U : Set V)) :=
    b.repr.toHomeomorph.isCompact_preimage.2 hU
  have hKΩ : b.repr ⁻¹' closure (U : Set V) ⊆ Ω := by
    intro x hx
    simpa using hsub hx
  have hvalue := hu.memLp_restrict
    (U := ⟨b.repr ⁻¹' (U : Set V), U.isOpen.preimage b.repr.continuous⟩)
    hK (preimage_mono subset_closure) hKΩ
  have hsymm := MeasurePreserving.symm b.repr.toHomeomorph.toMeasurableEquiv
    b.measurePreserving_repr
  have hf := hvalue.comp_measurePreserving
    (hsymm.restrict_preimage (U.isOpen.preimage b.repr.continuous).measurableSet)
  have heq : b.repr.symm ⁻¹' (b.repr ⁻¹' (U : Set V)) = U := by ext y; simp
  change MemLp (u ∘ b.repr.symm) 2
    (volume.restrict (b.repr.symm ⁻¹' (b.repr ⁻¹' (U : Set V)))) at hf
  rw [heq] at hf
  exact ⟨hf.toLp _, by simpa only [Wkp.value_zero] using hf.coeFn_toLp⟩

/-- Local membership at every finite order gives a smooth representative. -/
theorem exists_smooth_of_locSob {b : OrthonormalBasis ι ℝ E} {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (h : ∀ m, LocSob b Ω m u) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g Ω ∧ u =ᵐ[volume.restrict Ω] g := by
  let Ω' : Set V := b.repr.symm ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage b.repr.symm.continuous
  have hs : ∃ g : V → ℝ, ContDiffOn ℝ ∞ g Ω' ∧
      u ∘ b.repr.symm =ᵐ[volume.restrict Ω'] g := by
    refine TauCeti.exists_contDiffOn_ae_eq_of_locally fun x hx => ?_
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ'.mem_nhds hx)
    let U : Opens V := ⟨ball x r, isOpen_ball⟩
    have hclosure : closure (U : Set V) ⊆ closedBall x r := closure_ball_subset_closedBall
    obtain ⟨g, hg, hvalue⟩ := TauCeti.exists_contDiffOn_ae_eq_of_forall_wkp fun m =>
      h m U ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure hclosure)
        (hclosure.trans hrΩ)
    exact ⟨U, U.isOpen.mem_nhds (mem_ball_self hr), g, hg, hvalue⟩
  obtain ⟨g, hg, hvalue⟩ := hs
  have hmaps : MapsTo b.repr Ω Ω' := fun x hx => by simpa [Ω'] using hx
  have hm := b.measurePreserving_repr.restrict_preimage hΩ'.measurableSet
  have hpreimage : b.repr ⁻¹' Ω' = Ω := by ext y; simp [Ω']
  rw [hpreimage] at hm
  refine ⟨g ∘ b.repr, hg.comp b.repr.toContinuousLinearEquiv.contDiff.contDiffOn hmaps, ?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hvalue] with x hx
  simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using hx

/-- A weak divergence-form solution gains two local Sobolev orders over the forcing.
The coefficients and density are smooth, the density is positive, and the principal
coefficient is locally elliptic. The real shift parameter may have either sign. -/
theorem weak_solution_locSob_step (b : OrthonormalBasis ι ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    {A : ι → ι → E → ℝ} (hAs : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hAell : ∀ x ∈ Ω, ∃ c > 0, ∀ ξ : ι → ℝ,
      c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ j * ξ i)
    {ρ : E → ℝ} (hρ : ContDiffOn ℝ ∞ ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x) (lam : ℝ)
    {u g : E → ℝ} {du : ι → E → ℝ} (hu : LocH1 b Ω u du)
    (heq : WeightedWeakEquation b Ω A ρ lam g u du)
    (m : ℕ) (hg : LocSob b Ω m g) : LocSob b Ω (m + 2) u := by
  classical
  intro U hU hUΩ
  let Ω' : Set V := b.repr.symm ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage b.repr.symm.continuous
  obtain ⟨O, hO, hUO, hOΩ, hOc⟩ := exists_open_between_and_isCompact_closure hU hΩ' hUΩ
  let W : Opens V := ⟨O, hO⟩
  let W' : Opens E := ⟨b.repr ⁻¹' O, hO.preimage b.repr.continuous⟩
  have hWΩ : (W : Set V) ⊆ Ω' := subset_closure.trans hOΩ
  have hW'Ω : (W' : Set E) ⊆ Ω := fun x hx => by simpa [Ω'] using hWΩ hx
  have hWrepr : (W : Set V) = b.repr.symm ⁻¹' (W' : Set E) := by ext x; simp [W, W']
  obtain ⟨w, hw, hdw⟩ := hu.exists_sobolev b (U := W')
    (b.repr.toHomeomorph.isCompact_preimage.2 hOc) (preimage_mono subset_closure)
    (fun x hx => by simpa [Ω'] using hOΩ hx)
  obtain ⟨v, hv, hdv⟩ := exists_sobolev_repr b hWrepr w hw hdw
  let a : V → Matrix ι ι ℝ := fun y i j => ρ (b.repr.symm y) * A i j (b.repr.symm y)
  have hs : ContDiffOn ℝ ∞ b.repr.symm Ω' :=
    b.repr.symm.toContinuousLinearEquiv.contDiff.contDiffOn
  have hm : MapsTo b.repr.symm Ω' Ω := mapsTo_preimage _ _
  have hρ' := hρ.comp hs hm
  have ha (i j : ι) : ContDiffOn ℝ ∞ (fun y => a y i j) Ω' := hρ'.mul ((hAs i j).comp hs hm)
  have hc : ContDiffOn ℝ ∞ (fun y => lam * ρ (b.repr.symm y)) Ω' := contDiffOn_const.mul hρ'
  obtain ⟨_, _, hell⟩ := uniformlyEllipticOn_of_isCompact (fun i j => (ha i j).continuousOn)
    (weighted_pointwise_ellipticity b hAell hρpos) hOc hOΩ
  obtain ⟨f, hf⟩ := hg W hOc hOΩ
  obtain ⟨weighted, hweighted⟩ :=
    Wkp.exists_value_ae_eq_mul_of_contDiffOn hΩ'.uniqueDiffOn hOc hOΩ m hρ' f
  have hforcing := hweighted.trans (hf.mono fun y hy => congrArg (ρ (b.repr.symm y) * ·) hy)
  have henergy := energyForm_eq_of_coordinateWeakEquation hOc
    (show (W : Set V) ⊆ closure O from subset_closure) hOΩ ha hc
    ((Lp.memLp (Wkp.value m weighted)).ae_eq hforcing) v hv hdv (coordinate_equation b hW'Ω heq)
  obtain ⟨z, hz⟩ := (hell.mono_set (show (W : Set V) ⊆ closure O from subset_closure))
    |>.exists_value_eq_value_restrictL_of_contDiffOn
      (fun i j => (ha i j).mono hWΩ) contDiffOn_const (hc.mono hWΩ) m
      (fun test => (henergy test).trans (integral_congr_ae
        (hforcing.mono fun _ hy => congrArg (· * _) hy.symm))) hU hUO
  refine ⟨z, ?_⟩
  rw [hz]
  exact (W1p.value_restrictL_ae _ _).trans
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hUO) hv)

end FiniteOrder

end CutoffRigidity.Riemann.Diff
