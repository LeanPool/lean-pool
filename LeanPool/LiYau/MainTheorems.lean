/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DeltaNeg
public import LeanPool.LiYau.Form.TheoremCD
public import LeanPool.LiYau.Form.TraceRegular
public import LeanPool.LiYau.Lie.Polynomial
public import LeanPool.LiYau.CarnotTheorem

/-! # Theorems A–E of the paper (paper/li-yau.tex)

The metric, form domain, density and heat kernel below implement Assumption 1.1.
The explicit factors in A and B have no dependence on the space.
Their proofs require δ > 0. On a space with two distinct points, even the
short-time Li–Yau inequality forces δ ≥ 1 (one_le_delta_of_short_time).
The B statements with suffix _with_domain exhibit the domain of every density.
For C and D use S = {R₀} at finite scale and S = univ at infinite scale.
The positive weak extension in C uses one version on the entire strip.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau
open FormData.IsDirichlet
namespace Main
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {𝓔 : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : 𝓔.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

variable {A Λ δ ε r R q : ℝ} {a : F} {o : X}
include K m

/-- Lemma LY-delta-lower-bound on the intrinsic form. The estimate is needed only for 0 < t < T. -/
theorem one_le_delta_of_short_time [Nontrivial X] {T : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hT : 0 < T)
    (L : ∀ t > 0, t < T → ∀ x : X, ∀ᵐ y ∂μ, h.localGamma d (fun z => Real.log (p t x z)) y ≤
      δ * (deriv (fun s => p s x y) t / p t x y) + Λ + A / t) : 1 ≤ δ := by
  obtain ⟨x₀,y₀,ne⟩ := exists_pair_ne X
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  apply (K.intrinsicShort h d m).one_le_delta_real hA hΛ hT _ ne
  intro t ht lt x
  let G := K.intrinsicHeat h d m
  have i : G.p t = p t := K.intrinsicHeat_pos_eq h d m ht
  have j (y : X) : G.p' t x y = deriv (fun s => p s x y) t :=
    congrFun (iteratedDeriv_one (f := fun s => p s x y)) t
  have q : G.logp x t = fun y => log (p t x y) := by
    unfold HeatKernelSpace.logp
    rw [i]
  change G.Floc univ (G.logp x t) ∧
    ∀ᵐ y ∂G.μ, G.Γ (G.logp x t) y ≤ δ * G.logp' x t y + Λ + A / t
  simp only [q,HeatKernelSpace.logp',i,j]
  exact ⟨K.log_local h d ht x,L t ht lt x⟩

/-- The intrinsic Li–Yau inequality forces δ ≥ 1 on every nontrivial space. -/
theorem one_le_delta [Nontrivial X] (L : h.HasLY d p A Λ δ) : 1 ≤ δ := by
  apply one_le_delta_of_short_time h d m K (le_max_left 0 A) (le_max_left 0 Λ) one_pos
  intro t ht _ x
  filter_upwards [L t ht x] with y hy
  exact hy.trans (add_le_add (add_le_add le_rfl (le_max_right _ _))
    (div_le_div_of_nonneg_right (le_max_right _ _) ht.le))

/-- Without a two-point assumption this says that any δ < 1 forces at most one point. -/
theorem subsingleton_of_delta_lt_one (L : h.HasLY d p A Λ δ) (hlt : δ < 1) : Subsingleton X := by
  refine ⟨fun x y => by_contra fun ne => ?_⟩
  let : Nontrivial X := ⟨x,y,ne⟩
  exact (not_le_of_gt hlt) (one_le_delta h d m K L)

theorem A_conservative (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (x : X) : ∫ y, p t x y ∂μ = 1 :=
  K.conservative h d m hA hΛ hδ L ht x

theorem A_volume (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (x : X) (hr : 0 < r) (j : r ≤ R) :
    (μ (ball x R)).toReal ≤ vg A δ (thetaA A) 1 0 * (R/r) ^ (2*A/δ) *
      exp (√Λ * R) * (μ (ball x r)).toReal :=
  K.volume_growth h d m hA hΛ hδ L x hr j

theorem A_entropy (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (x : X) (u : 0 < ε) :
    ∀ᶠ R in atTop, Real.log (μ (ball x R)).toReal ≤ (√Λ + ε) * R :=
  K.volume_entropy h d m hA hΛ hδ L x u

theorem A_gaussian (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (u : 0 < ε) (ht : 0 < t) (x y : X) :
    let V := Real.sqrt ((μ (ball x (√t))).toReal * (μ (ball y (√t))).toReal)
    let C := max (A/(2*δ) + 1/δ) (δ/2)
    (2 * thetaA A) ^ (A/δ) * exp (-(A/(2*δ))) / 4 / V *
      exp (-(C * Λ * t) - C * (dist x y ^ 2 / t)) ≤ p t x y ∧
    p t x y ≤ GaussianKernel.CUeps A δ ε / V *
      exp (ε * Λ * t - dist x y ^ 2 / ((4 + ε) * t)) :=
  K.gaussian_bounds h d m hA hΛ hδ L u ht x y

theorem A_poincare (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hr : 0 < r) (hq : 1 ≤ q)
    (hf : 𝓔.LocalDomain (closure (ball o r)) f) :
    let C := ballConstant A δ (thetaA A)
    ((μ (ball o r))⁻¹ *
      ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ q ∂μ) ^ q⁻¹ ≤
      ENNReal.ofReal (C * r * exp (C * (√Λ * r))) * ((μ (ball o r))⁻¹ *
        ∫⁻ x in ball o r, ENNReal.ofReal (√(h.localGamma d f x)) ^ q ∂μ) ^ q⁻¹ :=
  K.poincare h d m hA hΛ hδ L hr hq hf

theorem B_kernel (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (y : X) :
    ∀ᵐ x ∂μ, Real.sqrt (h.localGamma d (fun w => p t w y) x) ≤
      CBmain A δ (thetaA A) / (Real.sqrt t * (μ (Metric.ball y (Real.sqrt t))).toReal) *
        Real.exp (CBmain A δ (thetaA A) * Λ * t - dist x y ^ 2 / (CBmain A δ (thetaA A) * t)) :=
  K.gradient_gaussian h d m hA hΛ hδ L ht y

theorem B_domain (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (e : ⇑(𝓔.j a) =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (Real.sqrt (h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x)) ≤
      ENNReal.ofReal (CBmain A δ (thetaA A) * Real.exp (CBmain A δ (thetaA A) * (Λ*t))) *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (Real.sqrt (h.localGamma d f y)) ∂μ :=
  K.gradient_domain h d m hA hΛ hδ L ht e

/-- B(a), including the local form domain of the column for every pole. -/
theorem B_kernel_with_domain (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (y : X) :
    𝓔.LocalDomain univ (fun w => p t w y) ∧
    ∀ᵐ x ∂μ, Real.sqrt (h.localGamma d (fun w => p t w y) x) ≤
      CBmain A δ (thetaA A) / (Real.sqrt t * (μ (Metric.ball y (Real.sqrt t))).toReal) *
        Real.exp (CBmain A δ (thetaA A) * Λ * t - dist x y ^ 2 / (CBmain A δ (thetaA A) * t)) :=
  ⟨.of_global (K.column_rep h ht y), B_kernel h d m K hA hΛ hδ L ht y⟩

/-- B(b), including local membership for both the datum and its heat average. -/
theorem B_semigroup_with_domain (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (e : ⇑(𝓔.j a) =ᵐ[μ] f) :
    𝓔.LocalDomain univ f ∧
    𝓔.LocalDomain univ (fun z => ∫ y, p t z y * f y ∂μ) ∧
    ∀ᵐ x ∂μ, ENNReal.ofReal (Real.sqrt (h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x)) ≤
      ENNReal.ofReal (CBmain A δ (thetaA A) * Real.exp (CBmain A δ (thetaA A) * (Λ*t))) *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (Real.sqrt (h.localGamma d f y)) ∂μ :=
  ⟨.of_global e, .of_global (K.lift_version e ht), B_domain h d m K hA hΛ hδ L ht e⟩

/-- Theorem C. In (ii) HasCY includes local membership of log u on 2B.
In (iv) HasGGB includes local membership of the heat kernel column on X. -/
theorem C (S : Set ℝ) :
    (h.UniformLY d p S ↔ h.UniformElliptic d S) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasWBE d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasGGB d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE d p)) ∧
    (h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE2 d p)) :=
  K.theoremC h d m S

theorem D (S : Set ℝ) :
    letI : ProperSpace X := h.intrinsic_proper d m
    (h.UniformLY d p S ↔ h.UniformHub d S) ∧
    (h.UniformLY d p S ↔ h.UniformHG d S) ∧
    (h.UniformLY d p S ↔ h.UniformLocalLY d S) :=
  K.theoremD h d m S

theorem C_strip [Nonempty X] {T : ℝ} {v : ℝ → X → ℝ}
    (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 1 ≤ δ) (L : h.HasLY d p A Λ δ)
    (ht : 0 < T) (hu : 𝓔.PositiveWeak T v) :
    ∃ w, h.SolutionLY d T A Λ δ v w :=
  K.positive_weak_LY h d m hA hΛ (zero_lt_one.trans_le hδ) L ht hu

theorem C_forever [Nonempty X] {v : ℝ → X → ℝ}
    (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 1 ≤ δ) (L : h.HasLY d p A Λ δ)
    (hw : 𝓔.Weak (Ioi 0) univ v) (hu : FormData.Positive μ (Ioi 0 ×ˢ univ) v) :
    ∃ w, ∀ T > 0, h.SolutionLY d T A Λ δ v w :=
  K.positive_weak_forever_LY h d m hA hΛ (zero_lt_one.trans_le hδ) L hw hu

/-- The limsup formulation in (A.b), using the actual volume entropy. -/
theorem A_limsup (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (x : X) : entropyRate μ x ≤ √Λ :=
  Real.le_sqrt_of_sq_le (K.entropy_sq h d m hA hΛ hδ L x).2

/-- The essential-bound formulation of (C.iii), for any L² datum. -/
theorem C_essential (S : Set ℝ) :
    h.UniformLY d p S ↔
    ∃ B ≥ 1, ∀ R ∈ S, 0 < R → VolumeBound μ R B ∧
      ∀ t > 0, t ≤ R^2 → ∀ (u : Lp ℝ 2 μ) (M : ℝ), 0 ≤ M →
        (∀ᵐ x ∂μ, |u x| ≤ M) →
        ∀ᵐ x ∂μ, √(h.formGamma d (h.heatLift u t) x) ≤ B/√t*M := by
  let : ProperSpace X := h.intrinsic_proper d m
  constructor
  · intro L
    obtain ⟨B,hB,g⟩ := (K.LY_iff_wbe h d m).mp L
    refine ⟨B,hB,fun R i hr => ⟨(g R i hr).1,?_⟩⟩
    intro t ht j u M a b
    rcases isEmpty_or_nonempty X with e|e
    · exact ae_of_all _ isEmptyElim
    exact K.wbe_L2 d (g R i hr).2 ht j b a
  rintro ⟨B,hB,w⟩
  apply (K.LY_iff_wbe h d m).mpr
  refine ⟨B,hB,fun R i hr => ⟨(w R i hr).1,?_⟩⟩
  intro t ht j g b M l k
  rcases isEmpty_or_nonempty X with e|ne
  · exact ae_of_all _ isEmptyElim
  have a := Kernel.mem_compact (μ := μ) b ⟨M,l⟩ k
  have z : ∀ᵐ y ∂μ, |a.toLp g y| ≤ M := a.coeFn_toLp.mono fun y hy => hy.symm ▸ l y
  filter_upwards [(w R i hr).2 t ht j _ M ((abs_nonneg _).trans (l (Classical.choice ne))) z,
    h.localGamma_global d (K.lift_version a.coeFn_toLp ht)] with y hy he
  rwa [← he] at hy

omit K [CompleteSpace X] in
/-- The patch and cutoff definitions of regular solution agree. -/
theorem D_regular {I : Set ℝ} {U : Set X} {v vt : ℝ → X → ℝ}
    (hi : IsOpen I) (ho : IsOpen U) :
    𝓔.ClassicalOn I U v vt ↔ 𝓔.RegularOn I U v vt := by
  refine ⟨fun q => ⟨q.weak hi ho,q.1,?_⟩,fun a => a.classical h hi ho⟩
  intro χ k l s i
  obtain ⟨V,o,j,w,c⟩ := exists_open_between_and_isCompact_closure
    (show IsCompact (tsupport χ) from s) ho i
  obtain ⟨f,hf⟩ := q.2 V o c w
  obtain ⟨B,hB⟩ := s.exists_bound_of_continuous l.continuous
  obtain ⟨T,e,_⟩ := (h.intrinsic_compatible d m).multiplier h l
    (M := B) (fun x => by simpa using hB x)
  refine ⟨T ∘ f,T.contDiff.comp_contDiffOn hf.smooth,?_⟩
  intro t ht
  filter_upwards [e (f t),(ae_restrict_iff' o.measurableSet).mp (hf.matches_on t ht)] with x a b
  refine a.trans ?_
  by_cases hx : x ∈ V
  · exact congrArg (χ x * ·) (b hx)
  · have z := image_eq_zero_of_notMem_tsupport (f := χ) (mt (@j x) hx)
    simp [z]

open FormData.IsDirichlet.Kernel

/-- D(a) with essential bounds on both the function and the source. -/
theorem D_essential (S : Set ℝ) :
    h.UniformLY d p S ↔
      ∃ α H E : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ H ∧ 1 ≤ E ∧
      ∀ R ∈ S, 0 < R → 𝓔.WeakPHI (α*R) H ∧
      ∀ (z : X) (r : ℝ), 0 < r → r ≤ α*R → ∀ (f g : X → ℝ) (M N : ℝ),
        𝓔.WeakPoisson (ball z (2*r)) f g → 0 ≤ M → 0 ≤ N →
        (∀ᵐ y ∂μ, y ∈ ball z (2*r) → |f y| ≤ M) →
        (∀ᵐ y ∂μ, y ∈ ball z (2*r) → |g y| ≤ N) →
        ∀ᵐ y ∂μ.restrict (ball z r), √(h.localGamma d f y) ≤ E * (M/r+r*N) := by
  let : ProperSpace X := h.intrinsic_proper d m
  constructor
  · intro L
    obtain ⟨B,j,w⟩ := (K.LY_iff_wbe h d m).mp L
    have b := zero_le_one.trans j
    refine ⟨1,max 1 (phiCost j b),max 1 (4*interiorCost B B),one_pos,le_rfl,
      le_max_left _ _,le_max_left _ _,?_⟩
    intro R i hr
    rw [one_mul]
    refine ⟨K.wbe_weak_phi h d m j (w R i hr).1 b (w R i hr).2 hr,?_⟩
    intro z r u k f g M N q a c l n
    exact (K.wbe_poisson_ae h d m j (w R i hr).1 b (w R i hr).2 hr z u k q a c l n).mono
      fun _ e => e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rintro ⟨α,H,E,a,b,c,e,w⟩
  apply (K.LY_iff_hub h d m).mpr
  refine ⟨α,H,E,a,b,c,e,fun R i hr => ⟨(w R i hr).1,?_⟩⟩
  intro z r u k f g M N q l n
  have hz := mem_ball_self (x := z) (by positivity : 0 < 2*r)
  exact (w R i hr).2 z r u k f g M N q ((abs_nonneg _).trans (l z hz))
    ((abs_nonneg _).trans (n z hz)) (ae_of_all _ l) (ae_of_all _ n)

/-- D(c) and the weak-solution conclusion with the very same constants. -/
theorem D_weak {S : Set ℝ} (L : h.UniformLY d p S) :
    letI : ProperSpace X := h.intrinsic_proper d m
    ∃ A δ : ℝ, 0 < A ∧ 1 ≤ δ ∧ ∀ R ∈ S, 0 < R →
    (h.solutionClass d).LocLY R A δ ∧
    ∀ (s : ℝ) (o : X) (r : ℝ), 0 < r → r ≤ R → ∀ u, 𝓔.Cylinder s o r u →
    ∃ (v : ℝ → X → ℝ) (w g : ℝ × X → ℝ),
      𝓔.Weak (Ioo (s-r^2) s) (ball o r) v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod μ).restrict (ocyl s o r), u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl s o r) ∧
      (∀ q ∈ ocyl s o r, 0 < v q.1 q.2) ∧
      ContinuousOn w (ocyl s o r) ∧
      (∀ q ∈ ocyl s o r, HasDerivAt (fun t => v t q.2) (w q) q.1) ∧
      Measurable g ∧ FormData.LogVersion (h.intrinsicEnergy d m) (Ioo (s-r^2) s) (ball o r) v g ∧
      (∀ J ⊆ ocyl s o r, IsCompact J → IntegrableOn g J ((volume : Measure ℝ).prod μ)) ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod μ).restrict (ocyl s o (r/4)),
        g q - δ * (w q / v q.1 q.2) ≤ A/r^2 := by
  let : ProperSpace X := h.intrinsic_proper d m
  obtain ⟨B,j,w⟩ := (K.LY_iff_wbe h d m).mp L
  have b := zero_le_one.trans j
  refine ⟨reverseCost j b,reverseDelta j b,reverseCost_pos j b,le_max_left _ _,?_⟩
  intro R i hr
  obtain ⟨v,q⟩ := w R i hr
  exact ⟨K.wbe_locLY h d m j v b q hr,fun _ _ _ a k _ u =>
    K.wbe_weak_local_LY h d m j v b q hr a k u⟩

end
open scoped Manifold ContDiff
open Horizontal
variable {W H G ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
  [MetricSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [Fintype ι] {V : ι → GroupLieAlgebra I G}
  [MeasurableSpace G] [BorelSpace G] [I.Boundaryless] [IsTopologicalGroup G]
  [FiniteDimensional ℝ W] [LocallyCompactSpace G] [SecondCountableTopology G]

local instance : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n:=∞) (by simp)

/-- thm:intro-Li. GradientEstimate includes every point for smooth compact
data and an almost-everywhere bound for arbitrary form-domain data. -/
theorem E [PreconnectedSpace G] (b : Hormander V) (μ : Measure G) [μ.IsHaarMeasure] :
    let : MetricSpace G := b.generates.metric
    PolynomialGrowth μ 1 → ∃ C ≥ (1:ℝ), Hormander.GradientEstimate μ V (fun _ => C) :=
  b.polynomial_gradient μ

theorem E_carnot [SimplyConnectedSpace G] {s : ℕ} (b : Stratification V s)
    (μ : Measure G) [μ.IsHaarMeasure] :
    let : MetricSpace G := b.hormander.generates.metric
    Hormander.GradientEstimate μ V (fun _ => Kernel.homogeneousCost b.dimension) :=
  b.gradient μ

end Main
end LiYau
