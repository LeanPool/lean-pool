/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.TheoremCD

/-! # Theorems C and D with constants uniform across spaces

One test consists of a space, its form and kernel, and a positive scale.
A set of tests may vary all four. An existential *outside* the family therefore
gives constants independent of both the space and the scale. In particular,
take all tests satisfying any one input estimate with specified constants.
-/

@[expose] public section

open Set MeasureTheory Real Metric
namespace LiYau
open FormData FormData.IsDirichlet FormData.IsDirichlet.Kernel
noncomputable section
universe u v

/-- Assumption 1.1 at one positive scale. No quantitative bound is a field. -/
structure ScaleTest where
  /-- The underlying metric space. -/
  X : Type u
  /-- The normed form domain. -/
  F : Type v
  /-- The metric used in all spatial estimates. -/
  [metric : MetricSpace X]
  /-- The measurable structure of the underlying space. -/
  [meas : MeasurableSpace X]
  /-- Local compactness for compactly supported test functions. -/
  [lc : LocallyCompactSpace X]
  /-- Second countability of the underlying space. -/
  [second : SecondCountableTopology X]
  /-- Compatibility of the topology and the measurable structure. -/
  [borel : BorelSpace X]
  /-- Completeness in the underlying metric. -/
  [complete : CompleteSpace X]
  /-- The reference measure for the energy and heat kernel. -/
  μ : Measure X
  /-- Regularity of the reference measure. -/
  [regular : μ.Regular]
  /-- Countable decomposition into sets of finite reference measure. -/
  [sigma : SigmaFinite μ]
  /-- Positive reference measure on nonempty open sets. -/
  [support : μ.IsOpenPosMeasure]
  /-- The normed additive structure of the form domain. -/
  [group : NormedAddCommGroup F]
  /-- The real normed vector-space structure of the form domain. -/
  [normed : NormedSpace ℝ F]
  /-- Completeness of the form domain. -/
  [closed : CompleteSpace F]
  /-- The continuous energy pairing and its realization in `L²`. -/
  D : FormData μ F
  /-- The Dirichlet form properties of `D`. -/
  h : D.IsDirichlet
  /-- Absolute continuity of the core energy measures with respect to the reference measure. -/
  d : h.EnergyDominant
  /-- Compatibility of the energy with the underlying metric. -/
  m : h.Intrinsic d
  /-- The proposed heat kernel. -/
  p : ℝ → X → X → ℝ
  /-- The heat kernel properties of `p`. -/
  K : h.Kernel p
  /-- The reference radius for the estimates. -/
  R : ℝ
  /-- Strict positivity of the reference radius. -/
  pos : 0 < R

namespace ScaleTest
attribute [local instance] metric meas lc second borel
  complete regular sigma support group normed closed

variable (q : ScaleTest.{u, v})

/-- The kernel Li–Yau bound with the shift scaled by the inverse squared reference radius. -/
def AtLY (A δ : ℝ) := q.h.HasLY q.d q.p A (A/q.R^2) δ
/-- The volume growth condition at the reference scale. -/
def Double (C : ℝ) := VolumeBound q.μ q.R C
/-- The weak Bakry–Émery smoothing bound at the reference scale. -/
def Smooth (C : ℝ) := q.h.HasWBE q.d q.p q.R C
/-- The Poincaré and elliptic gradient bounds with a common scale and constant. -/
def Elliptic (C : ℝ) := q.h.HasPoincare q.d q.R C ∧ q.h.HasCY q.d q.R C
/-- The Gaussian heat-kernel gradient bound at the reference scale. -/
def Gaussian (C : ℝ) := q.h.HasGGB q.d q.p q.R C
/-- The first-power Bakry–Émery gradient estimate at the reference scale. -/
def First (C : ℝ) := q.h.HasQBE q.d q.p q.R C
/-- The squared Bakry–Émery gradient estimate at the reference scale. -/
def Square (C : ℝ) := q.h.HasQBE2 q.d q.p q.R C

/-- A common pair for the kernel inequality over arbitrary spaces and scales. -/
def LY (S : Set ScaleTest.{u, v}) : Prop :=
  ∃ A δ, 0 < A ∧ 1 ≤ δ ∧ ∀ q ∈ S, q.AtLY A δ

/-- Double and estimate with the same constant for every test. -/
def WithDoubling (S : Set ScaleTest.{u, v}) (P : ScaleTest.{u, v} → ℝ → Prop) : Prop :=
  ∃ C ≥ 1, ∀ q ∈ S, q.Double C ∧ P q C

variable {S : Set ScaleTest.{u, v}}

/-- Keep the annular sum independent of the model, even in the reverse implication. -/
theorem gaussian_smoothing {C : ℝ} (j : 1 ≤ C) (v : q.Double C) (g : q.Gaussian C) :
    q.Smooth (C * (annulusCost C C).toReal) := by
  let : GeodesicSpace q.X := q.h.intrinsic_geodesic q.d q.m
  let : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
  have b := zero_lt_one.trans_le j
  let G := q.K.intrinsicT q.h q.d q.m (q.K.rowBound_ggb q.h q.d q.m q.pos b g)
  intro t ht r f i M l k
  rw [← q.K.intrinsicHeat_pos_eq q.h q.d q.m ht]
  apply G.iv_to_wBE_cost geo_step j b q.R q.pos v _ t ht r f i M l k
  intro s hs w
  apply G.GGB_Gk hs
  have e := fun y => (g s hs w y).2
  rw [← q.K.intrinsicHeat_pos_eq q.h q.d q.m hs] at e
  exact e

/-- On the short time interval the defect contributes at most A. -/
theorem gaussian_of_LY {A δ : ℝ} (ha : 0 < A) (hd : 1 ≤ δ) (L : q.AtLY A δ) :
    let C := CBmain A δ (thetaA A)
    q.Gaussian (C * exp (C*A)) := by
  let C := CBmain A δ (thetaA A)
  have hc : 0 < C := zero_lt_one.trans_le (one_le_CBmain ..)
  have hR := q.pos
  have hC : C ≤ C * exp (C*A) := le_mul_of_one_le_right hc.le (one_le_exp (by positivity))
  change q.h.HasGGB q.d q.p q.R (C * exp (C*A))
  intro t ht i y
  refine ⟨.of_global (q.K.column_rep q.h ht y), ?_⟩
  filter_upwards [q.K.gradient_gaussian q.h q.d q.m ha (by positivity : 0 ≤ A/q.R^2)
    (zero_lt_one.trans_le hd) L ht y] with x hx
  refine hx.trans ?_
  have hΛ : C * (A / q.R^2) * t ≤ C * A := by
    rw [mul_assoc, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left i ha.le)) hc.le
  have hcost := div_le_div_of_nonneg_left (sq_nonneg (dist x y))
    (mul_pos hc ht) (mul_le_mul_of_nonneg_right hC ht.le)
  rw [mul_div_right_comm C (exp _), mul_assoc _ (exp (C*A)), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hc.le (by positivity))
  apply exp_le_exp.mpr
  rw [← sub_eq_add_neg]
  exact sub_le_sub hΛ hcost

theorem smoothing : LY S ↔ WithDoubling S Smooth := by
  constructor
  · rintro ⟨A,δ,a,d,L⟩
    let B := vg A δ (thetaA A) 2 (2 * √A)
    refine ⟨max 1 (max B (√(2*A))),le_max_left _ _,?_⟩
    intro q i
    obtain ⟨v,w⟩ := q.K.LY_to_doubling_wbe q.h q.d q.m a (zero_lt_one.trans_le d) q.pos (L q i)
    exact ⟨VolumeBound.mono v ((le_max_left _ _).trans (le_max_right _ _)),
      w.mono q.h q.d ((le_max_right _ _).trans (le_max_right _ _))⟩
  rintro ⟨C,j,g⟩
  have b := zero_le_one.trans j
  exact ⟨4*reverseCost j b,reverseDelta j b,mul_pos (by norm_num) (reverseCost_pos j b),
    le_max_left _ _,fun q i => q.K.wbe_to_LY q.h q.d q.m j (g q i).1 b (g q i).2 q.pos⟩

theorem elliptic : LY S ↔ WithDoubling S Elliptic := by
  rw [smoothing]
  constructor
  · rintro ⟨C,j,g⟩
    have b := zero_le_one.trans j
    let A := max C (max (wbePIConstant C C) (2*√(reverseCost j b)))
    have l : C ≤ A := le_max_left _ _
    have f : wbePIConstant C C ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have e : 2*√(reverseCost j b) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨A,j.trans l,?_⟩
    intro q i
    obtain ⟨v,w⟩ := g q i
    refine ⟨VolumeBound.mono v l,?_,?_⟩
    · intro o r h₀ k u hu
      exact (q.K.wbe_poincare q.h q.d q.m j v b w q.pos h₀ k hu).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right f
          (sq_nonneg _))) zero_le)
    exact (q.K.wbe_cheng_yau q.h q.d q.m j v b w q.pos).mono q.h q.d e
  rintro ⟨C,j,g⟩
  have b := zero_le_one.trans j
  refine ⟨max C (ellipticCost j b),j.trans (le_max_left _ _),?_⟩
  intro q i
  obtain ⟨v,P,Y⟩ := g q i
  exact ⟨VolumeBound.mono v (le_max_left _ _),
    (q.K.elliptic_to_wbe q.h q.d q.m j v b P
      (Y.bound q.h q.d) q.pos).mono q.h q.d (le_max_right _ _)⟩

theorem gaussian : LY S ↔ WithDoubling S Gaussian := by
  constructor
  · intro l
    obtain ⟨C,j,w⟩ := smoothing.mp l
    obtain ⟨A,δ,a,d,L⟩ := l
    let B := CBmain A δ (thetaA A)
    have hb : 0 < B := zero_lt_one.trans_le (one_le_CBmain ..)
    exact ⟨max C (B*exp (B*A)),j.trans (le_max_left _ _),fun q i =>
      ⟨VolumeBound.mono (w q i).1 (le_max_left _ _),
        HasGGB.mono q.h q.d (q.gaussian_of_LY a d (L q i)) (mul_pos hb (exp_pos _))
          (le_max_right _ _)⟩⟩
  rintro ⟨C,j,g⟩
  apply smoothing.mpr
  exact ⟨max C (C*(annulusCost C C).toReal),j.trans (le_max_left _ _),fun q i =>
    ⟨VolumeBound.mono (g q i).1 (le_max_left _ _),
      HasWBE.mono q.h q.d (q.gaussian_smoothing j (g q i).1 (g q i).2) (le_max_right _ _)⟩⟩

theorem first_of_LY (l : LY S) : WithDoubling S First := by
  obtain ⟨C,j,w⟩ := smoothing.mp l
  obtain ⟨A,δ,a,d,L⟩ := l
  let B := CBmain A δ (thetaA A)
  exact ⟨max C (B*exp (B*A)),j.trans (le_max_left _ _),fun q i =>
    ⟨VolumeBound.mono (w q i).1 (le_max_left _ _),
      (q.K.LY_to_qbe q.h q.d q.m a (zero_lt_one.trans_le d) q.pos (L q i)).mono
        q.h q.d (le_max_right _ _)⟩⟩

theorem square_of_first (l : WithDoubling S First) : WithDoubling S Square := by
  obtain ⟨C,j,g⟩ := l
  exact ⟨C,j,fun q i => ⟨(g q i).1,
    q.K.qbe_to_quadratic q.h q.d q.m (zero_le_one.trans j) (g q i).2⟩⟩

theorem LY_of_square (l : WithDoubling S Square) : LY S := by
  obtain ⟨C,j,g⟩ := l
  apply smoothing.mpr
  exact ⟨max C (C/√2),j.trans (le_max_left _ _),fun q i =>
    ⟨VolumeBound.mono (g q i).1 (le_max_left _ _),
      (q.K.quadratic_to_wbe q.h q.d q.m (zero_lt_one.trans_le j) (g q i).2).mono q.h q.d
        (le_max_right _ _)⟩⟩

/-- The essential-bound version permits all bounded L² inputs. -/
def Essential (C : ℝ) : Prop :=
  ∀ t > 0, t ≤ q.R^2 → ∀ (u : Lp ℝ 2 q.μ) (M : ℝ), 0 ≤ M →
    (∀ᵐ x ∂q.μ, |u x| ≤ M) →
    ∀ᵐ x ∂q.μ, √(q.h.formGamma q.d (q.h.heatLift u t) x) ≤ C/√t*M

theorem essential : WithDoubling S Smooth ↔ WithDoubling S Essential := by
  constructor
  · rintro ⟨B,hB,g⟩
    refine ⟨B,hB,fun q i => ⟨(g q i).1,?_⟩⟩
    let : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
    intro t ht j u M a b
    rcases isEmpty_or_nonempty q.X with e|e
    · exact ae_of_all _ isEmptyElim
    exact q.K.wbe_L2 q.d (g q i).2 ht j b a
  rintro ⟨B,hB,w⟩
  refine ⟨B,hB,fun q i => ⟨(w q i).1,?_⟩⟩
  intro t ht j g b M l k
  rcases isEmpty_or_nonempty q.X with e|ne
  · exact ae_of_all _ isEmptyElim
  have a := Kernel.mem_compact (μ := q.μ) b ⟨M,l⟩ k
  have z : ∀ᵐ y ∂q.μ, |a.toLp g y| ≤ M := a.coeFn_toLp.mono fun y hy => hy.symm ▸ l y
  filter_upwards [(w q i).2 t ht j _ M ((abs_nonneg _).trans (l (Classical.choice ne))) z,
    q.h.localGamma_global q.d (q.K.lift_version a.coeFn_toLp ht)] with y hy he
  rwa [← he] at hy

/-- Weak parabolic Harnack and essential Poisson bounds with scale loss α. -/
def AtHub (α H E : ℝ) : Prop :=
  q.D.WeakPHI (α*q.R) H ∧
  ∀ (z : q.X) (r : ℝ), 0 < r → r ≤ α*q.R → ∀ (f g : q.X → ℝ) (M N : ℝ),
    q.D.WeakPoisson (ball z (2*r)) f g → 0 ≤ M → 0 ≤ N →
    (∀ᵐ y ∂q.μ, y ∈ ball z (2*r) → |f y| ≤ M) →
    (∀ᵐ y ∂q.μ, y ∈ ball z (2*r) → |g y| ≤ N) →
    ∀ᵐ y ∂q.μ.restrict (ball z r), √(q.h.localGamma q.d f y) ≤ E * (M/r+r*N)

/-- A common scale loss and common Harnack and Poisson constants across the family. -/
def Hub (S : Set ScaleTest.{u, v}) : Prop :=
  ∃ α H E : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ H ∧ 1 ≤ E ∧ ∀ q ∈ S, q.AtHub α H E

/-- The local Harnack and gradient criterion for the form-domain solution class. -/
def AtHG (b H G η : ℝ) : Prop :=
  letI : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
  (q.h.solutionClass q.d).CondHG q.R b H G η

/-- The local Harnack and gradient criterion with common parameters across the family. -/
def HG (S : Set ScaleTest.{u, v}) : Prop :=
  ∃ b H G η : ℝ, 1 ≤ b ∧ 1 ≤ H ∧ 0 < G ∧ 0 < η ∧ η < 1 ∧ ∀ q ∈ S, q.AtHG b H G η

/-- The cylindrical Li–Yau estimate for local solutions at the reference scale. -/
def AtLocal (A δ : ℝ) : Prop :=
  letI : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
  (q.h.solutionClass q.d).LocLY q.R A δ

/-- The local Li–Yau estimate with common parameters across the family. -/
def LocalLY (S : Set ScaleTest.{u, v}) : Prop :=
  ∃ A δ, 0 < A ∧ 1 ≤ δ ∧ ∀ q ∈ S, q.AtLocal A δ

theorem hub : LY S ↔ Hub S := by
  constructor
  · intro l
    obtain ⟨B,j,w⟩ := smoothing.mp l
    have b := zero_le_one.trans j
    refine ⟨1,max 1 (phiCost j b),max 1 (4*interiorCost B B),one_pos,le_rfl,
      le_max_left _ _,le_max_left _ _,?_⟩
    intro q i
    unfold AtHub
    rw [one_mul]
    obtain ⟨v,u⟩ := w q i
    refine ⟨q.K.wbe_weak_phi q.h q.d q.m j v b u q.pos,?_⟩
    intro z r a k f g M N e x y l n
    exact (q.K.wbe_poisson_ae q.h q.d q.m j v b u q.pos z a k e x y l n).mono
      fun _ h => h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rintro ⟨α,H,E,a,j,c,e,w⟩
  let G := 8*E*H*(1+theta0 3 H)
  let δ := max 1 (9*G^2)
  let A := δ*(4*theta0 3 H+16*3^2)
  have t := theta0_nonneg (b:=3) c
  have f : 0 < A := by unfold A δ; positivity
  refine ⟨4*A/α^2,δ,by positivity,le_max_left _ _,?_⟩
  intro q i
  let : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
  let U := q.h.solutionClass q.d
  have r : U.PE (α*q.R) E := by
    intro z r u k f g M N p l n
    have hz := mem_ball_self (x := z) (by positivity : 0 < 2*r)
    exact (w q i).2 z r u k f g M N p ((abs_nonneg _).trans (l z hz))
      ((abs_nonneg _).trans (n z hz)) (ae_of_all _ l) (ae_of_all _ n)
  have p := U.HG_of_PHI_PE (q.h.phi_of_weak_phi q.d (w q i).1) r c (zero_le_one.trans e)
  have g : 0 < G := by unfold G; positivity
  have u : U.LocLY (α*q.R) A δ := U.HG_locLY p (by norm_num) c g.le (by norm_num)
  have L := q.K.local_to_LY q.h q.d (mul_pos a q.pos) f u
  intro s hs x
  filter_upwards [L s hs x] with y hy
  rw [mul_pow,← div_div] at hy
  exact hy.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (le_div_self (by positivity) (by positivity) (pow_le_one₀ a.le j)) hs.le))

theorem HG_of_LY (l : LY S) : HG S := by
  obtain ⟨C,j,w⟩ := smoothing.mp l
  have b := zero_le_one.trans j
  let H := max 1 (phiCost j b)
  have p : 1 ≤ H := le_max_left _ _
  have t := theta0_nonneg (b:=3) p
  refine ⟨3,H,8*(4*interiorCost C C)*H*(1+theta0 3 H),1/8,by norm_num,p,
    by unfold interiorCost; positivity,by norm_num,by norm_num,?_⟩
  intro q i
  let : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
  exact q.K.wbe_HG q.h q.d q.m j (w q i).1 b (w q i).2 q.pos

theorem local_of_HG (l : HG S) : LocalLY S := by
  obtain ⟨b,H,G,η,hb,hH,hG,hη,_,L⟩ := l
  have t := theta0_nonneg (b:=b) hH
  refine ⟨max 1 (9*G^2)*(4*theta0 b H+16*b^2),max 1 (9*G^2),by positivity,le_max_left _ _,?_⟩
  intro q i
  let : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
  exact (q.h.solutionClass q.d).HG_locLY (L q i) hb hH hG.le hη

theorem LY_of_local (l : LocalLY S) : LY S := by
  obtain ⟨A,δ,hA,hδ,g⟩ := l
  refine ⟨4*A,δ,by positivity,hδ,?_⟩
  intro q i
  let : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
  exact q.K.local_to_LY q.h q.d q.pos hA (g q i)

/-- The weak conclusion on the open interior, with one continuous version. -/
def AtWeak (A δ : ℝ) : Prop :=
  ∀ (s : ℝ) (o : q.X) (r : ℝ), 0 < r → r ≤ q.R → ∀ u, q.D.Cylinder s o r u →
  ∃ (v : ℝ → q.X → ℝ) (w g : ℝ × q.X → ℝ),
    q.D.Weak (Ioo (s-r^2) s) (ball o r) v ∧
    (∀ᵐ z ∂((volume : Measure ℝ).prod q.μ).restrict (ocyl s o r), u z.1 z.2 = v z.1 z.2) ∧
    ContinuousOn (fun z : ℝ × q.X => v z.1 z.2) (ocyl s o r) ∧
    (∀ z ∈ ocyl s o r, 0 < v z.1 z.2) ∧
    ContinuousOn w (ocyl s o r) ∧
    (∀ z ∈ ocyl s o r, HasDerivAt (fun t => v t z.2) (w z) z.1) ∧
    Measurable g ∧ LogVersion (q.h.intrinsicEnergy q.d q.m) (Ioo (s-r^2) s) (ball o r) v g ∧
    (∀ J ⊆ ocyl s o r, IsCompact J → IntegrableOn g J ((volume : Measure ℝ).prod q.μ)) ∧
    ∀ᵐ z ∂((volume : Measure ℝ).prod q.μ).restrict (ocyl s o (r/4)),
      g z - δ * (w z / v z.1 z.2) ≤ A/r^2

/-- Kernel estimate of prop:hub-LY with the very same C and δ as in the cylinder. -/
def AtKernel (C δ : ℝ) : Prop :=
  ∀ t > 0, ∀ x, ∀ᵐ y ∂q.μ,
    q.h.localGamma q.d (fun z => log (q.p t x z)) y -
      δ * (deriv (fun s => q.p s x y) t / q.p t x y) ≤ C * (4/t + 1/q.R^2)

theorem kernel_of_local {A δ : ℝ} (a : 0 < A) (L : q.AtLocal A δ) : q.AtKernel A δ := by
  let : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
  intro t ht x
  have g := (q.h.solutionClass q.d).locLY_kernel q.pos a.le L
    (p:=q.p) (p':=fun s x y => iteratedDeriv 1 (fun t => q.p t x y) s) (x:=x)
    (fun U i => ⟨Ioi 0,univ,isOpen_Ioi,isOpen_univ,fun z hz => ⟨i z hz,mem_univ _⟩,
      q.K.classical_section x⟩) (fun s hs y => q.K.pos s hs x y) ht
  filter_upwards [g] with y hy
  rw [← iteratedDeriv_one]
  exact hy

theorem joint (l : LY S) :
    ∃ C δ, 0 < C ∧ 1 ≤ δ ∧ ∀ q ∈ S, q.AtLocal C δ ∧ q.AtWeak C δ ∧ q.AtKernel C δ := by
  obtain ⟨B,j,w⟩ := smoothing.mp l
  have b := zero_le_one.trans j
  refine ⟨reverseCost j b,reverseDelta j b,reverseCost_pos j b,le_max_left _ _,?_⟩
  intro q i
  let : ProperSpace q.X := q.h.intrinsic_proper q.d q.m
  obtain ⟨v,u⟩ := w q i
  have g := q.K.wbe_locLY q.h q.d q.m j v b u q.pos
  exact ⟨g,fun _ _ _ a k _ h => q.K.wbe_weak_local_LY q.h q.d q.m j v b u q.pos a k h,
    q.kernel_of_local (reverseCost_pos j b) g⟩

end ScaleTest

namespace Main
open ScaleTest

/-- thm:elliptic-LY and thm:local-characterizations, uniform even across
unrelated spaces. Members of S carry no common analytic assumptions beyond
the standing ones unless a condition on the indicated side supplies them. -/
theorem CD_family (S : Set ScaleTest.{u, v}) :
    (LY S ↔ WithDoubling S Elliptic) ∧
    (LY S ↔ WithDoubling S Smooth) ∧
    (LY S ↔ WithDoubling S Essential) ∧
    (LY S ↔ WithDoubling S Gaussian) ∧
    (LY S ↔ WithDoubling S First) ∧
    (LY S ↔ WithDoubling S Square) ∧
    (LY S ↔ Hub S) ∧ (LY S ↔ HG S) ∧ (LY S ↔ LocalLY S) :=
  ⟨elliptic,smoothing,smoothing.trans essential,gaussian,
    ⟨first_of_LY,fun l => LY_of_square (square_of_first l)⟩,
    ⟨fun l => square_of_first (first_of_LY l),LY_of_square⟩,hub,
    ⟨HG_of_LY,fun l => LY_of_local (local_of_HG l)⟩,
    ⟨fun l => local_of_HG (HG_of_LY l),LY_of_local⟩⟩

/-- From fixed Harnack and essential Poisson costs, choose C and δ before
the metric space, measure, Dirichlet form, kernel and radius. -/
theorem hub_costs {H E : ℝ} (c : 1 ≤ H) (e : 1 ≤ E) :
    ∃ C δ, 0 < C ∧ 1 ≤ δ ∧ ∀ q : ScaleTest.{u,v}, q.AtHub 1 H E →
      q.AtLocal C δ ∧ q.AtWeak C δ ∧ q.AtKernel C δ :=
  joint (S:={q | q.AtHub 1 H E}) (hub.mpr ⟨1,H,E,one_pos,le_rfl,c,e,fun _ i => i⟩)

end Main
end
end LiYau
