/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Opposite
public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
public import Mathlib.Topology.Algebra.Algebra.Rat
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.Transfer.MarkedPairs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.Uniformisation.ModelAlongArc

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Ball model for signature (1,n-1): periods, polarisation, linearised action at fixed
points. -/

@[expose] public section

namespace GRH

noncomputable section

open Topology Matrix Polynomial ComplexOrder Complex LinearMap Real Fintype Finset


variable (E) {n} [Field E] [Ψ : CMBase E] [Fintype.{0} n] {D : PEL E} (e : (n → ℂ)
    ≃L[ℂ] ℂ × BallBase n) (H : Matrix n n ℂ)
attribute [local simp] map_smul' mulVec_sub ModuliPoint.act polarisationForm mul_sum
  vecMulVec_mulVec roots_eq_map_numberedRoots smul_smul
  PeriodMap.intAction PEL.xi_im_pos_and_re_eq_zero Prod.ext_iff toBilin'_apply' mulVec_transpose
attribute [local simp ←] dotProduct_mulVec mulVec_mulVec
attribute [-simp] Prod.forall map_smul map_smul_of_tower map_sum Pi.star_apply Prod.smul_mk

/-- The map, ℂ-linear in q = (q₁,q') and ℝ-linear in w, with value ((e⁻¹q)ᵀHw₀, q₁y₂ − y₁q',
(q₁w_v)_{v≠v₀}), where w₀ = w_{v₀} and (y₁,y₂) = e(wBar₀). -/
@[simp] def ballPeriod : ℂ × BallBase n →ₗ[ℂ] RealVectors E n →ₗ[ℝ] BallFibre E
  n := by apply mk₂' ℂ ℝ fun q w ↦
  ((e.symm q ⬝ᵥ H *ᵥ (w · v₀)) • (1, 0) + q.1 • e (star (w · v₀)) - (e (star (w · v₀))).1 • q,
  fun v ↦ q.1 • (w · v)) <;> intros <;> ext <;>
  simp [-smul_eq_mul, ← Pi.add_def, ← Pi.smul_def, ← Complex.coe_smul] <;> ring

/-- The set of b in ℂ^(n−1) such that x = e⁻¹(1, b) in ℂⁿ is positive for H, that is, Re ∑ x_i
H_ij conj(x_j) > 0. -/
abbrev positiveBall := {b | 0 < (e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b))).re}

/-- The matrix of w ↦ 2(uᴴHw)/(uᴴHu)·u − w; if uᴴHu ≠ 0 it fixes u and is −1 on the w with uᴴHw
= 0. -/
abbrev formReflection u := vecMulVec u ((2 / star u ⬝ᵥ H *ᵥ u) • star u ᵥ* H) - 1

variable {E H}

lemma exists_eq_formReflection (hH : H.IsHermitian) {J} (p : (H * J).PosDef) : IsReflection J →
  ∃ u, 0 < star u ⬝ᵥ H *ᵥ u ∧ J = formReflection H u | ⟨u, _, _⟩ => ⟨u, by
              obtain _ := p.dotProduct_mulVec_pos (by aesop : u ≠ 0), star_form p.1
              simp_all [star_form hH, ext_iff_mulVec]
              grind⟩

private def ballFormAt (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (β : Matrix D.Index D.Index E)
    (v : NumberField.InfinitePlace E) :
    RealVectors E D.Index →ₗ[ℝ] BallFibre E D.Index →ₗ[ℂ] ℂ := by
  apply mk₂' ℝ ℂ fun w p ↦ 2 * π * (Φ v D.ξ).im *
    if h : v = v₀ then
      (e (star (w · v))).1 * p.1.1 -
        e.symm (p.1 - p.1.1 • (1, 0)) ⬝ᵥ H *ᵥ (w · v)
    else star (w · v) ⬝ᵥ β.map (Φ v) *ᵥ p.2 ⟨v, h⟩
  all_goals
    intros
    split <;> simp [-smul_eq_mul, ← Pi.add_def, mulVec_add, ← Complex.coe_smul,
      ← Pi.smul_def, mulVec_smul] <;> ring

private def ballForm (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (β : Matrix D.Index D.Index E) :
    RealVectors E D.Index →L[ℝ] BallFibre E D.Index →L[ℂ] ℂ :=
  (restrictScalars ℝ toContinuousLinearMap.toLinearMap ∘ₗ ∑ v, ballFormAt (D := D) e H β v)
    |>.toContinuousLinearMap

private lemma ballForm_apply (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (β : Matrix D.Index D.Index E)
    (y : RealVectors E D.Index) (p : BallFibre E D.Index) :
    ballForm (D := D) e H β y p = ∑ v, ballFormAt (D := D) e H β v y p := by
  simp [ballForm]

private lemma ballFormAt_period (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (β : Matrix D.Index D.Index E)
    (b : BallBase D.Index) (v : NumberField.InfinitePlace E) (y z : RealVectors E D.Index) :
    ballFormAt (D := D) e H β v y (ballPeriod E e H (1, b) z) =
      2 * π * (Φ v D.ξ).im * if v = v₀ then
        (e (star (y · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (z · v)) +
          (e (star (z · v))).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ (y · v)) -
          star (z · v) ⬝ᵥ H *ᵥ (y · v)
      else star (y · v) ⬝ᵥ β.map (Φ v) *ᵥ (z · v) := by
  by_cases h : v = v₀
  · simp [ballFormAt, h, -smul_eq_mul, -mul_eq_mul_left_iff]
    ring
  · simp [ballFormAt, h, -smul_eq_mul, -mul_eq_mul_left_iff]

private lemma ballForm_period_sub (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    {H : Matrix D.Index D.Index ℂ} {β : Matrix D.Index D.Index E}
    {g ℓ} (hβ : IsSignedFrameFor g ℓ β) (hH : β.map (Φ v₀) = H)
    (b : BallBase D.Index) (y z : RealVectors E D.Index) :
    ballForm (D := D) e H β y (ballPeriod E e H (1, b) z) -
      ballForm (D := D) e H β z (ballPeriod E e H (1, b) y) =
      2 * π * Complex.I * polarisationForm D β y z := by
  have term (v : NumberField.InfinitePlace E) :
      ballFormAt (D := D) e H β v y (ballPeriod E e H (1, b) z) -
        ballFormAt (D := D) e H β v z (ballPeriod E e H (1, b) y) =
      2 * π * Complex.I * (2 * (Φ v D.ξ * star (z · v) ⬝ᵥ β.map (Φ v) *ᵥ (y · v)).re : ℝ) := by
    set a : ℂ := star (z · v) ⬝ᵥ β.map (Φ v) *ᵥ (y · v) with ha
    have diff :
        ballFormAt (D := D) e H β v y (ballPeriod E e H (1, b) z) -
          ballFormAt (D := D) e H β v z (ballPeriod E e H (1, b) y) =
        2 * π * (Φ v D.ξ).im * (star a - a) := by
      rw [ballFormAt_period, ballFormAt_period, ha, star_form hβ.1.isHermitian_map]
      split_ifs with h
      · rw [h, hH]
        ring
      · ring
    rw [diff]
    simp [Complex.ext_iff]
    ring
  simp only [ballForm_apply, ← sum_sub_distrib, term]
  simp [polarisationForm, mul_sum]

private lemma ballForm_period_adjoint (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index)
    (H : Matrix D.Index D.Index ℂ) (β : Matrix D.Index D.Index E)
    (b : BallBase D.Index) (c : E) (y z : RealVectors E D.Index) :
    ballForm (D := D) e H β (cmEmbedding c • y) (ballPeriod E e H (1, b) z) =
      ballForm (D := D) e H β y (ballPeriod E e H (1, b) (cmEmbedding (star c) • z)) := by
  simp only [ballForm_apply]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [ballFormAt_period, ballFormAt_period]
  by_cases h : v = v₀ <;> simp [h, -smul_eq_mul, ← Pi.smul_def]

/-- Assume `IsSignedFrameFor` g ℓ β, H = Φ_{v₀}(β) negative definite on {e(yBar)₁ = 0}, and
`positiveBall` connected. Then an analytic family over this ball has frame g and, at b,
reflection in conj(e⁻¹(1,b)) and period map `ballPeriod` at (1,b). -/
lemma exists_analyticFamily_positiveBall e {H} (hS : IsConnected (positiveBall e H)) (hn : ∀ y ≠ 0,
  (e (star y)).1 = 0 → star y ⬝ᵥ H
  *ᵥ y < 0) {ℓ g β} (hβ : IsSignedFrameFor g ℓ β) (hH : β.map (Φ v₀) = H) : ∃ f : AnalyticFamily D,
  f.U.carrier = positiveBall e H ∧ f.frame = g ∧ ∀ b ∈ f.U, f.reflection b =
  formReflection H (star (e.symm (1, b))) ∧ ⇑(f.torus b).Q = ⇑(ballPeriod E e H (1, b)) := by
  let f := ballFormAt (D := D) e H β
  have U : IsOpen (positiveBall e H) := by apply isOpen_lt <;> fun_prop
  choose r hr _ using
    (hS.1.elim (by grind) : ∀ b, ∃ c ∈ positiveBall e H, b ∈ positiveBall e H → c = b)
  have z b := ne_zero_of_re_pos (hr b)
  let P b := ballPeriod E e H (1, r b)
  have l b w v (hv : (w · v) ≠ 0) : 0 < (f v w (P b w)).re := by
    by_cases v = v₀
    · simp only [f, P, ballFormAt, ne_eq, ↓reduceDIte, map_sub,
        ContinuousLinearEquiv.map_smulₛₗ, RingHom.id_apply, sub_dotProduct, smul_dotProduct,
        smul_eq_mul, ballPeriod, mk₂'_apply, one_smul, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
        mul_one, add_sub_cancel_right, map_add, ContinuousLinearEquiv.symm_apply_apply,
        add_dotProduct, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
        mul_im, zero_mul, add_zero, sub_re, add_re, sub_im, add_im,
        PEL.xi_im_pos_and_re_eq_zero, mul_pos_iff_of_pos_right, Nat.ofNat_pos,
        mul_pos_iff_of_pos_left,
        pi_pos, sub_pos, *]
      set s := (e _).1
      linarith [by simpa [normSq, ← star_form (hH ▸ hβ.1.isHermitian_map) (star _)] using (by_cases
        (fun _ ↦ by simp_all) (hn ((w · v₀) - star (s • e.symm (1, r b))) · (by simp [s])
        |>.1.trans_le (mul_nonneg s.normSq_nonneg (hr b).le)))]
    · simpa [*, f, ballFormAt, P, pi_pos] using (hβ.2 v).re_dotProduct_pos hv
  have pos b w hw := sum_pos (Pi.lt_def.2 ⟨(by_cases (by simp [f, ballFormAt, ·]) <|
    le_of_lt ∘ l b w ·), (Function.ne_iff.1 (mt transpose_eq_zero.1 hw)).imp (l b w)⟩)
  let Q b := ((P b).linearEquivOfInjective (.of_ker _ fun w ↦ (by simpa [·] using! pos b w))
    (by zify; simp [Fin.pos']; ring)).toContinuousLinearEquiv
  have hP b : IsPeriodMap (formReflection H (star (e.symm (1, r b)))) (Q b) := by
    simp_all [Q, P, IsPeriodMap, funext_iff, -smul_eq_mul, ← Pi.sub_def, ← Pi.smul_def]
    grind [smul_eq_mul]
  have d {w} b hb := (((ballPeriod E e H).flip w).toContinuousLinearMap.hasFDerivAt.comp _
    (hasFDerivAt_prodMk_right 1 b)).congr_of_eventuallyEq (f₁ := (Q · w))
    (.mono (U.mem_nhds hb) (by simp_all [P, Q]))
  let A := ballForm (D := D) e H β
  have hpos (b : BallBase D.Index) (u : BallFibre E D.Index) (hu : u ≠ 0) :
      0 < (A ((Q b).symm u) u).re := by
    have nonzero : (Q b).symm u ≠ 0 := fun h ↦ hu ((Q b).symm_apply_eq.1 h ▸ map_zero _)
    have value : P b ((Q b).symm u) = u := (Q b).apply_symm_apply u
    have positive := pos b ((Q b).symm u) nonzero
    simpa only [A, ballForm_apply, f, value, Complex.re_sum] using positive
  have Q_apply (b : BallBase D.Index) (w : RealVectors E D.Index) :
      Q b w = ballPeriod E e H (1, r b) w := rfl
  have alternates b y z : A y (Q b z) - A z (Q b y) = 2 * π * Complex.I *
      polarisationForm D β y z := ballForm_period_sub e hβ hH (r b) y z
  let fib (b : BallBase D.Index) :
      ThetaTorus D g (formReflection H (star (e.symm (1, r b)))) (BallFibre E D.Index) :=
    { toPeriodMap :=
        { β := β
          Q := Q b
          B := A ∘L (Q b).symm
          isFrameFor := hβ.1
          isPeriodMap := hP b
          re_symm := by simp [reindex_equiv (Q b), ← sub_eq_zero, ← sub_re, alternates]
          riemannForm_eq := by simp [riemannForm_def, alternates, field]
          isPosRiemann := isPosRiemann_of_re_pos (hpos b) }
      reflection := ⟨_, _, by simp [z], rfl⟩
      adjoint c := by
        simp only [reindex_equiv (Q b), ContinuousLinearMap.comp_apply, PeriodMap.intAction,
          RingHom.coe_comp, Function.comp_apply, IsPeriodMap.complexMul_apply_apply,
          ContinuousLinearEquiv.symm_apply_apply, A]
        intro y z'
        change A ((Q b).symm (Q b (cmEmbedding (c : E) • y))) (Q b z') =
          A ((Q b).symm (Q b y)) (Q b (cmEmbedding (star (c : E)) • z'))
        rw [(Q b).symm_apply_apply, (Q b).symm_apply_apply]
        exact ballForm_period_adjoint (D := D) e H β (r b) (c : E) y z'
      exists_std_equiv := ⟨.refl .., by
        simp [LinearMap.ext_iff, reindex_equiv (Q b)]
        simp [Q, P, -smul_eq_mul, ← Pi.smul_def]
        simp [funext_iff, field]⟩ }
  refine ⟨⟨⟨_, U⟩, hS, g, _, fib, ?_, ?_, ?_, hpos⟩, rfl, rfl, ?_⟩
  · intro b hb w
    exact analyticAt_of_eventually_differentiable (.mono (U.mem_nhds hb) (⟨_, d · ·⟩))
  · intro b hb v
    dsimp only
    intro p
    simpa [fib, z, ← hP .., (d _ hb).fderiv, two_smul, self_eq_neg, -smul_eq_mul,
      ← Pi.smul_def] using congr($(p (Q b fun i _ ↦ star (e.symm (1, r b)) i)).1.2)
  · intro b b'
    simp [fib]
  · simp +contextual [*, fib, Q, P, funext_iff]

/-- If H is hermitian and a = ūᵀHu > 0, there are linear coordinates e : ℂⁿ ≅ ℂ × ℂ^(n−1) with
a·e(y)₁ = yᵀHu and e(ū) = (1, 0), and the b for which x = e⁻¹(1, b) has Re xᵀHxBar > 0 form a
set star-convex at 0. -/
lemma exists_ball_chart (hH : H.IsHermitian) {u a} (ha : star u ⬝ᵥ H *ᵥ u = a) (hu : 0 < a) : ∃ e,
  StarConvex ℝ 0 (positiveBall e H) ∧ (∀ y, a * (e y).1 = y ⬝ᵥ H *ᵥ u) ∧ e.symm (1, 0) =
  star u := by
  obtain ⟨e, he, he₀⟩ : ∃ e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n,
      (∀ y : n → ℂ, a * (e y).1 = y ⬝ᵥ H *ᵥ u) ∧ e.symm (1, 0) = star u := by
    let φ : (n → ℂ) →L[ℂ] ℂ := (a⁻¹ • H.toBilin'.flip u).toContinuousLinearMap
    have hInv : Function.RightInverse (ContinuousLinearMap.toSpanSingleton ℂ (star u)) φ := by
      intro c
      simp [φ, ha, hu.ne']
    let j := ContinuousLinearEquiv.equivOfRightInverse φ (.toSpanSingleton ℂ (star u)) hInv
    have rank := congrArg (fun k : ℕ ↦ k - 1) j.finrank_eq.symm
    have rankKernel : Module.finrank ℂ φ.ker = Module.finrank ℂ (BallBase n) := by
      simpa -dsimp using rank
    exact ⟨j.trans (.prodCongr (.refl ℂ ℂ) (.ofFinrankEq rankKernel)),
      by simp -dsimp [j, φ, hu.ne']⟩
  refine ⟨e, fun b hb s t hs ht hst ↦ ?_, he, he₀⟩
  set x : n → ℂ := e.symm (1, b) with hx
  have point : e.symm (1, (t : ℂ) • b) = star u + t • (x - star u) :=
    e.injective (by simp [hx, ← he₀, ← Complex.coe_smul])
  have xu : x ⬝ᵥ H *ᵥ u = a := by simp [hx, ← he]
  have ux : star u ⬝ᵥ H *ᵥ star x = star a := by
    rw [← star_form hH (star x), star_star, xu]
  have convex : 0 < a.re + t ^ 2 * ((x ⬝ᵥ H *ᵥ star x).re - a.re) :=
    (convex_Ioi 0).add_smul_sub_mem hu.1 hb ⟨sq_nonneg t, by bound⟩
  simp [point, ha, xu, ux, ← Complex.coe_smul, mulVec_add, mulVec_smul, mulVec_sub]
  linarith

/-- An endomorphism Y of K × K^m that preserves both factors and acts by ν on the first is ν ⊕
N, and the characteristic roots of N are those of Y with one copy of ν removed. -/
lemma exists_roots_eq_erase {K} [Field K] ν (Y : Module.End K _) (h₀ : Y (1, 0) = (ν, 0)) (h : ∀ w,
    (Y (0, w)).1 = 0) : ∃ N : Matrix n n K, (∀ x, Y x = (ν * x.1, N *ᵥ x.2)) ∧ N.charpoly.roots =
    Y.charpoly.roots.erase ν := .imp (fun N (e : Y = .prodMap (0 - -ν • 1) N.toLin') ↦ e ▸ by
  simp [↓charpoly_prodMap, roots_mul, X_add_C_ne_zero, N.charpoly_monic.ne_zero, ↓charpoly_sub_smul,
    -map_neg]) ⟨(snd .. ∘ₗ Y ∘ₗ inr ..).toMatrix', by ext <;> simp [*, Prod.mk_zero_zero]⟩

/-- For an analytic family f and p = (b, z), the point with the frame of f, the reflection ℓ(b),
and vectors Q_b⁻¹(z_i) + P_i, Q_b the period map. -/
@[simp] def AnalyticFamily.ballPoint {ν} (f : AnalyticFamily D) (P : Fin ν → _) (p : _ × _) :=
  ModuliPoint.mk _ _ ((f.torus p.1).Q.symm ∘ p.2 + P) ⟨_,
  (f.torus p.1).isSignedFrameFor⟩ (f.torus _).reflection

/-- The Hecke translate of an analytic family by γ: frame gγ, same domain, complex structures
and period maps, forms B scaled by the c > 0 with c·γᴴγ in ℤ̂^×. -/
def AnalyticFamily.heckeTranslate (f : AnalyticFamily D) (γ : GUPlus E D.Index) :
  AnalyticFamily D := by
  choose c h k using γ.property.1
  exact ⟨_, f.isConnected, f.frame * γ, _, fun b ↦ let x := f.torus b
    ⟨⟨_, _, c • x.B, x.isFrameFor.mul_iff.2 k,
      x.isPeriodMap, by simp [x.re_symm], by simp [map_rat_smul, x.riemannForm_eq, Rat.smul_def,
      mul_left_comm], isPosRiemann_of_re_pos (by simpa [h] using f.re_pos b)⟩,
      x.reflection, by simpa [h.ne'] using x.adjoint, x.exists_std_equiv⟩, f.analyticAt,
    f.eq_zero_of_linear, by simp [f.form_const 0], by simpa [h] using f.re_pos⟩

private def fibreEnd (μ : ℂ) (N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ)
    (z : GL D.Index E) (a : E) : Module.End ℂ (BallFibre E D.Index) :=
  ((mulLeft ℂ (Φ v₀ a * μ)).prodMap (star (Φ v₀ a) • N).toLin').prodMap
    (piMap fun v : {v // v ≠ v₀} ↦ (Φ v.val a • z.val.map (Φ v.val)).toLin')

/-- The linear map on the coordinates (b, (z_i)_i) of points near the base point of a ball family
that an isomorphism z with eigenvalue μ and block `N` induces: (μ̄)⁻¹N on b, and
`fibreEnd` at α i on z_i. -/
private def ballEnd {ν : ℕ} (μ : ℂ)
    (N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ) (z : GL D.Index E)
    (α : Fin ν → NumberField.RingOfIntegers E) :
    Module.End ℂ (BallBase D.Index × (Fin ν → BallFibre E D.Index)) :=
  (star μ⁻¹ • N).toLin'.prodMap (piMap fun i : Fin ν ↦ fibreEnd μ N z (α i))

/-- The map 1 − t·`ballEnd μ N z α` is block diagonal, so its determinant is the product of the
factors 1 − tλ over the eigenvalues λ of its blocks: (μ̄)⁻¹ times the roots of `N`; and for each i,
Φ_{v₀}(α i)μ, the conjugate of Φ_{v₀}(α i) times the roots of `N`, and Φ_v(α i) times the roots of
the characteristic polynomial of z at each place v ≠ v₀. -/
private lemma det_one_sub_smul_ballEnd {ν : ℕ} (μ : ℂ)
    (N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ) (z : GL D.Index E)
    (α : Fin ν → NumberField.RingOfIntegers E) (t : ℂ) :
    LinearMap.det (1 - t • ballEnd μ N z α) =
      (N.charpoly.roots.map fun r : ℂ ↦ 1 - t * star μ⁻¹ * r).prod *
        ∏ i : Fin ν, (1 - t * (Φ v₀ (α i : E) * μ)) *
          (N.charpoly.roots.map fun r : ℂ ↦ 1 - t * star (Φ v₀ (α i : E)) * r).prod *
          ∏ v : {v // v ≠ v₀},
            ((z.val.charpoly.map (Φ v)).roots.map
              fun r : ℂ ↦ 1 - t * Φ v.val (α i : E) * r).prod := by
  have h_block : 1 - t • ballEnd μ N z α =
      .prodMap (1 - t • (star μ⁻¹ • N).toLin') (piMap fun i : Fin ν ↦
        .prodMap (.prodMap (1 - t • mulLeft ℂ (Φ v₀ (α i : E) * μ))
            (1 - t • (star (Φ v₀ (α i : E)) • N).toLin'))
          (piMap fun v : {v // v ≠ v₀} ↦
            1 - t • (Φ v.val (α i : E) • z.val.map (Φ v.val)).toLin')) := rfl
  simp [h_block, det_prodMap, det_pi, piMap, ← det_toMatrix', map_smul,
    det_one_sub_smul_eq_prod_roots, charpoly_map, prod_mul_distrib, smul_smul]

/-- Let μ be the j-th root (`numberedRoots`) under Φ_{v₀} of the separable
characteristic polynomial P of z, let every root r of P under Φ_{v₀} have r·r̄ = μ·μ̄, and let the
roots of `N` be those of P under the conjugate of Φ_{v₀} with one copy of μ̄ removed. Then the
polynomial p = `localTerm` α P j satisfies p(t) = p(0)·det(1 − t·`ballEnd μ N z α`). -/
private lemma eval_localTerm_eq_mul_det {ν : ℕ} {z : GL D.Index E} {j : D.Index}
    {α : Fin ν → NumberField.RingOfIntegers E} {μ : ℂ}
    {N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ}
    (hz : z.val.charpoly.Separable) (hμ : μ = numberedRoots (Φ v₀) z.val.charpoly j) (hμ_ne : μ ≠ 0)
    (hnorm : ∀ r ∈ (z.val.charpoly.map (Φ v₀)).roots, r * star r = μ * star μ)
    (hN_roots : N.charpoly.roots = (z.val.charpoly.map (star (Φ v₀))).roots.erase (star μ))
    (t : ℂ) :
    (localTerm α z.val.charpoly j).eval t =
      (localTerm α z.val.charpoly j).eval 0 * LinearMap.det (1 - t • ballEnd μ N z α) := by
  -- As `μ * star μ = r * star r`, a factor `μ * t - r` of the Lagrange polynomial is its value
  -- at `t = 0` times a factor of `det (1 - t • (star μ)⁻¹ • N)`.
  have hfactor (r : ℂ) (hr : r ∈ (z.val.charpoly.map (Φ v₀)).roots) :
      μ * t - r = -r * (1 - (star μ)⁻¹ * star r * t) := by
    grind [hnorm r hr, star_ne_zero.2 hμ_ne]
  subst hμ
  -- Split the embeddings into the `Φ v` and their conjugates, `v₀` apart, and the roots at `v₀`
  -- into `μ` and the others; the factors of `lieRoots` without `X` do not depend on `t`.
  simp [det_one_sub_smul_ballEnd, hN_roots, hfactor, hz, localTerm, lieRoots, IsLieRoot,
    Lagrange.basis, Lagrange.basisDivisor, eval_prod, ↓prod_embeddings_eq_prod_pairs,
    prod_eq_mul_prod_subtype_ne _ v₀, @Subtype.prop _ (· ≠ _), ↓roots_map_conjugate, ← map_val,
    ← map_erase, ← Multiset.map_erase _ star_injective, ← erase_val, prod_ite, filter_eq',
    filter_ne', sub_ite, ← star_def, mul_comm t, mul_assoc, prod_mul_distrib,
    -mul_eq_mul_left_iff, -neg_mul, -RCLike.star_def, roots_eq_map_numberedRoots]
  ring

/-- Some analytic family, parametrising points A(q) with A(0) = o, meets every point with frame o.x.
If z : o·(g,α) ≅ o at level K(𝔑), z separable, o.reflection = `eigenReflection` True z μ, then z :
A(q)·(g,α) ≅ A(Kq) near 0, K linear, `localTerm`(t) = `localTerm`(0)·det(1 − tK). -/
lemma exists_ball_family {ν} (o : ModuliPoint E D.Index ν) : ∃ f : AnalyticFamily D, 0 ∈ f.U ∧
  f.ballPoint o.P 0 = o ∧ (∀ a : ModuliPoint E D.Index ν, a.x = o.x → ∃ p ∈ f.U.carrier ×ˢ .univ,
  f.ballPoint 0 p = a) ∧ ∀ {g α z μ}, z.val.charpoly.Separable → o.reflection =
  eigenReflection True z
  μ → (o.act g α).IsLevelIso (levelGU D.Index D.𝔑) z o → ∃ K : Module.End ℂ _, (∀ᶠ q in 𝓝 0,
  ((f.ballPoint o.P q).act g α).IsLevelIso (levelGU D.Index D.𝔑) z (f.ballPoint o.P (K q))) ∧ ∀ t,
  (localTerm α z.val.charpoly μ).eval t = (localTerm α z.val.charpoly μ).eval 0 *
      (1 - t • K).det := by
  have ⟨_, _, _, ⟨β, S⟩, r₀⟩ := o
  obtain ⟨T, hH⟩ := ite_eq_left rfl ▸ S.2 _, S.1.isHermitian_map
  obtain ⟨u₀, hu₀, rfl⟩ := exists_eq_formReflection hH T r₀
  have ⟨e, hS, he, he₀⟩ := exists_ball_chart hH rfl hu₀
  have hn y hy (h : (e (star y)).1 = 0) := by
    simpa [← he (star y), h] using T.dotProduct_mulVec_pos (x := y) hy
  obtain ⟨f, hU, rfl, hf⟩ := exists_analyticFamily_positiveBall e (hS.isPathConnected
    (by simpa [*] using hu₀.1)).isConnected hn S rfl
  have h0 := (hU ▸ hS).mem f.isConnected.1
  refine ⟨f, h0, by simp [hf _ h0, *], ?_, fun {k α z j} hz hμ R ↦ ?_⟩
  · rintro ⟨_, _, P, ⟨_, s⟩, h⟩ ⟨⟩
    cases by simpa using s.conj_eq_smul S (y := 1) ⟨one_pos, 1, by simp⟩
    obtain ⟨u, hu, rfl⟩ := exists_eq_formReflection hH (ite_eq_left rfl ▸ s.2 _ :) h
    have k := mt (hn u (by aesop)) hu.not_gt
    have ⟨b, hb⟩ : ∃ b, (1, b) = (e (star u)).1⁻¹ • e (star u) := by simp [k]
    have m : b ∈ f.U := hU.ge (by simpa [*, inv_mul_eq_div, div_div, mul_conj] using hu.1)
    exact ⟨(b, (f.torus b).Q ∘ P), by
      simp [(hf b m).1, m, hb, formReflection, ext_iff_mulVec, funext_iff]; simp [field, *]⟩
  · obtain ⟨⟨c, h₀⟩, _, a, u⟩ := div_mem k.property.1 R.mem_level.1,
      (isReflection_eigenReflection hz).2 _ r₀ R.reflection_eq
    obtain ⟨⟨⟩, hc, h₂⟩ := (u _).1 hμ,
      S.similitude_and_root_norm (by simpa [← mul_assoc] using h₀) R.reflection_eq
    set μ := numberedRoots (Ψ.Φ v₀) _ j
    have hr := h₂ v₀ μ (by aesop)
    obtain ⟨hμ, h₀⟩ := by simpa [hu₀.ne', smul_comm μ, -vecMulVec_smul] using congr($a *ᵥ u₀),
      mul_ne_zero_iff.1 (hr.trans_ne (by aesop))
    have hZ x w := by simpa [↓map_conjTranspose_mul_mul,
      dotProduct_mulVec _ _ᴴ, -dotProduct_mulVec] using congr(x ⬝ᵥ ($hc).map (Φ v₀) *ᵥ w)
    have ⟨N, hY, hN⟩ := exists_roots_eq_erase (star μ) (e.conj (z.val.map (Φ v₀))ᴴᵀ.toLin')
      (by simp [*, ← star_mulVec, ← e.symm_apply_eq.1 he₀]) fun w ↦ by
      simpa [hμ, ← he (_ ᵥ* _), ← he (e.symm _), hu₀.ne', h₀] using hZ (e.symm (0, w)) u₀
    erw [e.charpoly_conj, charpoly_mulVecLin, z.val.charpoly_map (star _)] at hN
    let G a := fibreEnd (D := D) μ N z a
    let K := ballEnd (D := D) μ N z α
    refine ⟨K, .mono (((f.U.is_open'.prod f.U.is_open').preimage (f := fun p ↦ ((K p).1, p.1))
      (by fun_prop)).mem_nhds (by simpa)) fun p ⟨h', h⟩ ↦
      have key a w : (f.torus (K p).1).Q (cmEmbedding a • z.val.map cmEmbedding *ᵥ w) =
        G a ((f.torus p.1).Q w) := by
        simp [hf _ h, hf _ h', -smul_eq_mul, ← Pi.smul_def]
        simpa [G, K, ballEnd, fibreEnd, star_mulVec,
          by simpa [reindex_equiv e, ← e.eq_symm_apply] using hY, funext_iff, *, ← hr, field]
          using Or.inl (hZ (star μ⁻¹ • e.symm (1, p.1)) _)
      ⟨R.mem_level,
        (f.torus _).isPeriodMap.ratConj_eq (f.torus _).isPeriodMap (G 1) (by simp [← key]),
      by
        simpa [G, K, ballEnd, (f.torus _).Q.eq_symm_apply.2 (key ..)] using R.sub_mem_lattice⟩,
      fun t ↦ ?_⟩
    have normRoots (r : ℂ) (hr' : r ∈ (z.val.charpoly.map (Φ v₀)).roots) :
        r * star r = μ * star μ := (h₂ v₀ r hr').trans hr.symm
    exact eval_localTerm_eq_mul_det (D := D) hz rfl h₀.1 normRoots hN t

end

end GRH
