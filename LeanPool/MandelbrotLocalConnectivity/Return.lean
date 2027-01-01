/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.Algebra.Polynomial
public import LeanPool.MandelbrotLocalConnectivity.Frontier
public import LeanPool.MandelbrotLocalConnectivity.PrimitiveSize

/-! # The normalized return and [Jas26a, Lemma 10.2]

`Bpoly p` is the polynomial `B(c) = A(c) z_p(c)`, `A(c) = 2^{p-1} z_1 ⋯ z_{p-1}`, of [Jas26a,
Section 8], the critical
value of the return `f_c^p` in the coordinate in which its second coefficient is `1`. Lemma 10.2,
`1/r = 2 |B'(a)|`, is
proved from Milnor's theorem that the multiplier maps the component conformally onto the disk.
`sizeBase` gives the
hypotheses `SizeBase` for the concrete polynomials `Bpoly` and domains `Omega`. -/

@[expose] public section

open Set Filter Topology Metric Polynomial

namespace MLC

/-- `z_n` as a polynomial in the parameter. -/
noncomputable def Zpoly : ℕ → ℂ[X]
  | 0 => 0
  | n + 1 => Zpoly n ^ 2 + X

lemma eval_Zpoly (n : ℕ) (c : ℂ) : (Zpoly n).eval c = (f c)^[n] 0 := by
  induction n with
  | zero => simp [Zpoly]
  | succ n ih => rw [Function.iterate_succ_apply']; simp [Zpoly, f, ih]

/-- `B(c) = 2^{p-1} z_1 ⋯ z_{p-1} z_p`. -/
noncomputable def Bpoly (p : ℕ) : ℂ[X] :=
  C (2 ^ (p - 1)) * (∏ j ∈ Finset.Ico 1 p, Zpoly j) * Zpoly p

/-- The multiplier `(f_c^p)'(w) = ∏ 2 f_c^j(w)`. -/
noncomputable def mult (p : ℕ) (c w : ℂ) : ℂ := ∏ j ∈ Finset.range p, 2 * (f c)^[j] w

lemma hasDerivAt_f' (c z : ℂ) : HasDerivAt (f c) (2 * z) z :=
  by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const c
  exact h

lemma hasDerivAt_iterate (p : ℕ) (c w : ℂ) : HasDerivAt ((f c)^[p]) (mult p c w) w := by
  induction p with
  | zero => simpa [mult] using hasDerivAt_id w
  | succ p ih =>
    rw [Function.iterate_succ', mult, Finset.prod_range_succ, ← mult, mul_comm]
    have h : HasDerivAt (f c) (2 * (f c)^[p] w) ((f c)^[p] w) := hasDerivAt_f' c _
    exact h.comp w ih

lemma contDiff_iterate (p : ℕ) : ContDiff ℂ ⊤ fun q : ℂ × ℂ => (f q.1)^[p] q.2 := by
  induction p with
  | zero => exact contDiff_snd
  | succ p ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.pow 2).add contDiff_fst

/--
Near a superattracting parameter there is a holomorphic periodic point, and its multiplier has
derivative
`2 B'(a)`. -/
lemma exists_periodic {p : ℕ} (hp : 1 ≤ p) {a : ℂ} (ha : (f a)^[p] 0 = 0) :
    ∃ ζ : ℂ → ℂ,
      ζ a = 0 ∧
        (∀ᶠ c in 𝓝 a, (f c)^[p] (ζ c) = ζ c) ∧
          HasDerivAt (fun c => mult p c (ζ c)) (2 * (Bpoly p).derivative.eval a) a :=
  by
  let G : ℂ × ℂ → ℂ := fun q => (f q.1)^[p] q.2 - q.2
  have hG : ContDiff ℂ ⊤ G := (contDiff_iterate p).sub contDiff_snd
  have hGd :=
    ((hG.of_le le_top : ContDiff ℂ 1 G).contDiffAt (x :=
          (a, (0 : ℂ)))).hasStrictFDerivAt_fderiv
      one_ne_zero
  have hp0 : p ≠ 0 := by omega
  have hm0 : mult p a 0 = 0 := by
    rw [mult]; exact
      Finset.prod_eq_zero (Finset.mem_range.2 hp)
        (by simp)
          -- partial derivatives
  have h2 : ∀ v : ℂ, fderiv ℂ G (a, 0) (0, v) = -v :=
    by
    intro v
    have h1 : HasDerivAt (fun w : ℂ => G (a, w)) (0 - 1) 0 :=
      by
      have := (hasDerivAt_iterate p a 0).sub (hasDerivAt_id' (0 : ℂ))
      rwa [hm0] at this
    have h3 : HasDerivAt (fun w : ℂ => ((a, w) : ℂ × ℂ)) (0, 1) 0 :=
      (hasDerivAt_const 0 a).prodMk (hasDerivAt_id' 0)
    have h4 := (hGd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h3).unique h1
    have : ((0 : ℂ), v) = v • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    rw [this, map_smul, h4]; simp
  have h1 : fderiv ℂ G (a, 0) (1, 0) = (Zpoly p).derivative.eval a :=
    by
    have h1 : HasDerivAt (fun c : ℂ => G (c, 0)) ((Zpoly p).derivative.eval a) a :=
      by
      have := (Zpoly p).hasDerivAt a
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_)
      simp [G, eval_Zpoly]
    have h3 : HasDerivAt (fun c : ℂ => ((c, 0) : ℂ × ℂ)) (1, 0) a :=
      (hasDerivAt_id' a).prodMk (hasDerivAt_const a 0)
    have h4 : HasDerivAt (fun c : ℂ => G (c, 0)) (fderiv ℂ G (a, 0) (1, 0)) a :=
      HasFDerivAt.comp_hasDerivAt (f := fun c : ℂ => ((c, 0) : ℂ × ℂ)) a hGd.hasFDerivAt h3
    exact h4.unique h1
  have hcomp :
    fderiv ℂ G (a, 0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ((ContinuousLinearEquiv.neg ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) :=
    by ext; simpa using h2 1
  have hinv : (fderiv ℂ G (a, 0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible :=
    ⟨_, hcomp.symm⟩
  let ζ := hGd.implicitFunctionOfProdDomain hinv
  have hζa : ζ a = 0 := eq_of_tendsto_nhds (hGd.tendsto_implicitFunctionOfProdDomain hinv)
  have hζe : ∀ᶠ c in 𝓝 a, G (c, ζ c) = G (a, 0) :=
    hGd.eventually_apply_implicitFunctionOfProdDomain hinv
  have hG0 : G (a, 0) = 0 := by simp [G, ha]
  have hζd : HasDerivAt ζ ((Zpoly p).derivative.eval a) a :=
    by
    have hd :=
      (hGd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.hasDerivAt
    set d :=
      (-(fderiv ℂ G (a, 0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).inverse ∘L
            (fderiv ℂ G (a, 0) ∘L ContinuousLinearMap.inl ℂ ℂ ℂ))
        1
          -- differentiate `G (c, ζ c) = 0`
    have h3 : HasDerivAt (fun c => ((c, ζ c) : ℂ × ℂ)) (1, d) a :=
      (hasDerivAt_id' a).prodMk hd
    have h4 : HasDerivAt (fun c => G (c, ζ c)) (fderiv ℂ G (a, 0) (1, d)) a :=
      by
      have h5 : HasFDerivAt G (fderiv ℂ G (a, 0)) (a, ζ a) := by
        rw [hζa]
        exact hGd.hasFDerivAt
      exact h5.comp_hasDerivAt a h3
    have h6 : HasDerivAt (fun c => G (c, ζ c)) 0 a :=
      (hasDerivAt_const a (G (a, 0))).congr_of_eventuallyEq hζe
    have h7 := h4.unique h6
    have : ((1 : ℂ), d) = (1, 0) + (0, d) := by simp
    rw [this, map_add, h1, h2] at h7
    have h8 : d = (Zpoly p).derivative.eval a := by linear_combination -h7
    rwa [h8] at hd
  refine ⟨ζ, hζa, ?_, ?_⟩
  · filter_upwards [hζe] with c hc
    rw [hG0] at hc; exact sub_eq_zero.1 hc
  · -- the first factor `2 ζ` vanishes at `a`, the others converge
    have hsplit :
      ∀ c, mult p c (ζ c) = (2 * ζ c) * ∏ j ∈ Finset.Ico 1 p, 2 * (f c)^[j] (ζ c) :=
      by
      intro c
      rw [mult, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hp]; simp
    have hP : DifferentiableAt ℂ (fun c => ∏ j ∈ Finset.Ico 1 p, 2 * (f c)^[j] (ζ c)) a :=
      by
      refine DifferentiableAt.fun_finsetProd fun j _ => DifferentiableAt.const_mul ?_ _
      exact
        ((contDiff_iterate j).differentiable (by simp) (a, ζ a)).comp a
          (differentiableAt_id.prodMk hζd.differentiableAt)
    have h3 := (hζd.const_mul 2).fun_mul hP.hasDerivAt
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall hsplit)).congr_deriv ?_
    have hZp : (Zpoly p).eval a = 0 := by rw [eval_Zpoly, ha]
    have hB :
      (Bpoly p).derivative.eval a =
        2 ^ (p - 1) * (∏ j ∈ Finset.Ico 1 p, (f a)^[j] 0) * (Zpoly p).derivative.eval a :=
      by
      rw [Bpoly, derivative_mul, eval_add, eval_mul, eval_mul, hZp, mul_zero, zero_add,
        eval_mul, eval_C, eval_prod]
      simp only [eval_Zpoly]
    rw [hB, hζa, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]; ring

/-- The conformal radius is well defined. -/
lemma Unif.norm_deriv_eq {ψ ψ' : ℂ → ℂ} {H : Set ℂ} {a : ℂ} (h : Unif ψ H a) (h' : Unif ψ' H a) :
    ‖deriv ψ 0‖ = ‖deriv ψ' 0‖ := by
  have key : ∀ {ψ ψ' : ℂ → ℂ}, Unif ψ H a → Unif ψ' H a → ‖deriv ψ 0‖ ≤ ‖deriv ψ' 0‖ := by
    intro ψ ψ' h h'
    obtain ⟨g, hgd, hgm, hgl, hgr⟩ := h'.exists_inv
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hm : MapsTo ψ (ball 0 1) H := fun z hz => by rw [← h.image]; exact mem_image_of_mem _ hz
    have hφd : DifferentiableOn ℂ (g ∘ ψ) (ball 0 1) := hgd.comp h.diff hm
    have hφ0 : (g ∘ ψ) 0 = 0 := by
      rw [Function.comp_apply, h.zero, ← h'.zero]; exact hgl 0 h00
    have hS := Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 1) hφd (fun z hz => by
      rw [hφ0]; exact ball_subset_closedBall (hgm (hm hz))) one_pos
    have he : ψ =ᶠ[𝓝 0] ψ' ∘ (g ∘ ψ) := by
      filter_upwards [isOpen_ball.mem_nhds h00] with z hz
      exact (hgr _ (hm hz)).symm
    have h1 : deriv ψ 0 = deriv ψ' 0 * deriv (g ∘ ψ) 0 := by
      rw [he.deriv_eq, deriv_comp, hφ0]
      · rw [hφ0]; exact h'.diff.differentiableAt (isOpen_ball.mem_nhds h00)
      · exact hφd.differentiableAt (isOpen_ball.mem_nhds h00)
    rw [h1, norm_mul]
    rw [div_one] at hS
    exact mul_le_of_le_one_right (norm_nonneg _) hS
  exact le_antisymm (key h h') (key h' h)

/--
[Mil00b, Theorem 6.5] (Douady-Hubbard), for a component `H` of period `p` with center `a`: the
multiplier of
the attracting cycle maps `H` conformally onto the disk; `ψ₀` is the inverse. PROVED where used
(`NoSize.mult_of`).
-/
def MultiplierMap (H : Set ℂ) (a : ℂ) (p : ℕ) : Prop :=
  ∃ ψ₀, Unif ψ₀ H a ∧ ∀ c ∈ H, ∀ w, (f c)^[p] w = w → ‖mult p c w‖ < 1 → ψ₀ (mult p c w) = c

/-- **[Jas26a, Lemma 10.2]**: `1 / r = 2 |B'(a)|`. -/
theorem lemma_10_2 {H : Set ℂ} (hH : IsOpen H) {a : ℂ} (haH : a ∈ H) {p : ℕ} (hp : 1 ≤ p)
    (ha : (f a)^[p] 0 = 0) (hm : MultiplierMap H a p) {ψ : ℂ → ℂ} (hψ : Unif ψ H a) :
    1 = 2 * ‖deriv ψ 0‖ * ‖(Bpoly p).derivative.eval a‖ :=
  by
  obtain ⟨ψ₀, h0, hρ⟩ := hm
  obtain ⟨ζ, hζa, hζ, hd⟩ := exists_periodic hp ha
  have hma : mult p a (ζ a) = 0 := by
    rw [hζa, mult]; exact Finset.prod_eq_zero (Finset.mem_range.2 hp) (by simp)
  have hev : ∀ᶠ c in 𝓝 a, ψ₀ (mult p c (ζ c)) = c :=
    by
    have h1 : ∀ᶠ c in 𝓝 a, ‖mult p c (ζ c)‖ < 1 :=
      hd.continuousAt.norm.eventually_lt_const (by simp only [hma, norm_zero, one_pos])
    filter_upwards [hζ, h1, hH.mem_nhds haH] with c h2 h3 h4 using hρ c h4 _ h2 h3
  have hψ₀ : HasDerivAt ψ₀ (deriv ψ₀ 0) (mult p a (ζ a)) := by
    rw [hma]
    exact (h0.diff.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have h2 :
    HasDerivAt (fun c => ψ₀ (mult p c (ζ c)))
      (deriv ψ₀ 0 * (2 * (Bpoly p).derivative.eval a)) a :=
    hψ₀.comp a hd
  have h3 := h2.unique ((hasDerivAt_id' a).congr_of_eventuallyEq hev)
  have h4 : ‖deriv ψ₀ 0 * (2 * (Bpoly p).derivative.eval a)‖ = 1 := by rw [h3, norm_one]
  rw [hψ.norm_deriv_eq h0, ← h4, norm_mul, norm_mul]
  simp; ring

/-! ## The concrete domains -/

/-- The period of the copy with word `w`. -/
def TuningData.wordPeriod (T : TuningData) (w : List T.P) : ℕ := (w.map T.period).prod

lemma TuningData.one_le_wordPeriod (T : TuningData) (w : List T.P) : 1 ≤ T.wordPeriod w := by
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  obtain ⟨i, -, hi⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h)
  have := T.two_le_period i; omega

/-- `Ω`: the component of `{|B| < L}` that contains the center. -/
noncomputable def Omega (T : TuningData) (L : ℝ) (w : List T.P) (i : T.P) : Set ℂ :=
  connectedComponentIn {c | ‖(Bpoly (T.wordPeriod (w ++ [i]))).eval c‖ < L} (T.center (w ++ [i]))

/-- Accepted facts behind Section 10 of [Jas26a]. -/
structure SizeFacts (T : TuningData) : Prop where
  /-- ACCEPTED (Douady-Hubbard): `0` is periodic at the center, with the period of the copy -/
  center_per : ∀ w, (f (T.center w))^[T.wordPeriod w] 0 = 0
  /-- ACCEPTED [Mil00b, Theorem 6.5] -/
  mult : ∀ w, MultiplierMap (T.main w) (T.center w) (T.wordPeriod w)
  /-- ACCEPTED: hyperbolic components are open -/
  open_main : ∀ w, IsOpen (T.main w)
  /-- ACCEPTED [Lyu99, §5.1]: tuning maps are holomorphic on the main cardioid -/
  holo : ∀ w, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 (1 / 4)) ∧
    ∀ y : M, (y : ℂ) ∈ ball (0 : ℂ) (1 / 4) → F y = (T.comp w y : M)

/--
Textbook: a component of `{|P| < L}` for a nonconstant polynomial `P` is a bounded simply
connected domain (maximum
principle), so it has Riemann maps (Riemann mapping theorem). PROVED (`lemniscateRiemann`).
-/
def LemniscateRiemann : Prop :=
  ∀ P : ℂ[X],
    0 < P.natDegree →
      ∀ (L : ℝ) (x y : ℂ),
        y ∈ connectedComponentIn {c | ‖P.eval c‖ < L} x →
          ∃ ω, Unif ω (connectedComponentIn {c | ‖P.eval c‖ < L} x) y

/--
[Jas26a, (8.2)]: `|B| < L` on every primitive copy, with one absolute `L`. NEW, PROVED where used
(`returnBound`; it rests on the a priori bounds,
[Jas26a, Prop 6.1]). -/
def ReturnBound (T : TuningData) (L : ℝ) : Prop :=
  ∀ w i,
    ¬T.satellite i →
      ∀ y : M, ‖(Bpoly (T.wordPeriod (w ++ [i]))).eval ((T.comp (w ++ [i]) y : M) : ℂ)‖ < L

lemma zero_mem_Card : (0 : ℂ) ∈ Card := by
  refine ⟨0, by simp [f], ?_⟩
  rw [(hasDerivAt_f' 0 0).deriv]; simp

lemma TuningData.center_mem_main (T : TuningData) (w : List T.P) : T.center w ∈ T.main w :=
  ⟨_, ⟨⟨0, zero_mem_M⟩, zero_mem_Card, rfl⟩, rfl⟩

/-- The hypotheses `SizeBase` hold for the concrete `Ω` and `B`. -/
theorem sizeBase {T : TuningData} (hM : IsPreconnected M) (F : SizeFacts T)
    (hR : LemniscateRiemann) {L : ℝ} (hL : ReturnBound T L) :
    SizeBase T (Omega T L) (fun w i c => (Bpoly (T.wordPeriod (w ++ [i]))).eval c) L :=
  by
  have hopen : ∀ P : ℂ[X], IsOpen {c | ‖P.eval c‖ < L} := fun P =>
    isOpen_lt P.continuous.norm continuous_const
  have hrad :
    ∀ w ψ,
      Unif ψ (T.main w) (T.center w) →
        1 = 2 * ‖deriv ψ 0‖ * ‖(Bpoly (T.wordPeriod w)).derivative.eval (T.center w)‖ :=
    fun w ψ hψ =>
    lemma_10_2 (F.open_main w) (T.center_mem_main w) (T.one_le_wordPeriod w)
      (F.center_per w) (F.mult w) hψ
  have hsub :
    ∀ w i, ¬T.satellite i → ∀ y : M, ((T.comp (w ++ [i]) y : M) : ℂ) ∈ Omega T L w i :=
    by
    intro w i hi y
    refine
      (T.isPreconnected_copy hM (w ++ [i])).subset_connectedComponentIn
        ⟨T.comp (w ++ [i]) ⟨0, zero_mem_M⟩, ⟨_, rfl⟩, rfl⟩ ?_ ⟨_, ⟨y, rfl⟩, rfl⟩
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact hL w i hi y
  refine
    ⟨hsub, fun w i hi x hx => ?_, fun w i _ => (hopen _).connectedComponentIn, fun w i _ =>
      (Bpoly _).differentiable.differentiableOn, fun w i _ c hc =>
      (connectedComponentIn_subset _ _ hc).le, fun w i _ => ?_, fun w i _ ψ hψ => ?_,
      fun w i _ => F.holo _⟩
  · refine hR _ (Nat.pos_of_ne_zero fun h0 => ?_) L _ x hx
    obtain ⟨ψ, hψ, -⟩ := F.mult (w ++ [i])
    have h1 := hrad _ ψ hψ
    rw [natDegree_eq_zero.1 h0 |>.choose_spec.symm, derivative_C] at h1
    simp at h1
  · rw [Bpoly, eval_mul, eval_Zpoly, F.center_per, mul_zero]
  · rw [hrad _ ψ hψ, (Bpoly _).deriv]

/-! ## The bound (8.2) from the a priori bounds -/

/-- What [Jas26a, (8.2)] uses of [Jas26a, Proposition 6.1], applied to `f_c`, `c` in a primitive
copy. With
`d = diam K₀`, the source `V'` of the return contains the disk of radius `b d` about `0 ∈ K₀`, and
the target `V` has
diameter at most `D d` and contains `0` and `f_c^p(0)`. NEW.
PROVED where used (`Height.apriori_of_amplification`); the labels give the origin. -/
def APriori (T : TuningData) (b D : ℝ) : Prop :=
  ∀ w i, ¬ T.satellite i → ∀ y : M, ∃ d > 0,
    (∀ z ∈ closedBall (0 : ℂ) (b * d), ‖(f (T.comp (w ++ [i]) y : M))^[T.wordPeriod (w ++ [i])] z
      - (f (T.comp (w ++ [i]) y : M))^[T.wordPeriod (w ++ [i])] 0‖ ≤ D * d) ∧
    ‖(f (T.comp (w ++ [i]) y : M))^[T.wordPeriod (w ++ [i])] 0‖ ≤ D * d

/-- `A(c) = ½ (f_c^p)''(0)` -/
lemma second_deriv_iterate {p : ℕ} (hp : 1 ≤ p) (c : ℂ) :
    iteratedDeriv 2 (f c)^[p] 0 = 2 * (2 ^ (p - 1) * ∏ j ∈ Finset.Ico 1 p, (f c)^[j] 0) :=
  by
  have h1 : deriv (f c)^[p] = fun z => (2 * z) * ∏ j ∈ Finset.Ico 1 p, 2 * (f c)^[j] z :=
    by
    funext z
    rw [(hasDerivAt_iterate p c z).deriv, mult, Finset.range_eq_Ico,
      Finset.prod_eq_prod_Ico_succ_bot hp]
    simp
  have hP : DifferentiableAt ℂ (fun z => ∏ j ∈ Finset.Ico 1 p, 2 * (f c)^[j] z) 0 :=
    DifferentiableAt.fun_finsetProd fun j _ =>
      ((hasDerivAt_iterate j c 0).differentiableAt).const_mul _
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
    (((hasDerivAt_id' (0 : ℂ)).const_mul 2).fun_mul hP.hasDerivAt).deriv,
    Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  ring

/-- **[Jas26a, (8.2)]** from the a priori bounds, by Cauchy's estimate for the second coefficient.
-/
theorem returnBound {T : TuningData} {b D : ℝ} (hb : 0 < b) (hD : 0 ≤ D) (h : APriori T b D) :
    ReturnBound T (D ^ 2 / b ^ 2 + 1) := by
  intro w i hi y
  obtain ⟨d, hd, h1, h2⟩ := h w i hi y
  set c : ℂ := ((T.comp (w ++ [i]) y : M) : ℂ)
  set p := T.wordPeriod (w ++ [i])
  have hp : 1 ≤ p := T.one_le_wordPeriod _
  have hdiff : Differentiable ℂ fun z => (f c)^[p] z - (f c)^[p] 0 := fun z =>
    ((hasDerivAt_iterate p c z).differentiableAt).sub_const _
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (R :=
      b * d) 2
    (by positivity) hdiff.diffContOnCl fun z hz => h1 z (sphere_subset_closedBall hz)
  have h3 : iteratedDeriv 2 (fun z => (f c)^[p] z - (f c)^[p] 0) 0 = iteratedDeriv 2 (f c)^[p]
      0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    congr 1; funext z; exact deriv_sub_const _
  rw [h3, second_deriv_iterate hp, norm_mul] at hC
  set A : ℂ := 2 ^ (p - 1) * ∏ j ∈ Finset.Ico 1 p, (f c)^[j] 0
  have hB : (Bpoly p).eval c = A * (f c)^[p] 0 := by
    rw [Bpoly, eval_mul, eval_mul, eval_C, eval_prod, eval_Zpoly]
    simp only [eval_Zpoly, A]
  have hA : ‖A‖ * d ≤ D / b ^ 2 := by
    have h4 : ‖A‖ ≤ D * d / (b * d) ^ 2 := by
      simp only [Complex.norm_ofNat, Nat.factorial] at hC
      push_cast at hC
      have : 2 * ‖A‖ ≤ 2 * (D * d / (b * d) ^ 2) := by
        refine hC.trans (le_of_eq ?_); ring
      linarith
    calc ‖A‖ * d ≤ D * d / (b * d) ^ 2 * d := mul_le_mul_of_nonneg_right h4 hd.le
      _ = D / b ^ 2 := by field_simp
  rw [hB, norm_mul]
  calc ‖A‖ * ‖(f c)^[p] 0‖ ≤ ‖A‖ * (D * d) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = D * (‖A‖ * d) := by ring
    _ ≤ D * (D / b ^ 2) := mul_le_mul_of_nonneg_left hA hD
    _ = D ^ 2 / b ^ 2 := by ring
    _ < D ^ 2 / b ^ 2 + 1 := lt_add_one _

end MLC
