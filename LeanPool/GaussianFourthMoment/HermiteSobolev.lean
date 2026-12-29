/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/DerivativeSkorokhod/HermiteSobolev.lean
-/

public import LeanPool.GaussianFourthMoment.DerivativeSkorokhod

/-!
# The Malliavin derivative in Hermite coordinates

This file computes the partial derivatives, the divergence and the Ornstein–Uhlenbeck operator on
the normalized Hermite functions in several variables, and characterizes the domain of the weak
Malliavin derivative by a summability condition on Hermite coefficients.

## Main declarations

* `ProbabilityTheory.hasSum_update_succ_iff`: reindexing of a sum over multi-indices by raising one
  coordinate.
* `ProbabilityTheory.coordPartial_hermitePiFun`,
  `ProbabilityTheory.classicalSkorokhodDiv_single_hermitePiFun`,
  `ProbabilityTheory.classicalOrnsteinUhlenbeck_hermitePiFun`: the action of the three operators on
  Hermite functions.
* `ProbabilityTheory.HasMalliavinDerivative.gaussianHermitePiBasis_repr_eq`: Hermite coefficients of
  the weak derivative.
* `ProbabilityTheory.HasMalliavinDerivative.summable_degree_mul_norm_sq`,
  `ProbabilityTheory.HasMalliavinDerivative.sum_norm_sq_eq_tsum`: the squared norm of the weak
  derivative is the sum of the degrees times the squared Hermite coefficients.
* `ProbabilityTheory.inMalliavinSobolev_iff_summable`: the characterization of the domain.
-/

@[expose] public section

open MeasureTheory Filter Polynomial
open scoped ContDiff NNReal

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

section HermiteLadderAndChaosSobolev

private lemma injective_update_succ {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Injective (fun b : ι → ℕ ↦ Function.update b i (b i + 1)) := fun b₁ b₂ h ↦ by
  funext j; by_cases hj : j = i
  · subst hj; exact Nat.succ.inj (by simpa only [Function.update_self] using congrFun h j)
  · simpa only [Function.update_of_ne hj] using congrFun h j
private lemma eq_zero_of_notMem_range_update_succ {ι : Type*} [DecidableEq ι] (i : ι) {a : ι → ℕ}
    (ha : a ∉ Set.range (fun b : ι → ℕ ↦ Function.update b i (b i + 1))) : a i = 0 := by
  by_contra h0; apply ha; refine ⟨Function.update a i (a i - 1), ?_⟩
  ext j; by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
  · simp [hj]

/-- Reindexing a `HasSum` over multi-indices `ι → ℕ` along the coordinate raising shift
`b ↦ Function.update b i (b i + 1)` when the summand vanishes on `{a | a i = 0}`. -/
theorem hasSum_update_succ_iff {ι E : Type*} [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] (i : ι) {f : (ι → ℕ) → E} (hf0 : ∀ a : ι → ℕ, a i = 0 → f a = 0)
    {s : E} :
    HasSum (fun b : ι → ℕ ↦ f (Function.update b i (b i + 1))) s ↔ HasSum f s :=
  (injective_update_succ i).hasSum_iff fun a ha ↦
    hf0 a (eq_zero_of_notMem_range_update_succ i ha)

private lemma integral_mul_toLp {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) {g : (ι → ℝ) → ℝ}
    (hg : MemLp g 2 γ^[ι]) :
    ∫ x, f x * (hg.toLp g) x ∂γ^[ι] = ∫ x, f x * g x ∂γ^[ι] :=
  integral_congr_ae <| hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]

section FiniteCoordLadder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hermitePiFun_factor (i : ι) (a : ι → ℕ) (m : ℕ) (x : ι → ℝ) :
    hermitePiFun (Function.update a i m) x =
      (aeval (x i) (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ)) *
        ∏ j ∈ Finset.univ.erase i,
          aeval (x j) (Polynomial.hermite (a j)) / Real.sqrt ((a j).factorial : ℝ) := by
  rw [hermitePiFun_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- Malliavin lowering action $\partial_i \Psi_a = \sqrt{a_i} \Psi_{a - e_i}$ ($a_i \ge 1$) and $0$
($a_i = 0$). -/
theorem coordPartial_hermitePiFun (i : ι) (a : ι → ℕ) (x : ι → ℝ) :
    coordPartial i (hermitePiFun a) x = if a i = 0 then 0
      else Real.sqrt (a i : ℝ) * hermitePiFun (Function.update a i (a i - 1)) x := by
  rw [coordPartial_eq_deriv_update]
  let c : ℝ := ∏ j ∈ Finset.univ.erase i,
    aeval (x j) (Polynomial.hermite (a j)) / Real.sqrt ((a j).factorial : ℝ)
  let P : Polynomial ℝ := (Polynomial.hermite (a i)).map (algebraMap ℤ ℝ)
  have hfun : (fun t : ℝ ↦ hermitePiFun a (Function.update x i t)) =
      fun t : ℝ ↦ (c / Real.sqrt ((a i).factorial : ℝ)) * P.eval t := funext fun t ↦ by
    have hf := hermitePiFun_factor i a (a i) (Function.update x i t)
    rw [Function.update_eq_self] at hf
    rw [hf, Function.update_self, ← Polynomial.eval_map_algebraMap,
      show (∏ j ∈ Finset.univ.erase i, aeval (Function.update x i t j) (Polynomial.hermite (a j)) /
            Real.sqrt ((a j).factorial : ℝ)) = c from
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    dsimp only [P]; ring
  rw [hfun, ((P.hasDerivAt (x i)).const_mul _).deriv,
    show P.derivative.eval (x i) = (a i : ℝ) * aeval (x i) (Polynomial.hermite (a i - 1)) by
      dsimp only [P]
      rw [Polynomial.derivative_map, Polynomial.derivative_hermite, Polynomial.eval_map_algebraMap]
      simp [nsmul_eq_mul]]
  split_ifs with h0
  · simp [h0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hm, Nat.succ_sub_one, hermitePiFun_factor i a m x]
    have hm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hposf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    change c / Real.sqrt (((m + 1).factorial : ℝ)) *
        (((m + 1 : ℕ) : ℝ) * aeval (x i) (Polynomial.hermite m)) = Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (aeval (x i) (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ) * c)
    rw [hm1, Real.sqrt_mul hpos1.le]
    have hne1 := (Real.sqrt_pos.mpr hpos1).ne'; have hnef := (Real.sqrt_pos.mpr hposf).ne'
    field_simp; rw [Real.sq_sqrt hpos1.le]

/-- Skorokhod raising action $\delta_{\mathrm{cl}}(\Psi_a \mathbf{e}_i) = \sqrt{a_i + 1}
\Psi_{a + e_i}$. -/
theorem classicalSkorokhodDiv_single_hermitePiFun (i : ι) (a : ι → ℕ) (x : ι → ℝ) :
    classicalSkorokhodDiv (fun x j ↦ if j = i then hermitePiFun a x else 0) x =
      Real.sqrt ((a i + 1 : ℕ) : ℝ) * hermitePiFun (Function.update a i (a i + 1)) x := by
  rw [classicalSkorokhodDiv_apply, Finset.sum_eq_single i
    (fun j _ hj ↦ by simp [hj]) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp only [↓reduceIte]
  let c : ℝ := ∏ j ∈ Finset.univ.erase i,
    aeval (x j) (Polynomial.hermite (a j)) / Real.sqrt ((a j).factorial : ℝ)
  have hfac_a : hermitePiFun a x =
      (aeval (x i) (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)) * c := by
    simpa only [Function.update_eq_self] using hermitePiFun_factor i a (a i) x
  have hrec : aeval (x i) (Polynomial.hermite (a i + 1)) =
      x i * aeval (x i) (Polynomial.hermite (a i)) -
        (a i : ℝ) * aeval (x i) (Polynomial.hermite (a i - 1)) := by
    rw [Polynomial.hermite_succ, Polynomial.derivative_hermite]
    simp [map_sub, map_mul, nsmul_eq_mul]
  change x i * hermitePiFun a x - coordPartial i (hermitePiFun a) x = _
  rw [coordPartial_hermitePiFun, hfac_a, hermitePiFun_factor i a (a i + 1) x, hrec]
  have hfac_succ : ((a i + 1).factorial : ℝ) = ((a i + 1 : ℕ) : ℝ) * ((a i).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (a i)
  have hpos_s : (0 : ℝ) < ((a i + 1 : ℕ) : ℝ) := by positivity
  have hpos_fa : (0 : ℝ) < ((a i).factorial : ℝ) := Nat.cast_pos.mpr (a i).factorial_pos
  rw [hfac_succ, Real.sqrt_mul hpos_s.le]
  have hne_s := (Real.sqrt_pos.mpr hpos_s).ne'; have hne_fa := (Real.sqrt_pos.mpr hpos_fa).ne'
  split_ifs with h0
  · rw [h0]; simp only [CharP.cast_eq_zero, zero_mul, sub_zero, Nat.zero_add, Nat.cast_one,
      Real.sqrt_one, one_mul]; ring
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hermitePiFun_factor i a (a i - 1) x]
    have hm_fac : ((a i).factorial : ℝ) = (a i : ℝ) * ((a i - 1).factorial : ℝ) := by
      rw [hm, Nat.succ_sub_one]; exact_mod_cast Nat.factorial_succ m
    have hpos_ai : (0 : ℝ) < (a i : ℝ) := by rw [hm]; positivity
    have hpos_fm : (0 : ℝ) < ((a i - 1).factorial : ℝ) := Nat.cast_pos.mpr (a i - 1).factorial_pos
    have hne_ai := (Real.sqrt_pos.mpr hpos_ai).ne'; have hne_fm := (Real.sqrt_pos.mpr hpos_fm).ne'
    rw [hm_fac, Real.sqrt_mul hpos_ai.le]; field_simp; rw [Real.sq_sqrt hpos_ai.le]; ring

/-- Ornstein–Uhlenbeck eigenvalue equation $L_{\mathrm{cl}} \Psi_a = -(\sum_i a_i) \Psi_a$. -/
theorem classicalOrnsteinUhlenbeck_hermitePiFun (a : ι → ℕ) (x : ι → ℝ) :
    classicalOrnsteinUhlenbeck (hermitePiFun a) x = -(∑ i : ι, (a i : ℝ)) * hermitePiFun a x := by
  rw [classicalOrnsteinUhlenbeck_apply]
  have hterm : ∀ i : ι, coordPartial i (coordPartial i (hermitePiFun a)) x -
      x i * coordPartial i (hermitePiFun a) x = -(a i : ℝ) * hermitePiFun a x := fun i ↦ by
    have hcp_fn := funext (coordPartial_hermitePiFun i a)
    by_cases h0 : a i = 0
    · have hz : coordPartial i (hermitePiFun a) = fun _ ↦ 0 := by ext y; simp [hcp_fn, h0]
      simp [hz, h0]
    · let b : ι → ℕ := Function.update a i (a i - 1)
      have hnz : coordPartial i (hermitePiFun a) =
          fun y ↦ Real.sqrt (a i : ℝ) * hermitePiFun b y := by ext y; simp [hcp_fn, h0, b]
      have hcp2 : coordPartial i (coordPartial i (hermitePiFun a)) x =
          Real.sqrt (a i : ℝ) * coordPartial i (hermitePiFun b) x := by
        rw [hnz, coordPartial_mul_of_differentiableAt i (differentiableAt_const _)
          ((isAdmissibleObservable_hermitePiFun b).contDiff.differentiable (by simp) x),
          coordPartial_const, zero_mul, zero_add]
      have hraise := classicalSkorokhodDiv_single_hermitePiFun i b x
      rw [classicalSkorokhodDiv_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))] at hraise
      simp only [↓reduceIte] at hraise
      have hb_add : b i + 1 = a i := by
        dsimp only [b]; rw [Function.update_self]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
      have hb_upd : Function.update b i (a i) = a := by
        dsimp only [b]; rw [Function.update_idem, Function.update_eq_self]
      rw [hb_add, hb_upd] at hraise
      change x i * hermitePiFun b x - coordPartial i (hermitePiFun b) x = _ at hraise
      rw [hcp2, hnz]
      have hmul : Real.sqrt (a i : ℝ) *
          (x i * hermitePiFun b x - coordPartial i (hermitePiFun b) x) =
          (a i : ℝ) * hermitePiFun a x := by
        rw [hraise, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg (a i))]
      linarith
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, Finset.sum_neg_distrib]

/-- Hermite coordinate formula $\langle \Psi_b, G_i \rangle = \sqrt{b_i + 1} \hat{F}(b + e_i)$ for
weak Malliavin derivatives. -/
theorem HasMalliavinDerivative.gaussianHermitePiBasis_repr_eq {F : Lp ℝ 2 γ^[ι]}
    {G : ι → Lp ℝ 2 γ^[ι]} (hFG : HasMalliavinDerivative F G) (i : ι) (b : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (G i) b = Real.sqrt ((b i + 1 : ℕ) : ℝ) *
        (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (Function.update b i (b i + 1)) := by
  let u : ι → (ι → ℝ) → ℝ := fun j x ↦ if j = i then hermitePiFun b x else 0
  have hu : ∀ j, IsAdmissibleObservable (u j) := fun j ↦ by
    by_cases hj : j = i
    · rw [show u j = hermitePiFun b from funext fun _ ↦ by simp [u, hj]]
      exact isAdmissibleObservable_hermitePiFun b
    · rw [show u j = fun _ ↦ 0 from funext fun _ ↦ by simp [u, hj]]
      exact isAdmissibleObservable_const (E := ι → ℝ) 0
  have hlhs : ∑ j : ι, ∫ x, G j x * u j x ∂γ^[ι] =
      (TauCeti.gaussianHermitePiBasis ℝ ι).repr (G i) b := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [u, hj])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
      gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [u]; simp [mul_comm])
  have hrhs : ∫ x, F x * classicalSkorokhodDiv (fun x j ↦ u j x) x ∂γ^[ι] =
      Real.sqrt ((b i + 1 : ℕ) : ℝ) *
        (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (Function.update b i (b i + 1)) := by
    rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [u]; rw [classicalSkorokhodDiv_single_hermitePiFun i b x]; ring)
  exact hlhs.symm.trans ((hFG u hu).trans hrhs)

private lemma hasSum_degree_mul_norm_sq {F : Lp ℝ 2 γ^[ι]} {G : ι → Lp ℝ 2 γ^[ι]}
    (hFG : HasMalliavinDerivative F G) :
    HasSum (fun a : ι → ℕ ↦
      (∑ i : ι, (a i : ℝ)) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)
      (∑ i : ι, ‖G i‖ ^ 2) := by
  let B := TauCeti.gaussianHermitePiBasis ℝ ι
  have hcoord : ∀ i : ι, HasSum (fun a : ι → ℕ ↦ (a i : ℝ) * ‖B.repr F a‖ ^ 2) (‖G i‖ ^ 2) :=
    fun i ↦ by
      rw [← hasSum_update_succ_iff i (f := fun a : ι → ℕ ↦ (a i : ℝ) * ‖B.repr F a‖ ^ 2)
        (fun a ha ↦ by simp [ha])]
      refine (B.hasSum_norm_inner_sq (G i)).congr_fun fun b ↦ ?_
      rw [← B.repr_apply_apply, hFG.gaussianHermitePiBasis_repr_eq i b, Function.update_self,
        norm_mul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (hasSum_sum fun i _ ↦ hcoord i).congr_fun fun a ↦ by
    dsimp only [B]; rw [Finset.sum_mul]

/-- Finite spectral Dirichlet energy of every element admitting a weak Malliavin derivative. -/
theorem HasMalliavinDerivative.summable_degree_mul_norm_sq {F : Lp ℝ 2 γ^[ι]}
    {G : ι → Lp ℝ 2 γ^[ι]} (hFG : HasMalliavinDerivative F G) :
    Summable (fun a : ι → ℕ ↦
      (∑ i : ι, (a i : ℝ)) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) :=
  (hasSum_degree_mul_norm_sq hFG).summable

/-- Spectral Dirichlet-energy identity $\sum_i \|G_i\|_2^2 = \sum_a (\sum_i a_i) |\hat{F}(a)|^2$. -/
theorem HasMalliavinDerivative.sum_norm_sq_eq_tsum {F : Lp ℝ 2 γ^[ι]} {G : ι → Lp ℝ 2 γ^[ι]}
    (hFG : HasMalliavinDerivative F G) :
    ∑ i : ι, ‖G i‖ ^ 2 =
      ∑' a : ι → ℕ, (∑ i : ι, (a i : ℝ)) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2 :=
  (hasSum_degree_mul_norm_sq hFG).tsum_eq.symm

/-- Spectral characterization of $\mathbb{D}^{1,2}(\gamma^\iota)$ via summability of
$(\sum_i a_i) |\hat{F}(a)|^2$. -/
theorem inMalliavinSobolev_iff_summable (F : Lp ℝ 2 γ^[ι]) :
    InMalliavinSobolev F ↔ Summable (fun a : ι → ℕ ↦
      (∑ i : ι, (a i : ℝ)) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) := by
  refine ⟨fun ⟨_, hFG⟩ ↦ hFG.summable_degree_mul_norm_sq, fun hsum ↦ ?_⟩
  let B := TauCeti.gaussianHermitePiBasis ℝ ι
  have hmem_i : ∀ i : ι, Memℓp
      (fun b : ι → ℕ ↦ Real.sqrt ((b i + 1 : ℕ) : ℝ) * B.repr F (Function.update b i (b i + 1)))
      2 := fun i ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    obtain ⟨S, hS⟩ : Summable (fun a : ι → ℕ ↦ (a i : ℝ) * ‖B.repr F a‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun a ↦ mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (a j)) (Finset.mem_univ i))
          (sq_nonneg _)) hsum
    exact ((hasSum_update_succ_iff i (f := fun a : ι → ℕ ↦ (a i : ℝ) * ‖B.repr F a‖ ^ 2)
      (fun a ha ↦ by simp [ha])).mpr hS).summable.congr fun b ↦ by
      rw [Function.update_self, norm_mul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
  let G : ι → Lp ℝ 2 γ^[ι] := fun i ↦
    B.repr.symm ⟨fun b ↦ Real.sqrt ((b i + 1 : ℕ) : ℝ) * B.repr F (Function.update b i (b i + 1)),
      hmem_i i⟩
  refine ⟨G, fun u hu ↦ sum_eq_integral_mul_classicalSkorokhodDiv (Lp.memLp F) hu fun i ↦ ?_⟩
  have hui_lp := (hu i).memLp_two_pi_gaussianReal
  let U := hui_lp.toLp (u i)
  let δu_fn : (ι → ℝ) → ℝ := fun x ↦ x i * u i x - coordPartial i (u i) x
  have hδu_lp : MemLp δu_fn 2 γ^[ι] :=
    ((hu i).memLp_eval_mul_two_pi_gaussianReal i).sub
      ((hu i).memLp_coordPartial_two_pi_gaussianReal i)
  let V := hδu_lp.toLp δu_fn
  rw [show ∫ x, G i x * u i x ∂γ^[ι] = inner ℝ (G i) U by
      rw [L2.inner_def]; exact integral_congr_ae (hui_lp.coeFn_toLp.mono fun x hx ↦ by
        change G i x * u i x = U x * G i x; rw [hx, mul_comm]),
    show ∫ x, F x * δu_fn x ∂γ^[ι] = inner ℝ F V by
      rw [L2.inner_def]; exact integral_congr_ae (hδu_lp.coeFn_toLp.mono fun x hx ↦ by
        change F x * δu_fn x = V x * F x; rw [hx, mul_comm]),
    ← B.tsum_inner_mul_inner (G i) U, ← B.tsum_inner_mul_inner F V]
  have hV_repr : ∀ a : ι → ℕ, B.repr V a = if a i = 0 then 0
      else Real.sqrt (a i : ℝ) * B.repr U (Function.update a i (a i - 1)) := fun a ↦ by
    have ha := isAdmissibleObservable_hermitePiFun a
    rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun, integral_mul_toLp _ hδu_lp,
      ← integral_coordPartial_mul_eq_integral_mul_sub_coordPartial i
        (ha.contDiff.differentiable (by simp))
        ((hu i).contDiff.differentiable (by simp)) ha.memLp_two_pi_gaussianReal hui_lp
        (ha.memLp_coordPartial_two_pi_gaussianReal i)
        ((hu i).memLp_coordPartial_two_pi_gaussianReal i)
        ((hu i).memLp_eval_mul_two_pi_gaussianReal i)]
    split_ifs with ha0
    · have hz : ∀ x, coordPartial i (hermitePiFun a) x * u i x = 0 := fun x ↦ by
        rw [coordPartial_hermitePiFun, ite_eq_left ha0, zero_mul]
      simp [hz]
    · rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun, ← integral_const_mul]
      exact integral_congr_ae (hui_lp.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [coordPartial_hermitePiFun, ite_eq_right ha0, hx]; ring)
  let f : (ι → ℕ) → (ι → ℕ) := fun b ↦ Function.update b i (b i + 1)
  have hsupp : Function.support (fun a : ι → ℕ ↦ inner ℝ F (B a) * inner ℝ (B a) V) ⊆
      Set.range f := fun a ha ↦ by
    by_contra hnot; exact Function.mem_support.mp ha (by
      rw [← B.repr_apply_apply V a, hV_repr a,
        ite_eq_left (eq_zero_of_notMem_range_update_succ i hnot), mul_zero])
  rw [← (injective_update_succ i).tsum_eq hsupp]; refine tsum_congr fun b ↦ ?_
  have hfb_nz : f b i ≠ 0 := by simp [f]
  have hfb_sub : Function.update (f b) i (f b i - 1) = b := by
    ext j; by_cases hj : j = i <;> simp [f, hj]
  have hG_b : B.repr (G i) b =
      Real.sqrt ((b i + 1 : ℕ) : ℝ) * B.repr F (Function.update b i (b i + 1)) := by simp [G]
  have hfb_eq : f b i = b i + 1 := Function.update_self i (b i + 1) b
  rw [show inner ℝ (G i) (B b) = B.repr (G i) b by rw [real_inner_comm, ← B.repr_apply_apply],
    ← B.repr_apply_apply U b,
    show inner ℝ F (B (f b)) = B.repr F (f b) by rw [real_inner_comm, ← B.repr_apply_apply],
    ← B.repr_apply_apply V (f b), hG_b, hV_repr (f b), ite_eq_right hfb_nz, hfb_sub]
  change Real.sqrt ((b i + 1 : ℕ) : ℝ) * B.repr F (f b) * B.repr U b =
    B.repr F (f b) * (Real.sqrt ((f b i : ℕ) : ℝ) * B.repr U b)
  rw [hfb_eq]; ring

end FiniteCoordLadder
end HermiteLadderAndChaosSobolev

end ProbabilityTheory
