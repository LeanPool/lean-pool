/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import LeanPool.Hilbert16.Proof.Analysis.WeightedSuperposition
public import LeanPool.Hilbert16.Proof.Analysis.ExponentialGreenOperators
public import LeanPool.Hilbert16.Proof.Analysis.ExponentialInitialPath

/-!
# The smooth weighted Lyapunov–Perron operator

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: G09A2B_WeightedPerronOperator.

The manuscript invokes smooth invariant manifolds. This operator is part of the
explicit parameter-dependent Lyapunov–Perron expansion of that omitted argument.
The time variable ranges over the closed nonnegative half-line, and the state
product carries the max norm. The weighted paths use the existing complete
bounded-continuous-function space, with no custom weighted-space definition.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff

namespace Hilbert16

private theorem norm_fst_component_le {I : Type*} [TopologicalSpace I]
    (w : BoundedContinuousFunction I (ℝ × ℝ)) :
    ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).compLeftContinuousBounded I w‖ ≤ ‖w‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg w)).2
  intro t
  exact (norm_fst_le (w t)).trans (w.norm_coe_le_norm t)

private theorem norm_snd_component_le {I : Type*} [TopologicalSpace I]
    (w : BoundedContinuousFunction I (ℝ × ℝ)) :
    ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).compLeftContinuousBounded I w‖ ≤ ‖w‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg w)).2
  intro t
  exact (norm_snd_le (w t)).trans (w.norm_coe_le_norm t)

private theorem opNorm_apply_le_div_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : X →L[ℝ] X) (f : X) {ell b u l : ℝ} (hl : 0 < l) (hu : l ≤ u) (hK : ‖K‖ ≤ 1 / u)
    (hf : ‖f‖ ≤ ell * b) : ‖K f‖ ≤ ell / l * b := by
  calc
    ‖K f‖ ≤ ‖K‖ * ‖f‖ := K.le_opNorm f
    _ ≤ (1 / u) * ‖f‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    _ ≤ (1 / l) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hl hu) (norm_nonneg _)
    _ ≤ (1 / l) * (ell * b) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = ell / l * b := by ring

private theorem norm_le_of_green_components {I : Type*} [TopologicalSpace I]
    (K₁ K₂ : BoundedContinuousFunction I ℝ →L[ℝ] BoundedContinuousFunction I ℝ)
    (f g : BoundedContinuousFunction I ℝ) (v : BoundedContinuousFunction I (ℝ × ℝ))
    (hv : ∀ t, v t = ((K₁ f) t, -(K₂ g) t)) {ell b u₁ u₂ l₁ l₂ : ℝ}
    (hell : 0 ≤ ell) (hb : 0 ≤ b) (hf : ‖f‖ ≤ ell * b) (hg : ‖g‖ ≤ ell * b)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hu₁ : l₁ ≤ u₁) (hu₂ : l₂ ≤ u₂)
    (hK₁ : ‖K₁‖ ≤ 1 / u₁) (hK₂ : ‖K₂‖ ≤ 1 / u₂) :
    ‖v‖ ≤ max (ell / l₁) (ell / l₂) * b := by
  have hq : 0 ≤ max (ell / l₁) (ell / l₂) :=
    le_trans (div_nonneg hell hl₁.le) (le_max_left _ _)
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hq hb)).2
  intro t
  rw [hv, Prod.norm_def, norm_neg]
  apply max_le
  · exact ((K₁ f).norm_coe_le_norm t).trans
      ((opNorm_apply_le_div_mul K₁ f hl₁ hu₁ hK₁ hf).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hb))
  · exact ((K₂ g).norm_coe_le_norm t).trans
      ((opNorm_apply_le_div_mul K₂ g hl₂ hu₂ hK₂ hg).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hb))

/-- The weighted Perron integral formulas determine a jointly smooth bounded-path
operator on the open parameter domain, with the stated quantitative path bound.

Source: §2.4, proof of `lem:dulac`, lines 265–267, expanded by the six-step proof
of G09A2B_WeightedPerronOperator. This is an agent expansion of the source omission.

The uniform bounds on joint iterated derivatives encode the bounds on all finite
mixed parameter/state derivatives. Restricting multilinear slots to coordinate
injections yields the mixed bounds. Conversely, expand each input into its two
coordinate components: the finitely many mixed terms bound the joint derivative.
Thus this encoding adds no hypothesis to the natural-language statement, and
matches the output of `Hilbert16.smallSmoothCutoff`. The bound may depend on the
compact parameter set and the finite derivative order.

The let-bound clamp `c` only extends a half-line path to real integration variables.
It is the identity on every integration domain used below. `S` and `F` are explicit
raw functions, not definitions with deferred data. `IntervalIntegrable` and
`IntegrableOn` for the scalar integrands assert their absolute integrability.
`Phi` is a total family, but all regularity, formula and uniqueness assertions are
restricted to `V`; arbitrary extensions outside `V` need not be unique.

The partial derivative in the scalar initial datum is the path `Phi p 1 0`, whose
pointwise exponential formula is included. `HasFDerivAt` at the zero path states
both existence and vanishing of the path derivative. Neither a positive weight nor
a contraction constant below one is required; in particular `beta = 0` is allowed.
The positivity of `lamLower + beta` follows from the stated lower-bound hypotheses.

Proof:

1. Let H=Set.Ici(0:R), B=BoundedContinuousFunction(H,R×R) and X=BoundedContinuousFunction(H,R).
Apply G09A2B1 to the given R and fixed beta. Its hypotheses are exactly the parent zero jets,
global ell-Lipschitz bound and compact-parameter mixed-derivative bounds. Obtain the explicit
smooth S_beta:V×B→B, S_beta(p,0)=0, global path Lipschitz constant ell and D_yS_beta(p,0)=0.
This is a sup-norm result, including beta=0.

2. Define P1,P2:B→X by coordinate evaluation, J1,J2:X→B by inserting the scalar path into the
corresponding coordinate and zero into the other, and J(f,g)=J1(f)+J2(g). Pointwise continuity
and the product max norm show all are linear and bounded: ||Pi y||≤||y||, ||Ji f||=||f||, and
||J(f,g)||=max(||f||,||g||). The last equality follows from pointwise bounds in one direction
and the two coordinate inequalities in the other. They are therefore existing-type continuous
linear maps and smooth. These elementary coordinate maps introduce no new mathematical notion or
custom path space.

3. Put c(p)=mu(p)-beta and d(p)=lam(p)+beta. The lower bounds give c(p)≥c_*=mu_*-beta>0 and
d(p)≥d_*=lam_*+beta>0. Apply G09A2B2 to obtain A_c,B_d as continuous linear operators on X,
smooth in their positive scalar arguments with norms ≤1/c and ≤1/d. Apply G09A2B3 to obtain
E_c(t)=exp(-c*t), smooth into X with norm 1. Composing these families with the given smooth
rates gives smooth parameter families on the original open V.

4. For p∈V, a∈R, y∈B define Phi(p,a,y)=J(a*E_(c(p))+A_(c(p))(P1(S_beta(p,y))),
-B_(d(p))(P2(S_beta(p,y)))). This formula constructs an actual element of B. Evaluating at t≥0
gives exactly the two stated Perron integrals with the negative sign in the second component.
The Green child proves absolute convergence of all these integrals. Operator evaluation
(L,f)↦L(f) is bounded bilinear since ||L(f)||≤||L||||f||; bounded bilinear maps are smooth, as
follows by expanding the increment and bounding its quadratic remainder. With smooth addition,
scalar multiplication, coordinate maps and the three child families, the formula proves joint C∞
on V×R×B. No statement about smooth dependence on beta is needed. Two B-valued maps with these
pointwise formulas agree by extensionality, which proves the asserted uniqueness; it does not
assert uniqueness of a fixed point.

5. At fixed p,a the initial terms cancel. The first coordinate difference has norm
≤(ell/c(p))*||y-z||≤(ell/c_*)*||y-z|| and the second ≤(ell/d(p))*||y-z||≤(ell/d_*)*||y-z||, by
coordinate contraction, the superposition Lipschitz bound and the Green norm bounds. The max-
norm identity from step 2 gives ||Phi(p,a,y)-Phi(p,a,z)||≤max(ell/c_*,ell/d_*)*||y-z||.
Positivity of the denominators and ell≥0 justify all comparisons. No restriction q_beta<1 has
been used.

6. S_beta(p,0)=0 and linearity of both Green operators imply Phi(p,a,0)=J1(a*E_(c(p))). Its norm
is |a|, in particular at most |a|, and Phi(p,0,0)=0. Differentiation in y with p,a fixed gives
the composition of the fixed linear Green/coordinate maps with D_yS_beta(p,y). At y=0 this
derivative is zero, independently of a. Differentiation in a of the affine initial term gives
the bounded path J1(E_(c(p))), whose value at t is (exp(-(mu(p)-beta)*t),0). These statements
also hold at ell=0 and beta=0.
-/
theorem weightedPerronOperator
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (V : Set Q) (hV : IsOpen V)
    (mu lam : Q → ℝ)
    (hmu : ContDiffOn ℝ ∞ mu V) (hlam : ContDiffOn ℝ ∞ lam V)
    (muLower lamLower : ℝ) (_hmuLower : 0 < muLower) (hlamLower : 0 < lamLower)
    (hmuBound : ∀ p ∈ V, muLower ≤ mu p) (hlamBound : ∀ p ∈ V, lamLower ≤ lam p)
    (R : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hR : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (V ×ˢ univ))
    (hRzero : ∀ p ∈ V, R p 0 = 0)
    (hRderiv : ∀ p ∈ V, fderiv ℝ (R p) 0 = 0)
    (ell : ℝ) (hell : 0 ≤ ell)
    (hRlip : ∀ p ∈ V, LipschitzWith ⟨ell, hell⟩ (R p))
    (hRbounds : ∀ K : Set Q, IsCompact K → K ⊆ V → ∀ n : ℕ,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ w : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (p, w)‖ ≤ M)
    (beta : ℝ) (hbeta : 0 ≤ beta) (hbetaMu : beta < muLower) :
    let I := Ici (0 : ℝ)
    let B := BoundedContinuousFunction I (ℝ × ℝ)
    let c : ℝ → I := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
    let S : Q → B → ℝ → ℝ × ℝ :=
      fun p y s ↦ Real.exp (beta * s) • R p (Real.exp (-beta * s) • y (c s))
    let F : Q → ℝ → B → I → ℝ × ℝ := fun p a y t ↦
      (Real.exp (-(mu p - beta) * (t : ℝ)) * a +
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-(mu p - beta) * ((t : ℝ) - s)) * (S p y s).1,
       -(∫ s in Ioi (t : ℝ),
          Real.exp (-(lam p + beta) * (s - (t : ℝ))) * (S p y s).2))
    let q := max (ell / (muLower - beta)) (ell / (lamLower + beta))
    ∃ Phi : Q → ℝ → B → B,
      (∀ p ∈ V, ∀ y : B, ∀ t : I,
        IntervalIntegrable
          (fun s ↦ Real.exp (-(mu p - beta) * ((t : ℝ) - s)) * (S p y s).1)
          volume 0 (t : ℝ) ∧
        IntegrableOn
          (fun s ↦ Real.exp (-(lam p + beta) * (s - (t : ℝ))) * (S p y s).2)
          (Ioi (t : ℝ))) ∧
      (∀ p ∈ V, ∀ a y t, Phi p a y t = F p a y t) ∧
      ContDiffOn ℝ ∞ (fun z : Q × (ℝ × B) ↦ Phi z.1 z.2.1 z.2.2) (V ×ˢ univ) ∧
      (∀ p ∈ V, ∀ a y z, ‖Phi p a y - Phi p a z‖ ≤ q * ‖y - z‖) ∧
      (∀ p ∈ V, ∀ a, ‖Phi p a 0‖ ≤ |a|) ∧
      (∀ p ∈ V, Phi p 0 0 = 0) ∧
      (∀ p ∈ V, ∀ a, HasFDerivAt (Phi p a) (0 : B →L[ℝ] B) (0 : B)) ∧
      (∀ p ∈ V,
        (∀ a y, HasDerivAt (fun b ↦ Phi p b y) (Phi p 1 0) a) ∧
        (∀ t : I, Phi p 1 0 t = (Real.exp (-(mu p - beta) * (t : ℝ)), 0))) ∧
      (∀ Psi : Q → ℝ → B → B,
        (∀ p ∈ V, ∀ a y t, Psi p a y t = F p a y t) →
        ∀ p ∈ V, ∀ a y, Psi p a y = Phi p a y) := by
  classical
  dsimp only
  let I := Ici (0 : ℝ)
  let B := BoundedContinuousFunction I (ℝ × ℝ)
  let X := BoundedContinuousFunction I ℝ
  let clamp : ℝ → I := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
  let Sraw : Q → B → ℝ → ℝ × ℝ := fun p y s ↦
    Real.exp (beta * s) • R p (Real.exp (-beta * s) • y (clamp s))
  let c : Q → ℝ := fun p ↦ mu p - beta
  let d : Q → ℝ := fun p ↦ lam p + beta
  let q := max (ell / (muLower - beta)) (ell / (lamLower + beta))
  have hc0 : 0 < muLower - beta := sub_pos.mpr hbetaMu
  have hd0 : 0 < lamLower + beta := add_pos_of_pos_of_nonneg hlamLower hbeta
  have hc : ∀ p ∈ V, 0 < c p := fun p hp ↦
    lt_of_lt_of_le hc0 (sub_le_sub_right (hmuBound p hp) beta)
  have hd : ∀ p ∈ V, 0 < d p := fun p hp ↦ lt_of_lt_of_le hd0 (add_le_add (hlamBound p hp) le_rfl)
  obtain ⟨T, hTval, hTsm, hTzero, hTlip, hTder, _⟩ :=
    weightedSuperposition V hV R hR hRzero hRderiv ell hell hRlip hRbounds beta hbeta
  obtain ⟨A, D, hInt, hGreen, hAsm, hDsm, _, _, hGreenNorm, _⟩ :=
    exponentialGreenOperators
  obtain ⟨E, hEval, hEsm, _, _, hEnorm, _, hEder, _, _⟩ := exponentialInitialPath
  let P1 : B →L[ℝ] X := (ContinuousLinearMap.fst ℝ ℝ ℝ).compLeftContinuousBounded I
  let P2 : B →L[ℝ] X := (ContinuousLinearMap.snd ℝ ℝ ℝ).compLeftContinuousBounded I
  let J1 : X →L[ℝ] B := (ContinuousLinearMap.inl ℝ ℝ ℝ).compLeftContinuousBounded I
  let J2 : X →L[ℝ] B := (ContinuousLinearMap.inr ℝ ℝ ℝ).compLeftContinuousBounded I
  let L : Q → B →L[ℝ] B := fun p ↦
    J1 ∘L (A (c p) ∘L P1) - J2 ∘L (D (d p) ∘L P2)
  let Phi : Q → ℝ → B → B := fun p a y ↦ J1 (a • E (c p)) + L p (T p y)
  have hJ1 : ∀ f : X, ‖J1 f‖ ≤ ‖f‖ := by
    intro f
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
    intro t
    change ‖(f t, (0 : ℝ))‖ ≤ ‖f‖
    simpa using f.norm_coe_le_norm t
  have hLval : ∀ p w t, L p w t = ((A (c p) (P1 w)) t, -(D (d p) (P2 w)) t) := by
    intro p w t
    change ((A (c p) (P1 w) t, (0 : ℝ)) - (0, D (d p) (P2 w) t)) = _
    simp
  have hPhi0 : ∀ p ∈ V, ∀ a, Phi p a 0 = J1 (a • E (c p)) := by
    intro p hp a
    simp [Phi, hTzero p hp]
  have hLsm : ContDiffOn ℝ ∞ L V := by
    have hac : ContDiffOn ℝ ∞ (fun p ↦ A (c p)) V :=
      hAsm.comp (hmu.sub contDiffOn_const) (fun p hp ↦ hc p hp)
    have hdd : ContDiffOn ℝ ∞ (fun p ↦ D (d p)) V :=
      hDsm.comp (hlam.add contDiffOn_const) (fun p hp ↦ hd p hp)
    exact (contDiffOn_const.clm_comp (hac.clm_comp contDiffOn_const)).sub
      (contDiffOn_const.clm_comp (hdd.clm_comp contDiffOn_const))
  have hPhism : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × B) ↦ Phi z.1 z.2.1 z.2.2)
      (V ×ˢ univ) := by
    have hec : ContDiffOn ℝ ∞ (fun p ↦ E (c p)) V :=
      hEsm.comp (hmu.sub contDiffOn_const) (fun p hp ↦ hc p hp)
    have he : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × B) ↦ E (c z.1)) (V ×ˢ univ) :=
      hec.comp contDiffOn_fst (fun z hz ↦ hz.1)
    have ht : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × B) ↦ T z.1 z.2.2) (V ×ˢ univ) :=
      hTsm.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd) (fun z hz ↦ ⟨hz.1, mem_univ _⟩)
    have hl : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × B) ↦ L z.1) (V ×ˢ univ) :=
      hLsm.comp contDiffOn_fst (fun z hz ↦ hz.1)
    exact (J1.contDiff.comp_contDiffOn (contDiffOn_snd.fst.smul he)).add (hl.clm_apply ht)
  have hTclamp : ∀ p ∈ V, ∀ y s, 0 ≤ s → T p y (clamp s) = Sraw p y s := by
    intro p hp y s hs
    rw [hTval p hp]
    simp [Sraw, clamp, max_eq_right hs]
  have hIntegrals : ∀ p ∈ V, ∀ y : B, ∀ t : I,
      IntervalIntegrable (fun s ↦ Real.exp (-c p * ((t : ℝ) - s)) * (Sraw p y s).1)
        volume 0 (t : ℝ) ∧
      IntegrableOn (fun s ↦ Real.exp (-d p * (s - (t : ℝ))) * (Sraw p y s).2)
        (Ioi (t : ℝ)) := by
    intro p hp y t
    have h1 := (hInt 0 (c p) (hc p hp) (P1 (T p y)) t).1
    have h2 := (hInt 0 (d p) (hd p hp) (P2 (T p y)) t).2
    simp only [pow_zero, one_mul] at h1 h2
    constructor
    · apply h1.congr
      intro s hs
      have hs0 : 0 ≤ s := ((uIoc_of_le (show (0 : ℝ) ≤ t from t.property)) ▸ hs).1.le
      change Real.exp (-c p * ((t : ℝ) - s)) * (T p y (clamp s)).1 = _
      rw [hTclamp p hp y s hs0]
    · apply h2.congr_fun _ measurableSet_Ioi
      intro s hs
      have hs0 : 0 ≤ s := t.property.trans (le_of_lt hs)
      change Real.exp (-d p * (s - (t : ℝ))) * (T p y (clamp s)).2 = _
      rw [hTclamp p hp y s hs0]
  have hFormula : ∀ p ∈ V, ∀ a y t, Phi p a y t =
      (Real.exp (-c p * (t : ℝ)) * a +
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-c p * ((t : ℝ) - s)) * (Sraw p y s).1,
       -(∫ s in Ioi (t : ℝ), Real.exp (-d p * (s - (t : ℝ))) * (Sraw p y s).2)) := by
    intro p hp a y t
    have h1 := (hGreen (c p) (hc p hp) (P1 (T p y)) t).1
    have h2 := (hGreen (d p) (hd p hp) (P2 (T p y)) t).2
    simp only [pow_zero, one_mul] at h1 h2
    have hi1 : A (c p) (P1 (T p y)) t =
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-c p * ((t : ℝ) - s)) * (Sraw p y s).1 := by
      rw [h1]
      apply intervalIntegral.integral_congr
      intro s hs
      have hs0 : 0 ≤ s := ((uIcc_of_le (show (0 : ℝ) ≤ t from t.property)) ▸ hs).1
      change Real.exp (-c p * ((t : ℝ) - s)) * (T p y (clamp s)).1 = _
      rw [hTclamp p hp y s hs0]
    have hi2 : D (d p) (P2 (T p y)) t =
        ∫ s in Ioi (t : ℝ), Real.exp (-d p * (s - (t : ℝ))) * (Sraw p y s).2 := by
      rw [h2]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hs0 : 0 ≤ s := t.property.trans (le_of_lt hs)
      change Real.exp (-d p * (s - (t : ℝ))) * (T p y (clamp s)).2 = _
      rw [hTclamp p hp y s hs0]
    change (J1 (a • E (c p))) t + (L p (T p y)) t = _
    rw [hLval]
    change (a * E (c p) t, (0 : ℝ)) + _ = _
    rw [hEval _ (hc p hp), hi1, hi2]
    simp [mul_comm]
  have hLbound : ∀ p ∈ V, ∀ w : B, ∀ b : ℝ, 0 ≤ b → ‖w‖ ≤ ell * b → ‖L p w‖ ≤ q * b := by
    intro p hp w b hb hw
    exact norm_le_of_green_components (A (c p)) (D (d p)) (P1 w) (P2 w) _ (hLval p w) hell hb
      ((norm_fst_component_le w).trans hw) ((norm_snd_component_le w).trans hw) hc0 hd0
      (sub_le_sub_right (hmuBound p hp) beta) (add_le_add (hlamBound p hp) le_rfl)
      (hGreenNorm _ (hc p hp)).1 (hGreenNorm _ (hd p hp)).2
  refine ⟨Phi, hIntegrals, hFormula, hPhism, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp a y z
    have heq : Phi p a y - Phi p a z = L p (T p y - T p z) := by
      simp only [Phi, map_sub]
      abel
    rw [heq]
    exact hLbound p hp _ _ (norm_nonneg _) (hTlip p hp y z)
  · intro p hp a
    rw [hPhi0 p hp]
    exact (hJ1 _).trans_eq (by rw [norm_smul, hEnorm _ (hc p hp), mul_one, Real.norm_eq_abs])
  · intro p hp
    simp [hPhi0 p hp]
  · intro p hp a
    have hh := ((L p).hasFDerivAt.comp (0 : B) (hTder p hp)).const_add (J1 (a • E (c p)))
    change HasFDerivAt (fun y : B ↦ J1 (a • E (c p)) + L p (T p y))
      (0 : B →L[ℝ] B) (0 : B)
    simpa only [ContinuousLinearMap.comp_zero, Function.comp_def] using hh
  · intro p hp
    constructor
    · intro a y
      have hh := (J1.hasFDerivAt.comp_hasDerivAt a (hEder _ (hc p hp) a)).add_const (L p (T p y))
      simpa [Phi, hTzero p hp] using hh
    · intro t
      rw [hPhi0 p hp]
      simp only [one_smul]
      change ((E (c p)) t, (0 : ℝ)) = _
      rw [hEval _ (hc p hp)]
  · intro Psi hPsi p hp a y
    apply BoundedContinuousFunction.ext
    intro t
    exact (hPsi p hp a y t).trans (hFormula p hp a y t).symm

end Hilbert16
