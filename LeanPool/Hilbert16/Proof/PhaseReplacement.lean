/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.Template
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.FiniteSimpleZeroStability
public import LeanPool.Hilbert16.Proof.Analysis.PhaseReplacementBound

/-!
# Replacing the linear negative phase by a third exponential frequency

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.1 lines 289–303,
with the template of §1.2 lines 90–95. DAG node: `C01_PhaseReplacement`.

The input is the existing `Hilbert16.template`, with arbitrary real outer coefficients.
All auxiliary formulas are local bindings in the theorem. In particular no second global
phase evaluator or simple-root predicate is introduced. A downstream caller can unfold
`OuterTransport.phase` and specialize the local real parameter to a rational coercion;
this module does not import that caller or depend on any compiler construction.

The positive integer translation is chosen before the frequency. The uniform estimates
hold for all sufficiently small positive REAL frequencies, and a rational is chosen only
at the end. All first derivatives are ordinary ambient derivatives. Analyticity holds on
the whole real line for each fixed positive frequency, including neighborhoods of the
endpoints of the compact estimation interval.
-/

@[expose] public section

namespace Hilbert16.PhaseReplacement

open Set
open scoped BigOperators

private theorem normalize_translated_template {N : ℕ} (a γ : ℝ)
    (α b : Fin N → ℝ) (ell : ℕ) (u : ℝ) :
    let bt : Fin N → ℝ := fun i ↦ -b i * Real.exp (-(ell : ℝ))
    let ct : Fin N → ℝ := fun i ↦ -b i * Real.exp (ell : ℝ)
    let A : ℝ → ℝ := fun u ↦ γ + ∑ i : Fin N, α i * Real.exp (bt i * Real.exp u)
    let B : ℝ → ℝ := fun u ↦ γ + ∑ i : Fin N, α i * Real.exp (ct i * Real.exp (-u))
    let H : ℝ → ℝ := fun u ↦
      Real.exp (-a * (u - (ell : ℝ))) * template N a γ α b (u - (ell : ℝ))
    H u = A u - Real.exp (2 * a * (ell : ℝ)) * Real.exp (-2 * a * u) * B u := by
  let bt : Fin N → ℝ := fun i ↦ -b i * Real.exp (-(ell : ℝ))
  let ct : Fin N → ℝ := fun i ↦ -b i * Real.exp (ell : ℝ)
  let A : ℝ → ℝ := fun u ↦ γ + ∑ i : Fin N, α i * Real.exp (bt i * Real.exp u)
  let B : ℝ → ℝ := fun u ↦ γ + ∑ i : Fin N, α i * Real.exp (ct i * Real.exp (-u))
  let H : ℝ → ℝ := fun u ↦
    Real.exp (-a * (u - (ell : ℝ))) * template N a γ α b (u - (ell : ℝ))
  change H u = A u - Real.exp (2 * a * (ell : ℝ)) * Real.exp (-2 * a * u) * B u
  have hexp (x y : ℝ) : Real.exp x * Real.exp y = Real.exp (x + y) :=
    (Real.exp_add x y).symm
  have hplus : Real.exp (u - (ell : ℝ)) = Real.exp (-(ell : ℝ)) * Real.exp u := by
    rw [hexp]; congr 1; ring
  have hminus : Real.exp (-(u - (ell : ℝ))) =
      Real.exp (ell : ℝ) * Real.exp (-u) := by
    rw [hexp]; congr 1; ring
  have hfac : Real.exp (2 * a * (ell : ℝ)) * Real.exp (-2 * a * u) =
      Real.exp (-a * (u - (ell : ℝ))) * Real.exp (-a * (u - (ell : ℝ))) := by
    rw [hexp, hexp]; congr 1; ring
  have cancel : Real.exp (-a * (u - (ell : ℝ))) *
      Real.exp (a * (u - (ell : ℝ))) = 1 := by
    rw [hexp]; convert Real.exp_zero using 2; ring
  have term (i : Fin N) :
      Real.exp (-a * (u - (ell : ℝ))) *
        (Real.exp (a * (u - (ell : ℝ)) - b i * Real.exp (u - (ell : ℝ))) -
         Real.exp (-a * (u - (ell : ℝ)) - b i * Real.exp (-(u - (ell : ℝ))))) =
        Real.exp (bt i * Real.exp u) -
          Real.exp (2 * a * (ell : ℝ)) * Real.exp (-2 * a * u) *
            Real.exp (ct i * Real.exp (-u)) := by
    have h1 : Real.exp (-a * (u - (ell : ℝ))) *
        Real.exp (a * (u - (ell : ℝ)) - b i * Real.exp (u - (ell : ℝ))) =
        Real.exp (bt i * Real.exp u) := by
      rw [hexp, hplus]
      congr 1
      dsimp [bt]
      ring
    have h2 : Real.exp (-a * (u - (ell : ℝ))) *
        Real.exp (-a * (u - (ell : ℝ)) - b i * Real.exp (-(u - (ell : ℝ)))) =
        Real.exp (2 * a * (ell : ℝ)) * Real.exp (-2 * a * u) *
          Real.exp (ct i * Real.exp (-u)) := by
      rw [hexp (-a * (u - (ell : ℝ)))
        (-a * (u - (ell : ℝ)) - b i * Real.exp (-(u - (ell : ℝ)))),
        hminus, hexp (2 * a * (ell : ℝ)) (-2 * a * u),
        hexp (2 * a * (ell : ℝ) + -2 * a * u) (ct i * Real.exp (-u))]
      congr 1
      dsimp [ct]
      ring
    calc
      _ = Real.exp (-a * (u - (ell : ℝ))) *
            Real.exp (a * (u - (ell : ℝ)) - b i * Real.exp (u - (ell : ℝ))) -
          Real.exp (-a * (u - (ell : ℝ))) *
            Real.exp (-a * (u - (ell : ℝ)) - b i * Real.exp (-(u - (ell : ℝ)))) := by ring
      _ = _ := by rw [h1, h2]
  have pure : Real.exp (-a * (u - (ell : ℝ))) *
      (Real.exp (a * (u - (ell : ℝ))) - Real.exp (-a * (u - (ell : ℝ)))) =
      1 - Real.exp (2 * a * (ell : ℝ)) * Real.exp (-2 * a * u) := by
    calc
      _ = Real.exp (-a * (u - (ell : ℝ))) * Real.exp (a * (u - (ell : ℝ))) -
          Real.exp (-a * (u - (ell : ℝ))) * Real.exp (-a * (u - (ell : ℝ))) := by ring
      _ = _ := by rw [cancel, hfac]
  dsimp only [H, A, B]
  unfold template
  rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum, add_sub_add_comm]
  congr 1
  · calc
      _ = γ * (Real.exp (-a * (u - (ell : ℝ))) *
          (Real.exp (a * (u - (ell : ℝ))) - Real.exp (-a * (u - (ell : ℝ))))) := by ring
      _ = _ := by rw [pure]; ring
  · rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = α i * (Real.exp (-a * (u - (ell : ℝ))) *
          (Real.exp (a * (u - (ell : ℝ)) - b i * Real.exp (u - (ell : ℝ))) -
            Real.exp (-a * (u - (ell : ℝ)) - b i * Real.exp (-(u - (ell : ℝ)))))) := by ring
      _ = _ := by rw [term]; ring

private theorem exists_positive_translation {R : ℕ} (z : Fin R → ℝ) :
    ∃ ell : ℕ, 0 < ell ∧ ∀ i, |z i| < (ell : ℝ) := by
  obtain ⟨ell, hell⟩ := exists_nat_gt (1 + ∑ i : Fin R, |z i|)
  have hs : 0 ≤ ∑ i : Fin R, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨ell, by exact_mod_cast (show (0 : ℝ) < ell by linarith), ?_⟩
  intro i
  have hi : |z i| ≤ ∑ j : Fin R, |z j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
  linarith

private theorem phase_expansion {N : ℕ} (a γ ell t u A : ℝ) (α ct : Fin N → ℝ) :
    A - Real.exp (2 * a * ell - 2 * a * (Real.exp (t * u) - 1) / t) *
        (γ + ∑ i : Fin N, α i * Real.exp (ct i * Real.exp (-u))) =
      A + -γ * Real.exp (2 * a * ell - -2 * a / t) *
          Real.exp (-2 * a / t * Real.exp (t * u)) +
        ∑ i : Fin N, -α i * Real.exp (2 * a * ell - -2 * a / t) *
          Real.exp (-2 * a / t * Real.exp (t * u) + ct i * Real.exp (-u)) := by
  have he : Real.exp (2 * a * ell - -2 * a / t) *
      Real.exp (-2 * a / t * Real.exp (t * u)) =
      Real.exp (2 * a * ell - 2 * a * (Real.exp (t * u) - 1) / t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : -γ * Real.exp (2 * a * ell - -2 * a / t) *
      Real.exp (-2 * a / t * Real.exp (t * u)) =
      -Real.exp (2 * a * ell - 2 * a * (Real.exp (t * u) - 1) / t) * γ := by
    rw [mul_assoc, he]; ring
  have hs (i : Fin N) : -α i * Real.exp (2 * a * ell - -2 * a / t) *
      Real.exp (-2 * a / t * Real.exp (t * u) + ct i * Real.exp (-u)) =
      -Real.exp (2 * a * ell - 2 * a * (Real.exp (t * u) - 1) / t) *
        (α i * Real.exp (ct i * Real.exp (-u))) := by
    rw [Real.exp_add, ← mul_assoc, mul_assoc (-α i), he]; ring
  simp_rw [hc, hs]
  rw [← Finset.mul_sum]
  ring

/-- Translation, quantitative C¹ phase replacement, and persistence at a rational frequency.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.1 lines 291–303.
This is the complete statement of DAG node `C01_PhaseReplacement`.

The first conjunct supplies a positive natural translation, even when `R = 0`. The rest
holds for EVERY positive natural translation exceeding all selected absolute root values.
`Htilde` is the original template times a positive factor after translation. `ψ` is the
normalized phase formula; the displayed identity identifies it with the source's four
groups of signed exponential terms and retains the exact coefficients `δ`, `γminus`, `β`.

The two uniform bounds use the same positive constant `C` and a common frequency threshold.
The following epsilon clause states the resulting one-sided C¹ convergence explicitly.
The intervals `[l i, r i]` are disjoint, contained in `(0,U)`, and contain the original
translated roots strictly inside. For every sufficiently small positive real frequency
there is one simple root in each interval, and no other root in that interval. The final
clause chooses a positive rational frequency below any prescribed positive upper bound.
It does not assert that there are no additional roots outside the selected intervals.

Natural-language proof (the eight steps of this node):

1. The finite nonnegative sum `S = ∑ i, |z i|` bounds each absolute root value.
   Apply `exists_nat_gt` to `1+S`, obtaining a positive natural `ell` exceeding all
   of them. For any such `ell`, put `p i = z i + ell` and `U = 2*ell`. Then
   `0 < p i < U`, and translation preserves injectivity. The template and `Htilde`
   are analytic by analytic composition, finite sums and products of the exponential.
   At `p i`, the product rule leaves only `exp(-a*z i) * H'(z i)`, because `H(z i)=0`.
   The exponential factor is positive, so each translated zero is simple.

2. Expand `exp(-a*(u-ell))*H(u-ell)`. The identity `exp(x+y)=exp(x)*exp(y)`
   gives `btilde i=-b i*exp(-ell)` and `ctilde i=-b i*exp(ell)`, both negative,
   and the normalized expression `A(u)-exp(2*a*ell)*exp(-2*a*u)*B(u)`.
   For fixed `theta>0` put `q_theta(u)=(exp(theta*u)-1)/theta` and
   `E_theta(u)=exp(-2*a*q_theta(u))`. The identity
   `exp(-δ)*exp(δ*exp(theta*u))=exp(-2*a*(exp(theta*u)-1)/theta)`
   identifies the four-term-group formula with `ψ=A-exp(2*a*ell)*E_theta*B`.
   All coefficients retain their source signs, even when `γ` or an `α i` is negative.

3. If `0<theta≤1/U` and `0≤u≤U`, then `|theta*u|≤1`. Apply
   `Real.abs_exp_sub_one_sub_id_le` and divide by positive theta to obtain
   `|q_theta(u)-u|≤theta*u²≤theta*U²`. Differentiating with theta fixed gives
   `q_theta'(u)=exp(theta*u)`. `Real.abs_exp_sub_one_le` then yields
   `|q_theta'(u)-1|≤2*theta*U`. Also `q_theta(u)≥0` by monotonicity of exp.
   This includes `u=0` without division by u. The source's sharper Taylor constant
   is unnecessary: this local Mathlib remainder bound gives the same limit.

4. Put `E_0(u)=exp(-2*a*u)` explicitly, rather than substituting zero into a quotient.
   Both `E_theta` and `E_0` lie in `(0,1]` on `[0,U]`. Impose also
   `theta≤1/(2*a*U²)`. Then `D=-2*a*(q_theta(u)-u)` satisfies `|D|≤1`.
   Factor `E_theta-E_0=E_0*(exp D-1)` and use the linear exponential remainder
   to get `|E_theta-E_0|≤c0*theta`, where `c0=4*a*U²`.
   The chain rule gives `E_theta'=-2*a*exp(theta*u)*E_theta` and `E_0'=-2*a*E_0`.
   Split their difference using
   `exp(theta*u)*E_theta-E_0=(exp(theta*u)-1)*E_theta+(E_theta-E_0)`.
   Hence `|E_theta'-E_0'|≤c1*theta`, where `c1=4*a*U+8*a²*U²`.

5. Set `B0=|γ|+∑ i, |α i|` and `B1=∑ i, |α i|*b i*exp(ell)`.
   Since `ctilde i<0`, every `exp(ctilde i*exp(-u))` lies in `(0,1]`, so `|B|≤B0`.
   Its summand's derivative is
   `α i*(-ctilde i)*exp(-u)*exp(ctilde i*exp(-u))`. On `[0,U]` also `exp(-u)≤1`,
   giving `|B'|≤B1`. Subtract the normalized expressions from step 2; their A terms
   cancel exactly. The value error is at most `exp(2*a*ell)*B0*c0*theta`, and by
   the product rule the derivative error is at most
   `exp(2*a*ell)*(B0*c1+B1*c0)*theta`. Thus a common positive constant is
   `C=1+exp(2*a*ell)*(B0*(c0+c1)+B1*c0)`, with
   `theta_bar=min(1/U,1/(2*a*U²))>0`. Both normalized formulas are analytic in u
   for each fixed positive theta. No separate bound on the potentially diverging
   coefficients `γminus` and `β` is used; their exponential cancellation is exact.

6. For any `ε>0`, choose the positive threshold
   `min(theta_bar, ε/(2*C))`. At every smaller positive theta both uniform errors
   are bounded by `C*theta<ε/2<ε`. This proves the explicit C¹ convergence clause.
   All constants depend only on the fixed translation and template, not on theta.

7. Apply `C07_FiniteSimpleZeroStability` to `Htilde` on the nondegenerate compact
   `[0,U]` and the injective family `p`. Step 1 supplies all interior root and derivative
   hypotheses, and analyticity supplies C¹ regularity on a neighborhood. Obtain disjoint
   closed brackets containing the roots in their interiors and a tolerance `εstab>0`.
   Choose `theta_root=min(theta_bar, εstab/(2*C))`. Steps 5–6 give the required
   uniform value and derivative errors for every `0<theta<theta_root`.
   The stability argument preserves nonzero endpoint signs and a constant nonzero
   derivative sign in each bracket. IVT gives an interior zero; monotonicity gives
   uniqueness on the closed bracket and the derivative bound gives simplicity.
   Choose these zeros simultaneously. Disjointness makes their finite selection
   injective. For `R=0`, take empty endpoint and root functions and any stability tolerance.

8. Given `eta>0`, apply `exists_rat_btwn` to the interval
   `(0,min(theta_root,eta))`. Its positive length gives a rational theta whose real
   coercion lies below both bounds. Apply step 7 to this one real frequency, obtaining
   all R simple positive roots together. Their bracket membership implies membership
   in `(0,U)`. The same reasoning works for arbitrarily small eta.

Edge cases: `R=0` has no root or bracket constraints. All-zero outer coefficients can
only meet a positive-R hypothesis if a nonzero derivative exists, so no roots of the zero
function are invented. Repeated `b i` are allowed. The source hypotheses `N≥1`, `a>0`
and `b i>0` are retained. The formula at theta zero is not asserted to equal its limit.
-/
theorem phase_replacement (N R : ℕ) (a γ : ℝ) (α b : Fin N → ℝ)
    (_hN : 1 ≤ N) (ha : 0 < a) (hb : ∀ i, 0 < b i)
    (z : Fin R → ℝ) (hz : Function.Injective z)
    (hroot : ∀ i, template N a γ α b (z i) = 0 ∧
      deriv (template N a γ α b) (z i) ≠ 0) :
    (∃ ell : ℕ, 0 < ell ∧ ∀ i, |z i| < (ell : ℝ)) ∧
    ∀ ell : ℕ, 0 < ell → (∀ i, |z i| < (ell : ℝ)) →
      let U : ℝ := 2 * (ell : ℝ)
      let btilde : Fin N → ℝ := fun i ↦ -b i * Real.exp (-(ell : ℝ))
      let ctilde : Fin N → ℝ := fun i ↦ -b i * Real.exp (ell : ℝ)
      let A : ℝ → ℝ := fun u ↦ γ + ∑ i : Fin N, α i * Real.exp (btilde i * Real.exp u)
      let B : ℝ → ℝ := fun u ↦ γ + ∑ i : Fin N, α i * Real.exp (ctilde i * Real.exp (-u))
      let Htilde : ℝ → ℝ := fun u ↦
        Real.exp (-a * (u - (ell : ℝ))) * template N a γ α b (u - (ell : ℝ))
      let ψ : ℝ → ℝ → ℝ := fun theta u ↦
        A u - Real.exp (2 * a * (ell : ℝ) -
          2 * a * (Real.exp (theta * u) - 1) / theta) * B u
      let δ : ℝ → ℝ := fun theta ↦ -2 * a / theta
      let γminus : ℝ → ℝ := fun theta ↦ -γ * Real.exp (2 * a * (ell : ℝ) - δ theta)
      let β : ℝ → Fin N → ℝ := fun theta i ↦
        -α i * Real.exp (2 * a * (ell : ℝ) - δ theta)
      let p : Fin R → ℝ := fun i ↦ z i + (ell : ℝ)
      (∀ i, btilde i < 0 ∧ ctilde i < 0) ∧
      AnalyticOnNhd ℝ Htilde univ ∧
      (∀ u : ℝ, Htilde u =
        A u - Real.exp (2 * a * (ell : ℝ)) * Real.exp (-2 * a * u) * B u) ∧
      Function.Injective p ∧
      (∀ i, p i ∈ Ioo 0 U ∧ Htilde (p i) = 0 ∧
        deriv Htilde (p i) = Real.exp (-a * z i) * deriv (template N a γ α b) (z i) ∧
        deriv Htilde (p i) ≠ 0) ∧
      (∀ theta : ℝ, 0 < theta →
        AnalyticOnNhd ℝ (ψ theta) univ ∧
        ∀ u : ℝ, ψ theta u = A u + γminus theta * Real.exp (δ theta * Real.exp (theta * u)) +
          ∑ i : Fin N, β theta i *
            Real.exp (δ theta * Real.exp (theta * u) + ctilde i * Real.exp (-u))) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ theta_bar : ℝ, 0 < theta_bar ∧
        ∀ theta : ℝ, 0 < theta → theta ≤ theta_bar → ∀ u ∈ Icc 0 U,
          |ψ theta u - Htilde u| ≤ C * theta ∧
          |deriv (ψ theta) u - deriv Htilde u| ≤ C * theta) ∧
      (∀ ε : ℝ, 0 < ε → ∃ theta₀ : ℝ, 0 < theta₀ ∧
        ∀ theta : ℝ, 0 < theta → theta < theta₀ → ∀ u ∈ Icc 0 U,
          |ψ theta u - Htilde u| < ε ∧
          |deriv (ψ theta) u - deriv Htilde u| < ε) ∧
      ∃ l r : Fin R → ℝ,
        (∀ i, Icc (l i) (r i) ⊆ Ioo 0 U ∧ p i ∈ Ioo (l i) (r i)) ∧
        Pairwise (fun i j ↦ Disjoint (Icc (l i) (r i)) (Icc (l j) (r j))) ∧
        ∃ theta_root : ℝ, 0 < theta_root ∧
          (∀ theta : ℝ, 0 < theta → theta < theta_root →
            ∃ w : Fin R → ℝ, Function.Injective w ∧
              ∀ i, w i ∈ Ioo (l i) (r i) ∧ ψ theta (w i) = 0 ∧
                deriv (ψ theta) (w i) ≠ 0 ∧
                ∀ u ∈ Icc (l i) (r i), ψ theta u = 0 → u = w i) ∧
          (∀ eta : ℝ, 0 < eta → ∃ theta : ℚ,
            0 < theta ∧ (theta : ℝ) < eta ∧ (theta : ℝ) < theta_root ∧
            ∃ w : Fin R → ℝ, Function.Injective w ∧
              ∀ i, w i ∈ Ioo (l i) (r i) ∧ w i ∈ Ioo 0 U ∧
                ψ (theta : ℝ) (w i) = 0 ∧ deriv (ψ (theta : ℝ)) (w i) ≠ 0) := by
  classical
  refine ⟨exists_positive_translation z, ?_⟩
  intro ell hell hzell
  dsimp only
  let U : ℝ := 2 * (ell : ℝ)
  let bt : Fin N → ℝ := fun i ↦ -b i * Real.exp (-(ell : ℝ))
  let ct : Fin N → ℝ := fun i ↦ -b i * Real.exp (ell : ℝ)
  let A : ℝ → ℝ := fun u ↦ γ + ∑ i : Fin N, α i * Real.exp (bt i * Real.exp u)
  let B : ℝ → ℝ := fun u ↦ γ + ∑ i : Fin N, α i * Real.exp (ct i * Real.exp (-u))
  let H : ℝ → ℝ := fun u ↦
    Real.exp (-a * (u - (ell : ℝ))) * template N a γ α b (u - (ell : ℝ))
  let ψ : ℝ → ℝ → ℝ := fun t u ↦
    A u - Real.exp (2 * a * (ell : ℝ) - 2 * a * (Real.exp (t * u) - 1) / t) * B u
  let p : Fin R → ℝ := fun i ↦ z i + (ell : ℝ)
  have hU : 0 < U := mul_pos (by norm_num) (by exact_mod_cast hell)
  have hTA : AnalyticOnNhd ℝ (template N a γ α b) univ := by
    intro x _
    unfold template
    fun_prop
  have hHA : AnalyticOnNhd ℝ H univ := by
    intro x _
    exact ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).rexp).mul
      ((hTA _ (mem_univ _)).comp (analyticAt_id.sub analyticAt_const))
  have hAA : AnalyticOnNhd ℝ A univ := by
    intro x _
    dsimp [A]
    fun_prop
  have hBA : AnalyticOnNhd ℝ B univ := by
    intro x _
    dsimp [B]
    fun_prop
  have hψA (t : ℝ) : AnalyticOnNhd ℝ (ψ t) univ := by
    intro x _
    dsimp [ψ]
    apply (hAA x (mem_univ _)).sub
    apply AnalyticAt.mul _ (hBA x (mem_univ _))
    fun_prop
  have hnorm (u : ℝ) : H u =
      A u - Real.exp (2 * a * (ell : ℝ)) * Real.exp (-2 * a * u) * B u :=
    normalize_translated_template a γ α b ell u
  have hp : Function.Injective p := by
    intro i j hij
    apply hz
    exact add_right_cancel hij
  have hproot (i : Fin R) : p i ∈ Ioo 0 U ∧ H (p i) = 0 ∧
      deriv H (p i) = Real.exp (-a * z i) * deriv (template N a γ α b) (z i) ∧
      deriv H (p i) ≠ 0 := by
    have hi := abs_lt.mp (hzell i)
    have hpz : p i - (ell : ℝ) = z i := by dsimp [p]; ring
    have hd : HasDerivAt H
        (Real.exp (-a * z i) * deriv (template N a γ α b) (z i)) (p i) := by
      have ht := ((hTA (p i - (ell : ℝ)) (mem_univ _)).differentiableAt.hasDerivAt).comp (p i)
        ((hasDerivAt_id (p i)).sub_const (ell : ℝ))
      have he := (((hasDerivAt_id (p i)).sub_const (ell : ℝ)).const_mul (-a)).exp
      convert he.mul ht using 1
      · rfl
      · simp only [Function.comp_apply, id_eq, hpz, (hroot i).1,
          mul_zero, zero_add, mul_one]
    refine ⟨⟨by dsimp [p]; linarith, by dsimp [p, U]; linarith⟩, ?_, hd.deriv, ?_⟩
    · simp only [H, hpz, (hroot i).1, mul_zero]
    · rw [hd.deriv]
      exact mul_ne_zero (Real.exp_ne_zero _) (hroot i).2
  refine ⟨(fun i ↦ ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos (hb i)) (Real.exp_pos _),
    mul_neg_of_neg_of_pos (neg_neg_of_pos (hb i)) (Real.exp_pos _)⟩),
    hHA, hnorm, hp, hproot, ?_, ?_⟩
  · intro t ht
    exact ⟨hψA t, fun u ↦ phase_expansion a γ (ell : ℝ) t u (A u) α ct⟩
  have hbound := Hilbert16.phaseReplacement_bound a (2 * a * (ell : ℝ)) U ha hU
    A B hAA.contDiff hBA.contDiff
  have hHeq : H = fun u ↦ A u -
      Real.exp (2 * a * (ell : ℝ)) * Real.exp (-2 * a * u) * B u := funext hnorm
  change ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ,
    0 < t → t ≤ t₀ → ∀ u ∈ Icc 0 U, |ψ t u - _| ≤ C * t ∧
      |deriv (ψ t) u - _| ≤ C * t at hbound
  rw [← hHeq] at hbound
  simp_rw [← hnorm] at hbound
  refine ⟨hbound, ?_⟩
  obtain ⟨C, hC, tbar, htbar, hbnd⟩ := hbound
  have heps : ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t < t₀ → ∀ u ∈ Icc 0 U,
        |ψ t u - H u| < ε ∧ |deriv (ψ t) u - deriv H u| < ε := by
    intro ε hε
    refine ⟨min tbar (ε / C), lt_min htbar (div_pos hε hC), ?_⟩
    intro t ht hlt u hu
    have hsmall : C * t < ε := by
      have := (lt_div_iff₀ hC).mp (lt_of_lt_of_le hlt (min_le_right _ _))
      linarith
    have hb' := hbnd t ht (le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))) u hu
    exact ⟨hb'.1.trans_lt hsmall, hb'.2.trans_lt hsmall⟩
  refine ⟨heps, ?_⟩
  obtain ⟨l, r, ε, hε, hlr, hdisj, hstab⟩ := finiteSimpleZeroStability
    0 U hU H ⟨univ, isOpen_univ, subset_univ _, hHA.contDiff.contDiffOn⟩
    R p hp (fun i ↦ (hproot i).1) (fun i ↦ (hproot i).2.1)
      (fun i ↦ (hproot i).2.2.2)
  have hbracket (i : Fin R) : Icc (l i) (r i) ⊆ Ioo 0 U ∧ p i ∈ Ioo (l i) (r i) := by
    refine ⟨fun u hu ↦ ⟨(hlr i).1.trans_le hu.1, hu.2.trans_lt (hlr i).2.2.2⟩,
      (hlr i).2.1, (hlr i).2.2.1⟩
  let tr := min tbar (ε / C)
  have htr : 0 < tr := lt_min htbar (div_pos hε hC)
  have hpersist : ∀ t : ℝ, 0 < t → t < tr → ∃ w : Fin R → ℝ,
      Function.Injective w ∧ ∀ i, w i ∈ Ioo (l i) (r i) ∧ ψ t (w i) = 0 ∧
        deriv (ψ t) (w i) ≠ 0 ∧ ∀ u ∈ Icc (l i) (r i), ψ t u = 0 → u = w i := by
    intro t ht hlt
    have hsmall : C * t < ε := by
      have := (lt_div_iff₀ hC).mp (lt_of_lt_of_le hlt (min_le_right _ _))
      linarith
    have hbe := hbnd t ht (le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _)))
    apply hstab (ψ t) ⟨univ, isOpen_univ, subset_univ _, (hψA t).contDiff.contDiffOn⟩
    · refine lt_of_le_of_lt (csSup_le ?_ ?_) hsmall
      · exact (nonempty_Icc.mpr hU.le).image _
      · rintro y ⟨u, hu, rfl⟩
        exact (hbe u hu).1
    · refine lt_of_le_of_lt (csSup_le ?_ ?_) hsmall
      · exact (nonempty_Icc.mpr hU.le).image _
      · rintro y ⟨u, hu, rfl⟩
        exact (hbe u hu).2
  refine ⟨l, r, hbracket, hdisj, tr, htr, hpersist, ?_⟩
  intro eta heta
  obtain ⟨t, ht0, ht⟩ := exists_rat_btwn (lt_min htr heta)
  obtain ⟨w, hw, hwi⟩ := hpersist (t : ℝ) ht0 (ht.trans_le (min_le_left _ _))
  refine ⟨t, by exact_mod_cast ht0, ht.trans_le (min_le_right _ _),
    ht.trans_le (min_le_left _ _), w, hw, ?_⟩
  intro i
  exact ⟨(hwi i).1, (hbracket i).1 (Ioo_subset_Icc_self (hwi i).1),
    (hwi i).2.1, (hwi i).2.2.1⟩

end Hilbert16.PhaseReplacement
