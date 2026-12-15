/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.GroupWithZero
public import LeanPool.Hilbert16.Proof.Analysis.NormalizedTaylor
public import LeanPool.Hilbert16.Proof.Analysis.WeightedCompositionBound

/-!
# Weighted Dulac errors under regular scalar coordinate changes

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G09E_WeightedComposition`.
The theorem expands the source's regular-coordinate transport step while preserving
the corrected forward exponent and the exact coefficient `b * C * a ^ ν`.

The parameter space is only topological. The five regularity assumptions for each
coordinate map are precisely the fields of the existing `ScalarC2On`, written separately
to keep this helper independent of its downstream `RegularSectionTransport` module.
All derivatives are ordinary derivatives in the scalar variable; none is a parameter
derivative. Joint continuity of the original corner error and its derivative is needed
only for the conditional continuity conclusion.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- Regular scalar coordinate changes preserve a uniform weighted power expansion.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G09E_WeightedComposition`.

The local functions `D`, `κ`, and `T` are respectively the given corner expansion,
its exact transported leading coefficient, and the actual composed map. One positive
interval works simultaneously for all parameters and both compositions. The error
witness is constructed explicitly below; its expansion fixes its value uniquely on
that interval because `κ p * t ^ ν p` is positive. No value or derivative at zero is
asserted. In particular `ν_min < 1` is allowed, and the ordinary corner derivative
may be unbounded as the positive input tends to zero.

Proof, following the thirteen-step DAG argument:

1. If `P` is empty, use `t₁ = min(t₀,R,1)/2`, `K₁ = 1`, and `ε = 0`; all assertions
   on `P` are vacuous. Otherwise `0 < ν_min ≤ ν_max`. Put `a(p) = h_t(p,0)`,
   `b(p) = j_z(p,0)`, `Δ(p) = j(p,0)`, and `B(p) = C(p)*a(p)^ν(p)`.
   The zero slices give continuity of `a`, `b`, and `Δ`. The positive-base real-power
   continuity theorem gives `B > 0` and continuity of `B`. Apply the general compact
   bound theorem to choose `a_star,B_star ≥ 1` with `a ≤ a_star` and `B ≤ B_star`.
   For the recorded `ContinuousAt.rpow` leaf, use the relative parameter subtype `P`.
2. Apply `normalized_taylor` to `h` and `j` with inner radius `R/2`. Obtain constants
   `A_h,A_j ≥ 0` and `0 < δ_h,δ_j ≤ R/2`. Define
   `r(p,t) = h(p,t)/(a(p)*t)-1` and
   `q(p,z) = (j(p,z)-Δ(p))/(b(p)*z)-1`.
   On the respective positive intervals, `h = a*t*(1+r)`, `j = Δ+b*z*(1+q)`,
   `|r|+|t*r_t| ≤ A_h*t`, `|q|+|z*q_z| ≤ A_j*z`, and `|r|,|q| ≤ 1/2`.
   These explicit quotient functions and their scalar derivatives are jointly continuous
   on the original punctured strips. The child also gives `t*r_t = (h_t-a)/a-r`.
3. Put `H0 = 3*a_star/2`, `W_h = 1+2*A_h`, and
   `τ = min(1,δ_h,R/2,t₀,t₀/(H0+1)) > 0`. For `0 < t < τ` the Taylor comparison
   gives `0 < h ≤ H0*t < t₀`, validating the input of the corner error. Rearranging
   the child's derivative identity gives `t*h_t/h = 1+t*r_t/(1+r)`.
   Since `1+r ≥ 1/2` and `t < 1`, its absolute value is at most `W_h`.
4. On the compact rectangle `[1/2,3/2] × [ν_min,ν_max]`, the continuous function
   `(w,v) ↦ v*w^(v-1)` has an absolute bound `D0 ≥ 1`. For fixed `p`, the scalar
   mean value theorem between `1` and `1+r` gives
   `|F-1| ≤ D0*|r|`, where `F = (1+r)^ν`. Order the endpoints if `r < 0`; if `r = 0`
   the bound is immediate. The power derivative and chain rule give
   `t*F_t = ν*(1+r)^(ν-1)*t*r_t`. Consequently
   `|F-1|+|t*F_t| ≤ F1*t` with `F1 = D0*A_h`, and `|F| ≤ F_star = 1+F1`.
   All bases here are positive; no derivative of `ν` with respect to the parameter occurs.
5. Let `E(p,t) = e(p,h(p,t))`. Its scalar derivative is `e_t(p,h)*h_t`, hence
   `|E|+|t*E_t| ≤ W_h*(|e(p,h)|+|h*e_t(p,h)|) ≤ W_h*K*h^η`.
   Base monotonicity and the product-power identity give
   `h^η ≤ (H0*t)^η = H0^η*t^η`. Thus the last bound is `E1*t^η`, where
   `E1 = W_h*K*H0^η ≥ 0`. On `0 < t ≤ 1`, exponent antitonicity gives `t^η ≤ 1`,
   so `|E| ≤ E1`. No joint continuity of `e` or `e_t` has been used.
6. Set `H = F*(1+E)`. Its derivative is `H_t = F_t*(1+E)+F*E_t`. Expand
   `H-1 = (F-1)*(1+E)+E`. Triangle inequalities and `F_star ≥ 1` give
   `|H-1|+|t*H_t| ≤ (1+E1)*(|F-1|+|t*F_t|)+F_star*(|E|+|t*E_t|)`.
   Since `η < 1` and `0 < t ≤ 1`, `t ≤ t^η`. Therefore this is at most `H1*t^η`,
   where `H1 = (1+E1)*F1+F_star*E1 ≥ 0`.
7. The fixed positive exponent `η` gives `H1*t^η → 0` as `t → 0` from the right.
   Choose `s_H > 0` so `H1*t^η < 1/2` for `0 < t < s_H`. On
   `0 < t < min(τ,s_H)` this implies `1/2 < H < 3/2`. If `H1 = 0`, any positive
   `s_H` works. Positivity is obtained on the common small interval, without a sign
   assumption on the original error multiplier throughout its original domain.
8. Put `z(p,t) = D(p,h(p,t))`. Twice applying `Real.mul_rpow` to the positive
   factors of `h = a*t*(1+r)` gives `z = B*t^ν*H > 0`. As `ν_min ≤ ν` and `t ≤ 1`,
   `t^ν ≤ t^ν_min`, so `z ≤ Z0*t^ν_min`, where `Z0 = 3*B_star/2 > 0`.
   The original expression for `z` is differentiable by the scalar chain, power and
   product rules. Its factorized expression agrees on an open interval, so equality
   of ambient derivatives and `Real.rpow_add` give
   `t*z_t = B*t^ν*(ν*H+t*H_t)`. Cancelling positive factors yields
   `t*z_t/z = ν+t*H_t/H`. Its absolute value is at most `L_z = ν_max+2*H1 > 0`.
9. Since `ν_min > 0`, choose `s_z > 0` such that `Z0*t^ν_min < δ_j` for
   `0 < t < s_z`. Take `t₁ = min(τ,s_H,s_z)/2 > 0`. It satisfies `t₁ ≤ t₀` and
   `t₁ < R`. On this single interval, `0 < h < t₀` and `0 < z < δ_j ≤ R/2 < R`.
   Thus both compositions and the outgoing Taylor estimate have valid domains.
10. Let `Q(p,t) = q(p,z(p,t))`. The chain rule gives `Q_t = q_z(p,z)*z_t`.
    Hence `|Q|+|t*Q_t| ≤ (1+L_z)*(|q(p,z)|+|z*q_z(p,z)|) ≤ (1+L_z)*A_j*z`.
    With `Q1 = (1+L_z)*A_j*Z0 ≥ 0`, this is at most `Q1*t^ν_min`.
    The outgoing Taylor half-bound also gives `|Q| ≤ 1/2`.
11. Define the witness `ε = H*(1+Q)-1`, using the total expressions above, and restrict
    all claims to the final positive interval. It is differentiable, with derivative
    `ε_t = H_t*(1+Q)+H*Q_t`. Since `|H| ≤ 3/2` and `|Q| ≤ 1/2`, expanding
    `ε = (H-1)*(1+Q)+Q` gives
    `|ε|+|t*ε_t| ≤ (3/2)*[(|H-1|+|t*H_t|)+(|Q|+|t*Q_t|)]`.
    Now `η < ν_min` and `t ≤ 1` imply `t^ν_min ≤ t^η`. Choose
    `K₁ = 1+(3/2)*(H1+Q1) > 0`. Since `t > 0`, `|t*ε_t| = t*|ε_t|`, yielding
    exactly the stated bound. Substitution in `j = Δ+b*z*(1+Q)` gives
    `T = Δ+(b*C*a^ν)*t^ν*(1+ε)`. All coefficients are fixed before `p,t` are chosen.
12. The exact coefficient `κ = b*C*a^ν` is positive and continuous on `P`.
    On `P × P`, the continuous denominator `κ(q)` never vanishes. The quotient
    continuity theorem gives continuity of `κ(p)/κ(q)`, whose value at `(p₀,p₀)` is
    one. Its continuity within the relative product is precisely the asserted limit.
13. Finally assume joint continuity of `e` and `e_t`. The maps
    `(p,t) ↦ (p,h(p,t))` and `(p,t) ↦ (p,z(p,t))` land in the positive strips
    proved above. Thus `E` and `E_t = e_t(p,h)*h_t` are jointly continuous.
    Positive-base power continuity gives continuity of `F` and
    `F_t = ν*(1+r)^(ν-1)*r_t`, hence of `H,H_t`. Similarly `z` and
    `z_t = B*(ν*t^(ν-1)*H+t^ν*H_t)` are jointly continuous on the positive strip.
    Composition gives continuity of `Q,Q_t`, then `ε,ε_t`. The actual composed map
    is `j(p,z)`, with derivative `j_z(p,z)*z_t`, so it and its derivative are jointly
    continuous as well. Scalar differentiability already follows without this optional
    hypothesis from the chain rule and the two certified domains.

For affine `h,j` and zero initial error, the construction gives zero final error and
the exact coefficient `b*C*a^ν`; `K₁` is still positive. The offset `j(p,0)` is
unrestricted. Empty or singleton parameter sets and continuous nonconstant exponents
are allowed, including exponents below one. All estimates concern positive scalar input.
-/
theorem weighted_composition
    {E : Type*} [TopologicalSpace E]
    (P : Set E) (hP : IsCompact P) (ν C : E → ℝ)
    (hν : ContinuousOn ν P) (hC : ContinuousOn C P) (hCpos : ∀ p ∈ P, 0 < C p)
    (ν_min ν_max : ℝ) (hν_min : 0 < ν_min)
    (hν_bounds : ∀ p ∈ P, ν_min ≤ ν p ∧ ν p ≤ ν_max)
    (t₀ η K : ℝ) (ht₀ : 0 < t₀) (hη : 0 < η) (hη_one : η < 1)
    (hη_ν : η < ν_min) (hK : 0 ≤ K) (e : E → ℝ → ℝ)
    (he : ∀ p ∈ P, DifferentiableOn ℝ (e p) (Ioo 0 t₀))
    (he_bound : ∀ p ∈ P, ∀ t ∈ Ioo 0 t₀,
      |e p t| + t * |deriv (e p) t| ≤ K * t ^ η)
    (R : ℝ) (hR : 0 < R) (h j : E → ℝ → ℝ)
    (hh : ∀ p ∈ P, DifferentiableOn ℝ (h p) (Ioo (-R) R))
    (hh' : ∀ p ∈ P, DifferentiableOn ℝ (deriv (h p)) (Ioo (-R) R))
    (hhc : ContinuousOn (fun z : E × ℝ ↦ h z.1 z.2) (P ×ˢ Ioo (-R) R))
    (hhc' : ContinuousOn (fun z : E × ℝ ↦ deriv (h z.1) z.2) (P ×ˢ Ioo (-R) R))
    (hhc'' : ContinuousOn (fun z : E × ℝ ↦ deriv (deriv (h z.1)) z.2)
      (P ×ˢ Ioo (-R) R))
    (hj : ∀ p ∈ P, DifferentiableOn ℝ (j p) (Ioo (-R) R))
    (hj' : ∀ p ∈ P, DifferentiableOn ℝ (deriv (j p)) (Ioo (-R) R))
    (hjc : ContinuousOn (fun z : E × ℝ ↦ j z.1 z.2) (P ×ˢ Ioo (-R) R))
    (hjc' : ContinuousOn (fun z : E × ℝ ↦ deriv (j z.1) z.2) (P ×ˢ Ioo (-R) R))
    (hjc'' : ContinuousOn (fun z : E × ℝ ↦ deriv (deriv (j z.1)) z.2)
      (P ×ˢ Ioo (-R) R))
    (hh_zero : ∀ p ∈ P, h p 0 = 0)
    (ha : ∀ p ∈ P, 0 < deriv (h p) 0) (hb : ∀ p ∈ P, 0 < deriv (j p) 0) :
    let D : E → ℝ → ℝ := fun p t ↦ C p * t ^ ν p * (1 + e p t)
    let κ : E → ℝ := fun p ↦ deriv (j p) 0 * C p * (deriv (h p) 0) ^ ν p
    let T : E → ℝ → ℝ := fun p t ↦ j p (D p (h p t))
    (∀ p ∈ P, 0 < κ p) ∧ ContinuousOn κ P ∧ ContinuousOn (fun p ↦ j p 0) P ∧
    (∀ p₀ ∈ P, Tendsto (fun z : E × E ↦ κ z.1 / κ z.2)
      (𝓝[P ×ˢ P] (p₀, p₀)) (𝓝 1)) ∧
    ∃ (t₁ K₁ : ℝ) (ε : E → ℝ → ℝ),
      0 < t₁ ∧ t₁ ≤ t₀ ∧ t₁ < R ∧ 0 < K₁ ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, h p t ∈ Ioo 0 t₀ ∧ D p (h p t) ∈ Ioo 0 R) ∧
      (∀ p ∈ P, DifferentiableOn ℝ (ε p) (Ioo 0 t₁)) ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, T p t = j p 0 + κ p * t ^ ν p * (1 + ε p t)) ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, |ε p t| + t * |deriv (ε p) t| ≤ K₁ * t ^ η) ∧
      (∀ p ∈ P, DifferentiableOn ℝ (T p) (Ioo 0 t₁)) ∧
      (ContinuousOn (fun z : E × ℝ ↦ e z.1 z.2) (P ×ˢ Ioo 0 t₀) →
        ContinuousOn (fun z : E × ℝ ↦ deriv (e z.1) z.2) (P ×ˢ Ioo 0 t₀) →
        ContinuousOn (fun z : E × ℝ ↦ ε z.1 z.2) (P ×ˢ Ioo 0 t₁) ∧
        ContinuousOn (fun z : E × ℝ ↦ deriv (ε z.1) z.2) (P ×ˢ Ioo 0 t₁) ∧
        ContinuousOn (fun z : E × ℝ ↦ T z.1 z.2) (P ×ˢ Ioo 0 t₁) ∧
        ContinuousOn (fun z : E × ℝ ↦ deriv (T z.1) z.2) (P ×ˢ Ioo 0 t₁)) := by
  dsimp only
  let D : E → ℝ → ℝ := fun p t ↦ C p * t ^ ν p * (1 + e p t)
  let κ : E → ℝ := fun p ↦ deriv (j p) 0 * C p * (deriv (h p) 0) ^ ν p
  let T : E → ℝ → ℝ := fun p t ↦ j p (D p (h p t))
  -- On the positive interval this quotient equals the factorized Taylor error.
  let ε : E → ℝ → ℝ := fun p t ↦ (T p t - j p 0) / (κ p * t ^ ν p) - 1
  have hzero : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_neg_of_pos hR, hR⟩
  have hslice : MapsTo (fun p : E ↦ (p, (0 : ℝ))) P (P ×ˢ Ioo (-R) R) :=
    fun p hp ↦ ⟨hp, hzero⟩
  have hac : ContinuousOn (fun p ↦ deriv (h p) 0) P :=
    hhc'.comp (continuousOn_id.prodMk continuousOn_const) hslice
  have hbc : ContinuousOn (fun p ↦ deriv (j p) 0) P :=
    hjc'.comp (continuousOn_id.prodMk continuousOn_const) hslice
  have hdc : ContinuousOn (fun p ↦ j p 0) P :=
    hjc.comp (continuousOn_id.prodMk continuousOn_const) hslice
  have hκpos : ∀ p ∈ P, 0 < κ p := fun p hp ↦
    mul_pos (mul_pos (hb p hp) (hCpos p hp)) (Real.rpow_pos_of_pos (ha p hp) _)
  have hκc : ContinuousOn κ P :=
    (hbc.mul hC).mul (hac.rpow hν (fun p hp ↦ Or.inl (ne_of_gt (ha p hp))))
  refine ⟨hκpos, hκc, hdc, ?_, ?_⟩
  · intro p hp
    have hc : ContinuousOn (fun z : E × E ↦ κ z.1 / κ z.2) (P ×ˢ P) :=
      (hκc.comp (s := P ×ˢ P) continuousOn_fst (fun _ hz ↦ hz.1)).div
        (hκc.comp (s := P ×ˢ P) continuousOn_snd (fun _ hz ↦ hz.2))
        (fun z hz ↦ ne_of_gt (hκpos z.2 hz.2))
    simpa only [ContinuousWithinAt, div_self (ne_of_gt (hκpos p hp))] using
      hc (p, p) ⟨hp, hp⟩
  obtain ⟨t₁, K₁, ht₁, ht₁₀, ht₁R, hK₁, hdom, hbound⟩ :=
    weighted_composition_bound P hP ν C hν hC hCpos ν_min ν_max hν_min hν_bounds
      t₀ η K ht₀ hη hη_one hη_ν hK e he he_bound R hR h j hh hh' hhc hhc' hhc''
      hj hj' hjc hjc' hjc'' hh_zero ha hb
  have hsub : Ioo 0 t₁ ⊆ Ioo (-R) R :=
    fun t ht ↦ ⟨lt_trans (neg_neg_of_pos hR) ht.1, lt_trans ht.2 ht₁R⟩
  have hden : ∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, κ p * t ^ ν p ≠ 0 :=
    fun p hp t ht ↦ ne_of_gt (mul_pos (hκpos p hp) (Real.rpow_pos_of_pos ht.1 _))
  -- Explicit derivative formulae also serve as continuous representatives below.
  let Z' : E → ℝ → ℝ := fun p t ↦
    C p * (deriv (h p) t * ν p * (h p t) ^ (ν p - 1)) * (1 + e p (h p t)) +
      C p * (h p t) ^ ν p * (deriv (e p) (h p t) * deriv (h p) t)
  let T' : E → ℝ → ℝ := fun p t ↦ deriv (j p) (D p (h p t)) * Z' p t
  let ε' : E → ℝ → ℝ := fun p t ↦
    (T' p t * (κ p * t ^ ν p) -
      (T p t - j p 0) * (κ p * (ν p * t ^ (ν p - 1)))) / (κ p * t ^ ν p) ^ 2
  have hTder : ∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, HasDerivAt (T p) (T' p t) t := by
    intro p hp t ht
    have hhd := ((hh p hp) t (hsub ht)).differentiableAt (isOpen_Ioo.mem_nhds (hsub ht))
    have hed := ((he p hp) (h p t) (hdom p hp t ht).1).differentiableAt
      (isOpen_Ioo.mem_nhds (hdom p hp t ht).1)
    have hjmem : D p (h p t) ∈ Ioo (-R) R :=
      ⟨lt_trans (neg_neg_of_pos hR) (hdom p hp t ht).2.1, (hdom p hp t ht).2.2⟩
    have hjd := ((hj p hp) _ hjmem).differentiableAt (isOpen_Ioo.mem_nhds hjmem)
    have hpow := hhd.hasDerivAt.rpow_const
      (p := ν p) (Or.inl (ne_of_gt (hdom p hp t ht).1.1))
    have hz : HasDerivAt (fun t ↦ D p (h p t)) (Z' p t) t :=
      (hpow.const_mul (C p)).mul
        ((hed.hasDerivAt.comp t hhd.hasDerivAt).const_add 1)
    exact hjd.hasDerivAt.comp t hz
  have hεder : ∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, HasDerivAt (ε p) (ε' p t) t := by
    intro p hp t ht
    exact (((hTder p hp t ht).sub_const (j p 0)).fun_div
      ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht.1))).const_mul (κ p))
      (hden p hp t ht)).sub_const 1
  refine ⟨t₁, K₁, ε, ht₁, ht₁₀, ht₁R, hK₁, hdom, ?_, ?_, hbound, ?_, ?_⟩
  · exact fun p hp t ht ↦ (hεder p hp t ht).differentiableAt.differentiableWithinAt
  · intro p hp t ht
    change T p t = j p 0 + κ p * t ^ ν p * (1 + ((T p t - j p 0) /
      (κ p * t ^ ν p) - 1))
    rw [add_sub_cancel, mul_div_cancel₀ _ (hden p hp t ht)]
    ring
  · exact fun p hp t ht ↦ (hTder p hp t ht).differentiableAt.differentiableWithinAt
  · intro hec hec'
    let S : Set (E × ℝ) := P ×ˢ Ioo 0 t₁
    have hs : S ⊆ P ×ˢ Ioo (-R) R := fun z hz ↦ ⟨hz.1, hsub hz.2⟩
    have hhcS := hhc.mono hs
    have hhcS' := hhc'.mono hs
    have hνS : ContinuousOn (fun z : E × ℝ ↦ ν z.1) S :=
      hν.comp continuousOn_fst (fun z hz ↦ hz.1)
    have hCS : ContinuousOn (fun z : E × ℝ ↦ C z.1) S :=
      hC.comp continuousOn_fst (fun z hz ↦ hz.1)
    have hκS : ContinuousOn (fun z : E × ℝ ↦ κ z.1) S :=
      hκc.comp continuousOn_fst (fun z hz ↦ hz.1)
    have hdS : ContinuousOn (fun z : E × ℝ ↦ j z.1 0) S :=
      hdc.comp continuousOn_fst (fun z hz ↦ hz.1)
    have hHmap : MapsTo (fun z : E × ℝ ↦ (z.1, h z.1 z.2)) S (P ×ˢ Ioo 0 t₀) :=
      fun z hz ↦ ⟨hz.1, (hdom z.1 hz.1 z.2 hz.2).1⟩
    have heS := hec.comp (continuousOn_fst.prodMk hhcS) hHmap
    have heS' := hec'.comp (continuousOn_fst.prodMk hhcS) hHmap
    have hpS : ContinuousOn (fun z : E × ℝ ↦ (h z.1 z.2) ^ ν z.1) S :=
      hhcS.rpow hνS (fun z hz ↦ Or.inl (ne_of_gt (hdom z.1 hz.1 z.2 hz.2).1.1))
    have hpS' : ContinuousOn (fun z : E × ℝ ↦ (h z.1 z.2) ^ (ν z.1 - 1)) S :=
      hhcS.rpow (hνS.sub continuousOn_const)
        (fun z hz ↦ Or.inl (ne_of_gt (hdom z.1 hz.1 z.2 hz.2).1.1))
    have hzS : ContinuousOn (fun z : E × ℝ ↦ D z.1 (h z.1 z.2)) S :=
      (hCS.mul hpS).mul (continuousOn_const.add heS)
    have hzS' : ContinuousOn (fun z : E × ℝ ↦ Z' z.1 z.2) S :=
      ((hCS.mul ((hhcS'.mul hνS).mul hpS')).mul (continuousOn_const.add heS)).add
        ((hCS.mul hpS).mul (heS'.mul hhcS'))
    have hZmap : MapsTo (fun z : E × ℝ ↦ (z.1, D z.1 (h z.1 z.2))) S
        (P ×ˢ Ioo (-R) R) := by
      intro z hz
      exact ⟨hz.1, lt_trans (neg_neg_of_pos hR) (hdom z.1 hz.1 z.2 hz.2).2.1,
        (hdom z.1 hz.1 z.2 hz.2).2.2⟩
    have hTc : ContinuousOn (fun z : E × ℝ ↦ T z.1 z.2) S :=
      hjc.comp (continuousOn_fst.prodMk hzS) hZmap
    have hT'c : ContinuousOn (fun z : E × ℝ ↦ T' z.1 z.2) S :=
      (hjc'.comp (continuousOn_fst.prodMk hzS) hZmap).mul hzS'
    have htp : ContinuousOn (fun z : E × ℝ ↦ z.2 ^ ν z.1) S :=
      continuousOn_snd.rpow hνS (fun z hz ↦ Or.inl (ne_of_gt hz.2.1))
    have htp' : ContinuousOn (fun z : E × ℝ ↦ z.2 ^ (ν z.1 - 1)) S :=
      continuousOn_snd.rpow (hνS.sub continuousOn_const)
        (fun z hz ↦ Or.inl (ne_of_gt hz.2.1))
    have hdenS : ∀ z ∈ S, κ z.1 * z.2 ^ ν z.1 ≠ 0 :=
      fun z hz ↦ hden z.1 hz.1 z.2 hz.2
    have hεc : ContinuousOn (fun z : E × ℝ ↦ ε z.1 z.2) S :=
      ((hTc.sub hdS).div (hκS.mul htp) hdenS).sub continuousOn_const
    have hε'c : ContinuousOn (fun z : E × ℝ ↦ ε' z.1 z.2) S :=
      ((hT'c.mul (hκS.mul htp)).sub
        ((hTc.sub hdS).mul (hκS.mul (hνS.mul htp')))).div
        ((hκS.mul htp).pow 2) (fun z hz ↦ pow_ne_zero 2 (hdenS z hz))
    exact ⟨hεc, hε'c.congr (fun z hz ↦ (hεder z.1 hz.1 z.2 hz.2).deriv),
      hTc, hT'c.congr (fun z hz ↦ (hTder z.1 hz.1 z.2 hz.2).deriv)⟩

end Hilbert16
