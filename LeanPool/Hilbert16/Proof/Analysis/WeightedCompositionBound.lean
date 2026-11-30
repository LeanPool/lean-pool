/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import LeanPool.Hilbert16.Proof.Analysis.IncomingWeightedBound
public import LeanPool.Hilbert16.Proof.Analysis.OutgoingWeightedBound
public import LeanPool.Hilbert16.Proof.Analysis.NormalizedTaylor

/-! # Weighted Composition Bound -/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- The quantitative radius and error bound for regular scalar coordinate changes.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G09E_WeightedCompositionBound`.

The local functions `D`, `κ`, and `T` are respectively the given corner expansion,
its exact transported leading coefficient, and the actual composed map. One positive
interval works simultaneously for all parameters and both compositions. The error
witness is constructed explicitly below; its expansion fixes its value uniquely on
that interval because `κ p * t ^ ν p` is positive. No value or derivative at zero is
asserted. In particular `ν_min < 1` is allowed, and the ordinary corner derivative
may be unbounded as the positive input tends to zero.

Proof of the quantitative estimate:

1. If `P` is empty, use `t₁ = min(t₀,R,1)/2` and `K₁ = 1`; all assertions
   about the explicit quotient on `P` are vacuous. Otherwise `0 < ν_min ≤ ν_max`. Put `a(p) =
     h_t(p,0)`,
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
12. On the final open interval the factorized error from step 11 equals
    the explicit quotient in this statement: subtract the offset from the expansion
    and divide by the positive coefficient times t^ν. Equality on this open interval
    implies equality of ordinary derivatives there, so step 11 proves the quotient's
    weighted bound as well. This argument also handles affine coordinate changes and
    zero error, and never evaluates the quotient or its derivative at zero.
-/
theorem weighted_composition_bound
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
    let ε : E → ℝ → ℝ := fun p t ↦ (T p t - j p 0) / (κ p * t ^ ν p) - 1
    ∃ t₁ K₁ : ℝ, 0 < t₁ ∧ t₁ ≤ t₀ ∧ t₁ < R ∧ 0 < K₁ ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, h p t ∈ Ioo 0 t₀ ∧ D p (h p t) ∈ Ioo 0 R) ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, |ε p t| + t * |deriv (ε p) t| ≤ K₁ * t ^ η) := by
  dsimp only
  let a := fun p ↦ deriv (h p) 0
  let b := fun p ↦ deriv (j p) 0
  let B := fun p ↦ C p * (a p) ^ ν p
  let r := fun p t ↦ (h p t - h p 0) / (a p * t) - 1
  let q := fun p t ↦ (j p t - j p 0) / (b p * t) - 1
  let hhat := fun p t ↦ a p * t * (1 + r p t)
  let u := fun p t ↦ (1 + r p t) ^ ν p * (1 + e p (hhat p t)) - 1
  let z := fun p t ↦ B p * t ^ ν p * (1 + u p t)
  let ε := fun p t ↦ (1 + u p t) * (1 + q p (z p t)) - 1
  let εactual := fun p t ↦
    (j p (C p * (h p t) ^ ν p * (1 + e p (h p t))) - j p 0) /
      (b p * C p * (a p) ^ ν p * t ^ ν p) - 1
  have hzero : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_neg_of_pos hR, hR⟩
  have hac : ContinuousOn a P := hhc'.comp
    (continuousOn_id.prodMk continuousOn_const) (fun p hp ↦ ⟨hp, hzero⟩)
  have hBc : ContinuousOn B P := hC.mul
    (hac.rpow hν (fun p hp ↦ Or.inl (ne_of_gt (ha p hp))))
  obtain ⟨a₀, ha₀⟩ := hP.exists_bound_of_continuousOn hac
  obtain ⟨B₀, hB₀⟩ := hP.exists_bound_of_continuousOn hBc
  let aM := |a₀| + 1
  let BM := |B₀| + 1
  have haM : 0 < aM := by dsimp [aM]; positivity
  have hBM : 0 < BM := by dsimp [BM]; positivity
  have hab : ∀ p ∈ P, 0 < a p ∧ a p ≤ aM := by
    intro p hp
    refine ⟨ha p hp, ?_⟩
    have hh := ha₀ p hp
    rw [Real.norm_eq_abs] at hh
    dsimp [aM]
    linarith [le_abs_self (a p), le_abs_self a₀]
  have hBb : ∀ p ∈ P, 0 < B p ∧ B p ≤ BM := by
    intro p hp
    refine ⟨mul_pos (hCpos p hp) (Real.rpow_pos_of_pos (ha p hp) _), ?_⟩
    have hh := hB₀ p hp
    rw [Real.norm_eq_abs] at hh
    dsimp [BM]
    linarith [le_abs_self (B p), le_abs_self B₀]
  have hrall := normalized_taylor P hP R hR h hh hh' hhc hhc' hhc'' ha
  have hqall := normalized_taylor P hP R hR j hj hj' hjc hjc' hjc'' hb
  obtain ⟨Ah, δh, hAh, hδh, hδhR, hrbound, _⟩ :=
    hrall.2.2.2.2 (R / 2) (by positivity) (by linarith)
  obtain ⟨Aj, δj, hAj, hδj, hδjR, hqbound, _⟩ :=
    hqall.2.2.2.2 (R / 2) (by positivity) (by linarith)
  have hsubh : Ioo 0 δh ⊆ Ioo (-R) R := by
    intro t ht
    exact ⟨(neg_neg_of_pos hR).trans ht.1, by linarith [ht.2]⟩
  have hsubj : Ioo 0 δj ⊆ Ioo (-R) R := by
    intro t ht
    exact ⟨(neg_neg_of_pos hR).trans ht.1, by linarith [ht.2]⟩
  have hrd : ∀ p ∈ P, DifferentiableOn ℝ (r p) (Ioo 0 δh) := by
    intro p hp t ht
    have hd := (hrall.2.2.2.1 p hp t (hsubh ht) (ne_of_gt ht.1)).1
    exact hd.differentiableAt.differentiableWithinAt
  have hqd : ∀ p ∈ P, DifferentiableOn ℝ (q p) (Ioo 0 δj) := by
    intro p hp t ht
    have hd := (hqall.2.2.2.1 p hp t (hsubj ht) (ne_of_gt ht.1)).1
    exact hd.differentiableAt.differentiableWithinAt
  have hrb : ∀ p ∈ P, ∀ t ∈ Ioo 0 δh,
      |r p t| + |t * deriv (r p) t| ≤ Ah * t ∧ |r p t| ≤ 1 / 2 := by
    intro p hp t ht
    simpa only [abs_of_pos ht.1] using hrbound p hp t
      (by simpa only [abs_of_pos ht.1] using ht.1)
      (by simpa only [abs_of_pos ht.1] using ht.2)
  have hqb : ∀ p ∈ P, ∀ t ∈ Ioo 0 δj,
      |q p t| + |t * deriv (q p) t| ≤ Aj * t ∧ |q p t| ≤ 1 / 2 := by
    intro p hp t ht
    simpa only [abs_of_pos ht.1] using hqbound p hp t
      (by simpa only [abs_of_pos ht.1] using ht.1)
      (by simpa only [abs_of_pos ht.1] using ht.2)
  have heb : ∀ p ∈ P, ∀ t ∈ Ioo 0 t₀,
      |e p t| + |t * deriv (e p) t| ≤ K * t ^ η := by
    intro p hp t ht
    simpa only [abs_mul, abs_of_pos ht.1] using he_bound p hp t ht
  obtain ⟨ρ, J, hρ, hρδ, hJ, hhdom, hud, hub⟩ :=
    incoming_weighted_bound P ν a ν_min ν_max aM haM hν_bounds hab
      δh Ah t₀ η K hδh hAh ht₀ hη hη_one.le hK r e hrd hrb he heb
  obtain ⟨s, K₁, hs, hsρ, hK₁, hzdom, hεbound⟩ :=
    outgoing_weighted_bound P ν B ν_min ν_max BM hν_min hBM hν_bounds hBb
      ρ η J δj Aj hρ hη hη_ν.le hJ hδj hAj u q hud hub hqd hqb
  let t₁ := min s (min t₀ (R / 2))
  have ht₁ : 0 < t₁ := lt_min hs (lt_min ht₀ (by positivity))
  have ht₁s : t₁ ≤ s := min_le_left _ _
  have ht₁t : t₁ ≤ t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have ht₁R : t₁ < R := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hts : ∀ t ∈ Ioo 0 t₁, t ∈ Ioo 0 s :=
    fun t ht ↦ ⟨ht.1, ht.2.trans_le ht₁s⟩
  have htρ : ∀ t ∈ Ioo 0 t₁, t ∈ Ioo 0 ρ :=
    fun t ht ↦ ⟨ht.1, (hts t ht).2.trans_le hsρ⟩
  have htδ : ∀ t ∈ Ioo 0 t₁, t ∈ Ioo 0 δh :=
    fun t ht ↦ ⟨ht.1, (htρ t ht).2.trans_le hρδ⟩
  have hheq : ∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, h p t = hhat p t := by
    intro p hp t ht
    have hh := (hrall.2.2.2.1 p hp t (hsubh (htδ t ht)) (ne_of_gt ht.1)).2
    change h p t = h p 0 + hhat p t at hh
    simpa only [hh_zero p hp, zero_add] using hh
  have hzeq : ∀ p ∈ P, ∀ t ∈ Ioo 0 t₁,
      C p * (h p t) ^ ν p * (1 + e p (h p t)) = z p t := by
    intro p hp t ht
    have hrpos : 0 < 1 + r p t := by
      have hh := (abs_le.mp (hrb p hp t (htδ t ht)).2).1
      linarith
    rw [hheq p hp t ht]
    dsimp [hhat, z, B, u]
    rw [Real.mul_rpow (mul_nonneg (ha p hp).le ht.1.le) hrpos.le,
      Real.mul_rpow (ha p hp).le ht.1.le]
    ring
  have heq : ∀ p ∈ P, EqOn (εactual p) (ε p) (Ioo 0 t₁) := by
    intro p hp t ht
    have hzδ := hzdom p hp t (hts t ht)
    have hjexp := (hqall.2.2.2.1 p hp (z p t) (hsubj hzδ) (ne_of_gt hzδ.1)).2
    change j p (z p t) = j p 0 + b p * z p t * (1 + q p (z p t)) at hjexp
    have hden : b p * C p * (a p) ^ ν p * t ^ ν p ≠ 0 :=
      ne_of_gt (mul_pos (mul_pos (mul_pos (hb p hp) (hCpos p hp))
        (Real.rpow_pos_of_pos (ha p hp) _)) (Real.rpow_pos_of_pos ht.1 _))
    change (j p (C p * (h p t) ^ ν p * (1 + e p (h p t))) - j p 0) /
      (b p * C p * (a p) ^ ν p * t ^ ν p) - 1 = ε p t
    rw [hzeq p hp t ht, hjexp]
    rw [sub_eq_iff_eq_add, div_eq_iff hden]
    dsimp only [ε, z, B]
    ring
  refine ⟨t₁, K₁, ht₁, ht₁t, ht₁R, hK₁, ?_, ?_⟩
  · intro p hp t ht
    constructor
    · rw [hheq p hp t ht]
      exact hhdom p hp t (htρ t ht)
    · rw [hzeq p hp t ht]
      have hh := hzdom p hp t (hts t ht)
      exact ⟨hh.1, by linarith [hh.2]⟩
  · intro p hp t ht
    change |εactual p t| + t * |deriv (εactual p) t| ≤ K₁ * t ^ η
    rw [heq p hp ht, (heq p hp).deriv isOpen_Ioo ht]
    simpa only [abs_mul, abs_of_pos ht.1] using hεbound p hp t (hts t ht)

end Hilbert16
