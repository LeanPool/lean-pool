/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Proof.PositiveWord.AppendLegality
public import LeanPool.Hilbert16.Proof.PositiveWord.ExponentAppend
public import LeanPool.Hilbert16.Proof.PositiveWord.OpenNeighborhood
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Tactic.Positivity

/-!
# The two-segment weight coordinate

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, line 66,
and §3.2, lines 307–325. DAG node: `C04_WeightCoordinate`.

The weight parameter `L` is real and positive. The integer `m` is fixed before taking
`L → +∞`; it is unrelated to the translation parameter in the template-root argument.
The coordinate is legal on `(0,∞)`, and its inverse is legal on `(1,∞)`.
Neither two-segment word generally has exponent product one.

The theorem includes a bridge from a legal word to the open C¹ domain used in the
calculus statement. Short inverse words are supplied separately, on the actual image
of the base. The convergence concerns the cancelled factor, and requires no second
derivative of the base. All functions and words below have explicit data.
-/

@[expose] public section

namespace Hilbert16.WeightCoordinate

/-- Inner positive expression in the coordinate of source §3.2, line 320. -/
noncomputable def radicand (m : ℕ) (L u : ℝ) : ℝ :=
  1 + Real.rpow u ((m : ℝ) + 1) / (((m : ℝ) + 1) * L)

/-- The source's `χ_L`, §1.1 line 66 and §3.2 line 320, restricted later to `u > 0`. -/
noncomputable def coordinate (m : ℕ) (L u : ℝ) : ℝ :=
  Real.rpow (radicand m L u) L

/-- Explicit inverse from source §1.1 line 66. Its legal domain is `z > 1`. -/
noncomputable def inverseCoordinate (m : ℕ) (L z : ℝ) : ℝ :=
  Real.rpow (((m : ℝ) + 1) * L * (Real.rpow z L⁻¹ - 1)) (((m : ℝ) + 1)⁻¹)

/-- Traversal-order word for `χ_L`: first the translated power, then the outer power.
Source: §1.1 line 66. Positivity of the parameters is proved when constructing the data. -/
noncomputable def forwardWord (m : ℕ) (L : ℝ) (hL : 0 < L) : PositiveWord :=
  [{ a := 1, c := (((m : ℝ) + 1) * L)⁻¹, nu := (m : ℝ) + 1,
     c_pos := by positivity, nu_pos := by positivity },
   { a := 0, c := 1, nu := L, c_pos := by positivity, nu_pos := hL }]

/-- Traversal-order inverse word: the negative translation is allowed, and its
output is positive exactly on the needed domain `z > 1`. Source: §1.1 line 66. -/
noncomputable def inverseWord (m : ℕ) (L : ℝ) (hL : 0 < L) : PositiveWord :=
  [{ a := -(((m : ℝ) + 1) * L), c := ((m : ℝ) + 1) * L, nu := L⁻¹,
     c_pos := by positivity, nu_pos := by positivity },
   { a := 0, c := 1, nu := ((m : ℝ) + 1)⁻¹,
     c_pos := by positivity, nu_pos := by positivity }]

/-- Composed coordinate `χ = χ_L ∘ B` in source §3.2, line 320. -/
noncomputable def composed (m : ℕ) (L : ℝ) (B : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ coordinate m L (B x)

/-- The pointwise weight `w = B^(-m)/B'` from source §3.2, line 313.
The negative power is a real power of the value of `B`, not an inverse map. -/
noncomputable def weight (m : ℕ) (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.rpow (B x) (-(m : ℝ)) / deriv B x

/-- The cancelled factor `P_L` from source §3.2, line 323. -/
noncomputable def factor (m : ℕ) (L : ℝ) (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  (radicand m L (B x))⁻¹

/-- Exact coordinate facts from source §1.1 line 66 and §3.2 line 320.
All inverse claims retain their positive domains; no product-one constraint is inserted. -/
structure CoordinateFacts (m : ℕ) (L : ℝ) (hL : 0 < L) : Prop where
  /-- Both explicit lists have the advertised two-segment length. -/
  lengths : (forwardWord m L hL).length = 2 ∧ (inverseWord m L hL).length = 2
  /-- Their exponents have reciprocal products. -/
  products : (forwardWord m L hL).exponentProduct = ((m : ℝ) + 1) * L ∧
    (inverseWord m L hL).exponentProduct = (((m : ℝ) + 1) * L)⁻¹
  /-- Every prefix of the forward word is positive on positive inputs. -/
  forward_legal : (forwardWord m L hL).LegalOn (Set.Ioi 0)
  /-- Every inverse prefix is positive for inputs strictly greater than one. -/
  inverse_legal : (inverseWord m L hL).LegalOn (Set.Ioi 1)
  /-- The word evaluates to the displayed coordinate. -/
  forward_eval : Set.EqOn (forwardWord m L hL).eval (coordinate m L) (Set.Ioi 0)
  /-- The inverse word evaluates to the displayed inverse. -/
  inverse_eval : Set.EqOn (inverseWord m L hL).eval (inverseCoordinate m L) (Set.Ioi 1)
  /-- Coordinate followed by inverse recovers a positive input. -/
  left_inverse : ∀ u : ℝ, 0 < u → inverseCoordinate m L (coordinate m L u) = u
  /-- Inverse followed by coordinate recovers an input greater than one. -/
  right_inverse : ∀ z : ℝ, 1 < z → coordinate m L (inverseCoordinate m L z) = z
  /-- The coordinate is a bijection onto precisely `(1,∞)`. -/
  bijective : Set.BijOn (coordinate m L) (Set.Ioi 0) (Set.Ioi 1)
  /-- The explicit inverse is a bijection back to `(0,∞)`. -/
  inverse_bijective : Set.BijOn (inverseCoordinate m L) (Set.Ioi 1) (Set.Ioi 0)
  /-- Both maps preserve order on their respective domains. -/
  increasing : StrictMonoOn (coordinate m L) (Set.Ioi 0) ∧
    StrictMonoOn (inverseCoordinate m L) (Set.Ioi 1)
  /-- Positive-base powers give C¹ regularity on the respective open domains. -/
  regularity : ContDiffOn ℝ 1 (coordinate m L) (Set.Ioi 0) ∧
    ContDiffOn ℝ 1 (inverseCoordinate m L) (Set.Ioi 1)

/-- The cancellation and its derivative from source §3.2, lines 320–325.
These hold on an open neighborhood, so all displayed derivatives are ambient derivatives. -/
structure CleanWeightOn (m : ℕ) (L : ℝ) (B : ℝ → ℝ) (U : Set ℝ) : Prop where
  /-- The coordinate and the cancelled factor are C¹; no C¹ claim about `w` is needed. -/
  regularity : ContDiffOn ℝ 1 (composed m L B) U ∧ ContDiffOn ℝ 1 (factor m L B) U
  /-- The coordinate takes values greater than one and has strictly positive derivative. -/
  positive : ∀ x ∈ U, 1 < composed m L B x ∧ 0 < deriv (composed m L B) x ∧
    0 < weight m B x ∧ 0 < factor m L B x
  /-- The exact logarithmic derivative, including the derivative of the base. -/
  logarithmic_derivative : ∀ x ∈ U,
    deriv (composed m L B) x / composed m L B x =
      factor m L B x * Real.rpow (B x) (m : ℝ) * deriv B x
  /-- Multiplying by `w` gives `P_L` exactly. -/
  cancellation : ∀ x ∈ U,
    (deriv (composed m L B) x / composed m L B x) * weight m B x = factor m L B x
  /-- The source's equivalent quotient form. -/
  quotient : ∀ x ∈ U,
    deriv (composed m L B) x / composed m L B x = factor m L B x / weight m B x
  /-- Explicit derivative of `P_L`, involving only the first derivative of `B`. -/
  factor_derivative : ∀ x ∈ U, HasDerivAt (factor m L B)
    (-(Real.rpow (B x) (m : ℝ) * deriv B x / L) / (radicand m L (B x)) ^ 2) x

/-- Concrete concatenations giving the source's symmetric `b+2` budget, §3.2 line 320.
The supplied inverse word is used only on `B(I)`. -/
structure WordFacts (m : ℕ) (L : ℝ) (hL : 0 < L) (B : ℝ → ℝ) (I : Set ℝ)
    (b : ℕ) (W Z : PositiveWord) : Prop where
  /-- Appending the forward coordinate after the base preserves legality. -/
  forward_legal : (W ++ forwardWord m L hL).LegalOn I
  /-- In inverse traversal the coordinate inverse acts before the base inverse. -/
  inverse_legal : (inverseWord m L hL ++ Z).LegalOn (composed m L B '' I)
  /-- The forward concatenation represents `χ_L ∘ B`. -/
  forward_eval : Set.EqOn (W ++ forwardWord m L hL).eval (composed m L B) I
  /-- The inverse concatenation represents `B⁻¹ ∘ χ_L⁻¹` on the actual image. -/
  inverse_eval : Set.EqOn (inverseWord m L hL ++ Z).eval
    (fun z ↦ Z.eval (inverseCoordinate m L z)) (composed m L B '' I)
  /-- Both concatenations obey the advertised length bound. -/
  lengths : (W ++ forwardWord m L hL).length ≤ b + 2 ∧
    (inverseWord m L hL ++ Z).length ≤ b + 2
  /-- Exact inversion on the original tube. -/
  left_inverse : ∀ x ∈ I, (inverseWord m L hL ++ Z).eval (composed m L B x) = x
  /-- Exact inversion on the image tube. -/
  right_inverse : ∀ z ∈ composed m L B '' I,
    composed m L B ((inverseWord m L hL ++ Z).eval z) = z
  /-- The inverse word lands back in the original tube. -/
  inverse_mapsTo : Set.MapsTo (inverseWord m L hL ++ Z).eval (composed m L B '' I) I
  /-- Exponent products keep the base factors; neither is silently replaced by one. -/
  products : (W ++ forwardWord m L hL).exponentProduct =
      W.exponentProduct * (((m : ℝ) + 1) * L) ∧
    (inverseWord m L hL ++ Z).exponentProduct =
      (((m : ℝ) + 1) * L)⁻¹ * Z.exponentProduct

private theorem coordinateFacts (m : ℕ) (L : ℝ) (hL : 0 < L) :
    CoordinateFacts m L hL := by
  have ha : 0 < (m : ℝ) + 1 := by positivity
  have hd : 0 < ((m : ℝ) + 1) * L := mul_pos ha hL
  have hrad : ∀ u : ℝ, 0 < u → 1 < radicand m L u := by
    intro u hu
    exact lt_add_of_pos_right 1 (div_pos (Real.rpow_pos_of_pos hu _) hd)
  have hp : ∀ u : ℝ, 0 < u → 1 < coordinate m L u := by
    intro u hu
    simpa [coordinate] using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (hrad u hu) hL
  have hr : ∀ z : ℝ, 1 < z →
      0 < ((m : ℝ) + 1) * L * (Real.rpow z L⁻¹ - 1) := by
    intro z hz
    apply mul_pos hd
    exact sub_pos.mpr (by
      simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hz (inv_pos.mpr hL))
  simp only [Real.rpow_eq_pow] at hr
  have hi : ∀ z : ℝ, 1 < z → 0 < inverseCoordinate m L z :=
    fun z hz ↦ Real.rpow_pos_of_pos (hr z hz) _
  have hf : ∀ u : ℝ, 0 < u → inverseCoordinate m L (coordinate m L u) = u := by
    intro u hu
    unfold inverseCoordinate coordinate
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_rpow_inv (le_of_lt (lt_trans zero_lt_one (hrad u hu))) (ne_of_gt hL)]
    have he : ((m : ℝ) + 1) * L * (radicand m L u - 1) =
        Real.rpow u ((m : ℝ) + 1) := by
      unfold radicand
      field_simp; ring
    simp only [Real.rpow_eq_pow] at he
    rw [he, Real.rpow_rpow_inv hu.le (ne_of_gt ha)]
  have hg : ∀ z : ℝ, 1 < z → coordinate m L (inverseCoordinate m L z) = z := by
    intro z hz
    unfold coordinate radicand inverseCoordinate
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_inv_rpow (hr z hz).le (ne_of_gt ha)]
    have he : 1 + (((m : ℝ) + 1) * L * (Real.rpow z L⁻¹ - 1)) /
        (((m : ℝ) + 1) * L) = Real.rpow z L⁻¹ := by
      field_simp; ring
    simp only [Real.rpow_eq_pow] at he
    rw [he, Real.rpow_inv_rpow (by linarith) (ne_of_gt hL)]
  have hfm : StrictMonoOn (coordinate m L) (Set.Ioi 0) := by
    intro x hx y hy hxy
    apply Real.rpow_lt_rpow (le_of_lt (lt_trans zero_lt_one (hrad x hx))) _ hL
    exact add_lt_add_right (div_lt_div_of_pos_right (Real.rpow_lt_rpow hx.le hxy ha) hd) 1
  have him : StrictMonoOn (inverseCoordinate m L) (Set.Ioi 1) := by
    intro x hx y hy hxy
    apply Real.rpow_lt_rpow (hr x hx).le _ (inv_pos.mpr ha)
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right
        (Real.rpow_lt_rpow (le_trans zero_le_one hx.le) hxy (inv_pos.mpr hL)) 1) hd
  have hfe : ∀ x : ℝ, (forwardWord m L hL).eval x = coordinate m L x := by
    intro x
    simp [forwardWord, PositiveWord.eval, PowerSegment.eval, coordinate, radicand,
      div_eq_mul_inv, mul_comm]
  have hie : ∀ x : ℝ, (inverseWord m L hL).eval x = inverseCoordinate m L x := by
    intro x
    simp only [inverseWord, PositiveWord.eval, List.foldl_cons, List.foldl_nil,
      PowerSegment.eval, zero_add, one_mul, inverseCoordinate]
    congr 1
    ring
  have hfl : (forwardWord m L hL).LegalOn (Set.Ioi 0) := by
    intro x hx k hk
    have hk' : k ≤ 2 := hk
    interval_cases k
    · exact hx
    · simpa [forwardWord, PositiveWord.prefixEval, PositiveWord.eval, PowerSegment.eval,
        radicand, div_eq_mul_inv, mul_comm] using lt_trans zero_lt_one (hrad x hx)
    · simpa [PositiveWord.prefixEval, forwardWord] using
        (show 0 < (forwardWord m L hL).eval x by rw [hfe]; exact lt_trans zero_lt_one (hp x hx))
  have hil : (inverseWord m L hL).LegalOn (Set.Ioi 1) := by
    intro x hx k hk
    have hk' : k ≤ 2 := hk
    interval_cases k
    · exact lt_trans zero_lt_one hx
    · change 0 < -(((m : ℝ) + 1) * L) + ((m : ℝ) + 1) * L * Real.rpow x L⁻¹
      simp only [Real.rpow_eq_pow]
      nlinarith [hr x hx]
    · simpa [PositiveWord.prefixEval, inverseWord] using
        (show 0 < (inverseWord m L hL).eval x by rw [hie]; exact hi x hx)
  refine ⟨⟨rfl, rfl⟩, ?_, hfl, hil, fun x _ ↦ hfe x, fun x _ ↦ hie x,
    hf, hg, ?_, ?_, ⟨hfm, him⟩, ?_⟩
  · simp [forwardWord, inverseWord, PositiveWord.exponentProduct, mul_inv_rev, mul_comm]
  · exact ⟨hp, hfm.injOn, fun z hz ↦ ⟨inverseCoordinate m L z, hi z hz, hg z hz⟩⟩
  · exact ⟨hi, him.injOn, fun u hu ↦ ⟨coordinate m L u, hp u hu, hf u hu⟩⟩
  · constructor
    · apply ContDiffOn.rpow_const_of_ne
      · exact contDiffOn_const.add
          ((contDiffOn_id.rpow_const_of_ne (fun x hx ↦ ne_of_gt hx)).div_const _)
      · exact fun x hx ↦ ne_of_gt (lt_trans zero_lt_one (hrad x hx))
    · apply ContDiffOn.rpow_const_of_ne
      · exact contDiffOn_const.mul
          ((contDiffOn_id.rpow_const_of_ne (fun x hx ↦ ne_of_gt (lt_trans zero_lt_one hx))).sub
            contDiffOn_const)
      · exact fun x hx ↦ ne_of_gt (hr x hx)

/-- The source's two-segment weight coordinate and fixed-`m` C¹ limit.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1 lines 53–66,
§3.2 lines 307–325. DAG node: `C04_WeightCoordinate`.

Proof:
1. Put `a = m+1 > 0`. For `L > 0`, the forward atoms are `(1,1/(aL),a)`
   and `(0,1,L)`. A positive input gives `H = 1+u^a/(aL) > 1`, hence
   `H^L > 1`. The inverse atoms are `(-aL,aL,1/L)` and `(0,1,1/a)`.
   For `z > 1`, their intermediate value `aL(z^(1/L)-1)` is positive.
   These calculations prove prefix legality, evaluations, lengths and products.
   Nested positive powers cancel by `Real.rpow_mul` and nonzero exponents:
   `(H^L)^(1/L)=H` and `(u^a)^(1/a)=u`. In the other direction set
   `R=aL(z^(1/L)-1)>0`; then `(R^(1/a))^a=R` and the coordinate returns `z`.
   Positive powers and positive affine coefficients are strictly increasing.
   Thus the two maps are increasing mutually inverse bijections on the stated
   domains. Their C¹ regularity follows from powers at nonzero positive bases.
2. For a legal word, start with the open domain `(0,∞)` of the empty prefix.
   Inductively intersect the preceding domain with the preimage of `(0,∞)`
   under the next evaluated prefix. Continuity of that prefix makes the domain
   open and legality ensures it contains `K`. A segment has derivative
   `c*nu*x^(nu-1)>0`. The chain rule and C¹ composition prove the final word
   C¹ with positive value and derivative on this open domain. This includes
   the empty word, whose evaluation is the identity. The word remains legal
   throughout the domain, establishing the bridge to the calculus hypotheses.
3. On the given open `U`, differentiate `H_L(u)` to get `u^m/L` and then
   `χ_L'(u)=u^m*H_L(u)^(L-1)>0`. Divide by `χ_L(u)=H_L(u)^L` and compose
   with `B` to obtain `χ'/χ=P_L*B^m*B'`. Since `B,B'>0`, the weight is
   positive and multiplying cancels `B'` and `B^m*B^(-m)=1`. Division by the
   positive weight gives the quotient form. Positive powers and composition
   also show that `χ` and `P_L` are C¹ on `U`.
4. Put `q=B^(m+1)/(m+1)`. Then `q>0`, `q'=B^m*B'`, and
   `P_L' = -(q'/L)/(1+q/L)^2`. These are ambient derivatives since `U` is
   open. The mean value theorem gives strict monotonicity of `χ` on `[l,r]`.
   Continuity, monotonicity and the intermediate value theorem identify its
   image with `[χ(l),χ(r)]`, contained in `(1,∞)`, also when `l=r`.
5. Compactness bounds `|q|` and `|q'|` on `[l,r]` by finite nonnegative
   constants `A0,A1`. To use the registered symmetric-interval bound, translate
   by `(l+r)/2` with radius `(r-l)/2`. Since `1+q/L ≥ 1`,
   `|P_L-1|=q/(L+q) ≤ A0/L` and `|P_L'| ≤ A1/L` for every positive `L`.
   Choose `C=max(A0,A1)+1`. Given `ε>0`, every
   `L ≥ max(1,2*C/ε)` gives both errors less than `ε`, proving both stated
   uniform limits. Only `m,B,[l,r]` determine `C`; no joint limit is asserted.
6. For supplied base words `W,Z`, concatenate `W` with the forward two atoms.
   For the inverse concatenate the inverse two atoms with `Z`, in that order.
   On `χ(I)` the first block reaches `B(I)`, where `Z` is legal and is an
   exact inverse. The given left-inverse identity implies the right-inverse
   identity on `B(I)` by writing each point as `B(x)`. Word evaluation under
   append is function composition; checking the prefixes of each block proves
   legality. Both length bounds are the corresponding base bound plus two;
   the fold defining exponent product multiplies the two block products.

The source assumes `m ≥ 1`; allowing `m=0` also satisfies every calculation.
`L=0`, `u=0` and `z=1` are excluded where required. The interval may be a
singleton. All postponed proof content is in this one named theorem.
-/
theorem weight_coordinate (m : ℕ) :
    (∀ (L : ℝ) (hL : 0 < L), CoordinateFacts m L hL) ∧
    (∀ (W : PositiveWord) (K : Set ℝ), W.LegalOn K →
      ∃ U : Set ℝ, IsOpen U ∧ K ⊆ U ∧ U ⊆ Set.Ioi 0 ∧ W.LegalOn U ∧
        ContDiffOn ℝ 1 W.eval U ∧ (∀ x ∈ U, 0 < W.eval x ∧ 0 < deriv W.eval x)) ∧
    (∀ (B : ℝ → ℝ) (U : Set ℝ) (l r : ℝ),
      IsOpen U → Set.Icc l r ⊆ U → 0 < l → l ≤ r →
      ContDiffOn ℝ 1 B U → (∀ x ∈ U, 0 < B x) → (∀ x ∈ U, 0 < deriv B x) →
      (∀ L : ℝ, 0 < L → CleanWeightOn m L B U ∧
        StrictMonoOn (composed m L B) (Set.Icc l r) ∧
        composed m L B '' Set.Icc l r =
          Set.Icc (composed m L B l) (composed m L B r) ∧
        composed m L B '' Set.Icc l r ⊆ Set.Ioi 1) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ x ∈ Set.Icc l r,
        |factor m L B x - 1| ≤ C / L ∧ |deriv (factor m L B) x| ≤ C / L) ∧
      TendstoUniformlyOn (fun L : ℝ ↦ factor m L B) (fun _ ↦ 1)
        Filter.atTop (Set.Icc l r) ∧
      TendstoUniformlyOn (fun L : ℝ ↦ deriv (factor m L B)) (fun _ ↦ 0)
        Filter.atTop (Set.Icc l r) ∧
      (∀ (L : ℝ) (hL : 0 < L) (b : ℕ) (W Z : PositiveWord),
        W.LegalOn (Set.Icc l r) → Z.LegalOn (B '' Set.Icc l r) →
        W.length ≤ b → Z.length ≤ b → Set.EqOn W.eval B (Set.Icc l r) →
        (∀ x ∈ Set.Icc l r, Z.eval (B x) = x) →
        WordFacts m L hL B (Set.Icc l r) b W Z)) := by
  have hc := coordinateFacts m
  refine ⟨hc, PositiveWord.exists_open_legal_neighborhood, ?_⟩
  intro B U l r hU hIU hl hlr hB hBp hBd
  have ha : 0 < (m : ℝ) + 1 := by positivity
  have hdiff : ∀ x ∈ U, HasDerivAt B (deriv B x) x := by
    intro x hx
    exact (((hB x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hclean : ∀ L : ℝ, 0 < L → CleanWeightOn m L B U := by
    intro L hL
    have hrad : ∀ x ∈ U, 1 < radicand m L (B x) := by
      intro x hx
      exact lt_add_of_pos_right 1 (div_pos (Real.rpow_pos_of_pos (hBp x hx) _) (mul_pos ha hL))
    have hrpos : ∀ x ∈ U, 0 < radicand m L (B x) :=
      fun x hx ↦ lt_trans zero_lt_one (hrad x hx)
    have hdH : ∀ x ∈ U, HasDerivAt (fun y ↦ radicand m L (B y))
        (Real.rpow (B x) (m : ℝ) * deriv B x / L) x := by
      intro x hx
      have hp := ((hdiff x hx).rpow_const (p := (m : ℝ) + 1)
        (Or.inl (ne_of_gt (hBp x hx)))).div_const
        (((m : ℝ) + 1) * L)
      have ht := hp.const_add 1
      convert ht using 1 <;> try rfl
      simp only [add_sub_cancel_right, Real.rpow_eq_pow]
      field_simp
    have hdC : ∀ x ∈ U, HasDerivAt (composed m L B)
        (Real.rpow (B x) (m : ℝ) * deriv B x * Real.rpow (radicand m L (B x)) (L - 1)) x := by
      intro x hx
      convert (hdH x hx).rpow_const (Or.inl (ne_of_gt (hrpos x hx))) using 1 <;> try rfl
      simp only [Real.rpow_eq_pow]
      field_simp
    have hHreg : ContDiffOn ℝ 1 (fun y ↦ radicand m L (B y)) U :=
      contDiffOn_const.add ((hB.rpow_const_of_ne (fun x hx ↦ ne_of_gt (hBp x hx))).div_const _)
    have hreg : ContDiffOn ℝ 1 (composed m L B) U ∧ ContDiffOn ℝ 1 (factor m L B) U :=
      ⟨hHreg.rpow_const_of_ne (fun x hx ↦ ne_of_gt (hrpos x hx)),
        hHreg.inv (fun x hx ↦ ne_of_gt (hrpos x hx))⟩
    have hpos : ∀ x ∈ U, 1 < composed m L B x ∧ 0 < deriv (composed m L B) x ∧
        0 < weight m B x ∧ 0 < factor m L B x := by
      intro x hx
      refine ⟨(hc L hL).bijective.mapsTo (hBp x hx), ?_, ?_, inv_pos.mpr (hrpos x hx)⟩
      · rw [(hdC x hx).deriv]
        exact mul_pos (mul_pos (Real.rpow_pos_of_pos (hBp x hx) _) (hBd x hx))
          (Real.rpow_pos_of_pos (hrpos x hx) _)
      · exact div_pos (Real.rpow_pos_of_pos (hBp x hx) _) (hBd x hx)
    have hlog : ∀ x ∈ U, deriv (composed m L B) x / composed m L B x =
        factor m L B x * Real.rpow (B x) (m : ℝ) * deriv B x := by
      intro x hx
      rw [(hdC x hx).deriv]
      unfold composed coordinate factor
      simp only [Real.rpow_eq_pow, Real.rpow_sub (hrpos x hx), Real.rpow_one]
      field_simp [ne_of_gt (hrpos x hx), ne_of_gt (Real.rpow_pos_of_pos (hrpos x hx) L)]
    have hcancel : ∀ x ∈ U,
        (deriv (composed m L B) x / composed m L B x) * weight m B x = factor m L B x := by
      intro x hx
      rw [hlog x hx]
      unfold weight
      simp only [Real.rpow_eq_pow, Real.rpow_neg (hBp x hx).le]
      have hn := ne_of_gt (Real.rpow_pos_of_pos (hBp x hx) (m : ℝ))
      field_simp [ne_of_gt (hBd x hx), hn]
    refine ⟨hreg, hpos, hlog, hcancel, ?_, ?_⟩
    · intro x hx
      exact (eq_div_iff (ne_of_gt (hpos x hx).2.2.1)).mpr (hcancel x hx)
    · intro x hx
      exact (hdH x hx).inv (ne_of_gt (hrpos x hx))
  have hbounds : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ x ∈ Set.Icc l r,
      |factor m L B x - 1| ≤ C / L ∧ |deriv (factor m L B) x| ≤ C / L := by
    let q : ℝ → ℝ := fun x ↦ Real.rpow (B x) ((m : ℝ) + 1) / ((m : ℝ) + 1)
    let qd : ℝ → ℝ := fun x ↦ Real.rpow (B x) (m : ℝ) * deriv B x
    have hq : ContinuousOn q (Set.Icc l r) :=
      ((hB.rpow_const_of_ne (fun x hx ↦ ne_of_gt (hBp x hx))).div_const _).continuousOn.mono hIU
    have hqd : ContinuousOn qd (Set.Icc l r) :=
      (((hB.rpow_const_of_ne (fun x hx ↦ ne_of_gt (hBp x hx))).continuousOn).mul
        (hB.continuousOn_deriv_of_isOpen hU le_rfl)).mono hIU
    obtain ⟨A0, hA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
    obtain ⟨A1, hA1⟩ := isCompact_Icc.exists_bound_of_continuousOn hqd
    let C := |A0| + |A1| + 1
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC, ?_⟩
    intro L hL x hx
    have hqpos : 0 < q x := div_pos (Real.rpow_pos_of_pos (hBp x (hIU hx)) _) ha
    have h0 : q x ≤ C := by
      have ht := hA0 x hx
      rw [Real.norm_eq_abs, abs_of_pos hqpos] at ht
      dsimp [C]; linarith [le_abs_self A0, abs_nonneg A1]
    have h1 : |qd x| ≤ C := by
      have ht := hA1 x hx
      rw [Real.norm_eq_abs] at ht
      dsimp [C]; linarith [le_abs_self A1, abs_nonneg A0]
    have hH : radicand m L (B x) = 1 + q x / L := by
      dsimp [radicand, q]
      field_simp
    have hqp : 0 ≤ q x / L := (div_pos hqpos hL).le
    have hHp : 0 < 1 + q x / L := by linarith
    have he : (1 + q x / L)⁻¹ - 1 = -(q x / L) / (1 + q x / L) := by
      field_simp
      ring
    constructor
    · change |(radicand m L (B x))⁻¹ - 1| ≤ C / L
      rw [hH, he, abs_div, abs_neg, abs_of_nonneg hqp, abs_of_pos hHp]
      exact (div_le_self hqp (by linarith)).trans (div_le_div_of_nonneg_right h0 hL.le)
    · rw [((hclean L hL).factor_derivative x (hIU hx)).deriv, hH]
      change |-(qd x / L) / (1 + q x / L) ^ 2| ≤ C / L
      rw [abs_div, abs_neg, abs_div, abs_of_pos hL, abs_of_pos (sq_pos_of_pos hHp)]
      exact (div_le_self (div_nonneg (abs_nonneg _) hL.le) (by nlinarith)).trans
        (div_le_div_of_nonneg_right h1 hL.le)
  obtain ⟨C, hC, hbound⟩ := hbounds
  have hconv : ∀ (F : ℝ → ℝ → ℝ) (c : ℝ),
      (∀ L : ℝ, 0 < L → ∀ x ∈ Set.Icc l r, |F L x - c| ≤ C / L) →
      TendstoUniformlyOn F (fun _ ↦ c) Filter.atTop (Set.Icc l r) := by
    intro F c hF
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Filter.eventually_gt_atTop (max 0 (C / ε))] with L hL
    have hLp : 0 < L := lt_of_le_of_lt (le_max_left _ _) hL
    have hlarge : C / ε < L := lt_of_le_of_lt (le_max_right _ _) hL
    have he : C / L < ε := (div_lt_iff₀ hLp).mpr (by
      have := (div_lt_iff₀ hε).mp hlarge
      nlinarith)
    intro x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hF L hLp x hx) he
  refine ⟨?_, ⟨C, hC, hbound⟩, ?_, ?_, ?_⟩
  · intro L hL
    have hcl := hclean L hL
    have hcont := hcl.regularity.1.continuousOn.mono hIU
    have hm : StrictMonoOn (composed m L B) (Set.Icc l r) :=
      strictMonoOn_of_deriv_pos (convex_Icc l r) hcont
        (fun x hx ↦ (hcl.positive x (hIU (interior_subset hx))).2.1)
    refine ⟨hcl, hm, hcont.image_Icc_of_monotoneOn hlr hm.monotoneOn, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    exact (hcl.positive x (hIU hx)).1
  · exact hconv _ 1 (fun L hL x hx ↦ (hbound L hL x hx).1)
  · apply hconv _ 0
    intro L hL x hx
    simpa using (hbound L hL x hx).2
  · intro L hL b W Z hW hZ hWlen hZlen hWeq hZinv
    have hcL := hc L hL
    have hci : ∀ x ∈ Set.Icc l r,
        (inverseWord m L hL).eval (composed m L B x) = B x := by
      intro x hx
      unfold composed
      rw [hcL.inverse_eval (hcL.bijective.mapsTo (hBp x (hIU hx)))]
      exact hcL.left_inverse _ (hBp x (hIU hx))
    have hfi : ∀ x ∈ Set.Icc l r,
        (inverseWord m L hL ++ Z).eval (composed m L B x) = x := by
      intro x hx
      rw [PositiveWord.eval_append, hci x hx]
      exact hZinv x hx
    refine ⟨?_, ?_, ?_, ?_, ?_, hfi, ?_, ?_, ?_⟩
    · apply hW.append
      apply hcL.forward_legal.mono
      rintro z ⟨x, hx, rfl⟩
      rw [hWeq hx]
      exact hBp x (hIU hx)
    · apply PositiveWord.LegalOn.append
      · apply hcL.inverse_legal.mono
        rintro z ⟨x, hx, rfl⟩
        exact hcL.bijective.mapsTo (hBp x (hIU hx))
      · apply hZ.mono
        rintro z ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        rw [hci x hx]
        exact ⟨x, hx, rfl⟩
    · intro x hx
      rw [PositiveWord.eval_append, hWeq hx]
      exact hcL.forward_eval (hBp x (hIU hx))
    · rintro z ⟨x, hx, rfl⟩
      unfold composed
      rw [PositiveWord.eval_append, hcL.inverse_eval (hcL.bijective.mapsTo (hBp x (hIU hx)))]
    · simpa only [List.length_append, hcL.lengths.1, hcL.lengths.2, Nat.add_comm 2]
        using And.intro (Nat.add_le_add_right hWlen 2) (Nat.add_le_add_right hZlen 2)
    · rintro z ⟨x, hx, rfl⟩
      rw [hfi x hx]
    · rintro z ⟨x, hx, rfl⟩
      rw [hfi x hx]
      exact hx
    · simp only [PositiveWord.exponentProduct_append, hcL.products.1, hcL.products.2,
        and_self]

end Hilbert16.WeightCoordinate
