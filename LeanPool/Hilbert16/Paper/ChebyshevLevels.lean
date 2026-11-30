/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevInteriorSimpleFibers
public import LeanPool.Hilbert16.Paper.ExteriorGrowth

/-!
# Regular levels of the squared Chebyshev polynomial

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
`lem:geom` (2)–(3), lines 184–189. DAG node: `G01L_ChebyshevLevels`.

The source uses the exact function `q(x) = (T_s(x) / 2)^2`. Its internal regular
levels count the upper host intersections; its external levels describe the two
bottom corners and the horizontal sublevel intervals. The theorem retains the
stronger range `s ≥ 1` of the DAG, although the host later uses `s ≥ 2`.
-/

@[expose] public section

namespace Hilbert16

/-- The squared Chebyshev levels used by the source polynomial host.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
`lem:geom` (2)–(3), lines 184–189; DAG node `G01L_ChebyshevLevels`.

Proof, following the source construction and filling its omitted details:

1. Write `p(x) = P.eval x`. The Mathlib parity identity
   `Polynomial.Chebyshev.T_eval_neg` gives `p(-x) = (-1)^s * p(x)`, so squaring
   gives evenness of `q`. The Mathlib bound `abs_eval_T_real_le_one` gives
   `|p(x)| ≤ 1` on `[-1,1]`; hence `0 ≤ q(x) ≤ 1/4` there.

2. Polynomial differentiation gives `q'(x) = p(x) * P.derivative.eval x / 2`.
   Here `Polynomial.deriv` identifies algebraic derivative evaluation with the
   ordinary real derivative. Thus `q'(x)` is nonzero exactly when the displayed
   product is nonzero. Differentiating `q(-x) = q(x)` also gives
   `q'(-x) = -q'(x)`.

3. For `0 < u < 1/4`, set `a = 2 * sqrt u`, so `0 < a < 1` and `a^2 = 4*u`.
   Factoring `p(x)^2 - a^2` shows that the full real fiber of `q` at `u` is
   the disjoint union of the fibers of `p` at `a` and at `-a`. The child
   `G01L_InteriorSimpleFibers` supplies exactly `s` distinct points in each
   fiber, all in `(-1,1)` with `P.derivative.eval x ≠ 0`. It obtains them as
   `cos ((k*pi + arccos ((-1)^k * a)) / s)` for `0 ≤ k < s`, uses the degree
   bound to exclude further roots, and proves simplicity using `T' = s*U`
   and the sine evaluation of `U`. The two fibers are disjoint because `a>0`.
   Their union is finite and has cardinality `2*s`. On it `p(x)=a` or `p(x)=-a`
   is nonzero, so step 2 proves both derivative conclusions in the statement.

4. The child `G01L_ExteriorGrowth` gives `p(1)=1`, strict increase of `p` on
   `[1,infinity)`, the bound `p(x) ≥ x` there, and positive derivative for `x>1`.
   Its proof uses `x = cosh t`, `T_s(cosh t) = cosh(s*t)`, and
   `P.derivative.eval (cosh t) * sinh t = s * sinh(s*t)` for `t>0`.
   Squaring preserves strict order for these positive values, so `q` is
   strictly increasing on `[1,infinity)` and `q(1)=1/4`. Step 2 gives `q'>0`
   for `x>1`. The estimate `q(x) ≥ x^2/4 ≥ x` for `x≥4` proves the full limit
   at positive infinity: for any threshold `A`, take `x≥max(4,A)`.

5. For `u>1/4`, set `a=2*sqrt u>1`. The same exterior child supplies the
   unique `b>1` with `p(b)=a`, explicitly `b=cosh(arcosh(a)/s)`. Hence `q(b)=u`.
   Conversely, for `c>1`, `p(c)≥1`, so `q(c)=u` forces `p(c)=a` and then `c=b`.
   Step 4 gives `q'(b)>0`.

6. For arbitrary real `x`, set `r=|x|`; evenness gives `q(x)=q(r)`. If `r≤1`,
   the interval bound gives `q(r)≤1/4<u` and `r<b`. If `r>1`, strict increase
   of `q` gives `q(r)<u` iff `r<b`, `q(r)=u` iff `r=b`, and `q(r)≤u` iff `r≤b`.
   Together these cases give the complete level set `{-b,b}`, strict sublevel
   interval `(-b,b)`, and closed sublevel interval `[-b,b]`. Since `b>1` the
   endpoints are distinct, and step 2 yields `q'(-b)=-q'(b)<0`.

Edge cases: `s=1` gives `q(x)=x^2/4` and satisfies every conclusion. `s=0`
is excluded because the polynomial is constant. At `u=0` the two signed fibers
coincide and the derivative of `q` vanishes; at `u=1/4` internal extrema can
occur. Both levels are excluded from the simple-level assertion. The exterior
derivative argument is only used for `x>1`, so it never divides by `sinh 0`.
-/
theorem chebyshev_levels (s : ℕ) (hs : 1 ≤ s) :
    let P : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (s : ℤ)
    let q : ℝ → ℝ := fun x ↦ (P.eval x / 2) ^ 2
    Function.Even q ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q x ∧ q x ≤ 1 / 4) ∧
      (∀ u : ℝ, 0 < u → u < 1 / 4 →
        {x : ℝ | q x = u}.Finite ∧
          {x : ℝ | q x = u}.ncard = 2 * s ∧
          ∀ x : ℝ, q x = u →
            x ∈ Set.Ioo (-1 : ℝ) 1 ∧
              deriv q x ≠ 0 ∧ P.eval x * P.derivative.eval x ≠ 0) ∧
      StrictMonoOn q (Set.Ici 1) ∧
      q 1 = 1 / 4 ∧
      Filter.Tendsto q Filter.atTop Filter.atTop ∧
      (∀ x : ℝ, 1 < x → 0 < deriv q x) ∧
      (∀ u : ℝ, 1 / 4 < u →
        ∃ b : ℝ, 1 < b ∧ q b = u ∧
          (∀ c : ℝ, 1 < c → q c = u → c = b) ∧
          {x : ℝ | q x = u} = ({-b, b} : Set ℝ) ∧
          {x : ℝ | q x < u} = Set.Ioo (-b) b ∧
          {x : ℝ | q x ≤ u} = Set.Icc (-b) b ∧
          deriv q (-b) ≠ 0 ∧ deriv q b ≠ 0) := by
  classical
  dsimp only
  let P : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (s : ℤ)
  let q : ℝ → ℝ := fun x ↦ (P.eval x / 2) ^ 2
  change Function.Even q ∧ _
  obtain ⟨hp1, hpmono, hplower, _, hpder, hpsurj, _⟩ :=
    chebyshev_exterior_growth s hs
  change P.eval 1 = 1 at hp1
  change StrictMonoOn (fun x ↦ P.eval x) (Set.Ici 1) at hpmono
  change ∀ x : ℝ, 1 ≤ x → x ≤ P.eval x at hplower
  change ∀ x : ℝ, 1 < x → 0 < P.derivative.eval x at hpder
  have heven : Function.Even q := by
    intro x
    simp only [q, P, Polynomial.Chebyshev.T_eval_neg, mul_div_assoc, mul_pow]
    have hsign : (((s : ℤ).negOnePow : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (s : ℤ).negOnePow with h | h <;> simp [h]
    rw [hsign, one_mul]
  have hbound (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      0 ≤ q x ∧ q x ≤ 1 / 4 := by
    have h := Polynomial.Chebyshev.abs_eval_T_real_le_one (s : ℤ)
      (show |x| ≤ 1 from abs_le.mpr hx)
    change |P.eval x| ≤ 1 at h
    have hsq : (P.eval x) ^ 2 ≤ 1 := by
      obtain ⟨hl, hu⟩ := abs_le.mp h
      nlinarith
    dsimp [q]
    constructor
    · positivity
    · nlinarith
  have hder (x : ℝ) : deriv q x = P.eval x * P.derivative.eval x / 2 := by
    have h := ((P.hasDerivAt x).div_const 2).pow 2
    convert h.deriv using 1
    dsimp [q]
    ring
  have hregular (x : ℝ) (hval : P.eval x ≠ 0) (hd : P.derivative.eval x ≠ 0) :
      deriv q x ≠ 0 ∧ P.eval x * P.derivative.eval x ≠ 0 := by
    rw [hder]
    exact ⟨div_ne_zero (mul_ne_zero hval hd) (by norm_num), mul_ne_zero hval hd⟩
  have hinterior (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1 / 4) :
      {x : ℝ | q x = u}.Finite ∧ {x : ℝ | q x = u}.ncard = 2 * s ∧
        ∀ x : ℝ, q x = u → x ∈ Set.Ioo (-1 : ℝ) 1 ∧
          deriv q x ≠ 0 ∧ P.eval x * P.derivative.eval x ≠ 0 := by
    let a := 2 * Real.sqrt u
    have hsqrt := Real.sq_sqrt hu0.le
    have ha0 : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.2 hu0)
    have hasq : a ^ 2 = 4 * u := by dsimp [a]; nlinarith
    have ha1 : a < 1 := by nlinarith
    obtain ⟨hfpos, hcpos, hrpos, _⟩ :=
      chebyshev_interior_simple_fibers s hs a (by linarith) ha1
    obtain ⟨hfneg, hcneg, hrneg, _⟩ :=
      chebyshev_interior_simple_fibers s hs (-a) (by linarith) (by linarith)
    change {x : ℝ | P.eval x = a}.Finite at hfpos
    change {x : ℝ | P.eval x = -a}.Finite at hfneg
    change {x : ℝ | P.eval x = a}.ncard = s at hcpos
    change {x : ℝ | P.eval x = -a}.ncard = s at hcneg
    have hsplit (x : ℝ) : q x = u ↔ P.eval x = a ∨ P.eval x = -a := by
      dsimp [q]
      constructor
      · intro hx
        have heq : (P.eval x) ^ 2 = a ^ 2 := by nlinarith
        exact (sq_eq_sq_iff_eq_or_eq_neg).mp heq
      · rintro (hx | hx) <;> rw [hx] <;> nlinarith
    have hset : {x : ℝ | q x = u} =
        {x : ℝ | P.eval x = a} ∪ {x : ℝ | P.eval x = -a} := by
      ext x
      exact hsplit x
    have hdisj : Disjoint {x : ℝ | P.eval x = a} {x : ℝ | P.eval x = -a} := by
      rw [Set.disjoint_left]
      intro x hx hy
      change P.eval x = a at hx
      change P.eval x = -a at hy
      linarith
    refine ⟨hset ▸ hfpos.union hfneg, ?_, ?_⟩
    · rw [hset, Set.ncard_union_eq hdisj hfpos hfneg, hcpos, hcneg]
      omega
    · intro x hx
      rcases (hsplit x).mp hx with hpos | hneg
      · obtain ⟨hxi, hxd, _⟩ := hrpos x hpos
        exact ⟨hxi, hregular x (by rw [hpos]; exact ne_of_gt ha0) hxd⟩
      · obtain ⟨hxi, hxd, _⟩ := hrneg x hneg
        exact ⟨hxi, hregular x (by rw [hneg]; exact neg_ne_zero.mpr (ne_of_gt ha0)) hxd⟩
  have hmono : StrictMonoOn q (Set.Ici 1) := by
    intro x hx y hy hxy
    have hpx := hplower x hx
    have hpy := hplower y hy
    have hlt := hpmono hx hy hxy
    have hx1 : 1 ≤ x := hx
    have hy1 : 1 ≤ y := hy
    dsimp [q]
    apply (sq_lt_sq₀ (by linarith) (by linarith)).2
    linarith
  have hq1 : q 1 = 1 / 4 := by simp [q, hp1]; norm_num
  have htop : Filter.Tendsto q Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono' Filter.atTop _ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with x hx
    have hpx := hplower x (by linarith)
    dsimp [q]
    nlinarith
  have hposder (x : ℝ) (hx : 1 < x) : 0 < deriv q x := by
    rw [hder]
    have hpx := hplower x hx.le
    exact div_pos (mul_pos (by linarith) (hpder x hx)) (by norm_num)
  refine ⟨heven, hbound, hinterior, hmono, hq1, htop, hposder, ?_⟩
  intro u hu
  have hu0 : 0 < u := by linarith
  let a := 2 * Real.sqrt u
  have hsqrt := Real.sq_sqrt hu0.le
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hasq : a ^ 2 = 4 * u := by dsimp [a]; nlinarith
  have ha1 : 1 < a := by nlinarith
  obtain ⟨b, hb, hpb, _, _⟩ := hpsurj a ha1
  change P.eval b = a at hpb
  have hqb : q b = u := by dsimp [q]; rw [hpb]; nlinarith
  have hqabs (x : ℝ) : q |x| = q x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, heven x]
  have hcmp (r : ℝ) (hr : 0 ≤ r) :
      (q r < u ↔ r < b) ∧ (q r ≤ u ↔ r ≤ b) ∧ (q r = u ↔ r = b) := by
    by_cases hr1 : r ≤ 1
    · have hqr := (hbound r ⟨by linarith, hr1⟩).2
      have hlt : q r < u := lt_of_le_of_lt hqr hu
      have hrb : r < b := lt_of_le_of_lt hr1 hb
      exact ⟨iff_of_true hlt hrb, iff_of_true hlt.le hrb.le,
        iff_of_false (ne_of_lt hlt) (ne_of_lt hrb)⟩
    · have hr1' : r ∈ Set.Ici (1 : ℝ) := (lt_of_not_ge hr1).le
      have hb1 : b ∈ Set.Ici (1 : ℝ) := hb.le
      rw [← hqb]
      exact ⟨hmono.lt_iff_lt hr1' hb1, hmono.le_iff_le hr1' hb1,
        hmono.injOn.eq_iff hr1' hb1⟩
  have hnegder : deriv q (-b) = -deriv q b := by
    have heq : (fun x ↦ q (-x)) = q := funext heven
    have h := deriv_comp_neg q b
    rw [heq] at h
    linarith
  refine ⟨b, hb, hqb, ?_, ?_, ?_, ?_, ?_, (ne_of_gt (hposder b hb))⟩
  · intro c hc hqc
    exact hmono.injOn hc.le hb.le (hqc.trans hqb.symm)
  · ext x
    change q x = u ↔ x = -b ∨ x = b
    rw [← hqabs x, (hcmp |x| (abs_nonneg x)).2.2]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exfalso; linarith
        · exact h
    · rw [abs_of_nonpos hx]
      constructor
      · intro h; left; linarith
      · rintro (h | h) <;> linarith
  · ext x
    change q x < u ↔ -b < x ∧ x < b
    rw [← hqabs x, (hcmp |x| (abs_nonneg x)).1, abs_lt]
  · ext x
    change q x ≤ u ↔ -b ≤ x ∧ x ≤ b
    rw [← hqabs x, (hcmp |x| (abs_nonneg x)).2.1, abs_le]
  · rw [hnegder]
    exact neg_ne_zero.mpr (ne_of_gt (hposder b hb))

end Hilbert16
