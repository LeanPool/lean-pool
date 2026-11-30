/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.LogPerturbationEstimate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.Hilbert16.Proof.Analysis.OuterWeightEventuallyPositive

/-! # Outer Weight Log Estimate -/

@[expose] public section

namespace Hilbert16

open Set

/-- The quantitative logarithmic part of outer transport.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 350–353;
`coord/PROOF_ROUTE.md`, Section 3, item 3. Node: `C07_OuterWeightLogEstimate`.

Proof. For each index, compactness and C² regularity give a common bound M ≥ 1 for
G, G′, G'' on J=[a,b]. Taking finite maxima gives the same M for every index; if the
index set is empty use M=1. Put d=a⁻¹+a⁻², P=M*d, E=A*d, U=(M+A)*d, V=M+A.
Write R=C-id+G/h, p=G/z, r=R/z, u=(C-z)/z=-p/h+r, v=C′-1.
The quotient rule and z≥a give |p|,|p′|≤P, |r|,|r′|≤E/h², and
|u|,|u′|≤U/h. Differentiating R twice gives v=-G′/h+R′ and
v′=-G''/h+R'', hence |v|,|v′|≤V/h. The remainder bounds use respectively
iteratedDeriv 0, 1 and 2. Choose h₁≥h₀,1,2U,2V. Then |u|,|v|≤1/2,
C=z(1+u)>0 and C′=1+v>0. C² regularity extends these strict inequalities to a
neighborhood of each point, including the endpoints of J.

For |t|≤1/2 set ell(t)=log(1+t)-t. The mean value theorem, or the n=0 and
n=1 cases of Real.abs_log_sub_add_sum_range_le, gives |log(1+t)|≤2|t| and
|ell(t)|≤2t². The chain rule gives (ell(u))′=-u*u′/(1+u) and
(log(1+v))′=v′/(1+v). Thus ell(u) and its spatial derivative are bounded by
2U²/h², and log(1+v) and its derivative by 2V/h.

On the positive neighborhood, Real.rpow_def_of_pos, log_div, log_mul and log_exp
give q=log(weight)=-h*log(1+u)-log(1+v). Consequently
q-p=-h*r-h*ell(u)-log(1+v). The same identity may be differentiated there,
so both its value and its ambient derivative have absolute value at most
(E+2U²+2V)/h. Taking L=E+2U²+2V proves both inequalities uniformly in the
finite index set. For the empty family h₁=h₀ and L=0 suffice. No conclusion is
required for h=0, at z=0, or before the eventual positivity threshold.
-/
theorem outer_weight_log_estimate
    (k : ℕ) (a b : ℝ) (G : Fin k → ℝ → ℝ) (C : Fin k → ℕ → ℝ → ℝ)
    (ha : 0 < a) (hab : a < b)
    (hG : ∀ i, ∀ z ∈ Icc a b, ContDiffAt ℝ 2 (G i) z)
    (hC : ∀ i h, 1 ≤ h → ∀ z ∈ Icc a b, ContDiffAt ℝ 2 (C i h) z)
    (A : ℝ) (hA : 0 ≤ A) (h₀ : ℕ) (hh₀ : 1 ≤ h₀)
    (hR : ∀ h : ℕ, h₀ ≤ h → ∀ i : Fin k, ∀ j : ℕ, j ≤ 2 → ∀ z ∈ Icc a b,
      |iteratedDeriv j (fun x ↦ C i h x - x + G i x / (h : ℝ)) z| ≤
        A / (h : ℝ) ^ 2) :
    let weight := fun (i : Fin k) (h : ℕ) (z : ℝ) ↦
      Real.rpow (C i h z) (-(h : ℝ)) /
        (Real.rpow z (-(h : ℝ)) * deriv (C i h) z)
    ∃ h₁ : ℕ, h₀ ≤ h₁ ∧ 1 ≤ h₁ ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ h : ℕ, h₁ ≤ h → ∀ i : Fin k, ∀ z ∈ Icc a b,
        0 < C i h z ∧ 0 < deriv (C i h) z ∧
        |Real.log (weight i h z) - G i z / z| ≤ L / (h : ℝ) ∧
        |deriv (fun x ↦ Real.log (weight i h x)) z -
          deriv (fun x ↦ G i x / x) z| ≤ L / (h : ℝ) := by
  classical
  dsimp only
  let p := fun (i : Fin k) (x : ℝ) ↦ G i x / x
  have hpreg (i : Fin k) (z : ℝ) (hz : z ∈ Icc a b) : ContDiffAt ℝ 2 (p i) z :=
    (hG i z hz).div contDiffAt_id (ha.trans_le hz.1).ne'
  have hcont (i : Fin k) : ContinuousOn
      (fun z ↦ |p i z| + |deriv (p i) z| + |deriv (G i) z| + |deriv (deriv (G i)) z|)
      (Icc a b) := by
    intro z hz
    have hGd := (hG i z hz).derivWithin (m := 1) (by norm_num)
    exact ((((hpreg i z hz).continuousAt.abs.add
      ((hpreg i z hz).derivWithin (m := 1) (by norm_num)).continuousAt.abs).add
      hGd.continuousAt.abs).add
      (hGd.derivWithin (m := 0) (by norm_num)).continuousAt.abs).continuousWithinAt
  choose t ht htmax using fun i ↦ isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) (hcont i)
  let M : ℝ := ∑ i : Fin k,
    (|p i (t i)| + |deriv (p i) (t i)| + |deriv (G i) (t i)| +
      |deriv (deriv (G i)) (t i)|)
  have hsnon (i : Fin k) : 0 ≤ |p i (t i)| + |deriv (p i) (t i)| +
      |deriv (G i) (t i)| + |deriv (deriv (G i)) (t i)| := by positivity
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hsnon i
  have hbound (i : Fin k) (z : ℝ) (hz : z ∈ Icc a b) :
      |p i z| ≤ M ∧ |deriv (p i) z| ≤ M ∧ |deriv (G i) z| ≤ M ∧
        |deriv (deriv (G i)) z| ≤ M := by
    have hs := (htmax i hz).trans (Finset.single_le_sum
      (fun j _ ↦ hsnon j) (Finset.mem_univ i))
    change _ ≤ M at hs
    exact ⟨by linarith [abs_nonneg (deriv (p i) z), abs_nonneg (deriv (G i) z),
      abs_nonneg (deriv (deriv (G i)) z)],
      by linarith [abs_nonneg (p i z), abs_nonneg (deriv (G i) z),
        abs_nonneg (deriv (deriv (G i)) z)],
      by linarith [abs_nonneg (p i z), abs_nonneg (deriv (p i) z),
        abs_nonneg (deriv (deriv (G i)) z)],
      by linarith [abs_nonneg (p i z), abs_nonneg (deriv (p i) z),
        abs_nonneg (deriv (G i) z)]⟩
  let E := A/a + A/a^2
  let V := A+M
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hV : 0 ≤ V := add_nonneg hA hM
  obtain ⟨hpos, h₀pos, hpos1, hpositive⟩ :=
    outer_weight_eventually_positive k a b G C ha hab hG hC A hA h₀ hh₀ hR
  obtain ⟨H, hH⟩ := exists_nat_gt (max (2*(M+E)) (2*V))
  refine ⟨max hpos H, h₀pos.trans (le_max_left _ _), hpos1.trans (le_max_left _ _),
    E + 2*(M+E)^2 + 2*V, by positivity, ?_⟩
  intro h hh i z hz
  have hhposnat : hpos ≤ h := (le_max_left _ _).trans hh
  have hh₀' := h₀pos.trans hhposnat
  have hh1 := hpos1.trans hhposnat
  have hh1R : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hhpos : (0 : ℝ) < h := by linarith
  have hhne := hhpos.ne'
  have hHh : (H : ℝ) ≤ h := by exact_mod_cast (le_max_right hpos H).trans hh
  have hUh : 2*(M+E) ≤ (h : ℝ) := ((le_max_left _ _).trans_lt hH).le.trans hHh
  have hVh : 2*V ≤ (h : ℝ) := ((le_max_right _ _).trans_lt hH).le.trans hHh
  have hzpos : 0 < z := ha.trans_le hz.1
  obtain ⟨hcpos, hdpos⟩ := hpositive h hhposnat i z hz
  refine ⟨hcpos, hdpos, ?_⟩
  let R := fun x ↦ C i h x - x + G i x / (h : ℝ)
  let r := fun x ↦ R x / x
  let v := fun x ↦ deriv (C i h) x - 1
  have hc := hC i h hh1 z hz
  have hg := hG i z hz
  have hdR : HasDerivAt R (deriv (C i h) z - 1 + deriv (G i) z / (h : ℝ)) z :=
    ((hc.differentiableAt (by norm_num)).hasDerivAt.sub (hasDerivAt_id z)).add
      ((hg.differentiableAt (by norm_num)).hasDerivAt.div_const _)
  have hrem0 : |R z| ≤ A/(h : ℝ)^2 := by
    simpa only [iteratedDeriv_zero] using hR h hh₀' i 0 (by omega) z hz
  have hrem1 : |deriv R z| ≤ A/(h : ℝ)^2 := by
    simpa only [iteratedDeriv_one] using hR h hh₀' i 1 (by omega) z hz
  have hrem2 : |deriv (deriv (C i h)) z + deriv (deriv (G i)) z / (h : ℝ)| ≤
      A/(h : ℝ)^2 := by
    have he := hR h hh₀' i 2 (by omega) z hz
    have hadd := iteratedDeriv_fun_add (hc.sub contDiffAt_id) (hg.div_const (h : ℝ))
    have hsub := iteratedDeriv_fun_sub hc contDiffAt_id
    simp only [id_eq] at hadd hsub
    rw [hadd, hsub, iteratedDeriv_div_const, iteratedDeriv_id] at he
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, ↓reduceIte, sub_zero] using he
  have hdr : HasDerivAt r (deriv R z / z - R z / z^2) z := by
    apply (hdR.fun_div (hasDerivAt_id z) hzpos.ne').congr_deriv
    rw [hdR.deriv]
    dsimp only [id_eq]
    field_simp [hzpos.ne']
  have hdv : HasDerivAt v (deriv (deriv (C i h)) z) z := by
    simpa only [sub_zero] using
      (((hc.derivWithin (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasDerivAt.sub_const 1)
  have hquot (x : ℝ) (hx : |x| ≤ A/(h : ℝ)^2) : |x/z| ≤ (A/a)/(h : ℝ)^2 := by
    rw [abs_div, abs_of_pos hzpos]
    calc
      _ ≤ (A/(h : ℝ)^2)/a := div_le_div₀ (by positivity) hx ha hz.1
      _ = _ := by ring
  have hquot2 (x : ℝ) (hx : |x| ≤ A/(h : ℝ)^2) :
      |x/z^2| ≤ (A/a^2)/(h : ℝ)^2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg z)]
    calc
      _ ≤ (A/(h : ℝ)^2)/a^2 := div_le_div₀ (by positivity) hx (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le hz.1 2)
      _ = _ := by ring
  have hr0 : |r z| ≤ E/(h : ℝ)^2 := by
    exact (hquot _ hrem0).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  have hr1 : |deriv R z/z - R z/z^2| ≤ E/(h : ℝ)^2 := by
    calc
      _ ≤ |deriv R z/z| + |R z/z^2| := abs_sub _ _
      _ ≤ (A/a)/(h : ℝ)^2 + (A/a^2)/(h : ℝ)^2 :=
        add_le_add (hquot _ hrem1) (hquot2 _ hrem0)
      _ = _ := by dsimp [E]; ring
  have herror (x y : ℝ) (hy : |y| ≤ M)
      (he : |x + y / (h : ℝ)| ≤ A/(h : ℝ)^2) : |x| ≤ V/(h : ℝ) := by
    calc
      |x| = |(x+y/(h : ℝ))-y/(h : ℝ)| := by congr 1; ring
      _ ≤ |x+y/(h : ℝ)| + |y/(h : ℝ)| := abs_sub _ _
      _ ≤ A/(h : ℝ)^2 + M/(h : ℝ) := by
        rw [abs_div, abs_of_pos hhpos]
        exact add_le_add he (div_le_div_of_nonneg_right hy hhpos.le)
      _ ≤ V/(h : ℝ) := by
        dsimp [V]; rw [add_div]
        exact add_le_add (div_le_div_of_nonneg_left hA hhpos (by nlinarith)) le_rfl
  have hv0 : |v z| ≤ V/(h : ℝ) := by
    apply herror _ _ (hbound i z hz).2.2.1
    rwa [hdR.deriv] at hrem1
  have hv1 := herror _ _ (hbound i z hz).2.2.2 hrem2
  have hest := log_perturbation_estimate (p i) r v z (deriv (p i) z)
    (deriv R z/z-R z/z^2) (deriv (deriv (C i h)) z) (h : ℝ) M E V
    ((hpreg i z hz).differentiableAt (by norm_num)).hasDerivAt hdr hdv
    hh1R hM hE hV hUh hVh (hbound i z hz).1 (hbound i z hz).2.1 hr0 hr1 hv0 hv1
  have heq : (fun x ↦ Real.log (Real.rpow (C i h x) (-(h : ℝ)) /
      (Real.rpow x (-(h : ℝ)) * deriv (C i h) x))) =ᶠ[nhds z]
      (fun x ↦ -(h : ℝ) * Real.log (1 + (-p i x / (h : ℝ) + r x)) -
        Real.log (1+v x)) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hcpos),
      (hc.derivWithin (m := 1) (by norm_num)).continuousAt.eventually (lt_mem_nhds hdpos),
      continuousAt_id.eventually (lt_mem_nhds hzpos)] with x hx hdx hxp
    change 0 < x at hxp
    have hnorm : 1 + (-p i x/(h : ℝ)+r x) = C i h x/x := by
      dsimp [p, r, R]
      field_simp [hhne, hxp.ne']
      ring
    simp only [Real.rpow_eq_pow]
    rw [hnorm, Real.log_div (Real.rpow_pos_of_pos hx _).ne'
        (mul_pos (Real.rpow_pos_of_pos hxp _) hdx).ne',
      Real.log_mul (Real.rpow_pos_of_pos hxp _).ne' hdx.ne',
      Real.log_rpow hx, Real.log_rpow hxp, Real.log_div hx.ne' hxp.ne']
    dsimp [v]
    rw [show 1 + (deriv (C i h) x - 1) = deriv (C i h) x by ring]
    ring
  have heqz := heq.self_of_nhds
  dsimp only at heqz
  rw [heqz, heq.deriv_eq]
  exact hest

end Hilbert16
