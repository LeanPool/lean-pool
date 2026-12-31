/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power barriers for a supplied normalized saddle orbit

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, expanding the corrected forward
Dulac passage in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267.
DAG node: `G09C_ScalarPowerBarrier`.

The independent variable is the positive unstable coordinate `y`; the state is `z y`.
The open field domain has coordinate order `(state, independent variable)`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

private theorem scalar_power_bounds_on_confined_segment
    {E : ℝ → ℝ → ℝ} {r R M c s b : ℝ} {z : ℝ → ℝ}
    (hs : 0 < s) (hb : b ≤ 1) (hrR : r ≤ R) (hM : 0 ≤ M)
    (hrate : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, c ≤ r - E x y)
    (herror : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |E x y| ≤ M * x * y)
    (hz : ContinuousOn z (Icc s b)) (hzs : z s = 1)
    (hzode : ∀ y ∈ Ioo s b, HasDerivAt z (z y * (-r + E (z y) y) / y) y)
    (v : ℝ) (hv : v ∈ Icc s b) (hconf : ∀ y ∈ Icc s v, 0 < z y ∧ z y ≤ 1) :
    ∀ y ∈ Icc s v, (s / y) ^ (R + M) ≤ z y ∧ z y ≤ (s / y) ^ c := by
  classical
  have hypos {y : ℝ} (hy : y ∈ Icc s b) : 0 < y := hs.trans_le hy.1
  have hratio {y : ℝ} (hy : y ∈ Icc s b) : 0 < s / y := div_pos hs (hypos hy)
  have hsub : Icc s v ⊆ Icc s b := Icc_subset_Icc_right hv.2
  have hlogz := (hz.mono hsub).log (fun y hy ↦ (hconf y hy).1.ne')
  have hlogy : ContinuousOn Real.log (Icc s v) :=
    continuousOn_id.log (fun y hy ↦ (hypos (hsub hy)).ne')
  have hd (a y : ℝ) (hy : y ∈ Ioo s v) :
      HasDerivAt (fun t ↦ Real.log (z t) + a * (Real.log t - Real.log s))
        ((a - r + E (z y) y) / y) y := by
    have hz0 := (hconf y ⟨hy.1.le, hy.2.le⟩).1.ne'
    have hy0 := (hs.trans hy.1).ne'
    convert ((hzode y ⟨hy.1, hy.2.trans_le hv.2⟩).log hz0).add
      (((Real.hasDerivAt_log hy0).sub_const (Real.log s)).const_mul a) using 1
    field_simp
    ring
  have hsign (y : ℝ) (hy : y ∈ Ioo s v) :
      0 ≤ (R + M - r + E (z y) y) / y ∧
        (c - r + E (z y) y) / y ≤ 0 := by
    have hyb : y ∈ Icc s b := hsub ⟨hy.1.le, hy.2.le⟩
    have hyunit : y ∈ Icc (0 : ℝ) 1 := ⟨(hypos hyb).le, hyb.2.trans hb⟩
    have hzunit : z y ∈ Icc (0 : ℝ) 1 :=
      ⟨(hconf y ⟨hy.1.le, hy.2.le⟩).1.le, (hconf y ⟨hy.1.le, hy.2.le⟩).2⟩
    have he := (abs_le.mp (herror (z y) hzunit y hyunit)).1
    have hmul : M * z y * y ≤ M := by
      calc
        M * z y * y ≤ M * 1 * y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzunit.2 hM) hyunit.1
        _ ≤ M := by nlinarith [hyunit.2]
    have hr' := hrate (z y) hzunit y hyunit
    exact ⟨div_nonneg (by linarith) (hypos hyb).le,
      div_nonpos_of_nonpos_of_nonneg (by linarith) (hypos hyb).le⟩
  have hmono : MonotoneOn
      (fun y ↦ Real.log (z y) + (R + M) * (Real.log y - Real.log s)) (Icc s v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hlogz.add ((hlogy.sub continuousOn_const).const_mul _))
    · intro y hy
      exact (hd (R + M) y (by simpa using hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      change 0 ≤ deriv (fun t ↦ Real.log (z t) +
        (R + M) * (Real.log t - Real.log s)) y
      rw [(hd (R + M) y (by simpa using hy)).deriv]
      exact (hsign y (by simpa using hy)).1
  have hanti : AntitoneOn
      (fun y ↦ Real.log (z y) + c * (Real.log y - Real.log s)) (Icc s v) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hlogz.add ((hlogy.sub continuousOn_const).const_mul _))
    · intro y hy
      exact (hd c y (by simpa using hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      change deriv (fun t ↦ Real.log (z t) + c * (Real.log t - Real.log s)) y ≤ 0
      rw [(hd c y (by simpa using hy)).deriv]
      exact (hsign y (by simpa using hy)).2
  intro y hy
  have hlo := hmono (left_mem_Icc.mpr hv.1) hy hy.1
  have hup := hanti (left_mem_Icc.mpr hv.1) hy hy.1
  simp only [hzs, Real.log_one, sub_self, mul_zero, add_zero] at hlo hup
  have hzpos := (hconf y hy).1
  rw [Real.rpow_def_of_pos (hratio (hsub hy)),
    Real.rpow_def_of_pos (hratio (hsub hy)),
    ← Real.exp_log hzpos, Real.exp_le_exp, Real.exp_le_exp,
    Real.log_div hs.ne' (hypos (hsub hy)).ne']
  constructor <;> nlinarith

/-- An existing normalized orbit stays positive and satisfies two-sided power bounds.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; the authorized corrected forward passage
expanding manuscript §2.4, lines 265–267. The confinement details below are supplied by the
stage-1 proof, since the manuscript does not give this comparison argument explicitly.

The initial state is `z s = 1`. The derivative equation is required only on `Ioo s b`,
while continuity and field-domain membership include both endpoints. Positivity and confinement
are conclusions. The singleton case `b = s` is allowed. The strict upper conclusion holds on
`Ioc s b`, and the non-strict power bounds hold on `Icc s b`.

This theorem compares a supplied solution segment; it does not construct a solution through `b`.
All notions in the statement are Mathlib notions, with no auxiliary ODE predicate.

Proof (the eight steps of the DAG):

1. Handle the singleton and fix the comparison powers. Put A=R+M. Since 0<r<=R and M>=0, A>0. If
b=s, the only y in [s,b] is s; z(s)=1, s/s=1, and both powers are 1, while the strict conclusion has
empty domain. Hence assume s<b. For y in [s,b], y>=s>0, so all divisions below are legitimate. Write
L(y)=(s/y)^A and U(y)=(s/y)^c.

2. Derive strict entry using only continuity and the interior ODE. Define H(y)=z(y)*(-r+E(z(y),y))/y
on [s,b]. Smoothness of E implies continuity on O, the supplied graph lies in O, and z is continuous
on [s,b]; thus H is continuous on this closed interval. At the initial point, (1,s) belongs to the
closed unit square, and H(s)=(-r+E(1,s))/s<=-c/s<0. Continuity of H at s within [s,b] and z(s)=1
give e with s<e<b such that H(y)<0 and z(y)>0 for all y in [s,e]. This neighborhood argument uses
continuity of E on O even at points where z might exceed 1; it does not assume confinement. For y in
(s,e), the supplied HasDerivAt equation gives deriv z y=H(y)<0. Apply M_C07_StrictAntiOfDerivNeg on
the convex interval [s,e], using continuity also at s and e. It yields z(y)<z(s)=1 for s<y<=e.
Therefore 0<z(y)<1 on (s,e], without assuming an ordinary derivative at s.

3. Compare logarithmic derivatives on any already confined segment. Fix v in [s,b] such that
0<z(y)<=1 for all y in [s,v]. If v=s, the desired estimates are the initial identity. Otherwise, for
y in (s,v), both z(y) and y are in [0,1], so |E(z(y),y)|<=M*z(y)*y<=M. Together with r<=R and
r-E(z(y),y)>=c this gives -A<=-r+E(z(y),y)<=-c. The positive z(y) permits M_C03_LogDerivative
applied to the supplied ODE: (log z) prime(y)=(-r+E(z(y),y))/y. Applying the same leaf to the
identity function gives (log y) prime=1/y. Hence the continuous functions g_A(y)=log z(y)+A*(log
y-log s) and g_c(y)=log z(y)+c*(log y-log s) have derivatives (A-r+E(z(y),y))/y>=0 and
(c-r+E(z(y),y))/y<=0 respectively on (s,v). Positivity on the entire closed segment supplies
continuity of log z, including the endpoints.

4. Obtain the closed-segment power inequalities. Apply the derivative-sign leaves to g_A and g_c on
the convex interval [s,v]. Their differentiability on its interior was established in step 3, and
both equal zero at s. Thus 0<=g_A(y) and g_c(y)<=0 for all y in [s,v], including v even if v=b.
Rearranging gives A*(log s-log y)<=log z(y)<=c*(log s-log y). Since s,y>0, M_C03_LogQuotient
identifies log s-log y with log(s/y). Monotonicity of exp, exp(log z(y))=z(y) for positive z(y), and
M_G10_PositiveRpowExp give L(y)<=z(y)<=U(y). This is a conditional estimate only on the confined
segment; no confinement conclusion has yet been assumed for later times.

5. Record continuous barriers with strict endpoint margins. For every y in [s,b], the base s/y is
positive and at most 1. The formula L(y)=exp(A*log(s/y)) makes L(y)>0. Likewise
U(y)=exp(c*log(s/y))<=1 because log(s/y)<=0 and c>0. If y>s, then s/y<1, so log(s/y)<0 and U(y)<1.
The positive-base formula also makes L and U continuous on [s,b], since y is bounded below by s>0.
These are elementary continuity and order properties of real log and exp; no estimate is asserted at
y=0.

6. Take the supremum of strictly confined initial segments. Let S={v in [s,b] : for every y in
(s,v], 0<z(y)<1}, and let T=sup S. Step 2 gives e in S with e>s, so S is nonempty, and b bounds it
above. By the defining least-upper-bound properties, e<=T; M_C01_ConditionalSupUpperBound gives
T<=b. Thus s<T<=b. If s<=y<T, there is v in S with y<v: otherwise y would bound S above and its
supremum would satisfy T<=y. On [s,v], z(s)=1 and the defining property of S give exactly the
confinement hypothesis in step 3. Consequently steps 3-5 give L(y)<=z(y)<=U(y) and, when y>s,
0<z(y)<1. No assertion that T belongs to S is used in this step.

7. Pass to the supremum without losing strict positivity. The three functions L,z,U are continuous
at T within [s,b]. Let y approach T from below through (s,T); such points exist since T>s (for
example y_n=T-(T-s)/(n+2)). The inequalities of step 6 pass to the limit by closedness of the real
order, giving L(T)<=z(T)<=U(T). Step 5 gives the strict numerical bounds L(T)>0 and U(T)<1 because
s<T. Hence 0<z(T)<1, even if T=b and no derivative is supplied there. Combining this with step 6 for
earlier times proves T belongs to S. In particular strictness is obtained from the power barriers at
T, not by passing a strict inequality directly to a limit.

8. Rule out an early exit and conclude at the terminal endpoint. If T<b, continuity of z at T within
[s,b] and 0<z(T)<1 give delta>0 such that T+delta<=b and 0<z(y)<1 on [T,T+delta]. Combine this
neighborhood with T in S to get T+delta in S, contradicting that T is an upper bound of S. Therefore
T=b. Steps 6 and 7 now supply L(y)<=z(y)<=U(y) throughout [s,b], and step 5 supplies 0<L(y), U(y)<=1
and U(y)<1 whenever s<y<=b. At y=s both barriers and z equal 1. These are exactly the original
conclusions for the supplied solution segment; no existence, uniqueness or parameter regularity has
been inferred.
-/
theorem scalarPowerBarrier
    (Ω : Set (ℝ × ℝ)) (_hΩ : IsOpen Ω)
    (_hbox : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ Ω)
    (E : ℝ → ℝ → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ E p.1 p.2) Ω)
    (r R M c : ℝ)
    (_hr : 0 < r) (hrR : r ≤ R) (hM : 0 ≤ M) (hc : 0 < c)
    (hrate : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, c ≤ r - E x y)
    (herror : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |E x y| ≤ M * x * y)
    (s b : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Icc s 1)
    (z : ℝ → ℝ) (hz : ContinuousOn z (Icc s b))
    (hzs : z s = 1)
    (hzΩ : ∀ y ∈ Icc s b, (z y, y) ∈ Ω)
    (hzode : ∀ y ∈ Ioo s b, HasDerivAt z (z y * (-r + E (z y) y) / y) y) :
    (∀ y ∈ Icc s b,
      0 < (s / y) ^ (R + M) ∧
        (s / y) ^ (R + M) ≤ z y ∧
        z y ≤ (s / y) ^ c ∧ (s / y) ^ c ≤ 1) ∧
      ∀ y ∈ Ioc s b, z y < 1 := by
  classical
  have hypos {y : ℝ} (hy : y ∈ Icc s b) : 0 < y := hs.1.trans_le hy.1
  have hratio {y : ℝ} (hy : y ∈ Icc s b) : 0 < s / y := div_pos hs.1 (hypos hy)
  have hratio_le {y : ℝ} (hy : y ∈ Icc s b) : s / y ≤ 1 :=
    (div_le_one (hypos hy)).2 hy.1
  have hupper {y : ℝ} (hy : y ∈ Icc s b) : (s / y) ^ c ≤ 1 :=
    Real.rpow_le_one (hratio hy).le (hratio_le hy) hc.le
  have hstrict {y : ℝ} (hy : y ∈ Ioc s b) : (s / y) ^ c < 1 :=
    Real.rpow_lt_one (hratio ⟨hy.1.le, hy.2⟩).le
      ((div_lt_one (hypos ⟨hy.1.le, hy.2⟩)).2 hy.1) hc
  have hpowcont (a : ℝ) : ContinuousOn (fun y ↦ (s / y) ^ a) (Icc s b) := by
    have hd : ContinuousOn (fun y ↦ s / y) (Icc s b) :=
      continuousOn_const.div continuousOn_id (fun y hy ↦ (hypos hy).ne')
    exact (Real.continuous_exp.comp_continuousOn
      ((hd.log (fun y hy ↦ (hratio hy).ne')).mul_const a)).congr
      (fun y hy ↦ Real.rpow_def_of_pos (hratio hy) a)
  have hbounds := scalar_power_bounds_on_confined_segment hs.1 hb.2 hrR hM hrate herror hz hzs hzode
  rcases eq_or_lt_of_le hb.1 with hsb | hsb
  · subst b
    constructor
    · intro y hy
      have hy' : y = s := le_antisymm hy.2 hy.1
      subst y
      simp [hzs, hs.1.ne']
    · intro y hy
      exact (not_lt_of_ge hy.2 hy.1).elim
  let F : ℝ → ℝ := fun y ↦ z y * (-r + E (z y) y) / y
  have hF : ContinuousOn F (Icc s b) := by
    exact (hz.mul (continuousOn_const.add
      (hE.continuousOn.comp (hz.prodMk continuousOn_id) hzΩ))).div continuousOn_id
        (fun y hy ↦ (hypos hy).ne')
  have hFs : F s < 0 := by
    have hh := hrate 1 ⟨zero_le_one, le_rfl⟩ s ⟨hs.1.le, hs.2.le⟩
    dsimp [F]
    rw [hzs, one_mul]
    exact div_neg_of_neg_of_pos (by linarith) hs.1
  have hentry : ∃ e ∈ Ioc s b, ∀ y ∈ Ioc s e, 0 < z y ∧ z y < 1 := by
    have hevent := (Filter.Tendsto.eventually_lt tendsto_const_nhds
      (hz s (left_mem_Icc.mpr hb.1)) (by simp [hzs] : (0 : ℝ) < z s)).and
      ((hF s (left_mem_Icc.mpr hb.1)).eventually_lt tendsto_const_nhds hFs)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hevent
    obtain ⟨e, hse, he⟩ := exists_between (lt_min hε (sub_pos.mpr hsb))
    have he := lt_min_iff.mp he
    refine ⟨s + e, ⟨by linarith, by linarith [he.2]⟩, ?_⟩
    have hg {y : ℝ} (hy : y ∈ Icc s (s + e)) : 0 < z y ∧ F y < 0 := by
      apply hball
      refine ⟨?_, ⟨hy.1, by linarith [hy.2, he.2]⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith [hy.2, he.1]
    have ha : StrictAntiOn z (Icc s (s + e)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hz.mono ?_)
      · intro y hy
        have hy' : y ∈ Ioo s (s + e) := by simpa using hy
        rw [(hzode y ⟨hy'.1, by linarith [hy'.2, he.2]⟩).deriv]
        exact (hg ⟨hy'.1.le, hy'.2.le⟩).2
      · exact Icc_subset_Icc_right (by linarith [he.2])
    intro y hy
    exact ⟨(hg ⟨hy.1.le, hy.2⟩).1,
      hzs ▸ ha ⟨le_rfl, by linarith⟩ ⟨hy.1.le, hy.2⟩ hy.1⟩
  obtain ⟨e, he, heconf⟩ := hentry
  let S : Set ℝ := {v | v ∈ Icc s b ∧ ∀ y ∈ Ioc s v, 0 < z y ∧ z y < 1}
  have heS : e ∈ S := ⟨⟨he.1.le, he.2⟩, heconf⟩
  have hSne : S.Nonempty := ⟨e, heS⟩
  have hSbd : BddAbove S := ⟨b, fun v hv ↦ hv.1.2⟩
  let T := sSup S
  have hTs : s < T := he.1.trans_le (le_csSup hSbd heS)
  have hTb : T ≤ b := csSup_le hSne (fun v hv ↦ hv.1.2)
  have hbefore : ∀ y ∈ Ico s T,
      (s / y) ^ (R + M) ≤ z y ∧ z y ≤ (s / y) ^ c := by
    intro y hy
    obtain ⟨v, hv, hyv⟩ := exists_lt_of_lt_csSup hSne hy.2
    apply hbounds v hv.1 ?_ y ⟨hy.1, hyv.le⟩
    intro t ht
    rcases eq_or_lt_of_le ht.1 with hst | hst
    · rw [← hst, hzs]
      exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨(hv.2 t ⟨hst, ht.2⟩).1, (hv.2 t ⟨hst, ht.2⟩).2.le⟩
  have hcl : closure (Ico s T) = Icc s T := closure_Ico hTs.ne
  have hsubT : Icc s T ⊆ Icc s b := Icc_subset_Icc_right hTb
  have hzcl : ContinuousOn z (closure (Ico s T)) := by
    rw [hcl]
    exact hz.mono hsubT
  have hpcl (a : ℝ) : ContinuousOn (fun y ↦ (s / y) ^ a) (closure (Ico s T)) := by
    rw [hcl]
    exact (hpowcont a).mono hsubT
  have hTcl : T ∈ closure (Ico s T) := by
    rw [hcl]
    exact ⟨hTs.le, le_rfl⟩
  have hTat : (s / T) ^ (R + M) ≤ z T ∧ z T ≤ (s / T) ^ c :=
    ⟨le_on_closure (fun y hy ↦ (hbefore y hy).1) (hpcl _) hzcl hTcl,
      le_on_closure (fun y hy ↦ (hbefore y hy).2) hzcl (hpcl _) hTcl⟩
  have hconfT : ∀ y ∈ Ioc s T, 0 < z y ∧ z y < 1 := by
    intro y hy
    have hbds : (s / y) ^ (R + M) ≤ z y ∧ z y ≤ (s / y) ^ c := by
      rcases eq_or_lt_of_le hy.2 with hyt | hyt
      · simpa [hyt] using hTat
      · exact hbefore y ⟨hy.1.le, hyt⟩
    have hyb : y ∈ Icc s b := ⟨hy.1.le, hy.2.trans hTb⟩
    exact ⟨(Real.rpow_pos_of_pos (hratio hyb) _).trans_le hbds.1,
      hbds.2.trans_lt (hstrict ⟨hy.1, hyb.2⟩)⟩
  have hT_eq : T = b := by
    by_contra hne
    have hlt : T < b := lt_of_le_of_ne hTb hne
    have hgoodT := hconfT T ⟨hTs, le_rfl⟩
    have hzt := hz T ⟨hTs.le, hTb⟩
    have hevent := (Filter.Tendsto.eventually_lt tendsto_const_nhds hzt hgoodT.1).and
      (hzt.eventually_lt tendsto_const_nhds hgoodT.2)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hevent
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hε (sub_pos.mpr hlt))
    have hd' := lt_min_iff.mp hd'
    have hnew : T + d ∈ S := by
      refine ⟨⟨by linarith, by linarith [hd'.2]⟩, ?_⟩
      intro y hy
      by_cases hyt : y ≤ T
      · exact hconfT y ⟨hy.1, hyt⟩
      · have hTy : T < y := lt_of_not_ge hyt
        apply hball
        refine ⟨?_, ⟨hy.1.le, by linarith [hy.2, hd'.2]⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hTy.le)]
        linarith [hy.2, hd'.1]
    have := le_csSup hSbd hnew
    change T + d ≤ T at this
    linarith
  rw [hT_eq] at hconfT
  have hfull := hbounds b ⟨hb.1, le_rfl⟩ (by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with hsy | hsy
    · rw [← hsy, hzs]
      exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨(hconfT y ⟨hsy, hy.2⟩).1, (hconfT y ⟨hsy, hy.2⟩).2.le⟩)
  exact ⟨fun y hy ↦ ⟨Real.rpow_pos_of_pos (hratio hy) _,
    (hfull y hy).1, (hfull y hy).2, hupper hy⟩, fun y hy ↦ (hconfT y hy).2⟩

end Hilbert16
