/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

/-! # Two interval integrals and uniqueness of the fitted parameter -/

@[expose] public section

namespace C19Pulse.Line
open Filter Topology
noncomputable section
open Complex (normSq)
namespace Enclose

/-- Squared rate of change of the observer's relative scale, as a
    function of scale, in the repository's flat comparison model. -/
def speedSqA (m H a : ℝ) := H^2 * (m/a+(1-m)*a^2)
end Enclose
end
end C19Pulse.Line

namespace C19Pulse.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section

/-- x = 1 - F/F0. Continuous extension outside the small observational
domain only. On the domain the max disappears by 'exactWeight'. -/
def den (m x : ℝ) := m+(1-m)*(1-x)^3
/-- The comparison integrand, using a lower bound on the denominator for its continuous
extension. -/
def weight (m x : ℝ) := Real.sqrt ((1-x)/max (1/2) (den m x))
/-- The integral of the comparison weight over the directed interval from `a` to `b`. -/
def span (m a b : ℝ) := ∫ x in a..b, weight m x
/-- The cross-multiplied difference of the two interval integrals per unit measured duration. -/
def gap (x y d e m : ℝ) := e*span m 0 x - d*span m x y
/-- Both interval integrals agree with the measured durations after scaling by the same positive
factor. -/
def fitsBoth (x y d e m H : ℝ) := 0 < H ∧ span m 0 x = H*d ∧ span m x y = H*e

theorem denom {m x : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 0.1) :
    1/2 < den m x := by
  have t := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.9)
    (by linarith [hx.2] : 0.9 ≤ 1-x) 3
  unfold den
  nlinarith [hm.1,hm.2,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hm.2)]

theorem exactWeight {m x : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 0.1) :
    weight m x = Real.sqrt ((1-x)/den m x) := by
  rw [weight,max_eq_right (denom hm hx).le]

theorem reciprocal {m x : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 0.1) :
    0 < weight m x ∧ weight m x ^ 2 * speedSqA m 1 (1-x) = 1 := by
  have a : 0 < 1-x := by linarith [hx.2]
  have b : 0 < den m x := by linarith [denom hm hx]
  rw [exactWeight hm hx]
  refine ⟨Real.sqrt_pos.mpr (by positivity),?_⟩
  rw [Real.sq_sqrt (by positivity),speedSqA]
  field_simp
  unfold den
  ring

theorem joint : Continuous (Function.uncurry weight) := by
  unfold Function.uncurry weight den
  apply Continuous.sqrt
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro p
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1/2) (le_max_left _ _))

theorem cont (m : ℝ) : Continuous (weight m) :=
  joint.comp (continuous_const.prodMk continuous_id)

theorem positive {m a b : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (l : 0 ≤ a) (ab : a < b) (u : b ≤ 0.1) : 0 < span m a b := by
  refine intervalIntegral.integral_pos ab (cont m).continuousOn
    (fun x h ↦ (reciprocal hm ⟨l.trans h.1.le,h.2.trans u⟩).1.le) ?_
  exact ⟨a,⟨le_rfl,ab.le⟩,(reciprocal hm ⟨l,ab.le.trans u⟩).1⟩

/-- Expansion and the signs of finite changes of speed in the comparator. -/
theorem switch (m H a b : ℝ) (sa : 0 < a) (sb : 0 < b) :
    speedSqA m H b - speedSqA m H a =
      H^2*(b-a)/(a*b)*((1-m)*a*b*(a+b)-m) := by
  unfold speedSqA
  field_simp
  ring
end
end C19Pulse.Line.Enclose.Rules

namespace C19Pulse.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section

theorem tilted {m n x y : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hn : n ∈ Icc (0 : ℝ) 1)
    (mn : m < n) (l : 0 ≤ x) (p : x < y) (u : y ≤ 0.1) :
    weight m x*weight n y < weight n x*weight m y := by
  have a : x ∈ Icc (0 : ℝ) 0.1 := ⟨l,p.le.trans u⟩
  have b : y ∈ Icc (0 : ℝ) 0.1 := ⟨l.trans p.le,u⟩
  have v : 0 < 1-y := by linarith
  have w : 0 < 1-x := by linarith
  have q := mul_pos (sub_pos.mpr mn) (sub_pos.mpr
    (pow_lt_pow_left₀ (by linarith : 1-y < 1-x) v.le (by decide : (3 : ℕ) ≠ 0)))
  have z : den n x * den m y < den m x * den n y := by
    unfold den
    linarith only [q]
  have r {t i : ℝ} (h : t ∈ Icc (0 : ℝ) 1) (j : i ∈ Icc (0 : ℝ) 0.1) : 0 < den t i :=
    lt_trans (by norm_num) (denom h j)
  rw [exactWeight hm a, exactWeight hn b,exactWeight hn a,exactWeight hm b,
      ← Real.sqrt_mul (div_nonneg w.le (r hm a).le),
      ← Real.sqrt_mul (div_nonneg w.le (r hn a).le), div_mul_div_comm,div_mul_div_comm]
  apply Real.sqrt_lt_sqrt (div_nonneg (mul_pos w v).le (mul_pos (r hm a) (r hn b)).le)
  exact div_lt_div_of_pos_left (mul_pos w v) (mul_pos (r hn a) (r hm b)) z

theorem strictSpan {m n a b c d : ℝ} (ab : a < b)
    (k : ∀ x ∈ Icc a b, c * weight m x ≤ d * weight n x)
    (w : ∃ x ∈ Icc a b, c * weight m x < d * weight n x) :
    c*span m a b < d*span n a b := by
  let f := fun x ↦ d * weight n x-c * weight m x
  have p : 0 < ∫ x in a..b, f x := by
    obtain ⟨x,h,g⟩ := w
    exact intervalIntegral.integral_pos ab
      (((continuous_const.mul (cont n)).sub (continuous_const.mul (cont m))).continuousOn)
      (fun i l ↦ sub_nonneg.mpr (k i ⟨l.1.le,l.2⟩)) ⟨x,h,sub_pos.mpr g⟩
  unfold f at p
  rw [intervalIntegral.integral_sub
      ((show Continuous (fun x ↦ d * weight n x) from
        continuous_const.mul (cont n)).intervalIntegrable a b)
      ((show Continuous (fun x ↦ c * weight m x) from
        continuous_const.mul (cont m)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at p
  exact sub_pos.mp p

theorem separation {m n x y : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hn : n ∈ Icc (0 : ℝ) 1)
    (mn : m < n) (l : 0 < x) (p : x < y) (u : y ≤ 0.1) :
    span m 0 x * span n x y < span n 0 x * span m x y := by
  have k (i : ℝ) (hi : i ∈ Icc x y) :
      weight n i * span m 0 x < weight m i * span n 0 x := by
    have pos (j : ℝ) (hj : 0 ≤ j) (f : j < i) :
        weight n i * weight m j < weight m i * weight n j := by
      rw [mul_comm,mul_comm (weight m i)]
      exact tilted hm hn mn hj f (hi.2.trans u)
    apply strictSpan l
    · intro j hj
      rcases (hj.2.trans hi.1).eq_or_lt with rfl|e
      · exact le_of_eq (mul_comm _ _)
      · exact (pos j hj.1 e).le
    · exact ⟨0,⟨le_rfl,l.le⟩,pos 0 le_rfl (l.trans_le hi.1)⟩
  apply strictSpan p
  · intro i hi
    rw [mul_comm,mul_comm (span n 0 x)]
    exact (k i hi).le
  · refine ⟨x,⟨le_rfl,p.le⟩,?_⟩
    rw [mul_comm,mul_comm (span n 0 x)]
    exact k x ⟨le_rfl,p.le⟩

theorem unique {m n x y d e H G : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hn : n ∈ Icc (0 : ℝ) 1)
    (l : 0 < x) (p : x < y) (u : y ≤ 0.1)
    (s : fitsBoth x y d e m H) (t : fitsBoth x y d e n G) : m = n := by
  rcases lt_trichotomy m n with v|v|v
  · have b := separation hm hn v l p u
    rw [s.2.1,s.2.2,t.2.1,t.2.2] at b
    linarith only [b]
  · exact v
  · have b := separation hn hm v l p u
    rw [s.2.1,s.2.2,t.2.1,t.2.2] at b
    linarith only [b]
end
end C19Pulse.Line.Enclose.Rules

namespace C19Pulse.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section

theorem spanEndpoints (m : ℝ) : Continuous (fun p : ℝ × ℝ ↦ span m p.1 p.2) := by
  have c : Continuous (span m 0) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun (_ : ℝ) t ↦ weight m t)
      (show Continuous (fun p : ℝ × ℝ ↦ weight m p.2) from (cont m).comp continuous_snd)
      (a₀ := 0) (s := fun t : ℝ ↦ t) continuous_id
  have eq : (fun p : ℝ × ℝ ↦ span m p.1 p.2) =
      fun p ↦ span m 0 p.2 - span m 0 p.1 := by
    funext p
    exact eq_sub_iff_add_eq.mpr (by
      rw [add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((cont m).intervalIntegrable _ _) ((cont m).intervalIntegrable _ _))
  rw [eq]
  exact (c.comp continuous_snd).sub (c.comp continuous_fst)
end
end C19Pulse.Line.Enclose.Rules

namespace C19Pulse.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section

theorem increasingWeight {m x y : ℝ} (hm : m ∈ Icc (0 : ℝ) (1 / 3))
    (l : 0 ≤ x) (p : x < y) (u : y ≤ 0.1) : weight m x < weight m y := by
  have h : m ∈ Icc (0 : ℝ) 1 := ⟨hm.1,by linarith [hm.2]⟩
  have a : 0 < 1-y := by linarith
  have b : 0 < 1-x := by linarith
  have f : (2/3 : ℝ)*0.9*0.9*1.8 ≤ (1-m)*(1-y)*(1-x)*((1-y)+(1-x)) := by
    have k : 2/3 ≤ 1-m := by linarith [hm.2]
    gcongr <;> linarith
  have sign : 0 < (1-m)*(1-y)*(1-x)*((1-y)+(1-x))-m := by linarith [hm.2]
  have less : speedSqA m 1 (1-y) < speedSqA m 1 (1-x) := by
    apply sub_pos.mp
    rw [switch m 1 _ _ a b]
    exact mul_pos (div_pos (mul_pos (by norm_num) (by linarith)) (mul_pos a b)) sign
  obtain ⟨wx,ax⟩ := reciprocal h (show x ∈ Icc (0 : ℝ) 0.1 from ⟨l,p.le.trans u⟩)
  obtain ⟨wy,ay⟩ := reciprocal h (show y ∈ Icc (0 : ℝ) 0.1 from ⟨l.trans p.le,u⟩)
  have pos : 0 ≤ speedSqA m 1 (1-y) := by
    by_contra! neg
    linarith only [ay,mul_neg_of_pos_of_neg (pow_pos wy 2) neg]
  by_contra! rev
  have bad := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ wy.le rev 2) pos)
    (mul_lt_mul_of_pos_left less (pow_pos wx 2))
  linarith only [bad,ax,ay]

theorem splitAge {m x y : ℝ} (hm : m ∈ Icc (0 : ℝ) (1 / 3))
    (l : 0 < x) (p : x < y) (u : y ≤ 0.1) :
    span m 0 x < x * weight m x ∧ (y-x) * weight m x < span m x y := by
  have c : Continuous (fun _ : ℝ ↦ weight m x) := continuous_const
  have q := p.le.trans u
  constructor
  · have r : 0 < ∫ t in (0 : ℝ)..x, weight m x - weight m t := by
      apply intervalIntegral.integral_pos l (c.sub (cont m)).continuousOn
      · intro t ht
        rcases ht.2.eq_or_lt with h|h
        · simp [h]
        exact sub_nonneg.mpr (increasingWeight hm ht.1.le h q).le
      exact ⟨0,⟨le_rfl,l.le⟩,sub_pos.mpr (increasingWeight hm le_rfl l q)⟩
    rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) ((cont m).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,sub_zero] at r
    exact sub_pos.mp r
  · have r : 0 < ∫ t in x..y, weight m t - weight m x := by
      apply intervalIntegral.integral_pos p ((cont m).sub c).continuousOn
      · intro t ht
        exact sub_nonneg.mpr (increasingWeight hm l.le ht.1 (ht.2.trans u)).le
      exact ⟨y,⟨p.le,le_rfl⟩,sub_pos.mpr (increasingWeight hm l.le p u)⟩
    rw [intervalIntegral.integral_sub
      ((cont m).intervalIntegrable _ _) (c.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul] at r
    exact sub_pos.mp r

/-- The one scale-free condition is necessary and sufficient. In this
range it also gives positive and increasing finite expansion rates. -/
theorem oneCondition {m x y d e : ℝ} (hm : m ∈ Icc (0 : ℝ) (1 / 3))
    (l : 0 < x) (p : x < y) (u : y ≤ 0.1) (hd : 0 < d) (he : 0 < e) :
    gap x y d e m = 0 ↔
      (0 < (y-x)/e ∧ (y-x)/e < x/d) ∧
      ∃ H, fitsBoth x y d e m H ∧
        ∀ n G, n ∈ Icc (0 : ℝ) 1 → fitsBoth x y d e n G → n = m := by
  have h : m ∈ Icc (0 : ℝ) 1 := ⟨hm.1,by linarith [hm.2]⟩
  constructor
  · intro z
    have fit : fitsBoth x y d e m (span m 0 x/d) := by
      refine ⟨div_pos (positive h le_rfl l (p.le.trans u)) hd,
        (div_mul_cancel₀ _ hd.ne').symm,?_⟩
      unfold gap at z
      field_simp
      linarith only [z]
    refine ⟨⟨div_pos (sub_pos.mpr p) he,?_⟩,_,fit,fun _ _ hn g ↦ unique hn h l p u g fit⟩
    obtain ⟨a,b⟩ := splitAge hm l p u
    rw [div_lt_div_iff₀ he hd]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ weight m x from
      (reciprocal h ⟨l.le,p.le.trans u⟩).1.le)
    unfold gap at z
    linarith only [mul_lt_mul_of_pos_right a he,mul_lt_mul_of_pos_right b hd,z]
  · rintro ⟨_,H,⟨_,a,b⟩,_⟩
    rw [gap,a,b]
    ring
end
end C19Pulse.Line.Enclose.Rules

namespace C19Pulse.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section

private theorem meanBounds {a b : ℝ} (l : 0 ≤ a) (ab : a < b) (u : b ≤ 0.1) :
    b-a < span (6 / 19) a b ∧ span (6 / 19) a b < (b-a)*(20/19) := by
  have hm : (6/19 : ℝ) ∈ Icc (0 : ℝ) (1 / 3) := by constructor <;> norm_num
  have zero : weight (6 / 19) 0 = 1 := by norm_num [weight,den]
  have top : weight (6 / 19) 0.1 < 20/19 := by
    rw [weight,Real.sqrt_lt' (by norm_num)]
    norm_num [den]
  have lo (t : ℝ) (h : t ∈ Ioc a b) : 1 < weight (6 / 19) t := by
    rw [← zero]
    exact increasingWeight hm le_rfl (l.trans_lt h.1) (h.2.trans u)
  have hi (t : ℝ) (h : t ∈ Icc a b) : weight (6 / 19) t < 20/19 := by
    rcases (h.2.trans u).eq_or_lt with e|e
    · exact e.symm ▸ top
    exact (increasingWeight hm (l.trans h.1) e le_rfl).trans top
  have c (v : ℝ) : Continuous (fun _ : ℝ ↦ v) := continuous_const
  constructor
  · have p : 0 < ∫ t in a..b, weight (6 / 19) t - 1 := by
      apply intervalIntegral.integral_pos ab ((cont _).sub (c 1)).continuousOn
      · exact fun t h ↦ sub_nonneg.mpr (lo t h).le
      exact ⟨b,⟨ab.le,le_rfl⟩,sub_pos.mpr (lo b ⟨ab,le_rfl⟩)⟩
    rw [intervalIntegral.integral_sub
      ((cont _).intervalIntegrable _ _) ((c 1).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,mul_one] at p
    exact sub_pos.mp p
  · have p : 0 < ∫ t in a..b, 20/19 - weight (6 / 19) t := by
      apply intervalIntegral.integral_pos ab ((c _).sub (cont _)).continuousOn
      · exact fun t h ↦ sub_nonneg.mpr (hi t ⟨h.1.le,h.2⟩).le
      exact ⟨b,⟨ab.le,le_rfl⟩,sub_pos.mpr (hi b ⟨ab.le,le_rfl⟩)⟩
    rw [intervalIntegral.integral_sub
      ((c _).intervalIntegrable _ _) ((cont _).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul] at p
    exact sub_pos.mp p

/-- Algebraic endpoint tests. For any positive independent ages the
earlier mean rate has to be strictly between 95% and 100% of the recent
one for an exact 6/19 fit in this band. -/
theorem rateSigns {x y d e : ℝ} (hx : 0 < x) (xy : x < y) (uy : y ≤ 0.1)
    (hd : 0 < d) (he : 0 < e) :
    (20 * d * (y-x) ≤ 19 * e * x → 0 < gap x y d e (6 / 19)) ∧
    (e*x ≤ d*(y-x) → gap x y d e (6 / 19) < 0) := by
  constructor
  · intro h
    have a := (meanBounds le_rfl hx (xy.le.trans uy)).1
    have b := (meanBounds hx.le xy uy).2
    unfold gap
    linarith only [h,mul_lt_mul_of_pos_left a he,mul_lt_mul_of_pos_left b hd]
  · intro h
    have hm : (6/19 : ℝ) ∈ Icc (0 : ℝ) (1 / 3) := by constructor <;> norm_num
    obtain ⟨a,b⟩ := splitAge hm hx xy uy
    have w := (reciprocal (m:=6/19) (by constructor <;> norm_num) ⟨hx.le,xy.le.trans uy⟩).1
    unfold gap
    linarith only [mul_le_mul_of_nonneg_right h w.le,mul_lt_mul_of_pos_left a he,
      mul_lt_mul_of_pos_left b hd]
end
end C19Pulse.Line.Enclose.Rules
