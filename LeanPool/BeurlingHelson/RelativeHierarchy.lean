/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! # Relative centering in a two-level hierarchy -/

@[expose] public section
namespace FourierBank
open Finset BigOperators
namespace FourierRelativeHierarchy
noncomputable section

/-- The centered value `(z - w) / √w`. -/
def relativeCenter (w z : ℝ) : ℝ := (z-w)/Real.sqrt w
/-- The test value `h` multiplied by `√(u / w)`. -/
def rescaledTest (w u : ℝ) (h : ℂ) : ℂ := (Real.sqrt (u/w):ℂ)*h

/-- Pointwise exact conditional centering, including zero parent or child
means (a nonnegative zero mean forces all its support values zero). -/
theorem relative_center_comp (w u z : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (hwu : w = 0 → u = 0) (huz : u = 0 → z = 0) :
    relativeCenter w z =
      Real.sqrt (u/w)*relativeCenter u z+relativeCenter w u := by
  by_cases h0 : w=0
  · subst w
    have hu0 := hwu rfl
    subst u
    have hz0 := huz rfl
    subst z
    simp [relativeCenter]
  · by_cases h1 : u=0
    · subst u
      have hz0 := huz rfl
      subst z
      simp [relativeCenter]
    · have hw' : 0<Real.sqrt w := Real.sqrt_pos.2 (lt_of_le_of_ne hw (Ne.symm h0))
      have hu' : 0<Real.sqrt u := Real.sqrt_pos.2 (lt_of_le_of_ne hu (Ne.symm h1))
      unfold relativeCenter
      rw [Real.sqrt_div hu]
      field_simp
      ring

theorem rescaled_test_identity (w u z : ℝ) (h : ℂ) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (hwu : w = 0 → u = 0) (huz : u = 0 → z = 0) :
    h*(relativeCenter w z:ℂ)=
      rescaledTest w u h*(relativeCenter u z:ℂ)+h*(relativeCenter w u:ℂ) := by
  rw [relative_center_comp w u z hw hu hwu huz]
  push_cast
  unfold rescaledTest
  ring

theorem rescaled_test_budget {ι : Type*} (S : Finset ι) (p u : ι → ℝ)
    (w : ℝ) (h : ℂ) (hw : 0 ≤ w) (_hp : ∀ i ∈ S, 0 ≤ p i) (hu : ∀ i ∈ S, 0 ≤ u i)
    (hm : ∑ i ∈ S, p i * u i = w) :
    ∑ i∈S,p i*‖rescaledTest w (u i) h‖^2 ≤ ‖h‖^2 := by
  classical
  have hs : ∀ i∈S, ‖rescaledTest w (u i) h‖^2=(u i/w)*‖h‖^2 := by
    intro i hi
    unfold rescaledTest
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (div_nonneg (hu i hi) hw)]
  calc
    (∑ i∈S,p i*‖rescaledTest w (u i) h‖^2) =
        (∑ i∈S,p i*u i)/w*‖h‖^2 := by
      rw [Finset.sum_div,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hs i hi]
      ring
    _≤‖h‖^2 := by
      rw [hm]
      by_cases he : w=0
      · simp [he]
      · rw [div_self he,one_mul]

/-- Conditional law of total variance for a normalized complex test.
All distributions are finite; child budgets need not be identical. -/
theorem finite_conditional_variance {ι κ : Type*} (S : Finset ι) (T : ι → Finset κ)
    (p : ι → ℝ) (r : ι → κ → ℝ) (A : ι → κ → ℂ) (B : ι → ℂ)
    (hr : ∀ i ∈ S, ∑ j ∈ T i, r i j = 1)
    (hA : ∀ i ∈ S, ∑ j ∈ T i, (r i j : ℂ) * A i j = 0) :
    (∑ i∈S,p i*(∑ j∈T i,r i j*‖A i j+B i‖^2)) =
      (∑ i∈S,p i*(∑ j∈T i,r i j*‖A i j‖^2))+
      ∑ i∈S,p i*‖B i‖^2 := by
  classical
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : ∑ j∈T i,r i j*‖A i j+B i‖^2 =
      (∑ j∈T i,r i j*‖A i j‖^2)+‖B i‖^2 := by
    have hcross : ∑ j∈T i,r i j*(A i j*star (B i)).re=0 := by
      have hh := congrArg (fun u : ℂ=>(u*star (B i)).re) (hA i hi)
      rw [Finset.sum_mul,Complex.re_sum,zero_mul,Complex.zero_re] at hh
      simpa only [mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
          using hh
    have hnorm : ∀ j,‖A i j+B i‖^2=‖A i j‖^2+‖B i‖^2+2*(A i j*star (B i)).re := by
      intro j
      simp_rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
          Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
      ring
    simp_rw [hnorm,mul_add]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,hr i hi,one_mul]
    have hh : (∑ j∈T i,r i j*(2*(A i j*star (B i)).re))=2*(∑ j∈T i,r i j*(A i j*star (B i)).re) :=
        by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hh,hcross,mul_zero,add_zero]
  rw [he,mul_add]

theorem normalized_covariance_root_difference (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hzero : B = 0 → A = 0) :
    |Real.sqrt A-Real.sqrt B|≤|(A-B)/Real.sqrt B| := by
  by_cases hz : B=0
  · subst B
    simp [hzero rfl]
  · have hB' : 0<Real.sqrt B := Real.sqrt_pos.2 (lt_of_le_of_ne hB (Ne.symm hz))
    have he : A-B=(Real.sqrt A-Real.sqrt B)*(Real.sqrt A+Real.sqrt B) := by
      nlinarith [Real.sq_sqrt hA,Real.sq_sqrt hB]
    rw [abs_div,abs_of_pos hB',he,abs_mul,abs_of_nonneg (by positivity : 0≤Real.sqrt A+Real.sqrt B)]
    apply (le_div_iff₀ hB').mpr
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg A]) (abs_nonneg _)

theorem relative_child_l2_bound (w z p : ℝ) (hw : 0 < w) (hz : 0 ≤ z) (hw1 : w ≤ 1) (hz1 : z ≤ 1)
    (hp : 0 < p) (hp1 : p ≤ 1) (hrel : z ≤ w / p) :
    ((z-w)/Real.sqrt w)^2 ≤ 8*((Real.sqrt z-Real.sqrt w)^2/(2*Real.sqrt w))/Real.sqrt p := by
  let a := Real.sqrt w
  let b := Real.sqrt z
  let c := Real.sqrt p
  have ha : 0<a := Real.sqrt_pos.2 hw
  have hb : 0≤b := Real.sqrt_nonneg _
  have hc : 0<c := Real.sqrt_pos.2 hp
  have ha1 : a≤1 := by simpa [a] using Real.sqrt_le_sqrt hw1
  have hb1 : b≤1 := by simpa [b] using Real.sqrt_le_sqrt hz1
  have hc1 : c≤1 := by simpa [c] using Real.sqrt_le_sqrt hp1
  have hew : a^2=w := Real.sq_sqrt hw.le
  have hez : b^2=z := Real.sq_sqrt hz
  have hrel' : b≤a/c := by
    dsimp [a,b,c]
    rw [←Real.sqrt_div hw.le]
    exact Real.sqrt_le_sqrt hrel
  have hbc : b*c≤a := (le_div_iff₀ hc).mp hrel'
  have hcc : (b+a)^2*c≤4*a := by
    have hb2 : b^2*c≤a := by
        nlinarith [mul_le_mul_of_nonneg_right hbc hb, mul_le_mul_of_nonneg_left hb1 ha.le]
    have hab : a*b*c≤a := by
        nlinarith [mul_le_mul_of_nonneg_left hbc ha.le,mul_le_mul_of_nonneg_left ha1 ha.le]
    have ha2 : a^2*c≤a := by
      have hhh := mul_le_mul_of_nonneg_left hc1 (sq_nonneg a)
      nlinarith [mul_le_mul_of_nonneg_left ha1 ha.le]
    nlinarith
  change ((z-w)/a)^2 ≤ 8*((b-a)^2/(2*a))/c
  rw [←hew,←hez,show b^2-a^2=(b-a)*(b+a) by ring]
  have hmul := mul_le_mul_of_nonneg_left hcc (sq_nonneg (b-a))
  field_simp
  nlinarith

theorem weighted_reverse_root_triangle {ι : Type*} [Fintype ι]
    (p a b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (Real.sqrt (∑ i,p i*(a i)^2)-Real.sqrt (∑ i,p i*(b i)^2))^2 ≤
      ∑ i,p i*(a i-b i)^2 := by
  have hA : 0≤∑ i,p i*(a i)^2 := Finset.sum_nonneg (fun i _=>mul_nonneg (hp i) (sq_nonneg _))
  have hB : 0≤∑ i,p i*(b i)^2 := Finset.sum_nonneg (fun i _=>mul_nonneg (hp i) (sq_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i=>Real.sqrt (p i)*a i) (fun i=>Real.sqrt (p i)*b i)
  have h1 : ∀ i,(Real.sqrt (p i)*a i)*(Real.sqrt (p i)*b i)=p i*a i*b i := by
    intro i
    calc
      _=(Real.sqrt (p i))^2*a i*b i := by ring
      _=_ := by rw [Real.sq_sqrt (hp i)]
  have h2 : ∀ i,(Real.sqrt (p i)*a i)^2=p i*(a i)^2 := by
    intro i; rw [mul_pow,Real.sq_sqrt (hp i)]
  have h3 : ∀ i,(Real.sqrt (p i)*b i)^2=p i*(b i)^2 := by
    intro i; rw [mul_pow,Real.sq_sqrt (hp i)]
  simp_rw [h1,h2,h3] at hcs
  have hcross : (∑ i,p i*a i*b i)≤Real.sqrt (∑ i,p i*(a i)^2)*Real.sqrt (∑ i,p i*(b i)^2) := by
    rw [←Real.sqrt_mul hA]
    by_cases hneg : (∑ i,p i*a i*b i)<0
    · exact hneg.le.trans (Real.sqrt_nonneg _)
    · exact (Real.le_sqrt (le_of_not_gt hneg) (mul_nonneg hA hB)).mpr hcs
  have he : (∑ i,p i*(a i-b i)^2) =
      (∑ i,p i*(a i)^2)+(∑ i,p i*(b i)^2)-2*(∑ i,p i*a i*b i) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  nlinarith [Real.sq_sqrt hA,Real.sq_sqrt hB]

/-- Finite weighted Hilbert kernel identity, followed by the direct
strong-L² test bound. No spectral theorem or Gaussian rounding. -/
theorem strong_covariance_hs {ι τ : Type*} [Fintype ι] [Fintype τ]
    (ν : ι → ℝ) (p : τ → ℝ) (v : τ → ι → ℝ) (M V : ℝ)
    (hM : 0 < M) (hV : 0 ≤ V) (hν : ∀ x, 0 ≤ ν x) (hp : ∀ s, 0 ≤ p s)
    (hm : ∑ x, ν x ≤ M) (hdiag : ∀ x, ∑ s, p s * (v s x) ^ 2 ≤ 1)
    (hstrong : ∀ h : ι→ℝ, (∑ s,p s*(∑ x,ν x*h x*v s x)^2)≤V/M*(∑ x,ν x*(h x)^2)) :
    (∑ x,∑ y,ν x*ν y*(∑ s,p s*v s x*v s y)^2)≤V := by
  have hexp : (∑ x,∑ y,ν x*ν y*(∑ s,p s*v s x*v s y)^2) =
      ∑ x,∑ y,∑ s,∑ t,p s*p t*(ν x*v s x*v t x)*(ν y*v s y*v t y) := by
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    apply Finset.sum_congr rfl; intro s hs
    apply Finset.sum_congr rfl; intro t ht
    ring
  rw [hexp]
  let f : ι→ι→τ→τ→ℝ := fun x y s t=>p s*p t*(ν x*v s x*v t x)*(ν y*v s y*v t y)
  change (∑ x,∑ y,∑ s,∑ t,f x y s t)≤V
  have hswap : (∑ x,∑ y,∑ s,∑ t,f x y s t)=(∑ s,∑ t,∑ x,∑ y,f x y s t) := by
    calc
      _=(∑ x,∑ s,∑ y,∑ t,f x y s t) := by
        apply Finset.sum_congr rfl; intro x hx
        rw [Finset.sum_comm]
      _=(∑ s,∑ x,∑ y,∑ t,f x y s t) := by rw [Finset.sum_comm]
      _=(∑ s,∑ x,∑ t,∑ y,f x y s t) := by
        apply Finset.sum_congr rfl; intro s hs
        apply Finset.sum_congr rfl; intro x hx
        rw [Finset.sum_comm]
      _=(∑ s,∑ t,∑ x,∑ y,f x y s t) := by
        apply Finset.sum_congr rfl; intro s hs
        rw [Finset.sum_comm]
  rw [hswap]
  have hsum : (∑ s,∑ t,∑ x,∑ y,f x y s t) =
      ∑ t,p t*(∑ s,p s*(∑ x,ν x*v t x*v s x)^2) := by
    rw [Finset.sum_comm]
    simp_rw [pow_two,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro t ht
    apply Finset.sum_congr rfl; intro s hs
    apply Finset.sum_congr rfl; intro x hx
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y hy
    unfold f
    ring
  rw [hsum]
  have hle : (∑ t,p t*(∑ s,p s*(∑ x,ν x*v t x*v s x)^2)) ≤
      V/M*(∑ x,ν x*(∑ t,p t*(v t x)^2)) := by
    calc
      _≤∑ t,p t*(V/M*(∑ x,ν x*(v t x)^2)) :=
        Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (hstrong (v t)) (hp t))
      _=(∑ t,∑ x,p t*(V/M*(ν x*(v t x)^2))) := by
        apply Finset.sum_congr rfl; intro t ht
        rw [Finset.mul_sum,Finset.mul_sum]
      _=(∑ x,∑ t,p t*(V/M*(ν x*(v t x)^2))) := by rw [Finset.sum_comm]
      _=_ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x hx
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t ht
        ring
  apply hle.trans
  have hmass : ∑ x,ν x*(∑ t,p t*(v t x)^2)≤M := by
    calc
      _≤∑ x,ν x*1 := Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hdiag x) (hν x))
      _≤M := by simpa using hm
  calc
    _≤V/M*M := mul_le_mul_of_nonneg_left hmass (div_nonneg hV hM.le)
    _=V := div_mul_cancel₀ _ hM.ne'

theorem relative_conditional_budget {ι κ : Type*} (S : Finset ι) (T : ι → Finset κ)
    (p E : ι → ℝ) (r : ι → κ → ℝ) (A : ι → κ → ℂ) (B : ι → ℂ)
    (M V W : ℝ) (hM : 0 < M) (hV : 0 ≤ V)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (hr : ∀ i ∈ S, ∑ j ∈ T i, r i j = 1)
    (hA : ∀ i ∈ S, ∑ j ∈ T i, (r i j : ℂ) * A i j = 0)
    (hwithin : ∀ i ∈ S, (∑ j ∈ T i, r i j * ‖A i j‖ ^ 2) ≤ V / M * E i)
    (hbudget : ∑ i ∈ S, p i * E i ≤ M)
    (hbetween : ∑ i ∈ S, p i * ‖B i‖ ^ 2 ≤ W) :
    (∑ i∈S,p i*(∑ j∈T i,r i j*‖A i j+B i‖^2)) ≤ V+W := by
  rw [finite_conditional_variance S T p r A B hr hA]
  have h1 : (∑ i∈S,p i*(∑ j∈T i,r i j*‖A i j‖^2))≤V := by
    calc
      _≤∑ i∈S,p i*(V/M*E i) :=
        Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hwithin i hi) (hp i hi))
      _=V/M*(∑ i∈S,p i*E i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _≤V/M*M := mul_le_mul_of_nonneg_left hbudget (div_nonneg hV hM.le)
      _=V := div_mul_cancel₀ _ hM.ne'
  linarith

theorem root_covariance_budget (M c : ℝ) (l L : ℕ) (hM : 1 ≤ M) (hc : 0 ≤ c) (hl : l ≤ L) :
    (2+Real.sqrt l)*(c/(M*Real.sqrt ((L:ℝ)+2)))≤3*c/M := by
  have hm : 0<M := by linarith
  have hL : 0<Real.sqrt ((L:ℝ)+2) := by positivity
  have hs : Real.sqrt (l:ℝ)≤Real.sqrt ((L:ℝ)+2) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_add_right_of_le hl : l≤L+2))
  have hs1 : 1≤Real.sqrt ((L:ℝ)+2) := by
      simpa using (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) L] : (1:ℝ)≤(L:ℝ)+2))
  have h2 : 2+Real.sqrt l≤3*Real.sqrt ((L:ℝ)+2) := by linarith
  have hm' : 0≤c/(M*Real.sqrt ((L:ℝ)+2)) := by positivity
  calc
    _≤(3*Real.sqrt ((L:ℝ)+2))*(c/(M*Real.sqrt ((L:ℝ)+2))) := mul_le_mul_of_nonneg_right h2 hm'
    _=3*c/M := by field_simp

end
end FourierRelativeHierarchy

end FourierBank
