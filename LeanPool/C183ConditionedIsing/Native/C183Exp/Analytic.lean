/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Exp.Recurrence
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Real analytic evaluation of the actual exponential recurrence.
Absolute convergence and differentiability are proved before using the
ODE. The identity is then the real logarithm of the native partition. -/

@[expose] public section

namespace C183Exp
noncomputable section

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
/-- Evaluate the power series with coefficients `c` at the real argument `z`. -/
def evalPower (c : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n : ℕ,c n*z^n

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
/-- The term of degree `m` in the formal derivative of the power series with coefficients `c`. -/
def derivTerm (c : ℕ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  ((m+1:ℕ):ℝ)*c (m+1)*z^m

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
/-- The interval `(-3/2, 3/2)` on which the native partition-series identity is proved. -/
def evaluationInterval : Set ℝ := Ioo (-(3/2:ℝ)) (3/2)

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem evaluationInterval_open : IsOpen evaluationInterval := isOpen_Ioo

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem evaluationInterval_preconnected : IsPreconnected evaluationInterval :=
  (convex_Ioo _ _).isPreconnected

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem evaluation_zero : (0:ℝ)∈evaluationInterval := by norm_num [evaluationInterval]

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem evaluation_one : (1:ℝ)∈evaluationInterval := by norm_num [evaluationInterval]

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem interval_abs_bound {y : ℝ} (hy : y ∈ evaluationInterval) : |y|≤3/2 := by
  exact (abs_lt.mpr hy).le

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem power_at_zero_is_initial (c : ℕ → ℝ) : evalPower c 0=c 0 := by
  unfold evalPower
  rw [tsum_eq_sum (s:={0})]
  · simp
  · intro m hm
    have nz : m≠0 := by simpa only [Finset.mem_singleton] using hm
    simp [zero_pow nz]

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem summable_finite_coefficient_value (a : ℕ → ℝ) {K : ℕ}
    (cut : ∀ n, K ≤ n → a n = 0) (z : ℝ) :
    Summable (fun n => ‖a n*z^n‖) := by
  apply summable_of_ne_finset_zero (s:=range K)
  intro n hn
  have le : K≤n := Nat.le_of_not_gt (fun h=>hn (mem_range.mpr h))
  rw [cut n le,zero_mul,norm_zero]

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem derivative_at_power_series_on_interval (c u : ℕ → ℝ)
    (us : Summable u)
    (derivBound : ∀ n y, y ∈ evaluationInterval → ‖derivTerm c n y‖ ≤ u n)
    (valueSum : ∀ y ∈ evaluationInterval, Summable (fun n => c n * y ^ n))
    {y : ℝ} (hy : y ∈ evaluationInterval) :
    HasDerivAt (evalPower c) (∑' n,derivTerm c n y) y := by
  have powDerivative (n : ℕ) (z : ℝ) (_ : z∈evaluationInterval) :
      HasDerivAt (fun z=>c (n+1)*z^(n+1)) (derivTerm c n z) z := by
    have p := (hasDerivAt_pow (n+1) z).const_mul (c (n+1))
    convert p using 1
    simp [derivTerm]
    ring
  have hzero : Summable (fun n : ℕ=>c (n+1)*(0:ℝ)^(n+1)) := by simp
  have d := hasDerivAt_tsum_of_isPreconnected us evaluationInterval_open
    evaluationInterval_preconnected powDerivative derivBound evaluation_zero hzero hy
  have d' := d.const_add (c 0)
  apply d'.congr_of_eventuallyEq
  filter_upwards [evaluationInterval_open.mem_nhds hy] with z hz
  unfold evalPower
  rw [(valueSum z hz).tsum_eq_zero_add]
  simp

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem true_real_exponential_from_checked_coefficients (a b : ℕ → ℝ) {K : ℕ}
    (a0 : a 0 = 1) (b0 : b 0 = 0)
    (cut : ∀ n, K ≤ n → a n = 0)
    (rec : ∀ n, ((n + 1 : ℕ) : ℝ) * a (n + 1) =
      ∑ k ∈ range (n + 1), (((k + 1 : ℕ) : ℝ) * b (k + 1)) * a (n - k))
    (M : ℝ) (Mn : 0 ≤ M)
    (bd : ∀ m, |((m + 1 : ℕ) : ℝ) * b (m + 1)| ≤ M * (1 / 2 : ℝ) ^ m) :
    evalPower a 1=Real.exp (evalPower b 1) := by
  have geom := summable_geometric_of_lt_one
    (show (0:ℝ)≤3/4 by norm_num) (show (3/4:ℝ)<1 by norm_num)
  let u (m : ℕ) := |((m+1:ℕ):ℝ)*a (m+1)| *(3/2:ℝ)^m
  let v (m : ℕ) := M*(3/4:ℝ)^m
  have su : Summable u := by
    apply summable_of_ne_finset_zero (s:=range K)
    intro n hn
    have le : K≤n+1 := by
      have h : K≤n := Nat.le_of_not_gt (fun h=>hn (mem_range.mpr h))
      omega
    simp [u,cut (n+1) le]
  have sv : Summable v := geom.mul_left _
  have uba (m : ℕ) (y : ℝ) (hy : y∈evaluationInterval) : ‖derivTerm a m y‖≤u m := by
    unfold derivTerm u
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (interval_abs_bound hy) _)
      (abs_nonneg _)
  have ubb (m : ℕ) (y : ℝ) (hy : y∈evaluationInterval) : ‖derivTerm b m y‖≤v m := by
    unfold derivTerm v
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    calc
      _≤(M*(1/2:ℝ)^m)*(3/2:ℝ)^m := mul_le_mul (bd m)
        (pow_le_pow_left₀ (abs_nonneg _) (interval_abs_bound hy) _) (by positivity) (by positivity)
      _=_ := by rw [mul_assoc,←mul_pow]; norm_num
  have powb (y : ℝ) (hy : y∈evaluationInterval) :
      Summable (fun m=>‖b m*y^m‖) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (sv.mul_left (3/2))
    intro m
    have hb : |b (m+1)|≤|((m+1:ℕ):ℝ)*b (m+1)| := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤((m+1:ℕ):ℝ))]
      have q : (1:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right q (abs_nonneg (b (m+1)))
    have hb' := hb.trans (bd m)
    have ap := pow_le_pow_left₀ (abs_nonneg y) (interval_abs_bound hy) (m+1)
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    calc
      _≤(M*(1/2:ℝ)^m)*(3/2:ℝ)^(m+1) := mul_le_mul hb' ap (by positivity) (by positivity)
      _=(3/2:ℝ)*v m := by unfold v; rw [pow_succ,←show (1/2:ℝ)*(3/2)=3/4 by norm_num,mul_pow]; ring
  have da {y : ℝ} (hy : y∈evaluationInterval) :
      HasDerivAt (evalPower a) (∑' m,derivTerm a m y) y :=
    derivative_at_power_series_on_interval a u su uba
      (fun z _=>(summable_finite_coefficient_value a cut z).of_norm) hy
  have db {y : ℝ} (hy : y∈evaluationInterval) :
      HasDerivAt (evalPower b) (∑' m,derivTerm b m y) y :=
    derivative_at_power_series_on_interval b v sv ubb (fun z h=>(powb z h).of_norm) hy
  have ode (y : ℝ) (hy : y∈evaluationInterval) :
      (∑' m,derivTerm a m y)=(∑' m,derivTerm b m y)*evalPower a y := by
    have has : Summable (fun m=>‖derivTerm b m y‖) :=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>ubb m y hy) sv
    unfold evalPower
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm has
      (summable_finite_coefficient_value a cut y)]
    apply tsum_congr
    intro n
    unfold derivTerm
    rw [rec n,sum_mul]
    apply sum_congr rfl
    intro k hk
    have eq : k+(n-k)=n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
    have p : y^n=y^k*y^(n-k) := by rw [←pow_add,eq]
    rw [p]
    ring
  let h (y : ℝ) := evalPower a y*Real.exp (-evalPower b y)
  have hd (y : ℝ) (hy : y∈evaluationInterval) : HasDerivAt h 0 y := by
    have d := (da hy).mul (db hy).neg.exp
    rw [ode y hy] at d
    convert d using 1
    ring
  have same : evaluationInterval.EqOn h (fun _=>1) :=
    evaluationInterval_open.eqOn_of_deriv_eq evaluationInterval_preconnected
      (fun y hy=>(hd y hy).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (1:ℝ))
      (fun y hy=>by rw [(hd y hy).deriv,deriv_const])
      evaluation_zero (by
        unfold h
        rw [power_at_zero_is_initial, power_at_zero_is_initial, a0, b0]
        simp)
  have eq := same evaluation_one
  change evalPower a 1*Real.exp (-evalPower b 1)=1 at eq
  calc
    evalPower a 1=(evalPower a 1*Real.exp (-evalPower b 1))*Real.exp (evalPower b 1) := by
      rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    _=_ := by rw [eq,one_mul]

variable {L : ℕ} [NeZero L]

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem native_connected_derivative_factorial (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (n : ℕ) :
    ((n+1:ℕ):ℝ)*nativeFullConnectedCoefficient β J t a B r (n+1)=
      standardConnectedMass β J t a B r (n+1)/(Nat.factorial n:ℝ) := by
  unfold nativeFullConnectedCoefficient
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp

open Classical Finset Set Filter Topology C183Dipole C183Coeff C183Color C183Compat C183Rooted in
theorem native_true_partition_exponential_and_log {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (L4 : 4 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ (R : ℕ) (r : R≤L),R≤⌈β^2⌉₊→
      ∀ a B : Mark L,longOnly R B →
        nativeMixedShortΞ β J t a B r=Real.exp (∑' n,nativeFullConnectedCoefficient β J t a B r n) ∧
        shortPressure β J t a B r=∑' n,nativeFullConnectedCoefficient β J t a B r n := by
  filter_upwards [eventually_native_anchored_size_coefficient t0 gap 0 L4] with β h
  intro R r poly a B long
  let Z := nativeSequenceCoefficient β J t a B r
  let C := nativeFullConnectedCoefficient β J t a B r
  let K := Fintype.card (C183Walls.Grid L)+1
  let M := (∑ x : Atom B r,|atomWeight β J t a x|)*Real.exp 1
  have pos : 0≤M := by unfold M; positivity
  have bd (n : ℕ) : |((n+1:ℕ):ℝ)*C (n+1)|≤M*(1/2:ℝ)^n := by
    unfold C
    rw [native_connected_derivative_factorial,abs_div,
      abs_of_nonneg (show (0:ℝ)≤(Nat.factorial n:ℝ) by positivity)]
    calc
      _≤∑ x : Atom B r,|atomWeight β J t a x| *nativeAnchoredAbsolute β J t 0 a x n :=
        actual_connected_coefficient_anchored_majorization β J t a B r n
      _≤∑ x : Atom B r,|atomWeight β J t a x| *(Real.exp 1*(1/2:ℝ)^n) :=
        sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (h R r poly a B x n) (abs_nonneg _))
      _=_ := by unfold M; rw [←sum_mul]; ring
  have cut (n : ℕ) (hn : K≤n) : Z n=0 :=
    native_Z_coefficient_finite_support β J t a B r (by unfold K at hn; omega)
  have recEq (n : ℕ) :
       ((n+1:ℕ):ℝ)*Z (n+1)=∑ k∈range (n+1),(((k+1:ℕ):ℝ)*C (k+1))*Z (n-k) := by
    unfold Z C
    simp_rw [native_connected_derivative_factorial]
    exact native_exact_formal_derivative_coefficient β J t a B r n
  have ex := true_real_exponential_from_checked_coefficients Z C
    (native_empty_occurrence_coefficient β J t a B r)
    (by simp [C,nativeFullConnectedCoefficient,standardConnectedMass]) cut recEq M pos bd
  have native : nativeMixedShortΞ β J t a B r=evalPower Z 1 := by
    rw [original_partition_as_unrestricted_factorial_labels β J t a B r long]
    unfold evalPower
    simp only [one_pow,mul_one]
    symm
    exact tsum_eq_sum (s:=range K)
      (fun n hn=>cut n (Nat.le_of_not_gt (fun hh=>hn (mem_range.mpr hh))))
  have eq : nativeMixedShortΞ β J t a B r=Real.exp (∑' n,C n) := by
    rw [native,ex]
    simp [evalPower]
  exact ⟨eq,by unfold shortPressure; rw [eq,Real.log_exp]⟩

end
end C183Exp
