/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183BiasTriangular.Strict
public import LeanPool.C183ConditionedIsing.Native.C183Centered.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Thermal estimates for the residual conditional strict odds. -/

@[expose] public section
namespace C183OddsResidual
open C183Dipole C183Gradient C183Screened C183BiasLong C183BiasStrict C183BiasTriangular
  C183BiasLimit C183RareStrict C183Inference C183Skeleton C183Walls C183Reach
  Filter MeasureTheory unitInterval
noncomputable section

open scoped Classical Topology in
private def TailAt (β J t : ℝ) (L : ℕ) (L4 : 4 ≤ L) : Prop :=
  letI : NeZero L := ⟨by omega⟩
  ∀ (r : ⌈β^2⌉₊≤L) (p : I),gridEvent (fun _ : Site L=>p) (nativeLongBad β J t r)≤4/(L:ℝ)^3

open scoped Classical Topology in
/-- The inherited homogeneous-bias estimate has a common cold threshold for
all side lengths in the original log-volume window. Selection is used only
to read the existing theorem uniformly, not to change the mark law. -/
private theorem uniform_long {J t K : ℝ} (ht : 0 < t) (gap : t < J) (hK : 0 < K) :
    ∀ᶠ b : ℝ in atTop,∀ (L : ℕ) (L4 : 4≤L),Real.log (L:ℝ)≤K*b→TailAt b J t L L4 := by
  let Bad (b : ℝ) := ∃ (L : ℕ) (L4 : 4≤L), Real.log (L:ℝ)≤K*b ∧ ¬TailAt b J t L L4
  let v (b : ℝ) : ℕ := if h : Bad b then Classical.choose h else 4
  have fit : ∀ᶠ b : ℝ in atTop,4≤v b ∧ Real.log (v b:ℝ)≤K*b := by
    filter_upwards [eventually_ge_atTop (Real.log 4/K)] with b hb
    by_cases h : Bad b
    · have hw := Classical.choose_spec h
      simp only [v,dite_eq_left h]
      obtain ⟨h4,hlog,_⟩ := hw
      exact ⟨h4,hlog⟩
    · have z : Real.log 4≤K*b := by
        have h' := (div_le_iff₀ hK).1 hb
        rwa [mul_comm] at h'
      simpa only [v,dite_eq_right h,Nat.cast_ofNat] using And.intro (le_refl (4:ℕ)) z
  have longs := joint_cold_common_bias_actual_long_wall_mass ht.le gap v fit
  filter_upwards [longs] with b hb
  intro L hL hlog
  by_contra hm
  have bad : Bad b := ⟨L,hL,hlog,hm⟩
  obtain ⟨h4,_,hno⟩ := Classical.choose_spec bad
  let : NeZero (Classical.choose bad) := ⟨by omega⟩
  apply hno
  intro r p
  have h := hb (Classical.choose bad) (by simp [v,bad]) r p
  change gridEvent (fun _ : Site (Classical.choose bad)=>p) (fun a=>
    coldLongError b J t < longMass b J t (curryMarks a) ⌈b^2⌉₊ /
      (emptyMass b J t (curryMarks a) r true+emptyMass b J t (curryMarks a) r false))≤_
  exact h

open scoped Classical Topology in
/-- The current scale factor evaluated at the inverse temperature for side length `L`. -/
def sideQuantum (β : ℕ → ℝ) (J t : ℝ) (L : ℕ) : ℝ := quantum (β L) J t

open scoped Classical Topology in
/-- The strict-sector log odds minus `quantum β J t` times the vertical current. -/
def nativeDiff (β J t : ℝ) {L : ℕ} [NeZero L] (w : Word L) : ℝ :=
  strictOdds β J t w-quantum β J t*verticalCurrent (Function.curry w)

open scoped Classical Topology in
theorem event_read {L : ℕ} [NeZero L] (p : I) (P : Word L → Prop) :
    gridEvent (fun _ : Site L=>p) P=E p (fun w=>if P w then 1 else 0) := by
  exact actual_grid_expectation p _

open scoped Classical Topology in
private theorem scale_abs_bound {L : ℕ} {β J t B : ℝ} (p : I)
    (h : |(L : ℝ) * quantum β J t| ≤ B) :
    |currentScale p β J t L|≤2*B := by
  have p0 := (p.property.1 : 0≤(p:ℝ))
  have p1 := (p.property.2 : (p:ℝ)≤1)
  have up : (p:ℝ)*(1-(p:ℝ))≤1 := by nlinarith [sq_nonneg ((p:ℝ)-1/2)]
  have u0 : 0≤(p:ℝ)*(1-(p:ℝ)) := mul_nonneg p0 (sub_nonneg.mpr p1)
  have hsd : siteStandardDeviation p≤2 := by
    have sp := pow_le_pow_left₀ u0 up 3
    unfold siteStandardDeviation siteVariance
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · linarith
  have sd0 : 0≤siteStandardDeviation p := Real.sqrt_nonneg _
  rw [currentScale,abs_mul,abs_of_nonneg sd0,show quantum β J t*(L:ℝ)=(L:ℝ)*quantum β J t by ring]
  exact (mul_le_mul h hsd sd0 ((abs_nonneg _).trans h)).trans_eq (mul_comm _ _)

open scoped Classical Topology in
/-- Same disorder word, genuine positive/negative-sector log ratio, and
the original domino quantum. Only probabilities of errors are controlled. -/
theorem actual_same_word_cold_odds_tail {J t K ℓ : ℝ} (ht : 0 < t) (gap : t < J)
    (β : ℕ → ℝ) (p : ℕ → I)
    (hβ : Tendsto β atTop atTop)
    (vol : ∀ᶠ L : ℕ in atTop, Real.log (L : ℝ) ≤ K * β L)
    (fit : ∀ᶠ L : ℕ in atTop, 4 * ⌈(β L) ^ 2⌉₊ < L)
    (hp : ∀ᶠ L : ℕ in atTop, 0 < (p L : ℝ) ∧ (p L : ℝ) < 1)
    (hk : Tendsto (fun L : ℕ=>(L:ℝ)*sideQuantum β J t L) atTop (𝓝 ℓ))
    {u : ℝ} (hu : 0<u) :
    Tendsto (fun n : ℕ=>gridEvent (fun _ : Site (n+3)=>p (n+3))
      (fun w=>u < |nativeDiff (β (n+3)) J t w|)) atTop (𝓝 0) := by
  let e := u/3
  have e0 : 0<e := by unfold e; positivity
  let B := 2*(|ℓ|+1)
  have B0 : 0<B := by unfold B; positivity
  have side := tendsto_add_atTop_nat 3
  have cold := hβ.comp side
  have crit := (hk.abs).comp side
  have esc := crit.eventually (Iio_mem_nhds (show |ℓ| < |ℓ|+1 by linarith))
  let K' := max K 1
  have K'0 : 0<K' := zero_lt_one.trans_le (le_max_right _ _)
  have b3 := cold.eventually (eventually_ge_atTop (max (3:ℝ) (32/(J-t)^3)))
  have log := side.eventually vol
  have longs := cold.eventually (uniform_long ht gap K'0)
  have smallRow := cold.eventually (scalar_polynomial_reserve_is_eventually_small ht.le gap 5)
  have Lreal : Tendsto (fun n : ℕ=>((n+3:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp side
  have thick : Tendsto (fun n : ℕ=>4/(((n+3:ℕ):ℝ)^3)) atTop (𝓝 0) := by
    simpa [inv_pow,div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp Lreal).pow 3).const_mul (4:ℝ)
  have rem : Tendsto (fun n : ℕ=>(B*rareQuantumFactor (β (n+3)) J t)^2/(4*e^2)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((((actual_rare_quantum_factor_vanishes ht gap).comp cold).const_mul B).pow 2).div_const
        (4*e^2)
  refine Metric.tendsto_nhds.2 (fun δ δ0=>?_ )
  let M := 1+8/δ
  have M1 : 1≤M := by unfold M; linarith [div_pos (by norm_num : (0:ℝ)<8) δ0]
  have M0 : 0<M := zero_lt_one.trans_le M1
  have msmall : (M^2)⁻¹≤δ/8 := by
    rw [←one_div]
    apply (div_le_iff₀ (sq_pos_of_pos M0)).2
    have m : M*δ=δ+8 := by unfold M; field_simp [δ0.ne']
    have h : M≤M^2 := by nlinarith only [M1,mul_nonneg M0.le (sub_nonneg.mpr M1)]
    nlinarith only [m,δ0.le,mul_le_mul_of_nonneg_right h δ0.le]
  have ce := ((coldMassError_zero gap).comp cold).mul_const (1+Real.exp (B*M+e))
  rw [zero_mul] at ce
  have es := ce.eventually (Iic_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have ee := (ce.const_mul 4).eventually (Iic_mem_nhds (show 4*(0:ℝ)<e by simpa using e0))
  have fsmall := (thick.add rem).eventually (Iio_mem_nhds (show (0:ℝ)+0<δ/2 by linarith))
  filter_upwards [b3,log,longs,smallRow,side.eventually fit,side.eventually hp,esc,es,ee,fsmall]
    with n hn hlog hl hs hf hpn hc hes hee hd
  let L := n+3
  let b := β L
  have bge : 3≤b := (le_max_left _ _).trans hn
  have b1 : 1≤b := by linarith
  have bg : 32/(J-t)^3≤b := (le_max_right _ _).trans hn
  let R : ℕ := ⌈b^2⌉₊
  have fb : 4*R<L := hf
  have R6 : 6<R := by
    have h : (6:ℝ)<b^2 := by nlinarith
    exact_mod_cast h.trans_le (Nat.le_ceil (b^2))
  have L4 : 4≤L := by omega
  have hLg : Real.log (L:ℝ)≤K'*b :=
    hlog.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hLong := (hl L L4 hLg : TailAt b J t L L4) (show R≤L by omega) (p L)
  have hS : |currentScale (p L) b J t L|≤B := by
    have q : |(L:ℝ)*quantum b J t|≤|ℓ|+1 := (Set.mem_Iio.mp hc).le
    exact scale_abs_bound _ q
  have eCold : 4*coldMassError b J t*(1+Real.exp (B*M+e))≤e := by
    change 4*(coldMassError b J t*(1+Real.exp (B*M+e)))≤e at hee
    simpa only [mul_assoc] using hee
  have htail := actual_triangular_strict_to_current_tail
    (c:=currentScale (p L) b J t L) b1 ht gap bg L4 hs (show R≤L by omega)
    R6 (show 2*R<L by omega) (p L) hpn.1 hpn.2 M0 e0 hS
    (show |currentScale (p L) b J t L-currentScale (p L) b J t L| * M≤e by simpa using e0.le)
    hes eCold hLong
  have scale (w : Word L) := native_scale_comp hpn.1 hpn.2 b J t w
  have normalize : (fun w : Word L=>3*e < |strictOdds b J t w-
      currentScale (p L) b J t L*nativeStandardCurrent (p L) w|)=
      fun w=>u < |nativeDiff b J t w| := by
    funext w
    rw [scale w,show 3*e=u by unfold e; ring]
    rfl
  rw [normalize] at htail
  change dist (gridEvent (fun _ : Site L=>p L) (fun w=>u < |nativeDiff b J t w|)) 0<δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by
    rw [event_read]
    exact integral_nonneg (fun _=>by split <;> norm_num))]
  have aux : (currentScale (p L) b J t L*rareQuantumFactor b J t)^2/(4*e^2)≤
      (B*rareQuantumFactor b J t)^2/(4*e^2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [←sq_abs (currentScale (p L) b J t L)]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  have hfinal := htail.trans (add_le_add (add_le_add le_rfl aux) le_rfl)
  have hd' : 4/(L:ℝ)^3+(B*rareQuantumFactor b J t)^2/(4*e^2)<δ/2 := hd
  change gridEvent (fun _ : Site L=>p L) (fun w=>u < |nativeDiff b J t w|)≤_ at hfinal
  linarith only [hfinal,hd',msmall,δ0]

end
end C183OddsResidual
