/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE26InputLayer
public import LeanPool.C149.C149.DRE26PhysicalLayer
public import LeanPool.C149.C149.LowAngleMass
public import LeanPool.C149.C149.DRE26EpsilonLayer

/-! Source DRE26 (12): faithful physical cross-entropy subtraction.
The actual cutoff masses are retained. The scalar low-tail integration uses
x=log(M/epsilon), so eps < m/2 is x>log(2M/m).
This does not assert entropy cancellation, supported singular-reference limits,
or the full affine relative-entropy converse. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set Filter C003B.QuantumEntropy
open scoped MatrixOrder ComplexOrder Topology Interval
namespace C149.DRE26AffineSubtraction
open C003B.PositiveTrace C149.PhysicalHS C149.DRE26InputLayer
open C149.DRE26PhysicalLayer C149.UniformAffineJ C149.InverseDualLayer C149.ProfileIntegral

/-- The finite low-tail excess, including r=0 and the endpoint q=1. -/
theorem low_tail_J (c r L : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hr : 0 ≤ r) (hr1 : r < 1) :
    let b := (1-c^2)/(1-c^2*r^2)
    let q := fun x : ℝ => r+(1-r)*Real.exp (-(x-L))
    let H := fun x : ℝ => (1-c^2)/(1-c^2*(q x)^2)-b
    IntegrableOn H (Ioi L) ∧
      (∀ x  ∈  Ioi L, 0 ≤ H x) ∧
      (∫ x in Ioi L, H x) =
        b * (-(1/2 : ℝ)*Real.log b +
          c*r*(Real.artanh c - Real.artanh (c*r))) := by
  intro b q H
  have hdr : 0 < 1-c^2*r^2 := denominator_pos c r hc hc1 hr hr1.le
  have ha : 0 < 1-c^2 := by nlinarith
  have hb : 0 < b := div_pos ha hdr
  have hqrange (x : ℝ) (hx : L ≤ x) : r ≤ q x ∧ q x ≤ 1 := by
    have he0 := (Real.exp_pos (-(x-L))).le
    have he1 : Real.exp (-(x-L)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [q]
    constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ 1-r) he0,
      mul_le_mul_of_nonneg_left he1 (by linarith : 0 ≤ 1-r)]
  have hHnonneg (x : ℝ) (hx : L ≤ x) : 0 ≤ H x := by
    have hq := hqrange x hx
    have hdq : 0 < 1-c^2*(q x)^2 := denominator_pos c (q x) hc hc1
      (hr.trans hq.1) hq.2
    have hsq : r^2 ≤ (q x)^2 := sq_le_sq₀ hr (hr.trans hq.1) |>.mpr hq.1
    have hfrac : b ≤ (1-c^2)/(1-c^2*(q x)^2) := by
      dsimp [b]
      apply (div_le_div_iff₀ hdr hdq).mpr
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg c)) 1) ha.le
    exact sub_nonneg.mpr hfrac
  have hqderiv (x : ℝ) : HasDerivAt q (-((1-r)*Real.exp (-(x-L)))) x := by
    convert ((((hasDerivAt_id x).sub_const L).neg.exp).const_mul (1-r)).const_add r using 1 <;>
      simp [q]
  have hderiv (x : ℝ) (hx : x ∈ Ici L) :
      HasDerivAt (fun x => -primitive c r b (q x)) (H x) x := by
    have hq := hqrange x hx
    have hdq : 1-c^2*(q x)^2≠0 :=
      (denominator_pos c (q x) hc hc1 (hr.trans hq.1) hq.2).ne'
    have hh := ((primitive_hasDerivAt c r b (q x) hc hc1
      (hr.trans hq.1) hq.2).comp x (hqderiv x)).neg
    change HasDerivAt (fun x => -primitive c r b (q x)) _ x at hh
    have heq : H x = -(b*c^2*(q x+r)/(1-c^2*(q x)^2)*
        -((1-r)*Real.exp (-(x-L)))) := by
      dsimp only [H, b]
      field_simp [hdr.ne',hdq]
      dsimp only [q]
      ring
    rw [heq]
    exact hh
  have hqlim : Tendsto q atTop (𝓝 r) := by
    have hexp : Tendsto (fun x : ℝ => Real.exp (-(x-L))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_atTop_add_const_right atTop (-L) tendsto_id))
    convert (hexp.const_mul (1-r)).const_add r using 1
    simp
  have hlim : Tendsto (fun x => -primitive c r b (q x)) atTop
      (𝓝 (-primitive c r b r)) :=
    ((primitive_hasDerivAt c r b r hc hc1 hr hr1.le).continuousAt.tendsto.comp hqlim).neg
  have hInt : IntegrableOn H (Ioi L) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x hx => hHnonneg x hx.le) hlim
  have hFTC := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun x hx => hHnonneg x hx.le) hlim
  have hqL : q L=1 := by simp [q]
  rw [hqL] at hFTC
  have hcont : ContinuousOn (fun t : ℝ => b*c^2*(t+r)/(1-c^2*t^2)) (uIcc r 1) := by
    intro t ht
    have ht' : t ∈ Icc r 1 := by simpa [uIcc_of_le hr1.le] using ht
    have hd : 1-c^2*t^2≠0 := (denominator_pos c t hc hc1 (hr.trans ht'.1) ht'.2).ne'
    exact (by fun_prop (disch := exact hd) : ContinuousAt
      (fun t : ℝ => b*c^2*(t+r)/(1-c^2*t^2)) t).continuousWithinAt
  have hprimitive : (∫ t in r..1, b*c^2*(t+r)/(1-c^2*t^2)) =
      primitive c r b 1-primitive c r b r := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcont.intervalIntegrable
    intro t ht
    have ht' : t ∈ Icc r 1 := by simpa [uIcc_of_le hr1.le] using ht
    exact primitive_hasDerivAt c r b t hc hc1 (hr.trans ht'.1) ht'.2
  refine ⟨hInt, (fun x hx => hHnonneg x hx.le), ?_⟩
  rw [hFTC]
  have hJ := source_J_integral c r hc hc1 hr hr1
  dsimp only at hJ
  rw [hprimitive] at hJ
  linarith

variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

/-- Physical source equation (12) for a finite nonempty helper. Here m,M are
any valid positive helper lower/upper bounds, so in particular they may be its
spectral extrema. K,r,b are the exact source formulas. A,B are faithful and the
comparison C₀,C₁ is only PSD. Both actual inclusive cutoffs, all ties, and both
threshold intervals are covered. No angle, mass comparison or layer identity
is assumed in this public theorem. -/
theorem physical_crossEntropy_subtraction
    (A B C₀ C₁ τ : Matrix k k ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hAB : A + B = τ) (hC : C₀ + C₁ = τ) (hτTr : rTr τ = 1)
    (c m M : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ)
    (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    let K := M/m
    let r := (K-1)/(K+1)
    let b := (1-c^2)/(1-c^2*r^2)
    let J := b * (-(1/2 : ℝ)*Real.log b +
      c*r*(Real.artanh c - Real.artanh (c*r)))
    let Z := cqVectors (k := k) c
    let C := reference C₀ C₁
    let S := reference A B
    let R := Z*C*Zᴴ
    let T := Z*S*Zᴴ
    matrixCrossEntropy T R-b*matrixCrossEntropy S C  ≤
      -(1-b)*Real.log M+Real.log (1/(1-c))+J+(1-b)*Real.log (2*K) := by
  intro K r b J Z C S R T
  have hM : 0 < M := hm.trans_le hmM
  have hsum : 0 < M+m := by linarith
  have hrform : r=(M-m)/(M+m) := by
    dsimp [r,K]
    field_simp
  have hr : 0 ≤ r := by rw [hrform]; positivity
  have hr1 : r < 1 := by rw [hrform]; apply (div_lt_one hsum).mpr; linarith
  have hdr : 0 < 1-c^2*r^2 := denominator_pos c r hc hc1 hr hr1.le
  have ha : 0 < 1-c^2 := by nlinarith
  have hb : 0 < b := div_pos ha hdr
  have hb1 : b ≤ 1 := by
    apply (div_le_one hdr).mpr
    have hsq : r^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg c)]
  let L := Real.log (2*K)
  have h2K : 0 < 2*K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    dsimp [K]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hm).mpr
    linarith
  have hexpL : Real.exp L=2*M/m := by
    dsimp [L]
    rw [Real.exp_log h2K]
    dsimp [K]
    ring
  have hexpnegL : Real.exp (-L)=m/(2*M) := by
    rw [Real.exp_neg,hexpL]
    field_simp
  let f := inputLayer (reference_posDef hA hB).isHermitian C M
  let g := fun x : ℝ => physicalDualMass A B C₀ C₁ hA hB c (M*Real.exp (-x))
  let Remainder := fun x : ℝ => g x-b*f x
  have hcard : 0 < Fintype.card (Q k) := Fintype.card_pos_iff.mpr inferInstance
  have heq : Fintype.card (Q k)=Fintype.card (Q k)-1+1 := (Nat.sub_add_cancel hcard).symm
  let e : Q k ≃ Fin (Fintype.card (Q k)-1+1) :=
    (Fintype.equivFin _).trans (finCongr heq)
  obtain ⟨_,_,hgInt,hgRange,hOut⟩ := physical_output_layer_bound
    A B C₀ C₁ τ hA hB hC₀ hC₁ hAB hC hτTr c hc hc1 e M hM hhi
  obtain ⟨hfInt,hfRange,hIn⟩ := physical_input_layer
    A B C₀ C₁ τ hA hB hC₀ hC₁ hAB hC hτTr M hM hhi
  change IntegrableOn f (Ici (0:ℝ)) at hfInt
  change IntegrableOn g (Ici (0:ℝ)) at hgInt
  change ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1 at hfRange
  change matrixCrossEntropy S C = -Real.log M+(∫ x in Ici (0:ℝ), f x) at hIn
  change matrixCrossEntropy T R  ≤  -Real.log M+(∫ x in Ici (0:ℝ), g x)+
    Real.log (1/(1-c)) at hOut
  have hRInt : IntegrableOn Remainder (Ici (0:ℝ)) := hgInt.sub (hfInt.const_mul b)
  have hRIntHigh : IntegrableOn Remainder (Ico 0 L) := hRInt.mono_set Ico_subset_Ici_self
  have hRIntLow : IntegrableOn Remainder (Ioi L) :=
    hRInt.mono_set (fun x hx => hL.trans hx.le)
  have hAll (x : ℝ) : g x ≤ f x := by
    have hh := C149.PhysicalDualSupport.actual_all_threshold_mass_le_input
      A B C₀ C₁ hA.posSemidef hB.posSemidef hC₀ hC₁ c (M*Real.exp (-x)) hc.le hc1
    dsimp only at hh
    change physicalDualMass A B C₀ C₁ hA hB c (M*Real.exp (-x))  ≤
      inputCutoffMass (reference_posDef hA hB).isHermitian C (M*Real.exp (-x))
    dsimp only [physicalDualMass,inputCutoffMass]
    rw [C149.BlockProfileJoin.reference_lowProjection_blocks A B hA.posSemidef hB.posSemidef]
    exact hh
  have hHigh (x : ℝ) : Remainder x ≤ 1-b := by
    have hx := hAll x
    have hf := (hfRange x).2
    dsimp only [Remainder]
    calc
      g x-b*f x  ≤  (1-b)*f x := by linarith
      _  ≤  1-b := mul_le_of_le_one_right (sub_nonneg.mpr hb1) hf
  have hHighInt : (∫ x in Ico 0 L, Remainder x) ≤ (1-b)*L := by
    have hconst : IntegrableOn (fun _ : ℝ => 1-b) (Ico 0 L) :=
      integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    have hh := setIntegral_mono_on hRIntHigh hconst measurableSet_Ico (fun x _ => hHigh x)
    rw [setIntegral_const,Real.volume_real_Ico_of_le hL,sub_zero,smul_eq_mul] at hh
    nlinarith
  let q := fun x : ℝ => r+(1-r)*Real.exp (-(x-L))
  let H := fun x : ℝ => (1-c^2)/(1-c^2*(q x)^2)-b
  obtain ⟨hHInt,hHRange,hHJ⟩ := low_tail_J c r L hc hc1 hr hr1
  change IntegrableOn H (Ioi L) at hHInt
  change ∀ x ∈ Ioi L, 0 ≤ H x at hHRange
  change (∫ x in Ioi L, H x)=J at hHJ
  have hqform (x : ℝ) : q x=(M-m)/(M+m)+4*(M*Real.exp (-x))/(M+m) := by
    dsimp only [q]
    rw [show -(x-L)=-x+L by ring,Real.exp_add,hexpL,hrform]
    field_simp
    ring
  have hlow : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A+B := by
    rw [hAB]
    convert hlo using 1
  have hhigh : A+B ≤ (M : ℂ) • (1 : Matrix k k ℂ) := by
    rw [hAB]
    convert hhi using 1
  have hLow (x : ℝ) (hx : x ∈ Ioi L) : Remainder x ≤ H x := by
    have heps : 0 ≤ M*Real.exp (-x) := (mul_pos hM (Real.exp_pos _)).le
    have he : Real.exp (-x) < m/(2*M) := by
      rw [← hexpnegL]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hx)
    have hepsm : M*Real.exp (-x) < m/2 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2*M)).mp he
      nlinarith
    obtain ⟨_,_,_,_,hh⟩ := C149.LowAngleMass.actual_low_angle_mass_bound
      A B C₀ C₁ hA.posSemidef hB.posSemidef hC₀ hC₁ c m M (M*Real.exp (-x))
        hc hc1 hm hmM heps hepsm hlow hhigh
    have hmass : g x ≤ ((1-c^2)/(1-c^2*(q x)^2))*f x := by
      dsimp only [g,f,inputLayer,inputCutoffMass,physicalDualMass,C]
      rw [hqform]
      exact hh
    have hf := (hfRange x).2
    have hH := hHRange x hx
    change g x-b*f x ≤ (1-c^2)/(1-c^2*(q x)^2)-b
    calc
      g x-b*f x ≤ ((1-c^2)/(1-c^2*(q x)^2)-b)*f x := by linarith
      _ ≤ (1-c^2)/(1-c^2*(q x)^2)-b := mul_le_of_le_one_right hH hf
  have hLowInt : (∫ x in Ioi L, Remainder x) ≤ J := by
    rw [←hHJ]
    exact setIntegral_mono_on hRIntLow hHInt measurableSet_Ioi hLow
  have hsplit := intervalIntegral.integral_Ici_sub_Ici hRInt hL
  rw [show (∫ x in Ici L, Remainder x)=(∫ x in Ioi L, Remainder x) from
    integral_Ici_eq_integral_Ioi] at hsplit
  have hResInt : (∫ x in Ici (0:ℝ), Remainder x) ≤ J+(1-b)*L := by linarith
  have hResEq : (∫ x in Ici (0:ℝ), Remainder x)=
      (∫ x in Ici (0:ℝ), g x)-b*(∫ x in Ici (0:ℝ), f x) := by
    dsimp only [Remainder]
    rw [integral_sub hgInt (hfInt.const_mul b),integral_const_mul]
  rw [hResEq] at hResInt
  rw [hIn]
  change matrixCrossEntropy T R-b*(-Real.log M+(∫ x in Ici (0:ℝ), f x))  ≤
    -(1-b)*Real.log M+Real.log (1/(1-c))+J+(1-b)*L
  linarith

end C149.DRE26AffineSubtraction
