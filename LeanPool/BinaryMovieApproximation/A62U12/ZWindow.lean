/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FunProp

/-! Comparison of actual stopped marked-emission recursions. The history can store the
entire tape, not just the current register. Its clock is the next boundary in PHYSICAL
time. A terminal test sees the completed history; pending tapes pay no terminal reward.
Nothing here assumes independent entrance counts, proves a Palm identification of the
input laws, or claims positivity of clocks not supplied by the model. -/

@[expose] public section
noncomputable section
namespace A62U12.Window
open MeasureTheory Set
open scoped ENNReal
variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]

/-- A row integrates an arbitrary next-history payoff against a density on the
fresh draw (which may encode a register update and a real visit duration). -/
def row (μ : Measure Z) (f : H × Z → ℝ≥0∞) (step : H × Z → H)
    (v : H → ℝ≥0∞) (x : H) : ℝ≥0∞ :=
  ∫⁻ z, f (x,z) * v (step (x,z)) ∂μ

theorem row_meas (μ : Measure Z) [SFinite μ] {f : H × Z → ℝ≥0∞}
    {step : H × Z → H} {v : H → ℝ≥0∞} (hf : Measurable f)
    (hs : Measurable step) (hv : Measurable v) :
    Measurable (row μ f step v) :=
  (hf.mul (hv.comp hs)).lintegral_prod_right'

/-- Two directions, but both accumulated continuation costs are integrated against
the IDEAL row f. b dominates the absolute density discrepancy pointwise. -/
theorem compare_row (μ : Measure Z) (f g b u v d : Z → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u)
    (hv : Measurable v) (hd : Measurable d)
    (hfg : ∀ z, f z ≤ g z + b z) (hgf : ∀ z, g z ≤ f z + b z)
    (huv : ∀ z, u z ≤ v z + d z) (hvu : ∀ z, v z ≤ u z + d z)
    (hv1 : ∀ z, v z ≤ 1) :
    ((∫⁻ z, f z * u z ∂μ) ≤ (∫⁻ z, g z * v z ∂μ) +
      (∫⁻ z, f z * d z ∂μ) + ∫⁻ z, b z ∂μ) ∧
    ((∫⁻ z, g z * v z ∂μ) ≤ (∫⁻ z, f z * u z ∂μ) +
      (∫⁻ z, f z * d z ∂μ) + ∫⁻ z, b z ∂μ) := by
  have hb (z : Z) : b z * v z ≤ b z := by
    simpa only [mul_one] using mul_le_mul_right (hv1 z) (b z)
  constructor
  · rw [← lintegral_add_left (f:=fun z => g z*v z) (hg.mul hv) (fun z => f z*d z),
        ← lintegral_add_left (f:=fun z => g z*v z+f z*d z) ((hg.mul hv).add (hf.mul hd)) b]
    apply lintegral_mono; intro z
    calc
      _ ≤ f z * (v z + d z) := mul_le_mul_right (huv z) _
      _ = f z * v z + f z * d z := mul_add ..
      _ ≤ (g z + b z) * v z + f z * d z := by gcongr; exact hfg z
      _ ≤ g z * v z + f z * d z + b z := by
        rw [add_mul, add_right_comm]; exact add_le_add_right (hb z) _
  · rw [← lintegral_add_left (f:=fun z => f z*u z) (hf.mul hu) (fun z => f z*d z),
        ← lintegral_add_left (f:=fun z => f z*u z+f z*d z) ((hf.mul hu).add (hf.mul hd)) b]
    apply lintegral_mono; intro z
    calc
      _ ≤ (f z + b z) * v z := mul_le_mul_left (hgf z) _
      _ = f z * v z + b z * v z := add_mul ..
      _ ≤ f z * (u z + d z) + b z := add_le_add (mul_le_mul_right (hvu z) _) (hb z)
      _ = _ := by rw [mul_add]

/-- Up to n later entrances may be expanded. At a boundary exactly W, expand it:
the readout is right-continuous on the closed window. -/
def value (μ : Measure Z) (f : H × Z → ℝ≥0∞) (step : H × Z → H)
    (time : H → ℝ) (W : ℝ) (pay : H → ℝ≥0∞) : ℕ → H → ℝ≥0∞
  | 0, x => if time x ≤ W then 0 else pay x
  | n+1, x => if time x ≤ W then row μ f step (value μ f step time W pay n) x else pay x

/-- Expected number of expanded ideal entrances, with the SAME stopping rule. -/
def count (μ : Measure Z) (f : H × Z → ℝ≥0∞) (step : H × Z → H)
    (time : H → ℝ) (W : ℝ) : ℕ → H → ℝ≥0∞
  | 0, _ => 0
  | n+1, x => if time x ≤ W then 1 + row μ f step (count μ f step time W n) x else 0

theorem value_meas (μ : Measure Z) [SFinite μ] {f : H × Z → ℝ≥0∞}
    {step : H × Z → H} {time : H → ℝ} (W : ℝ) {pay : H → ℝ≥0∞}
    (hf : Measurable f) (hs : Measurable step) (ht : Measurable time)
    (hp : Measurable pay) (n : ℕ) : Measurable (value μ f step time W pay n) := by
  induction n with
  | zero => exact Measurable.ite (measurableSet_le ht measurable_const) measurable_const hp
  | succ n ih =>
    exact Measurable.ite (measurableSet_le ht measurable_const)
      (row_meas μ hf hs ih) hp

theorem count_meas (μ : Measure Z) [SFinite μ] {f : H × Z → ℝ≥0∞}
    {step : H × Z → H} {time : H → ℝ} (W : ℝ)
    (hf : Measurable f) (hs : Measurable step) (ht : Measurable time)
    (n : ℕ) : Measurable (count μ f step time W n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite (measurableSet_le ht measurable_const)
      (measurable_const.add (row_meas μ hf hs ih)) measurable_const

omit [MeasurableSpace H] in
theorem value_le_one (μ : Measure Z) (f : H × Z → ℝ≥0∞)
    (step : H × Z → H) (time : H → ℝ) (W : ℝ) (pay : H → ℝ≥0∞)
    (hf : ∀ x, ∫⁻ z, f (x, z) ∂μ ≤ 1) (hp : ∀ x, pay x ≤ 1)
    (n : ℕ) (x : H) : value μ f step time W pay n x ≤ 1 := by
  induction n generalizing x with
  | zero => by_cases h : time x ≤ W <;> simp [value,h,hp]
  | succ n ih =>
    by_cases h : time x ≤ W
    · simp only [value,h,ite_true,row]
      apply le_trans _ (hf x)
      apply lintegral_mono; intro z
      simpa only [mul_one] using mul_le_mul_right (ih (step (x,z))) (f (x,z))
    · simp [value,h,hp]

/-- Finite truncation estimate for every measurable terminal payoff in [0,1].
The local error bound is on primitive density rows, not on movies or path laws. -/
private theorem last_budget {a c d m e : ℝ≥0∞} (h : a ≤ c + d + m) (hm : m ≤ e) : a ≤ c+(e+d) := by
  calc
    _ ≤ c+d+m := h
    _ ≤ c+d+e := add_le_add_right hm _
    _ = _ := by ac_rfl

private theorem mid_budget {a c d m e : ℝ≥0∞} (h : a ≤ c + d + m) (hd : d ≤ e) : a ≤ c+(m+e) := by
  calc
    _ ≤ c+d+m := h
    _ ≤ c+e+m := add_le_add_left (add_le_add_right hd _) _
    _ = _ := by ac_rfl

theorem reached_transfer (μ : Measure Z) [SFinite μ] (f g b : H × Z → ℝ≥0∞)
    (step : H × Z → H) (time : H → ℝ) (W : ℝ) (pay : H → ℝ≥0∞) (e : ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) (hs : Measurable step)
    (ht : Measurable time) (hp : Measurable pay) (hp1 : ∀ x, pay x ≤ 1)
    (hg1 : ∀ x, ∫⁻ z, g (x, z) ∂μ ≤ 1)
    (hfg : ∀ p, f p ≤ g p + b p) (hgf : ∀ p, g p ≤ f p + b p)
    (hcost : ∀ x, time x ≤ W → ∫⁻ z, b (x, z) ∂μ ≤ e)
    (n : ℕ) (x : H) :
    let a := value μ f step time W pay n x
    let c := value μ g step time W pay n x
    let err := e * count μ f step time W n x
    a ≤ c + err ∧ c ≤ a + err := by
  induction n generalizing x with
  | zero => simp [value, count]
  | succ n ih =>
    by_cases h : time x ≤ W
    · simp only [value,count,h,ite_true]
      let k := fun z : Z => (x,z)
      have hk : Measurable k := measurable_const.prodMk measurable_id
      have hc := count_meas μ W hf hs ht n
      have hx := compare_row μ (f ∘ k) (g ∘ k) (b ∘ k)
        (value μ f step time W pay n ∘ step ∘ k)
        (value μ g step time W pay n ∘ step ∘ k)
        (fun z => e * count μ f step time W n (step (k z)))
        (hf.comp hk) (hg.comp hk)
        ((value_meas μ W hf hs ht hp n).comp (hs.comp hk))
        ((value_meas μ W hg hs ht hp n).comp (hs.comp hk))
        (measurable_const.mul (hc.comp (hs.comp hk)))
        (fun z => hfg (k z)) (fun z => hgf (k z))
        (fun z => (ih (step (k z))).1) (fun z => (ih (step (k z))).2)
        (fun z => value_le_one μ g step time W pay hg1 hp1 n (step (k z)))
      have heq : (∫⁻ z, (f ∘ k) z * (e * count μ f step time W n (step (k z))) ∂μ) =
          e * row μ f step (count μ f step time W n) x := by
        calc
          _ = ∫⁻ z, e * ((f ∘ k) z * count μ f step time W n (step (k z))) ∂μ :=
            lintegral_congr (fun z => mul_left_comm _ _ _)
          _ = _ := lintegral_const_mul e ((hf.comp hk).mul (hc.comp (hs.comp hk)))
      rw [heq] at hx
      have hb : (∫⁻ z, (b ∘ k) z ∂μ) ≤ e := hcost x h
      rw [mul_add,mul_one]
      constructor
      · exact last_budget hx.1 hb
      · exact last_budget hx.2 hb
    · simp [value,count,h]


/-- The actual marked central-cycle integrand: length times the JOINT
word/duration density. The input atom may additionally carry a common age fraction.
The origin map may retain the whole word, duration and age in its history. -/
def initial {R : Type*} [MeasurableSpace R] (ν : Measure R)
    (l p : R → ℝ≥0∞) (make : R → H) (v : H → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ r, (l r * p r) * v (make r) ∂ν

/-- No extra cost for the uniform fraction within the length-biased visit.
In particular this remains true whether the history exposes age or remaining age. -/
theorem fraction_error {R U : Type*} [MeasurableSpace R] [MeasurableSpace U]
    (ν : Measure R) (ξ : Measure U) [IsProbabilityMeasure ξ]
    (l b : R → ℝ≥0∞) (hl : Measurable l) (hb : Measurable b) :
    (∫⁻ p : R × U, l p.1 * b p.1 ∂ν.prod ξ) = ∫⁻ r, l r * b r ∂ν := by
  rw [lintegral_prod (fun p : R × U => l p.1*b p.1)
    (((hl.mul hb).comp measurable_fst).aemeasurable)]
  simp

/-- Assembly for an arbitrary event/reward of the eventual stopped tape.
Supremum of the monotone lower truncations means success after some finite number
of expansions. The only intensity hypothesis bounds the capped count under the
IDEAL length-biased origin. A stationary unit-intensity tape supplies that bound
with M=W (in nonnegative physical units); this theorem does not construct its Palm law. -/
theorem physical_window {R : Type*} [MeasurableSpace R] (ν : Measure R)
    (μ : Measure Z) [SFinite μ] (l p q b₀ : R → ℝ≥0∞) (make : R → H)
    (f g b : H × Z → ℝ≥0∞) (step : H × Z → H) (time : H → ℝ)
    (W : ℝ) (pay : H → ℝ≥0∞) (e M : ℝ≥0∞)
    (hl : Measurable l) (hp : Measurable p) (hq : Measurable q) (hm : Measurable make)
    (hf : Measurable f) (hg : Measurable g) (hs : Measurable step)
    (ht : Measurable time) (hpay : Measurable pay) (hpay1 : ∀ x, pay x ≤ 1)
    (hg1 : ∀ x, ∫⁻ z, g (x, z) ∂μ ≤ 1)
    (hpq : ∀ r, p r ≤ q r + b₀ r) (hqp : ∀ r, q r ≤ p r + b₀ r)
    (hfg : ∀ x, f x ≤ g x + b x) (hgf : ∀ x, g x ≤ f x + b x)
    (hcost : ∀ x, time x ≤ W → ∫⁻ z, b (x, z) ∂μ ≤ e)
    (hcount : ∀ n, initial ν l p make (count μ f step time W n) ≤ M) :
    let P := ⨆ n, initial ν l p make (value μ f step time W pay n)
    let Q := ⨆ n, initial ν l q make (value μ g step time W pay n)
    let B := (∫⁻ r, l r * b₀ r ∂ν) + e * M
    P ≤ Q+B ∧ Q ≤ P+B := by
  have hh (n : ℕ) (x : H) := reached_transfer μ f g b step time W pay e
    hf hg hs ht hpay hpay1 hg1 hfg hgf hcost n x
  have caps (n : ℕ) :
      let L := initial ν l p make (value μ f step time W pay n)
      let D := initial ν l q make (value μ g step time W pay n)
      let B := (∫⁻ r, l r * b₀ r ∂ν) + e*M
      L ≤ D+B ∧ D ≤ L+B := by
    have hc := count_meas μ W hf hs ht n
    have hr := compare_row ν (fun r => l r * p r) (fun r => l r * q r)
      (fun r => l r * b₀ r) (value μ f step time W pay n ∘ make)
      (value μ g step time W pay n ∘ make) (fun r => e * count μ f step time W n (make r))
      (hl.mul hp) (hl.mul hq) ((value_meas μ W hf hs ht hpay n).comp hm)
      ((value_meas μ W hg hs ht hpay n).comp hm) (measurable_const.mul (hc.comp hm))
      (fun r => by simpa only [mul_add] using mul_le_mul_right (hpq r) (l r))
      (fun r => by simpa only [mul_add] using mul_le_mul_right (hqp r) (l r))
      (fun r => (hh n (make r)).1) (fun r => (hh n (make r)).2)
      (fun r => value_le_one μ g step time W pay hg1 hpay1 n (make r))
    have hv : (∫⁻ r, (l r * p r) * (e * count μ f step time W n (make r)) ∂ν) =
        e * initial ν l p make (count μ f step time W n) := by
      calc
        _ = ∫⁻ r, e * ((l r*p r) * count μ f step time W n (make r)) ∂ν :=
          lintegral_congr (fun r => mul_left_comm _ _ _)
        _ = _ := lintegral_const_mul e ((hl.mul hp).mul (hc.comp hm))
    rw [hv] at hr
    have hbd := mul_le_mul_right (hcount n) e
    constructor
    · exact mid_budget hr.1 hbd
    · exact mid_budget hr.2 hbd
  constructor
  · apply iSup_le; intro n
    exact (caps n).1.trans
      (add_le_add_left (le_iSup (fun j => initial ν l q make (value μ g step time W pay j)) n) _)
  · apply iSup_le; intro n
    exact (caps n).2.trans
      (add_le_add_left (le_iSup (fun j => initial ν l p make (value μ f step time W pay j)) n) _)

omit [MeasurableSpace H] in
theorem value_mono (μ : Measure Z) (f : H × Z → ℝ≥0∞)
    (step : H × Z → H) (time : H → ℝ) (W : ℝ) (pay : H → ℝ≥0∞)
    (n : ℕ) (x : H) :
    value μ f step time W pay n x ≤ value μ f step time W pay (n+1) x := by
  induction n generalizing x with
  | zero => by_cases h : time x ≤ W <;> simp [value,h]
  | succ n ih =>
    by_cases h : time x ≤ W
    · simp only [value,h,ite_true,row]
      exact lintegral_mono (fun z => mul_le_mul_right (ih (step (x,z))) _)
    · simp [value,h]


end A62U12.Window
