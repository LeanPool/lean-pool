/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Square.Alternating
public import LeanPool.C185WholeSquare.C185Square.Field

/-!
# Marks in square
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace C185Square

/-- Flags recording whether the left and right exterior arrows occur. -/
abbrev Mark := Bool × Bool

/-- The six alternating arrows at positions one through six of the eight-edge word. -/
def base (y : C185Fine.Cell 8) : Prop :=
  y 1=1 ∧ y 2=2 ∧ y 3=1 ∧ y 4=2 ∧ y 5=1 ∧ y 6=2

/-- The base alternation with whichever exterior arrows are required by the two flags. -/
def covered (L R : Bool) (y : C185Fine.Cell 8) : Prop :=
  base y ∧ (L=true → y 0=2) ∧ (R=true → y 7=1)

/-- Return the two observed exterior flags on base words and `none` otherwise. -/
def mark (y : C185Fine.Cell 8) : Option Mark := by
  classical exact if base y then some (decide (y 0=2), decide (y 7=1)) else none

theorem code_one (s a b : ℝ) : code s a b=1 ↔ a<s*b := by
  unfold code; split_ifs <;> simp_all
theorem code_two {s a b : ℝ} (hs : s ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    code s a b=2 ↔ b<s*a := by
  unfold code
  split_ifs with h h' <;> simp_all
  have h1 := mul_le_of_le_one_left ha hs
  have h2 := mul_le_of_le_one_left hb hs
  linarith

private theorem mask_iff (L R : Bool) (s : ℝ) (x : Fin 9 → ℝ) (hs : s ≤ 1)
    (hx : ∀ i, 0 ≤ x i) :
    covered L R (cell 8 s x) ↔ x ∈ alternating L R s := by
  cases L <;> cases R <;>
    simp [covered,base,cell,code_one,code_two hs (hx _) (hx _),alternating,Fin.forall_fin_succ,
      loPeak,hiPeak,oddSite,evenSite] <;> tauto

/-- Exact optional marks satisfying the specified exterior-arrow requirements. -/
def allowed : Bool → Bool → Finset (Option Mark)
  | false,false => {some (false,false),some (false,true),some (true,false),some (true,true)}
  | true,false => {some (true,false),some (true,true)}
  | false,true => {some (false,true),some (true,true)}
  | true,true => {some (true,true)}

private theorem allowed_iff (L R : Bool) (y : C185Fine.Cell 8) :
    mark y ∈ allowed L R ↔ covered L R y := by
  classical
  cases L <;> cases R <;> by_cases hb : base y <;> by_cases hL : y 0=2 <;>
    by_cases hR : y 7=1 <;> simp [allowed,mark,covered,hb,hL,hR]

/-- Ternary encoding and optional mark extraction for a nine-site height vector. -/
def localMark (s : ℝ) := mark ∘ cell 8 s
theorem localMark_fiber (s : ℝ) (a : Option Mark) : MeasurableSet (localMark s ⁻¹' {a}) :=
  measurable_cell 8 s (Set.to_countable (mark ⁻¹' {a})).measurableSet

/-- Mass of the specified optional exterior mark under the nine-site product law. -/
def labelMass (μ : Measure ℝ) (s : ℝ) (a : Option Mark) :=
  (oneBlock 8 μ).real (localMark s ⁻¹' {a})

theorem cumulative_rates {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r s : ℝ} (H : C185Physical.LinearTail μ c r) (hs : 0 < s) (hs1 : s ≤ 1) (hr : s ≤ r) (L
      R : Bool) :
    ∑ a ∈ allowed L R, labelMass μ s a = altRate μ c L R*s^4 := by
  unfold labelMass
  rw [sum_measureReal_preimage_singleton _ (fun a _ => localMark_fiber s a)]
  have hx : ∀ᵐ x ∂(oneBlock 8 μ), ∀ j, x j ∈ Ioc (0:ℝ) 1 :=
    ae_all_iff.mpr fun j => (measurePreserving_eval (fun _ : Fin 9 => μ)
      j).quasiMeasurePreserving.ae H.supported
  rw [← alternating_rates H hs hr L R]
  apply measureReal_congr
  filter_upwards [hx] with x hx
  exact (allowed_iff L R _).trans (mask_iff L R s x hs1 (fun i => (hx i).1.le))

/-- Möbius inversion gives the four mutually exclusive rates rather than
mistakenly declaring the overlapping seven- and eight-edge counts independent. -/
def exclusiveRate (μ : Measure ℝ) (c : ℝ) : Mark → ℝ
  | (true,true) => altRate μ c true true
  | (true,false) => altRate μ c true false - altRate μ c true true
  | (false,true) => altRate μ c false true - altRate μ c true true
  | (false,false) => altRate μ c false false - altRate μ c true false -
      altRate μ c false true + altRate μ c true true

theorem exclusive_rates {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r s : ℝ} (H : C185Physical.LinearTail μ c r) (hs : 0 < s) (hs1 : s ≤ 1) (hr : s ≤ r)
    (a : Mark) : labelMass μ s (some a) = exclusiveRate μ c a * s^4 := by
  have a₀ := cumulative_rates H hs hs1 hr false false
  have a₁ := cumulative_rates H hs hs1 hr false true
  have a₂ := cumulative_rates H hs hs1 hr true false
  have a₃ := cumulative_rates H hs hs1 hr true true
  simp [allowed] at a₀ a₁ a₂ a₃
  rcases a with ⟨l,r'⟩
  cases l <;> cases r' <;> simp only [exclusiveRate] <;> linarith

end C185Square
