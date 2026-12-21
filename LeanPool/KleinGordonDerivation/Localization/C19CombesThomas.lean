/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon002ScalarTangent
public import LeanPool.DiscreteCombesThomas

/-!
# Exponential exterior decay for a native C19 matter mode

The weighted-graph bound is Michel Hua's Lean formalization of the
Combes–Thomas estimate. Here we identify its conductances, diagonal and
boundary forcing from the action-derived transverse matter update.
-/

@[expose] public section

namespace KleinGordonFormal.Localization

open scoped BigOperators
open Finset

noncomputable section

/-- Conductance of one directed C19 bond. -/
def bondRate (b : Bond) : ℝ := 2 * b.weight

private def conductance (bs : List Bond) (x y : Site) : ℝ :=
  (bs.map fun b => if shift x b = y then bondRate b else 0).sum

private theorem conductance_nonneg (bs : List Bond) (x y : Site) :
    0 ≤ conductance bs x y := by
  induction bs with
  | nil => simp [conductance]
  | cons b bs ih =>
    simpa only [conductance, List.map_cons, List.sum_cons] using
      add_nonneg (show 0 ≤ (if shift x b = y then bondRate b else 0) by
        split <;> simp [bondRate]) ih

private theorem reverse_match (b : Bond) (x y : Site) :
    shift x b.reverse = y ↔ shift y b = x := by
  rcases x with ⟨x₁,x₂,x₃⟩
  rcases y with ⟨y₁,y₂,y₃⟩
  rcases b with ⟨⟨b₁,b₂,b₃⟩,w⟩
  simp only [shift, Bond.reverse, Prod.mk.injEq]
  omega

private theorem conductance_reverse (bs : List Bond) (x y : Site) :
    conductance (bs.map Bond.reverse) x y = conductance bs y x := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [conductance, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [reverse_match]
    rfl

private theorem conductance_symm (x y : Site) :
    conductance directedBonds x y = conductance directedBonds y x := by
  unfold directedBonds
  have happ (bs cs : List Bond) (v w : Site) :
      conductance (bs ++ cs) v w = conductance bs v w + conductance cs v w := by
    simp [conductance]
  rw [happ, happ, conductance_reverse, conductance_reverse, add_comm]

private theorem collectBonds (P : Finset Site) (bs : List Bond) (x : Site)
    (F : Site → ℝ) :
    ∑ y ∈ P, conductance bs x y * F y =
      (bs.map fun b => if shift x b ∈ P then bondRate b * F (shift x b) else 0).sum := by
  classical
  induction bs with
  | nil => simp [conductance]
  | cons b bs ih =>
    have h₁ : ∑ y ∈ P, (if shift x b = y then bondRate b else 0) * F y =
        if shift x b ∈ P then bondRate b * F (shift x b) else 0 := by
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
    simp only [conductance, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, ← h₁, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [add_mul]

private theorem row_bound (P : Finset Site) (x : Site) :
    ∑ y ∈ P, conductance directedBonds x y ≤ 48 := by
  have h := collectBonds P directedBonds x (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  calc
    _ ≤ (directedBonds.map bondRate).sum := by
      generalize directedBonds = bs
      induction bs with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons]
        apply add_le_add _ ih
        split <;> simp [bondRate]
    _ = 48 := by norm_num [directedBonds, positiveBonds, Bond.reverse, bondRate]

/-- Detuning from the uniform rest oscillator in the exact native time update.
`gain` is cos Ω for a real harmonic profile of phase advance Ω per frame. -/
def detuning (dt gain : ℝ) : ℝ := 361 - 2 * (1 - gain) / dt ^ 2

/-- A prescribed exterior: sites omitted from the patch contribute to its diagonal. -/
def boundaryDiagonal (P : Finset Site) (x : Site) : ℝ :=
  (directedBonds.map fun b => if shift x b ∈ P then 0 else bondRate b).sum

/-- Values outside the patch are fixed boundary data, not a new term in the action. -/
def boundarySource (P : Finset Site) (u : Site → ℝ) (x : Site) : ℝ :=
  (directedBonds.map fun b => if shift x b ∈ P then 0 else bondRate b * u (shift x b)).sum

private theorem boundary_nonneg (P : Finset Site) (x : Site) :
    0 ≤ boundaryDiagonal P x := by
  unfold boundaryDiagonal
  generalize directedBonds = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    apply add_nonneg _ ih
    split <;> simp [bondRate]

private theorem splitExterior (P : Finset Site) (bs : List Bond) (u : Site → ℝ) (x : Site) :
    (bs.map fun b => bondRate b * (u x - u (shift x b))).sum =
    (bs.map fun b => if shift x b ∈ P then bondRate b * (u x - u (shift x b)) else 0).sum +
    (bs.map fun b => if shift x b ∈ P then 0 else bondRate b).sum * u x -
    (bs.map fun b => if shift x b ∈ P then 0 else bondRate b * u (shift x b)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    split <;> simp_all <;> ring

private theorem nativeEquation (P : Finset Site) (u : Site → ℝ) (x : Site)
    {dt gain : ℝ} (hdt : dt ≠ 0)
    (hNative : scalarNext chi0 dt (fun y => gain * u y) u x = gain * u x) :
    detuning dt gain * u x + boundaryDiagonal P x * u x +
        (∑ y ∈ P, conductance directedBonds x y * (u x - u y)) =
        boundarySource P u x := by
  rw [collectBonds]
  have hs := splitExterior P directedBonds u x
  unfold boundaryDiagonal boundarySource detuning
  norm_num [scalarNext, scalarForce, chi0, square] at hNative
  have hop :
      (directedBonds.map fun b => bondRate b * (u x - u (shift x b))).sum =
      -2 * (directedBonds.map fun b => (b.weight : ℝ) * (u (shift x b) - u x)).sum := by
    generalize directedBonds = bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      unfold bondRate
      ring
  rw [hop] at hs
  field_simp [hdt]
  linear_combination -hNative - dt ^ 2 * hs

/-- For every finite exterior patch, the native centered matter update forces a
Combes–Thomas decay envelope whenever the harmonic frequency is below its gap.
The distance weight may be any function changing by at most one on each occupied
bond. Boundary values and harmonicity are hypotheses, not a core existence result. -/
theorem native_harmonic_exterior_decay (P : Finset Site) (u ψ : Site → ℝ)
    {dt gain μ : ℝ} (hdt : dt ≠ 0) (hm : 0 < detuning dt gain)
    (hμ : 0 ≤ μ) (hrate : 48 * (Real.cosh μ - 1) ≤ detuning dt gain / 2)
    (hdist : ∀ x ∈ P, ∀ y ∈ P, (∃ b ∈ directedBonds, shift x b = y) →
      |ψ x - ψ y| ≤ 1)
    (hNative : ∀ x ∈ P, scalarNext chi0 dt (fun y => gain * u y) u x = gain * u x)
    {x : Site} (hx : x ∈ P) :
    |u x| ≤ 2 / detuning dt gain * Real.exp (-(μ * ψ x)) *
      Real.sqrt (∑ y ∈ P, (Real.exp (μ * ψ y) * boundarySource P u y) ^ 2) := by
  classical
  let V := ↥P
  have hv (x y : V) (hne : conductance directedBonds x.val y.val ≠ 0) :
      ∃ b ∈ directedBonds, shift x.val b = y.val := by
    by_contra h
    push Not at h
    apply hne
    unfold conductance
    exact List.sum_eq_zero (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      simp [h b hb])
  have H := LeanPool.DiscreteCombesThomas.abs_le_of_combesThomas
    (V := V) (Λ := 48) (a := fun x y => conductance directedBonds x.val y.val)
    (fun x y => conductance_nonneg _ _ _) (fun x y => conductance_symm _ _)
    (fun x => by
      change (∑ y : ↥P, conductance directedBonds x.val y.val) ≤ _
      rw [Finset.sum_coe_sort]
      exact row_bound P x.val)
    (fun x => boundary_nonneg P x.val)
    (fun x y h => hdist x.val x.property y.val y.property (hv x y h))
    hm hμ hrate (u := fun x => u x.val) (f := fun x => boundarySource P u x.val)
    (fun (x : V) => by
      change _ + _ + (∑ y : ↥P, conductance directedBonds x.val y.val * (u x.val - u y.val)) = _
      rw [Finset.sum_coe_sort P (fun y => conductance directedBonds x.val y * (u x.val - u y))]
      exact nativeEquation P u x.val hdt (hNative x.val x.property))
    ⟨x,hx⟩
  change |u x| ≤ _ * _ * Real.sqrt (∑ y : ↥P,
    (Real.exp (μ * ψ y.val) * boundarySource P u y.val) ^ 2) at H
  rwa [Finset.sum_coe_sort P (fun y => (Real.exp (μ * ψ y) * boundarySource P u y) ^ 2)] at H

/-- For the native step the rest edge is gain 1/2, i.e. Ω = π/3 on the principal branch. -/
theorem native_detuning_pos_iff (gain : ℝ) :
    0 < detuning (1 / 19) gain ↔ 1 / 2 < gain := by
  unfold detuning
  norm_num
  constructor <;> intro h <;> linarith

/-- Explicit decay rate (per graph step) from the native detuning. -/
def nativeDecayRate (gain : ℝ) : ℝ :=
  LeanPool.DiscreteCombesThomas.combesThomasRate (detuning (1 / 19) gain) 48

theorem nativeDecayRate_pos {gain : ℝ} (hgain : 1 / 2 < gain) :
    0 < nativeDecayRate gain := by
  have hm := (native_detuning_pos_iff gain).2 hgain
  unfold nativeDecayRate LeanPool.DiscreteCombesThomas.combesThomasRate
  apply Real.arcosh_pos
  have hp := div_pos hm (by norm_num : (0 : ℝ) < 2 * 48)
  linarith

/-- An explicit bound: choose the distance weight to vanish on
the support of the boundary source, and the prefactor is its ordinary ℓ² norm. -/
theorem native_exterior_decay_at_rest_gap (P : Finset Site) (u ψ : Site → ℝ)
    {gain : ℝ} (hgain : 1 / 2 < gain)
    (hdist : ∀ x ∈ P, ∀ y ∈ P, (∃ b ∈ directedBonds, shift x b = y) →
      |ψ x - ψ y| ≤ 1)
    (hZero : ∀ y ∈ P, boundarySource P u y ≠ 0 → ψ y = 0)
    (hNative : ∀ x ∈ P, scalarNext chi0 (1 / 19) (fun y => gain * u y) u x = gain * u x)
    {x : Site} (hx : x ∈ P) :
    |u x| ≤ 2 / detuning (1 / 19) gain * Real.exp (-(nativeDecayRate gain * ψ x)) *
      Real.sqrt (∑ y ∈ P, (boundarySource P u y) ^ 2) := by
  have hm := (native_detuning_pos_iff gain).2 hgain
  have h48 : (0 : ℝ) < 48 := by norm_num
  have hμ := LeanPool.DiscreteCombesThomas.combesThomasRate_nonneg hm.le h48
  have hr := LeanPool.DiscreteCombesThomas.combesThomasRate_admissible hm.le h48
  have hb := native_harmonic_exterior_decay P u ψ (by norm_num : (1 / 19 : ℝ) ≠ 0)
    hm hμ hr hdist hNative hx
  have hs :
      ∑ y ∈ P, (Real.exp (nativeDecayRate gain * ψ y) * boundarySource P u y) ^ 2 =
      ∑ y ∈ P, (boundarySource P u y) ^ 2 := by
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hf : boundarySource P u y = 0
    · simp [hf]
    · simp [hZero y hy hf]
  change |u x| ≤ 2 / detuning (1 / 19) gain * Real.exp (-(nativeDecayRate gain * ψ x)) *
      Real.sqrt (∑ y ∈ P, (Real.exp (nativeDecayRate gain * ψ y) * boundarySource P u y) ^ 2) at hb
  rwa [hs] at hb


/-- Chebyshev distance in native lattice spacings, a lower bound on C19 path distance. -/
def cellRadius (x z : Site) : ℝ :=
  max |(x.1 : ℝ) - z.1| (max |(x.2.1 : ℝ) - z.2.1| |(x.2.2 : ℝ) - z.2.2|)

private theorem native_offset_box {b : Bond} (hb : b ∈ directedBonds) :
    |(b.offset.1 : ℝ)| ≤ 1 ∧ |(b.offset.2.1 : ℝ)| ≤ 1 ∧ |(b.offset.2.2 : ℝ)| ≤ 1 := by
  let good (c : Bond) : Bool :=
    decide (|c.offset.1| ≤ 1 ∧ |c.offset.2.1| ≤ 1 ∧ |c.offset.2.2| ≤ 1)
  have h : directedBonds.all good = true := by decide
  have hb' : good b = true := List.all_eq_true.mp h b hb
  have hInt : |b.offset.1| ≤ 1 ∧ |b.offset.2.1| ≤ 1 ∧ |b.offset.2.2| ≤ 1 :=
    of_decide_eq_true hb'
  exact ⟨by exact_mod_cast hInt.1, by exact_mod_cast hInt.2.1,
    by exact_mod_cast hInt.2.2⟩

private theorem cellRadius_step (x z : Site) {b : Bond} (hb : b ∈ directedBonds) :
    cellRadius (shift x b) z ≤ cellRadius x z + 1 ∧
    cellRadius x z ≤ cellRadius (shift x b) z + 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := native_offset_box hb
  have step (p q o : ℝ) (ho : |o| ≤ 1) :
      |p + o - q| ≤ |p - q| + 1 ∧ |p - q| ≤ |p + o - q| + 1 := by
    constructor
    · calc
        |p + o - q| = |(p - q) + o| := by ring_nf
        _ ≤ |p - q| + |o| := abs_add_le _ _
        _ ≤ |p - q| + 1 := by linarith
    · calc
        |p - q| = |(p + o - q) + (-o)| := by ring_nf
        _ ≤ |p + o - q| + |-o| := abs_add_le _ _
        _ ≤ |p + o - q| + 1 := by rw [abs_neg]; linarith
  have mx (a b c A B C : ℝ) (ha : a ≤ A+1) (hb' : b ≤ B+1) (hc : c ≤ C+1) :
      max a (max b c) ≤ max A (max B C) + 1 := by
    apply max_le
    · exact ha.trans (add_le_add_left (le_max_left _ _) _)
    · apply max_le
      · exact hb'.trans (add_le_add_left ((le_max_left B C).trans (le_max_right A _)) _)
      · exact hc.trans (add_le_add_left ((le_max_right B C).trans (le_max_right A _)) _)
  have e₁ := step x.1 z.1 b.offset.1 h₁
  have e₂ := step x.2.1 z.2.1 b.offset.2.1 h₂
  have e₃ := step x.2.2 z.2.2 b.offset.2.2 h₃
  simp only [cellRadius, shift, Int.cast_add]
  exact ⟨mx _ _ _ _ _ _ e₁.1 e₂.1 e₃.1, mx _ _ _ _ _ _ e₁.2 e₂.2 e₃.2⟩

/-- Distance to a nonempty finite set of sites in the Chebyshev metric. -/
def distanceTo (S : Finset Site) (hS : S.Nonempty) (x : Site) : ℝ :=
  S.inf' hS (cellRadius x)

theorem distanceTo_zero {S : Finset Site} (hS : S.Nonempty)
    {x : Site} (hx : x ∈ S) : distanceTo S hS x = 0 := by
  unfold distanceTo
  apply le_antisymm
  · exact (Finset.inf'_le (cellRadius x) hx).trans (by simp [cellRadius])
  · apply Finset.le_inf'
    intro y _
    exact (abs_nonneg _).trans (le_max_left _ _)

theorem distanceTo_step {S : Finset Site} (hS : S.Nonempty)
    (x : Site) {b : Bond} (hb : b ∈ directedBonds) :
    |distanceTo S hS x - distanceTo S hS (shift x b)| ≤ 1 := by
  unfold distanceTo
  obtain ⟨z,hz,hzmin⟩ := Finset.exists_mem_eq_inf' hS (cellRadius x)
  obtain ⟨w,hw,hwmin⟩ := Finset.exists_mem_eq_inf' hS (cellRadius (shift x b))
  apply abs_le.mpr
  constructor
  · have h := (Finset.inf'_le (cellRadius (shift x b)) hz).trans (cellRadius_step x z hb).1
    linarith
  · have h := (Finset.inf'_le (cellRadius x) hw).trans (cellRadius_step x w hb).2
    linarith

/-- Concrete decay with distance to any set covering the nonzero boundary source.
No discrete-distance assumptions are left for the caller to check. -/
theorem native_exterior_decay_in_cells (P S : Finset Site) (hS : S.Nonempty) (u : Site → ℝ)
    {gain : ℝ} (hgain : 1 / 2 < gain)
    (hSupport : ∀ y ∈ P, boundarySource P u y ≠ 0 → y ∈ S)
    (hNative : ∀ x ∈ P, scalarNext chi0 (1 / 19) (fun y => gain * u y) u x = gain * u x)
    {x : Site} (hx : x ∈ P) :
    |u x| ≤ 2 / detuning (1 / 19) gain *
      Real.exp (-(nativeDecayRate gain * distanceTo S hS x)) *
      Real.sqrt (∑ y ∈ P, (boundarySource P u y) ^ 2) := by
  apply native_exterior_decay_at_rest_gap P u (distanceTo S hS) hgain _ _ hNative hx
  · rintro v _ _ _ ⟨b,hb,rfl⟩
    exact distanceTo_step hS v hb
  · exact fun y hy hy' => distanceTo_zero hS (hSupport y hy hy')

end

end KleinGordonFormal.Localization
