/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.PhysicalGap

/-! # Exactly clocked marked contact attempts for the original physical experiment -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open Finset Jump
open scoped ENNReal NNReal
/-- Per-orientation proposal intensity. All triples and both actual anchor units run at
rate one. Each other contacted site runs at rate η, including the terminal dry tip. -/
def intensity {d m : ℕ} (η : ℝ) : PhysicalLabels d m → ℝ :=
  Sum.elim (fun _ => 1) (fun c => if site _ c < 2 then 1 else η)
/--
Sum of unoriented label rates. The continuous-time total for the signed marks is twice this.
-/
def clockBase (d m : ℕ) (η : ℝ) : ℝ :=
  d + 2 + η * ((3 * (design d m).length - 2 : ℕ) : ℝ)
/--
Counting the native labels with their actual rates, including exactly two unit-rate anchors.
-/
theorem intensity_sum {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (η : ℝ) :
    (∑ i : PhysicalLabels d m, intensity η i) = clockBase d m η := by
  classical
  let ns := design d m
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, _, _⟩ := anchor_and_tip hm hd
  have pos : 0 < ns.length := (design_size hm hd).2.1
  have f (c : Contact ns) :
    (if site ns c < 2 then 1 else η) =
      η + (if c = a then 1 - η else 0) + (if c = b then 1 - η else 0) :=
    by
    have ea : c = a ↔ site ns c = 0 := by rw [← ha]; exact (site_injective ns).eq_iff.symm
    have eb : c = b ↔ site ns c = 1 := by rw [← hb]; exact (site_injective ns).eq_iff.symm
    rw [ea, eb];
    split_ifs <;>
      first
      | omega
      | ring
  change
    (∑ i : Fin d ⊕ Contact ns,
        Sum.elim (fun _ => (1 : ℝ)) (fun c => if site ns c < 2 then 1 else η) i) =
      _
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, f, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ite_true, contact_card]
  change _ = (d : ℝ) + 2 + η * ((3 * ns.length - 2 : ℕ) : ℝ)
  rw [Nat.cast_sub (by omega : 2 ≤ 3 * ns.length)]
  push_cast; ring
/-- The rate-one versus η split is always in the physical interval [η,1]. -/
theorem intensity_range {d m : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (i : PhysicalLabels d m) : 0 < intensity η i ∧ η ≤ intensity η i ∧ intensity η i ≤ 1 := by
  cases i with
  | inl i => simp [intensity, hη1]
  | inr c => simp only [intensity, Sum.elim_inr]; split_ifs <;> simp [hη, hη1]
/-- The true native clock has strictly positive finite total rate. -/
theorem base_pos {η : ℝ} (hη : 0 < η) (d m : ℕ) : 0 < clockBase d m η := by
  unfold clockBase
  positivity
/-- The normalized PMF on physical labels; nativeK already supplies fair signs. -/
def attemptLaw {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    PMF (PhysicalLabels d m) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (intensity η i / clockBase d m η))
    (by
      classical
        rw [←
        ENNReal.ofReal_sum_of_nonneg
          (fun i _ => div_nonneg (intensity_range hη hη1 i).1.le (base_pos hη _ _).le),
        ← sum_div, intensity_sum hm hd, div_self (base_pos hη _ _).ne', ENNReal.ofReal_one])
/-- Exact positive variational array gap with the native heterogeneous attempt scheduler. -/
theorem clocked_gap {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T η : ℝ} (hT : 0 < T)
    (hη : 0 < η) (hη1 : η ≤ 1) (f : (Fin (lengthSum (design d m)) → ℤ) → ℝ) :
    (rate (5 * (1 + d / m)) T (ENNReal.ofReal (η / clockBase d m η)) : ℝ≥0∞) *
        spread (gibbsProduct u T) f ≤
      jumpEnergy (gibbsProduct u T)
        (nativeK u T (attemptLaw hm hd η hη hη1) (physicalCol d m)) f :=
  physical_gap hm hd u hT _ _
    (fun i =>
      ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (intensity_range hη hη1 i).2.1 (base_pos hη _ _).le))
    f

/-- At the literal signed attempt intensity 2·clockBase, each sign of each actual generator
gets exactly its physical rate, with no unintended half-rate slowdown. -/
theorem signed_intensity {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (i : PhysicalLabels d m) :
    ENNReal.ofReal (2 * clockBase d m η) * (attemptLaw hm hd η hη hη1 i * 2⁻¹) =
      ENNReal.ofReal (intensity η i) :=
  by
  change
    ENNReal.ofReal (2 * clockBase d m η) *
        (ENNReal.ofReal (intensity η i / clockBase d m η) * 2⁻¹) =
      _
  have h0 : 0 ≤ 2 * clockBase d m η := by positivity [base_pos hη d m]
  have q : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [q, ← mul_assoc, ← ENNReal.ofReal_mul h0, ←
    ENNReal.ofReal_mul
      (mul_nonneg h0 (div_nonneg (intensity_range hη hη1 i).1.le (base_pos hη d m).le))]
  congr 1; field_simp [(base_pos hη d m).ne']
end C200.Physical.Patch.Array
