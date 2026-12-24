/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeAction
public import LeanPool.LatticeDiracDerivation.Gauge.Projected
public import LeanPool.LatticeDiracDerivation.Gauge.Obstruction

/-! # The complex overlap inside a polarized exterior-area bond -/

@[expose] public section
namespace LeanGauge
open LeanDirac
open scoped ComplexConjugate
noncomputable section

/-- Second complex coordinate for the right K action. -/
def second (p : Q) : ℂ := ⟨p.imI, p.imK⟩

theorem overlap_pair (p q : Q) :
    overlap p q = conj (readK p) * readK q + conj (second p) * second q := by
  apply Complex.ext <;> simp [overlap, readK, second] <;> ring

theorem pair_length {p : Q} (hp : UnitQ p) :
    Complex.normSq (readK p) + Complex.normSq (second p) = 1 := by
  rw [UnitQ, Quaternion.normSq_def'] at hp
  simp only [Complex.normSq_apply, readK, second]
  linarith

/-- The lost overlap is exactly the squared area of the two complex columns. -/
theorem overlap_gap {p q : Q} (hp : UnitQ p) (hq : UnitQ q) :
    Complex.normSq (overlap p q) +
      Complex.normSq (readK p * second q - second p * readK q) = 1 := by
  rw [overlap_pair]
  calc
    _ = (Complex.normSq (readK p) + Complex.normSq (second p)) *
        (Complex.normSq (readK q) + Complex.normSq (second q)) := by
      simp [Complex.normSq_apply]
      ring
    _ = 1 := by rw [pair_length hp, pair_length hq, one_mul]

/-- A restricted family of the native fields with one transverse matter component. -/
def polarized {S : Type} (p : S → Q) (u : S → ℂ) : State S :=
  ⟨fun x => ![0, 0, u x], fun x => ![19 * readK (p x), 19 * second (p x), 0]⟩

private theorem component_energy (a b u v : ℂ) :
    Complex.normSq (19 * b * v - 19 * a * u) =
      361 * (Complex.normSq a * Complex.normSq u + Complex.normSq b * Complex.normSq v -
        2 * (conj u * (conj a * b) * v).re) := by
  norm_num [Complex.normSq_apply]
  ring

/-- The unmodified wedge energy retains the overlap magnitude, even at zero overlap. -/
theorem native_overlap {S : Type} (p : S → Q) (u : S → ℂ) (e : Bond S)
    (hp : ∀ x, UnitQ (p x)) :
    exteriorAreaBond 19 (polarized p u) e = e.weight / 2 *
      (Complex.normSq (u e.source) + Complex.normSq (u e.target) -
        2 * (conj (u e.source) * overlap (p e.source) (p e.target) * u e.target).re) := by
  have expand : exteriorAreaBond 19 (polarized p u) e = e.weight / (2 * 19 ^ 2) *
      (Complex.normSq (19 * readK (p e.target) * u e.target -
        19 * readK (p e.source) * u e.source) +
       Complex.normSq (19 * second (p e.target) * u e.target -
        19 * second (p e.source) * u e.source)) := by
    simp [exteriorAreaBond, polarized, density, difference, wedge, Fin.sum_univ_succ]
  rw [expand, component_energy, component_energy, overlap_pair]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im]
  linear_combination e.weight / 2 * Complex.normSq (u e.source) * pair_length (hp e.source) +
    e.weight / 2 * Complex.normSq (u e.target) * pair_length (hp e.target)

/-- Simultaneously flipping both fields at the target preserves the wedge. -/
def flipPair (s : ℝ) : State Bool :=
  ⟨fun b => ![0, if b then (s : ℂ) else 1, 0],
    fun b => ![if b then 19 * (s : ℂ) else 19, 0, 0]⟩

/-- The chi spring still detects the joint sign change. -/
theorem spring_gap (w : ℝ) :
    exteriorAreaBond 19 (flipPair (-1)) (edge w) = exteriorAreaBond 19 (flipPair 1) (edge w) ∧
    substrateChiSpringBond (flipPair (-1)) (edge w) -
      substrateChiSpringBond (flipPair 1) (edge w) = 722 * w := by
  norm_num [exteriorAreaBond, substrateChiSpringBond, flipPair, edge, wedge, density,
    difference, Fin.sum_univ_succ, Complex.normSq_apply]
  ring

end
end LeanGauge
