/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
DRE11 (11.1): two-amplitude coefficient extraction at arbitrary degree,
and uniqueness on a finite downward-closed family of supports.
These are scalar polynomial observation theorems. They do not assume or
prove the physical determinant response representation.
-/

@[expose] public section

namespace CXS6106n.SupportSeparation
noncomputable section

/-- The denominator coefficient extracted from the two observed responses. -/
def extractedA (r1 r2 h1 h2 : ℝ) : ℝ := (h2 - h1) / (r1 - r2)
/-- The numerator coefficient extracted from the two observed responses. -/
def extractedB (r1 r2 h1 h2 : ℝ) : ℝ := h1 + r1 * extractedA r1 r2 h1 h2

theorem equations_extract (a b r1 r2 h1 h2 : ℝ)
    (hh1 : h1 = b - r1 * a) (hh2 : h2 = b - r2 * a)
    (hne : r1 ≠ r2) :
    a = extractedA r1 r2 h1 h2 ∧ b = extractedB r1 r2 h1 h2 := by
  have ha : a = extractedA r1 r2 h1 h2 := by
    unfold extractedA
    apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    rw [hh1, hh2]
    ring
  refine ⟨ha, ?_⟩
  unfold extractedB
  rw [← ha, hh1]
  ring

/-- Proper-subset sums `D,N` are lower-degree terms; q is unrestricted. -/
def coefficientH (D N r d : ℝ) (q : ℕ) : ℝ := (r * D - N) / d ^ q

theorem observation_equationH (a b D N r d : ℝ) (q : ℕ)
    (hd : d ≠ 0) (heq : r * (D + a * d ^ q) = N + b * d ^ q) :
    coefficientH D N r d q = b - r * a := by
  unfold coefficientH
  apply (div_eq_iff (pow_ne_zero q hd)).2
  nlinarith [heq]

theorem observation_extract (a b D1 N1 D2 N2 r1 r2 d1 d2 : ℝ) (q : ℕ)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hden1 : D1 + a * d1 ^ q ≠ 0) (hden2 : D2 + a * d2 ^ q ≠ 0)
    (hr1 : (N1 + b * d1 ^ q) / (D1 + a * d1 ^ q) = r1)
    (hr2 : (N2 + b * d2 ^ q) / (D2 + a * d2 ^ q) = r2) (hne : r1 ≠ r2) :
    a = extractedA r1 r2 (coefficientH D1 N1 r1 d1 q) (coefficientH D2 N2 r2 d2 q) ∧
    b = extractedB r1 r2 (coefficientH D1 N1 r1 d1 q) (coefficientH D2 N2 r2 d2 q) := by
  exact equations_extract a b r1 r2 _ _
    (observation_equationH a b D1 N1 r1 d1 q hd1 ((div_eq_iff hden1).mp hr1).symm)
    (observation_equationH a b D2 N2 r2 d2 q hd2 ((div_eq_iff hden2).mp hr2).symm) hne

variable {E : Type*} [DecidableEq E]

/-- The support polynomial evaluated at the specified increment. -/
def supportPolynomial (c : Finset E → ℝ) (F : Finset E) (d : ℝ) : ℝ :=
  ∑ S ∈ F.powerset, c S * d ^ S.card

/-- The evaluated support polynomial with its full-support term omitted. -/
def properPolynomial (c : Finset E → ℝ) (F : Finset E) (d : ℝ) : ℝ :=
  ∑ S ∈ F.powerset.erase F, c S * d ^ S.card

theorem supportPolynomial_split (c : Finset E → ℝ) (F : Finset E) (d : ℝ) :
    supportPolynomial c F d = properPolynomial c F d + c F * d ^ F.card := by
  exact (Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl F))).symm

/-- The response reconstructed from the selected support data. -/
def response (a b : Finset E → ℝ) (F : Finset E) (d : ℝ) : ℝ :=
  supportPolynomial b F d / supportPolynomial a F d

/-- Closure of a support family under taking smaller supports. -/
def DownwardClosed (family : Finset (Finset E)) : Prop :=
  ∀ F ∈ family, ∀ S, S ⊆ F → S ∈ family

/-- Actual responses at multipliers 2 and 3 correspond to increments 1 and 2.
The finite response denominators are required to be nonzero. -/
structure ValidTable (family : Finset (Finset E))
    (r1 r2 : Finset E → ℝ) (a b : Finset E → ℝ) : Prop where
  emptyA : a ∅ = 1
  emptyB : b ∅ = 1
  den1 : ∀ F ∈ family, F ≠ ∅ → supportPolynomial a F 1 ≠ 0
  den2 : ∀ F ∈ family, F ≠ ∅ → supportPolynomial a F 2 ≠ 0
  obs1 : ∀ F ∈ family, F ≠ ∅ → response a b F 1 = r1 F
  obs2 : ∀ F ∈ family, F ≠ ∅ → response a b F 2 = r2 F

omit [DecidableEq E] in
/-- Coefficients of every support are uniquely determined from the common table.
No equality of coefficients, same dimension, or same remote topology is assumed.
This theorem is conditional on each model's scalar support representation. -/
theorem table_unique (family : Finset (Finset E))
    (hdown : DownwardClosed family) (r1 r2 : Finset E → ℝ)
    (hgap : ∀ F ∈ family, F ≠ ∅ → r1 F ≠ r2 F)
    (a b a' b' : Finset E → ℝ)
    (hvalid : ValidTable family r1 r2 a b) (hvalid' : ValidTable family r1 r2 a' b') :
    ∀ F ∈ family, a' F = a F ∧ b' F = b F := by
  classical
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro hf
    by_cases hempty : F = ∅
    · subst F
      exact ⟨hvalid'.emptyA.trans hvalid.emptyA.symm, hvalid'.emptyB.trans hvalid.emptyB.symm⟩
    have hproper : ∀ S ∈ F.powerset.erase F, a' S = a S ∧ b' S = b S := by
      intro S hs
      have hSF : S ⊆ F := Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2
      have hne : S ≠ F := (Finset.mem_erase.mp hs).1
      exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨hSF, hne⟩) (hdown F hf S hSF)
    have hA (d : ℝ) : properPolynomial a' F d = properPolynomial a F d := by
      apply Finset.sum_congr rfl
      intro S hs
      rw [(hproper S hs).1]
    have hB (d : ℝ) : properPolynomial b' F d = properPolynomial b F d := by
      apply Finset.sum_congr rfl
      intro S hs
      rw [(hproper S hs).2]
    have hextract (a0 b0 : Finset E → ℝ) (hv : ValidTable family r1 r2 a0 b0) :
        a0 F = extractedA (r1 F) (r2 F)
          (coefficientH (properPolynomial a0 F 1) (properPolynomial b0 F 1) (r1 F) 1 F.card)
          (coefficientH (properPolynomial a0 F 2) (properPolynomial b0 F 2) (r2 F) 2 F.card) ∧
        b0 F = extractedB (r1 F) (r2 F)
          (coefficientH (properPolynomial a0 F 1) (properPolynomial b0 F 1) (r1 F) 1 F.card)
          (coefficientH (properPolynomial a0 F 2) (properPolynomial b0 F 2) (r2 F) 2 F.card) := by
      apply observation_extract
      · norm_num
      · norm_num
      · rw [← supportPolynomial_split]
        exact hv.den1 F hf hempty
      · rw [← supportPolynomial_split]
        exact hv.den2 F hf hempty
      · simpa only [response, supportPolynomial_split] using hv.obs1 F hf hempty
      · simpa only [response, supportPolynomial_split] using hv.obs2 F hf hempty
      · exact hgap F hf hempty
    obtain ⟨ha, hb⟩ := hextract a b hvalid
    obtain ⟨ha', hb'⟩ := hextract a' b' hvalid'
    simp only [hA, hB] at ha' hb'
    exact ⟨ha'.trans ha.symm, hb'.trans hb.symm⟩

/-- Empty baseline plus the exact 14 nonempty supports from DRE11 §1. -/
def family29 : Finset (Finset (Fin 5)) :=
  {∅, {0}, {1}, {2}, {3}, {4}, {0,2}, {0,3}, {0,4},
    {1,2}, {1,3}, {1,4}, {3,4}, {0,3,4}, {1,3,4}}

theorem family29_downward : DownwardClosed family29 := by
  unfold DownwardClosed
  decide
theorem family29_nonempty_count : (family29.erase ∅).card = 14 := by decide
theorem family29_settings : 1 + 2 * (family29.erase ∅).card = 29 := by decide

end
end CXS6106n.SupportSeparation
