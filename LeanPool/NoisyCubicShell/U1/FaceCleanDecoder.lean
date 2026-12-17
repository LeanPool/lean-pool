/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceFiniteMass

/-! # Face Clean Decoder -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- A valid choice of local dyadic triangles on the physical radius-R negative face. -/
structure FaceLayout (R : ℕ) where
  /-- The recursion depth used to size each local decoding triangle. -/
  depth : ℕ
  large : 6400 ≤ R
  contain : 6 * (R / 100) ≤ triangleSize depth
  modest : triangleSize depth ≤ 12 * (R / 100) + 3

/-- The chosen triangle size at each local target. -/
def FaceLayout.N {R : ℕ} (A : FaceLayout R) :=
  triangleSize A.depth

theorem triangleSize_unbounded (T : ℕ) : ∃ s : ℕ, T ≤ triangleSize s :=
  by
  refine ⟨T, ?_⟩
  have h : T + 1 ≤ (2 : ℕ) ^ T := by
    induction T with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  unfold triangleSize
  omega

theorem faceLayout_exists (R : ℕ) (hR : 6400 ≤ R) : Nonempty (FaceLayout R) :=
  by
  have h := triangleSize_unbounded (6 * (R / 100))
  let s := Nat.find h
  have hs : 6 * (R / 100) ≤ triangleSize s := Nat.find_spec h
  have hpos : 0 < s := by
    by_contra hneg
    have he : s = 0 := by omega
    rw [he] at hs
    simp [triangleSize] at hs
    omega
  have hmin : ¬6 * (R / 100) ≤ triangleSize (s - 1) :=
    Nat.find_min h (by change s - 1 < s; omega)
  have hstep := triangleSize_step (s - 1)
  rw [show s - 1 + 1 = s by omega] at hstep
  exact ⟨⟨s, hR, hs, by omega⟩⟩

/-- The translated monomial sub-targets needed for the physical center. -/
abbrev FaceParts (R : ℕ) :=
  CenterIndex (R - R / 100)

/-- A word observed on the entire physical shell (one reading at each site). -/
abbrev CubeOutput (R : ℕ) :=
  ↥(U1.Chi.sites R) → Bit

/-- Extract a local triangle from actual negative-face samples. -/
def observeFaceTriangle {R : ℕ} (A : FaceLayout R) (q : FaceParts R) (y : CubeOutput R) :
    TriangleOutput A.N := fun p =>
  let ⟨hi, hj⟩ := center_index_bounds (R - R / 100) R (Nat.sub_le _ _) q
  y
    ⟨placedTriangleSite R (R / 100) (centerI q) (centerJ q) p.val,
      placedTriangleSite_mem R (R / 100) A.N (centerI q) (centerJ q) p.val
        (by have := A.large; omega) rfl A.modest ⟨by positivity, by exact_mod_cast hi⟩
        ⟨by positivity, by exact_mod_cast hj⟩ p.property⟩

/-- The true local clean word from the one physical label functional. -/
def cleanFaceWord {R : ℕ} (A : FaceLayout R) (g : U1.Chi.RF →+ Bit) (q : FaceParts R) :
    Child A.N :=
  bottomOfForm A.N (shiftedForm (faceForm g R) (R / 100) (centerI q) (centerJ q))

/-- Predict the clean center by XORing the exact local bits of nearest clean triangle words.
-/
def faceCenterDecode {R : ℕ} (A : FaceLayout R) (y : CubeOutput R) : Bit :=
  ∑ q : FaceParts R,
    (centerMultiplicity q : Bit) *
      codeTargetBit (R / 100) (nearestTriangleWord (observeFaceTriangle A q y))

theorem faceCleanTarget_XOR {R : ℕ} (A : FaceLayout R) (g : U1.Chi.RF →+ Bit) :
    (∑ q : FaceParts R,
        (centerMultiplicity q : Bit) * codeTargetBit (R / 100) (cleanFaceWord A g q)) =
      g 1 :=
  by
  have hn : 4 * (R / 100) ≤ A.N := by have := A.contain; exact le_trans (by omega) this
  rw [← faceForm_target g R, center_bit_expansion (faceForm g R) R (R / 100) (by omega)]
  apply sum_congr rfl
  intro q _
  rw [cleanFaceWord, shifted_targetBit _ _ hn, zpow_natCast (RatFunc.X : U1.Chi.RF),
    zpow_natCast (zVar (RatFunc.X : U1.Chi.RF))]

theorem observeFaceTriangle_clean {R : ℕ} (A : FaceLayout R) (q : FaceParts R)
    (g : U1.Chi.RF →+ Bit) :
    observeFaceTriangle A q (fun p => g (U1.Chi.siteM p.val)) =
      triangleReadout (cleanFaceWord A g q) :=
  by
  funext p
  exact (clean_grid_agrees_site g R (R / 100) A.N (centerI q) (centerJ q) p).symm

/-- An arbitrary conditional shell detector law pushed into the local triangle at q. -/
def localTriangleMass {R : ℕ} (A : FaceLayout R) (q : FaceParts R) (μ : CubeOutput R → ℝ) :
    TriangleOutput A.N → ℝ :=
  pushFiniteMass μ (observeFaceTriangle A q)

/--
Actual clean-center error bound on the negative face, with shared/overlapping observations.
Only the physical pairwise noise contest bound is assumed, not any independence of decisions.
-/
theorem faceCenterDecode_bound {R : ℕ} (A : FaceLayout R) (g : U1.Chi.RF →+ Bit)
    (μ : CubeOutput R → ℝ) (hμ : ∀ y, 0 ≤ μ y) (α B : ℝ) (ha : 0 ≤ α) (hB : 0 ≤ B)
    (hα : 16384 / (2 : ℝ) ^ A.depth ≤ α / 16)
    (hβ : 16384 / (2 : ℝ) ^ A.depth ≤ B / (2 * ((A.N : ℝ) + 1)))
    (hcontest :
      ∀ q : FaceParts R,
        ∀ v ∈ oppositeWords (R / 100) (cleanFaceWord A g q),
          triangleContest (cleanFaceWord A g q) v (localTriangleMass A q μ) ≤
            Real.exp (-α * (codeWeight (cleanFaceWord A g q - v) : ℝ) / 8) +
              Real.exp (-B * Real.sqrt (codeWeight (cleanFaceWord A g q - v) : ℝ))) :
    finiteEventMass μ (fun y => faceCenterDecode A y ≠ g 1) ≤
      (2 * ((R : ℝ) + 1)) *
        (Real.exp (-α * ((((R / 100 : ℕ) : ℝ) / 64) ^ interiorExponent) / 16) +
          Real.exp (-B * Real.sqrt ((((R / 100 : ℕ) : ℝ) / 64) ^ interiorExponent) / 2)) :=
  by
  let d := ((((R / 100 : ℕ) : ℝ) / 64) ^ interiorExponent)
  let bd := Real.exp (-α * d / 16) + Real.exp (-B * Real.sqrt d / 2)
  have hbd : 0 ≤ bd := by unfold bd; positivity
  have hr : 64 ≤ R / 100 := by have := A.large; omega
  have H (q : FaceParts R) :
    nearestTargetError (R / 100) (cleanFaceWord A g q) (localTriangleMass A q μ) ≤ bd :=
    local_target_error_bound A.depth (R / 100) hr A.contain _ _
      (pushFiniteMass_nonneg μ (observeFaceTriangle A q) hμ) α B ha hB hα hβ (hcontest q)
  rw [← faceCleanTarget_XOR A g]
  have hx :=
    finite_xor_error μ hμ (fun q : FaceParts R => (centerMultiplicity q : Bit))
      (fun q => codeTargetBit (R / 100) (cleanFaceWord A g q))
      (fun y q => codeTargetBit (R / 100) (nearestTriangleWord (observeFaceTriangle A q y)))
  change finiteEventMass μ (fun y => faceCenterDecode A y ≠ _) ≤ _ at hx
  have hmass (q : FaceParts R) :
    finiteEventMass μ
        (fun y =>
          codeTargetBit (R / 100) (nearestTriangleWord (observeFaceTriangle A q y)) ≠
            codeTargetBit (R / 100) (cleanFaceWord A g q)) =
      nearestTargetError (R / 100) (cleanFaceWord A g q) (localTriangleMass A q μ) :=
    by rw [nearestTargetError, localTriangleMass, finiteEventMass_push]
  simp_rw [hmass] at hx
  refine hx.trans (le_trans (sum_le_sum (fun q _ => H q)) ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  change (Fintype.card (FaceParts R) : ℝ) * bd ≤ 2 * ((R : ℝ) + 1) * bd
  exact
    mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((center_index_count (R - R / 100)).trans (by omega))) hbd

end
end U1.OpenFace
