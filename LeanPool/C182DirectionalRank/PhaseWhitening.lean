/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagNormalized.Spectrum
public import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency

/-! # Phase Whitening -/

@[expose] public section
noncomputable section

open MeasureTheory ContinuousLinearMap C182TriadOp
open scoped InnerProductSpace CStarAlgebra ENNReal

namespace C182FiniteTag

variable {d m k : ℕ}

/-- In each actual physical cross block, only the recorded tag Gram entry changes
when the tag family changes. This compares the native operators on the same probe space. -/
theorem actualModeCovariance_cross_eq_smul (u v : Tags m k)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) (i j : S) (c : ℂ)
    (h : ⟪u i.val, u j.val⟫_ℂ = c * ⟪v i.val, v j.val⟫_ℂ) :
    let p := actualTagBlocks S Ω
    p.P i * actualModeCovariance u hu S Ω A bound hA R * p.P j =
      c • (p.P i * actualModeCovariance v hv S Ω A bound hA R * p.P j) := by
  classical
  let P := markProj (m := probeMeasure S Ω)
  let U := apertureX u hu S Ω A bound hA R
  let V := apertureX v hv S Ω A bound hA R
  ext f : 1
  change P i (U.adjoint (U (P j f))) = c • P i (V.adjoint (V (P j f)))
  apply Lp.ext
  filter_upwards [markProj_rep i (U.adjoint (U (P j f))),
    markProj_rep i (V.adjoint (V (P j f))),
    actual_tagged_fourier_compression u hu S Ω A bound hA R hR (P j f),
    actual_tagged_fourier_compression v hv S Ω A bound hA R hR (P j f),
    Lp.coeFn_smul c (P i (V.adjoint (V (P j f))))]
    with x hPu hPv hxU hxV hs
  rw [hs]
  change _ = c * P i (V.adjoint (V (P j f))) x
  rw [hPu, hPv]
  by_cases hx : x.1 = i
  · rw [ite_eq_left hx, ite_eq_left hx, hxU, hxV, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [markProj_rep j f] with y hy
    change (⟪u x.1.val, u y.1.val⟫_ℂ * occupiedBandKernel A R x.2 y.2) *
        (P j f) y =
      c * ((⟪v x.1.val, v y.1.val⟫_ℂ * occupiedBandKernel A R x.2 y.2) * (P j f) y)
    rw [hy]
    by_cases hj : y.1 = j
    · simp only [hx, hj, ite_true, h, mul_assoc]
    · simp [hj]
  · simp [hx]

/-- Rephasing each physical tag multiplies its native covariance cross block
by the conjugated left phase and the right phase. -/
theorem actualModeCovariance_rephase_cross (u : Tags m k) (hu : ∀ i, ‖u i‖ = 1)
    (phase : Fin m → ℂ) (hphase : ∀ i, ‖phase i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) (i j : S) :
    let p := actualTagBlocks S Ω
    let tags : Tags m k := fun a => phase a • u a
    let ht : ∀ a, ‖tags a‖ = 1 := fun a => by simp [tags, norm_smul, hphase, hu]
    p.P i * actualModeCovariance tags ht S Ω A bound hA R * p.P j =
      (star (phase i.val) * phase j.val) •
        (p.P i * actualModeCovariance u hu S Ω A bound hA R * p.P j) := by
  intro p tags ht
  apply actualModeCovariance_cross_eq_smul tags u ht hu S Ω A bound hA R hR
  simp [tags, inner_smul_left, inner_smul_right, mul_left_comm, mul_assoc]

/-- The compression of the physical covariance to one marked pocket is independent
of the unit tag. -/
theorem actualModeCovariance_singleton_eq (u v : Tags m k)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) (i : S) :
    let p := actualTagBlocks S Ω
    p.P i * actualModeCovariance u hu S Ω A bound hA R * p.P i =
      p.P i * actualModeCovariance v hv S Ω A bound hA R * p.P i := by
  have h : ⟪u i.val, u i.val⟫_ℂ = (1 : ℂ) * ⟪v i.val, v i.val⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K, hu, hv]
  simpa only [one_smul] using actualModeCovariance_cross_eq_smul u v hu hv S Ω A bound hA R hR i i
      1 h

/-- The actual continuous-functional-calculus whitening uses the same diagonal
deficiency for every unit-tag choice. -/
theorem actualModeCovariance_blockInverseRoot_eq (u v : Tags m k)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) :
    let p := actualTagBlocks S Ω
    p.blockInverseRoot (actualModeCovariance u hu S Ω A bound hA R) =
      p.blockInverseRoot (actualModeCovariance v hv S Ω A bound hA R) := by
  intro p
  have hd :
      p.tagDiagonal (actualModeCovariance u hu S Ω A bound hA R) =
        p.tagDiagonal (actualModeCovariance v hv S Ω A bound hA R) := by
    unfold MarkedBlocks.tagDiagonal
    apply Finset.sum_congr rfl
    intro i _
    exact actualModeCovariance_singleton_eq u v hu hv S Ω A bound hA R hR i
  rw [MarkedBlocks.blockInverseRoot, MarkedBlocks.blockInverseRoot,
    MarkedBlocks.blockDeficiency_eq, MarkedBlocks.blockDeficiency_eq, hd]

/-- Phase transport survives the actual CFC whitening. The identity block
is retained exactly, and every off-diagonal normalized block is rephased. -/
theorem actualNormalizedB_rephase_blocks (hd : 0 < d)
    (u : Tags m k) (hu : ∀ i, ‖u i‖ = 1)
    (phase : Fin m → ℂ) (hphase : ∀ i, ‖phase i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) (i j : S) :
    let p := actualTagBlocks S Ω
    let tags : Tags m k := fun a => phase a • u a
    let ht : ∀ a, ‖tags a‖ = 1 := fun a => by simp [tags, norm_smul, hphase, hu]
    p.P i * (actualNormalizedB tags ht S Ω A bound hA R - 1) * p.P j =
      (star (phase i.val) * phase j.val) •
        (p.P i * (actualNormalizedB u hu S Ω A bound hA R - 1) * p.P j) := by
  intro p tags ht
  let U := actualModeCovariance u hu S Ω A bound hA R
  let V := actualModeCovariance tags ht S Ω A bound hA R
  have hD (t : Tags m k) (unit : ∀ a, ‖t a‖ = 1) :
      IsStrictlyPositive (p.blockDeficiency (actualModeCovariance t unit S Ω A bound hA R)) := by
    let X := apertureX t unit S Ω A bound hA R
    have hK : 0 ≤ X.adjoint.comp X := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
    have hX : ‖X‖ < 1 := actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma ab hR t unit
    have hKn : ‖X.adjoint.comp X‖ < 1 := by
      rw [norm_adjoint_comp_self]
      simpa only [pow_two, one_mul] using pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
    exact p.blockDeficiency_strict _ hK hKn
  have hW : p.blockInverseRoot V = p.blockInverseRoot U :=
    actualModeCovariance_blockInverseRoot_eq tags u ht hu S Ω A bound hA R hR
  have hK : p.P i * V * p.P j =
      (star (phase i.val) * phase j.val) • (p.P i * U * p.P j) :=
    actualModeCovariance_rephase_cross u hu phase hphase S Ω A bound hA R hR i j
  change p.P i * (p.normalizedGram V - 1) * p.P j = _
  change _ = _ • (p.P i * (p.normalizedGram U - 1) * p.P j)
  rw [p.normalizedGram_block V (hD tags ht), p.normalizedGram_block U (hD u hu)]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ite_false]
    rw [hW, hK, mul_smul_comm, smul_mul_assoc, smul_neg]

/-- The full normalized physical operator is the sum of its rephased
cross blocks and the unchanged identity. -/
theorem actualNormalizedB_rephase_sum (hd : 0 < d)
    (u : Tags m k) (hu : ∀ i, ‖u i‖ = 1)
    (phase : Fin m → ℂ) (hphase : ∀ i, ‖phase i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) :
    let p := actualTagBlocks S Ω
    let tags : Tags m k := fun a => phase a • u a
    let ht : ∀ a, ‖tags a‖ = 1 := fun a => by simp [tags, norm_smul, hphase, hu]
    actualNormalizedB tags ht S Ω A bound hA R - 1 =
      ∑ i : S, ∑ j : S, (star (phase i.val) * phase j.val) •
        (p.P i * (actualNormalizedB u hu S Ω A bound hA R - 1) * p.P j) := by
  intro p tags ht
  let B := actualNormalizedB tags ht S Ω A bound hA R - 1
  calc
    B = ∑ i : S, ∑ j : S, p.P i * B * p.P j := by
      simp only [← Finset.mul_sum, p.sum_eq_one, mul_one, ← Finset.sum_mul, one_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact actualNormalizedB_rephase_blocks hd u hu phase hphase S Ω A meas bound sep hA ma ab R
          hR i j

end C182FiniteTag
