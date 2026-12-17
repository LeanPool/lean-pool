/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallGasLaw
public import LeanPool.NoisyCubicShell.U1.CubicNativeThermalProbabilities

/-! # Cubic Good Gibbs Law -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A torus spin whose syndrome components all lie strictly below the size cutoff. -/
abbrev TorusGoodSpin (N : ℕ) [NeZero N] (ell : ℕ) :=
  { q : TorusSpin N // ¬hasLargeTorusComponent N ell q }

/-- Restrict the syndrome map to spins and syndromes below the component size cutoff. -/
def torusGoodSpinSyndrome (N : ℕ) [NeZero N] (ell : ℕ) (q : TorusGoodSpin N ell) :
    TorusGoodSyndrome N ell :=
  ⟨(torusSyndrome N).rangeRestrict q.val, fun U hU =>
    lt_of_not_ge (fun h => q.property ⟨U, hU, h⟩)⟩

/-- Restore the physical spin using the actual sum of localized fills. -/
def torusRestoreSpin (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (G : TorusSmallGas N ell) (g : torusGroundSpace N) : TorusSpin N :=
  g.val + torusGasFill N ell hEll G.val

theorem torusRestoreSpin_syndrome (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (G : TorusSmallGas N ell) (g : torusGroundSpace N) :
    torusSyndrome N (torusRestoreSpin N ell hEll G g) =
      (torusSmallGasToGoodSyndrome N ell G).val.val :=
  by
  have hg : torusSyndrome N g.val = 0 :=
    by
    let q : TorusSpin N := g.val
    have hm : q ∈ torusGroundSpace N := g.property
    rw [torusGroundSpace_eq_ker] at hm
    exact LinearMap.mem_ker.mp hm
  rw [torusRestoreSpin, map_add, hg, zero_add, torusGasFill_syndrome]

/-- The good configurations split into their allowed contour gas and the
ground offset relative to the actual, localized filling. -/
def torusGoodSpinGasEquiv (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N) :
    TorusGoodSpin N ell ≃ TorusSmallGas N ell × torusGroundSpace N :=
  by
  let e := goodSyndromeSmallGasEquiv N ell hEll
  let good := torusGoodSpinSyndrome N ell
  have hfill (q : TorusGoodSpin N ell) :
    torusSyndrome N (torusGasFill N ell hEll (e (good q)).val) = torusSyndrome N q.val :=
    by
    rw [torusGasFill_syndrome]
    exact
      congrArg (fun s : TorusGoodSyndrome N ell => s.val.val) (e.symm_apply_apply (good q))
  let restore (x : TorusSmallGas N ell × torusGroundSpace N) : TorusGoodSpin N ell :=
    ⟨torusRestoreSpin N ell hEll x.1 x.2,
      by
      rintro ⟨U, hU, h⟩
      rw [torusRestoreSpin_syndrome] at hU
      exact (not_lt_of_ge h) ((torusSmallGasToGoodSyndrome N ell x.1).property U hU)⟩
  have hrestore (x : TorusSmallGas N ell × torusGroundSpace N) : e (good (restore x)) = x.1 :=
    by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    apply Subtype.ext
    exact torusRestoreSpin_syndrome N ell hEll x.1 x.2
  refine
    { toFun := fun q => (e (good q), ⟨q.val - torusGasFill N ell hEll (e (good q)).val, ?_⟩)
      invFun := restore
      left_inv := ?_
      right_inv := ?_ }
  · rw [torusGroundSpace_eq_ker, LinearMap.mem_ker, map_sub, hfill, sub_self]
  · intro q
    apply Subtype.ext
    exact sub_add_cancel _ _
  · intro x
    apply Prod.ext (hrestore x)
    apply Subtype.ext
    change
      torusRestoreSpin N ell hEll x.1 x.2 -
          torusGasFill N ell hEll (e (good (restore x))).val =
        x.2.val
    rw [hrestore, torusRestoreSpin, add_sub_cancel_right]

@[simp]
theorem torusGoodSpinGasEquiv_symm_val (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (x : TorusSmallGas N ell × torusGroundSpace N) :
    ((torusGoodSpinGasEquiv N ell hEll).symm x).val = torusRestoreSpin N ell hEll x.1 x.2 :=
  rfl

private theorem sum_div_real {A : Type*} [Fintype A] (f : A → ℝ) (d : ℝ) :
    (∑ a, f a) / d = ∑ a, f a / d := by simp only [div_eq_mul_inv, sum_mul]

theorem torusGibbsMass_positive (N : ℕ) [NeZero N] (J β : ℝ) (q : TorusSpin N) :
    0 < torusGibbsMass N J β q := by
  unfold torusGibbsMass
  exact div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)

theorem torusGibbsMass_total (N : ℕ) [NeZero N] (J β : ℝ) :
    ∑ q : TorusSpin N, torusGibbsMass N J β q = 1 :=
  by
  unfold torusGibbsMass
  rw [← sum_div_real, div_self]
  exact
    (sum_pos (fun _ _ => Real.exp_pos _)
        (univ_nonempty : (univ : Finset (TorusSpin N)).Nonempty)).ne'

theorem torusGoodGibbsMass_positive (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (J β : ℝ) : 0 < ∑ q : TorusGoodSpin N ell, torusGibbsMass N J β q.val :=
  by
  let x : TorusSmallGas N ell × torusGroundSpace N := ⟨⟨∅, pairAllowed_empty _⟩, 0⟩
  apply sum_pos (fun q _ => torusGibbsMass_positive N J β q.val)
  exact ⟨(torusGoodSpinGasEquiv N ell hEll).symm x, mem_univ _⟩

private theorem torusGoodGibbs_partition (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (u : ℝ) :
    (∑ q : TorusGoodSpin N ell, torusSpinWeight N u q.val) =
      (∑ s : TorusGoodSyndrome N ell, u ^ torusSyndromeMass N s.val.val) *
        (Fintype.card (torusGroundSpace N) : ℝ) :=
  by
  let w (G : TorusSmallGas N ell) :=
    u ^ torusSyndromeMass N (torusSmallGasToGoodSyndrome N ell G).val.val
  calc
    _ = ∑ x : TorusSmallGas N ell × torusGroundSpace N, w x.1 :=
      by
      symm
      apply Fintype.sum_equiv (torusGoodSpinGasEquiv N ell hEll).symm
      intro x
      rw [torusGoodSpinGasEquiv_symm_val, torusSpinWeight, torusRestoreSpin_syndrome]
    _ = (∑ G : TorusSmallGas N ell, w G) * (Fintype.card (torusGroundSpace N) : ℝ) :=
      by
      rw [Fintype.sum_prod_type, sum_mul]
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = _ := by
      congr 1
      exact Fintype.sum_equiv (goodSyndromeSmallGasEquiv N ell hEll).symm _ _ (fun _ => rfl)

/-- The conditioned physical Gibbs atom is exactly the hard-core gas atom
times uniform mass on the periodic ground space. -/
theorem torusGoodGibbs_atom (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N) (J β : ℝ)
    (G : TorusSmallGas N ell) (g : torusGroundSpace N) :
    torusGibbsMass N J β (torusRestoreSpin N ell hEll G g) /
        (∑ q : TorusGoodSpin N ell, torusGibbsMass N J β q.val) =
      torusNativeGasMass N ell (Real.exp (-2 * β * J)) G.val /
        (Fintype.card (torusGroundSpace N) : ℝ) :=
  by
  let u := Real.exp (-2 * β * J)
  let Z := ∑ q : TorusSpin N, torusSpinWeight N u q
  have hZ : Z ≠ 0 := by
    exact ne_of_gt (sum_pos (fun q _ => pow_pos (Real.exp_pos _) _) univ_nonempty)
  simp_rw [torusGibbsMass_eq_normalized_weight]
  change
    (torusSpinWeight N u (torusRestoreSpin N ell hEll G g) / Z) /
        (∑ q : TorusGoodSpin N ell, torusSpinWeight N u q.val / Z) =
      _
  rw [← sum_div_real, div_div_div_cancel_right₀ hZ, torusGoodGibbs_partition N ell hEll,
    torusSpinWeight, torusRestoreSpin_syndrome, div_mul_eq_div_div]
  congr 1
  exact goodSyndrome_nativeGas_law N ell hEll u G

/-- Any observable of the restored spin under good conditioning can be averaged
over the independently weighted contour gas and uniform periodic ground space. -/
theorem torusGoodGibbs_expect (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N) (J β : ℝ)
    (f : TorusSpin N → ℝ) :
    (∑ q : TorusGoodSpin N ell, torusGibbsMass N J β q.val * f q.val) /
        (∑ q : TorusGoodSpin N ell, torusGibbsMass N J β q.val) =
      ∑ g : torusGroundSpace N,
        (1 / (Fintype.card (torusGroundSpace N) : ℝ)) *
          (∑ G,
            torusNativeGasMass N ell (Real.exp (-2 * β * J)) G *
              f (g.val + torusGasFill N ell hEll G)) :=
  by
  classical
  rw [sum_div_real]
  let Z := ∑ q : TorusGoodSpin N ell, torusGibbsMass N J β q.val
  calc
    _ =
        ∑ x : TorusSmallGas N ell × torusGroundSpace N,
          (torusGibbsMass N J β (torusRestoreSpin N ell hEll x.1 x.2) / Z) *
            f (torusRestoreSpin N ell hEll x.1 x.2) :=
      by
      symm
      apply Fintype.sum_equiv (torusGoodSpinGasEquiv N ell hEll).symm
      intro x
      rw [torusGoodSpinGasEquiv_symm_val]
      apply Eq.symm
      exact mul_div_right_comm _ _ _
    _ = _ := by
      dsimp only [Z]
      simp_rw [torusGoodGibbs_atom N ell hEll J β]
      rw [Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro g _
      rw [mul_sum]
      have hsplit :=
        Fintype.sum_subtype_add_sum_subtype
          (pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val))
          (fun G =>
            (1 / (Fintype.card (torusGroundSpace N) : ℝ)) *
              (torusNativeGasMass N ell (Real.exp (-2 * β * J)) G *
                f (g.val + torusGasFill N ell hEll G)))
      rw [← hsplit]
      have hz :
        (∑ G :
            { G : Finset (TorusSmallSpec N ell) //
              ¬pairAllowed
                  (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val) G },
            (1 / (Fintype.card (torusGroundSpace N) : ℝ)) *
              (torusNativeGasMass N ell (Real.exp (-2 * β * J)) G.val *
                f (g.val + torusGasFill N ell hEll G.val))) =
          0 :=
        by
        apply sum_eq_zero
        intro G _
        simp [torusNativeGasMass, gasMass, gasWeight, G.property]
      rw [hz, add_zero]
      apply sum_congr rfl
      intro G _
      unfold torusRestoreSpin
      ring

end
end U1.Chi
