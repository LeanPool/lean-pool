/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanCanonicalMultipath
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.OrderedMelonEndpointSum

/-! # Pitman greene endpoint -/

@[expose] public section

open scoped BigOperators NNReal

namespace PathLaws.DL

/-- DOV E:sWf-melon: the input disjoint-family supremum for zero-start paths
is the sum of the first `k` terminal values of the canonical Pitman output. -/
theorem pitman_greene_endpoint_sum (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ)
    (T : ℝ≥0) (f : Fin (n + 1) → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0) :
    disjointFamilyLastPassage
      (fun j => ⟨fun s => f j.rev (Real.toNNReal s),
        (f j.rev).continuous.comp continuous_real_toNNReal⟩)
      (fun _ : Fin k => ⟨(0, (T : ℝ)), T.coe_nonneg⟩)
      (endpoint_family_admissible n k hk ℓ (T : ℝ) T.coe_nonneg) =
      ∑ i : Fin k, pitmanCanonicalAction f ⟨i.val, by omega⟩ T := by
  classical
  let g : RowProfiles n := fun j =>
    ⟨fun s => pitmanCanonicalAction f j.rev (Real.toNNReal s),
      (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩
  -- The canonical action preserves each zero start.
  have hactzero : ∀ j, pitmanCanonicalAction f j 0 = 0 :=
    pitmanCanonicalAction_zero f hzero
  have hgzero : ∀ i, g i 0 = 0 := by
    intro i
    change pitmanCanonicalAction f i.rev (Real.toNNReal 0) = 0
    simpa using hactzero i.rev
  -- Reversal turns bottom-up neighbors into an ordered output pair.
  have hgorder : ∀ j : Fin n, ∀ s : ℝ, ∀ _hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ),
      g j.castSucc s ≤ g j.succ s := by
    intro j s _hs
    have hstep : (j.castSucc).rev.val = (j.succ).rev.val + 1 := by
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
      omega
    have hidx : (⟨(j.succ).rev.val + 1, by omega⟩ : Fin (n + 1)) =
        (j.castSucc).rev := by
      apply Fin.ext
      exact hstep.symm
    change pitmanCanonicalAction f (j.castSucc).rev (Real.toNNReal s) ≤
      pitmanCanonicalAction f (j.succ).rev (Real.toNNReal s)
    rw [← hidx]
    exact pitmanCanonicalAction_ordered f hzero (j.succ).rev
      (by simp only [Fin.val_rev, Fin.val_succ]; omega) (Real.toNNReal s)
  -- The accepted multipath invariance transfers the original input to `g`.
  have hinput := pitmanCanonicalAction_multipath ℓ f
    (fun _ : Fin k => ⟨(0, (T : ℝ)), T.coe_nonneg⟩)
    (endpoint_family_admissible n k hk ℓ (T : ℝ) T.coe_nonneg)
    (by intro i; simp)
  -- Apply the ordered endpoint formula to the transformed profiles.
  have hsum := ordered_melon_endpoint_sum n k hk ℓ (T : ℝ) T.coe_nonneg g
    hgzero hgorder
  rw [hinput]
  -- Reverse each plateau index; zero starts remove the initial term.
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro i _
  have hrev : (⟨n - i.val, by omega⟩ : Fin (n + 1)).rev =
      ⟨i.val, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  change pitmanCanonicalAction f ⟨i.val, by omega⟩ T =
    pitmanCanonicalAction f (⟨n - i.val, by omega⟩ : Fin (n + 1)).rev
      (Real.toNNReal (T : ℝ)) -
    pitmanCanonicalAction f (⟨n - i.val, by omega⟩ : Fin (n + 1)).rev
      (Real.toNNReal 0)
  simp only [hrev, Real.toNNReal_coe, Real.toNNReal_zero, hactzero, sub_zero]

/-- DOV SS:melons and E:sWf-melon: for arbitrary input starts, the input
family supremum equals the endpoint sum of the canonical action on rowwise
centered paths. These endpoint sums determine the normalized zero-start output.
Even for one row, the output must be centered: its value is the increment
from zero, rather than the uncentered terminal value. -/
theorem pitman_greene_endpoint_sum_centered (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ)
    (T : ℝ≥0) (f : Fin (n + 1) → NonnegativePath) :
    disjointFamilyLastPassage
      (fun j => ⟨fun s => f j.rev (Real.toNNReal s),
        (f j.rev).continuous.comp continuous_real_toNNReal⟩)
      (fun _ : Fin k => ⟨(0, (T : ℝ)), T.coe_nonneg⟩)
      (endpoint_family_admissible n k hk ℓ (T : ℝ) T.coe_nonneg) =
      ∑ i : Fin k, pitmanCanonicalAction
        (fun j => ⟨fun t => f j t - f j 0, (f j).continuous.sub continuous_const⟩)
        ⟨i.val, by omega⟩ T := by
  classical
  let g : Fin (n + 1) → NonnegativePath := fun j =>
    ⟨fun t => f j t - f j 0, (f j).continuous.sub continuous_const⟩
  let F : RowProfiles n := fun j =>
    ⟨fun s => f j.rev (Real.toNNReal s),
      (f j.rev).continuous.comp continuous_real_toNNReal⟩
  let G : RowProfiles n := fun j =>
    ⟨fun s => g j.rev (Real.toNNReal s),
      (g j.rev).continuous.comp continuous_real_toNNReal⟩
  -- Row constants cancel in every increment of each admissible path.
  have hlength (xy : TimeInterval) (t : jumpSimplex n xy) :
      pathLength F xy t = pathLength G xy t := by
    unfold pathLength
    apply Finset.sum_congr rfl
    intro i _
    dsimp [F, G, g]
    ring
  -- The same families have the same lengths, so their suprema agree.
  have hsup (xy : Fin k → TimeInterval) (h : DisjointFamilyAdmissible n ℓ xy) :
      disjointFamilyLastPassage F xy h = disjointFamilyLastPassage G xy h := by
    unfold disjointFamilyLastPassage
    congr 1
    apply congrArg Set.range
    funext t
    unfold disjointFamilyLength
    exact Finset.sum_congr rfl (fun i _ => hlength (xy i) (t.val i))
  -- The centered input starts at zero, so the checked endpoint formula applies.
  have hzero : ∀ i, g i 0 = 0 := by
    intro i
    exact sub_self _
  exact (hsup _ _).trans (pitman_greene_endpoint_sum n k hk ℓ T g hzero)

end PathLaws.DL
