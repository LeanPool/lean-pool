/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Basic

/-!
For a coupled family of smooth unitary-valued maps, construct a single homotopy
from the product model to the required block maps, all with the same input X.
-/
@[expose] public section

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]


/-- Extract the unitary input tuple from a unitary incidence frame. -/
def familyX (p : unitary (Frames K R)) : unitary (Inputs K) :=
  ⟨xs p.val, funext (fun i => (unitary_alg_parts (frameAt p i)).1.1),
    funext (fun i => (unitary_alg_parts (frameAt p i)).1.2)⟩

omit [Fintype ι] in
lemma eval_unitary (X : unitary (Inputs K)) (i : ι) : X.val i ∈ unitary (Mat (K i)) :=
  ⟨congrFun X.property.1 i, congrFun X.property.2 i⟩

omit [Fintype ι] in
lemma inc_unitary {F : ℝ × Inputs K → Target K R}
    (hu : ∀ t (X : unitary (Inputs K)), F (t, X.val) ∈ unitary (Target K R))
    (t : ℝ) (p : unitary (Frames K R)) : inc F (t, p.val) ∈ unitary (Target K R) := by
  have hh (i : ι) : inc F (t, p.val) i ∈ unitary (Mat (K i ⊕ R i)) := by
    have h := hu t (familyX p)
    exact incidence_unitary (f := fun _ => F (t, xs p.val) i)
      (fun _ _ => ⟨congrFun h.1 i, congrFun h.2 i⟩) t (frameAt p i)
  exact ⟨funext (fun i => (hh i).1), funext (fun i => (hh i).2)⟩

/-- Only this local lemma needs to know the actual shape of the paired blocks.
The argument of U is the full tuple, even though we are proving one row. -/
lemma row_path (j : ι) {D : Type} [Fintype D] [DecidableEq D]
    (U : UMap (Inputs K) (Mat D)) (Y : unitary (Mat (K j ⊕ (D ⊕ D)))) :
    ∃ H : ℝ × Inputs K → Mat (K j ⊕ (D ⊕ D)), ContDiff ℝ ∞ H ∧
      (∀ t (X : unitary (Inputs K)), H (t, X.val) ∈ unitary _) ∧
      (∀ X : unitary (Inputs K), H (0, X.val) = diag (X.val j) (-1)) ∧
      (∀ X : unitary (Inputs K), H (1, X.val) =
        diag (X.val j) (diag (U X.val) (star (U X.val))) * Y.val) := by
  obtain ⟨a, ha, ha0, ha1, hau⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path
    (swapBlocks (L := D))
  obtain ⟨b, hb, hb0, hb1, hbu⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path
    (-1 : unitary (Mat (D ⊕ D)))
  obtain ⟨c, hc, hc0, hc1, hcu⟩ := KervaireUnitaryExponential.matrix_exists_smooth_path Y
  refine ⟨fun q => diag (q.2 j)
    (diag (U q.2) 1 * a (1-q.1) * diag 1 (star (U q.2)) * star (a (1-q.1)) *
      b (1-q.1)) * c q.1, ?_, ?_, ?_, ?_⟩
  · have hx : ContDiff ℝ ∞ (fun q : ℝ × Inputs K => q.2 j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => Mat (K i)) j).contDiff.comp contDiff_snd
    have ht : ContDiff ℝ ∞ (fun q : ℝ × Inputs K => 1 - q.1) :=
      contDiff_const.sub contDiff_fst
    have hU : ContDiff ℝ ∞ (fun q : ℝ × Inputs K => U q.2) := U.smooth.comp contDiff_snd
    refine (contDiff_diag hx ?_).mul (hc.comp contDiff_fst)
    exact ((((contDiff_diag hU contDiff_const).mul (ha.comp ht)).mul
      (contDiff_diag contDiff_const ((starL ℝ).contDiff.comp hU))).mul
        ((starL ℝ).contDiff.comp (ha.comp ht))).mul (hb.comp ht)
  · intro t X
    refine (unitary _).mul_mem (diag_unitary (eval_unitary X j) ?_) (hcu t)
    refine (unitary _).mul_mem ?_ (hbu _)
    refine (unitary _).mul_mem ?_ (Unitary.star_mem_iff.mpr (hau _))
    exact (unitary _).mul_mem
      ((unitary _).mul_mem (diag_unitary (U.unitary X) (by simp)) (hau _))
      (diag_unitary (by simp) (Unitary.star_mem_iff.mpr (U.unitary X)))
  · intro X
    dsimp only
    rw [sub_zero, ha1, pair_cancel ⟨U X.val, U.unitary X⟩, hb1, hc0, one_mul, mul_one]
    rfl
  · intro X
    dsimp only
    rw [sub_self, ha0, hb0, hc1, star_one, mul_one, mul_one, mul_one,
      diag_mul, mul_one, one_mul]

/-- The coordinate index for two copies of the auxiliary block of one row. -/
abbrev PairSize (L : ι → Type) (i : ι) := L i ⊕ L i

/-- A single time parameter and a common input for all rows. -/
theorem coupled_path (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ i, unitary (Mat (K i ⊕ PairSize L i))) :
    ∃ F : ℝ × Inputs K → Target K (PairSize L), ContDiff ℝ ∞ F ∧
      (∀ t (X : unitary (Inputs K)), F (t, X.val) ∈ unitary _) ∧
      (∀ X : unitary (Inputs K), F (0, X.val) = modelF (0, X.val)) ∧
      (∀ (X : unitary (Inputs K)) (j : ι), F (1, X.val) j =
        diag (X.val j) (diag (U j X.val) (star (U j X.val))) * (Y j).val) := by
  choose H hs hu h0 h1 using (fun j => row_path j (U j) (Y j))
  refine ⟨fun q i => H i q, contDiff_pi.mpr hs, ?_, ?_, ?_⟩
  · intro t X
    exact ⟨funext (fun i => (hu i t X).1), funext (fun i => (hu i t X).2)⟩
  · intro X
    exact funext (fun i => h0 i X)
  · intro X j
    exact h1 j X

/-- The incidence principle needed for the fixed-space problem.
It makes no independence assumption on the components of F. -/
def HitsIdentity (K R : ι → Type)
    [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] : Prop :=
  ∀ F : ℝ × Inputs K → Target K R, ContDiff ℝ ∞ F →
    (∀ t (X : unitary (Inputs K)), F (t, X.val) ∈ unitary _) →
    (∀ X : unitary (Inputs K), F (0, X.val) = modelF (0, X.val)) →
    ∃ p : unitary (Frames K R), inc F (1, p.val) = 1

/-- Recover all row bounds from the *same* preimage of the product identity. -/
theorem fixed_of_incidence (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ i, unitary (Mat (K i ⊕ PairSize L i))) (hhit : HitsIdentity K (PairSize L)) :
    ∃ X : unitary (Inputs K), ∀ j, Fintype.card (K j) ≤ Module.finrank ℂ
      (LinearMap.ker ((diag (X.val j) (diag (U j X.val) (star (U j X.val))) *
        (Y j).val).mulVecLin - LinearMap.id)) := by
  obtain ⟨F, hs, hu, h0, h1⟩ := coupled_path U Y
  obtain ⟨p, hp⟩ := hhit F hs hu h0
  refine ⟨familyX p, ?_⟩
  intro j
  rw [← h1 (familyX p) j]
  exact rank_of_incidence (f := fun _ => F (1, xs p.val) j) 1 (frameAt p j) (congrFun hp j)

end IdentitySystem.Fixed
