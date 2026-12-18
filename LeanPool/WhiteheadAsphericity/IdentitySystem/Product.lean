/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Bracket
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Basis
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Endpoint
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Path

/-!
Product incidence. The bracket condition and the orientation of the initial
fiber are independent ingredients of the same Haar integral argument.
-/
@[expose] public section

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]


open MeasureTheory Module ContinuousAlternatingMap


/-- Assemble the tangent vectors without reindexing any of the matrix algebras. -/
def horizontal (p : Frames K R) : Tangents K R →ₗ[ℝ] (ℝ × Frames K R) where
  toFun h := (0, p * (dirs h).val)
  map_add' h g := by
    refine Prod.ext (zero_add 0).symm (funext fun j => ?_)
    exact congrArg Prod.snd ((horizontalInput (p j)).map_add (h j) (g j))
  map_smul' c h := by
    refine Prod.ext (show (0 : ℝ) = c • (0 : ℝ) from (smul_zero c).symm) (funext fun j => ?_)
    exact congrArg Prod.snd ((horizontalInput (p j)).map_smul c (h j))

omit [Fintype ι] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] in
/-- The target skew space embeds in the direct product of its skew spaces.
The model differential identifies the latter with the horizontal space. -/
lemma target_dimension [Finite ι] [∀ i, Finite (K i)] [∀ i, Finite (R i)] {n : ℕ}
    (b : Basis
  (Fin n) ℝ (Tangents K R)) :
    Module.finrank ℝ (skewAdjoint.submodule ℝ (Target K R)) ≤ n := by
  classical
  let := Fintype.ofFinite ι
  let : ∀ i, Fintype (K i) := fun i => Fintype.ofFinite (K i)
  let : ∀ i, Fintype (R i) := fun i => Fintype.ofFinite (R i)
  let f : skewAdjoint.submodule ℝ (Target K R) →ₗ[ℝ] Sk K R :=
    { toFun := fun x j => ⟨x.val j, congrFun x.property j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  have hh := (modelEquiv (K := K) (R := R) 1 1).finrank_eq
  rw [← hh, finrank_eq_card_basis b, Fintype.card_fin] at hd
  exact hd

variable {n : ℕ}

/-- A real basis whose effective brackets have zero coordinates in the bracket's two input
directions. -/
def GoodFrame (b : Basis (Fin n) ℝ (Tangents K R)) : Prop :=
  ∀ (T : ∀ i, unitary (Mat (R i))) (i j : Fin n),
    let v : Tangents K R := fun k => effectiveBracket (T k) (b i k) (b j k)
    b.repr v i = 0 ∧ b.repr v j = 0

/-- The coefficient of each of the two removed directions is zero. -/
lemma product_bracket (b : Basis (Fin n) ℝ (Tangents K R)) (hb : GoodFrame b)
    {F : ℝ × Inputs K → Target K R} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (p : unitary (Frames K R)) (i j : Fin n) :
    ∃ c : Fin n → ℝ, c i = 0 ∧ c j = 0 ∧
      fderiv ℝ (inc F) (t, p.val) (0, p.val *
        ((dirs (b i)).val * (dirs (b j)).val - (dirs (b j)).val * (dirs (b i)).val)) =
        ∑ l, c l • fderiv ℝ (inc F) (t, p.val) (0, p.val * (dirs (b l)).val) := by
  let v := bracketAt p (b i) (b j)
  have hc : b.repr v i = 0 ∧ b.repr v j = 0 :=
    hb (fun k => ⟨(frameAt p k).val.2.2, (unitary_alg_parts (frameAt p k)).2.2⟩) i j
  refine ⟨fun l => b.repr v l, hc.1, hc.2, ?_⟩
  rw [fderiv_dirs_bracket hF]
  let d := (fderiv ℝ (inc F) (t, p.val)).toLinearMap.comp (horizontal p.val)
  change d v = ∑ l, b.repr v l • d (b l)
  simpa only [_root_.map_sum, _root_.map_smul] using congrArg d (b.sum_repr v).symm

/-- Transfer the model's orientation to an ambient representative which
only agrees with the model on the unitary locus. -/
theorem hits_of_basis (b : Basis (Fin (n + 1)) ℝ (Tangents K R)) (hb : GoodFrame b) :
    HitsIdentity K R := by
  classical
  intro F hF hu h0
  have hI := contDiff_inc hF
  have he (p : unitary (Frames K R)) : inc F (0, p.val) = inc modelF (0, p.val) := by
    have hm : F (0, xs p.val) = modelF (0, xs p.val) := h0 (familyX p)
    funext j
    simp only [inc, hm]
  obtain ⟨p₀, hp₀⟩ := product_model_point (K := K) (R := R)
  obtain ⟨form, hpos⟩ := product_model_positive b
  let jac : ℝ → Frames K R → ℝ := fun t p =>
    form (fun i => fderiv ℝ (inc F) (t, p) (0, p * (dirs (b i)).val))
  have hpos' (p : unitary (Frames K R)) (hp : inc F (0, p.val) = 1) :
      0 < jac 0 p.val := by
    have hd := fderiv_horizontal_congr hI (initial_smooth (K := K) (R := R)) 0 0 he p
    dsimp only [jac]
    simp only [hd]
    exact hpos p ((he p).symm.trans hp)
  have hj : Continuous (jac 0) := by
    apply form.toContinuousMultilinearMap.cont.comp
    apply continuous_pi
    intro j
    exact ((hI.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply
        (continuous_const.prodMk (continuous_id.mul continuous_const))
  let : CompactSpace (unitary (Frames K R)) := KervaireCompactUnitary.compactSpace
  let : MeasurableSpace (unitary (Frames K R)) := borel _
  let : BorelSpace (unitary (Frames K R)) := ⟨rfl⟩
  let μ : Measure (unitary (Frames K R)) := (Measure.haar (G := unitary (Frames K R))).inv
  refine KervaireCurrentExistence.mem_range_of_integral_invariant (μ := μ)
    (f₀ := fun p : unitary (Frames K R) => inc F (0, p.val))
    (f₁ := fun p : unitary (Frames K R) => inc F (1, p.val))
    (j₀ := fun p => jac 0 p.val) (j₁ := fun p => jac 1 p.val)
    (hI.continuous.comp (continuous_const.prodMk continuous_subtype_val))
    (hI.continuous.comp (continuous_const.prodMk continuous_subtype_val))
    (hj.comp continuous_subtype_val) 1 ⟨p₀, (he p₀).trans hp₀⟩ hpos' ?_
  intro φ hφ _
  have hi := KervaireHorizontalCurrent.integral_pullback_constant (μ := μ)
    (fun i => dirs (b i)) hI (inc_unitary hu) (target_dimension b)
    (fun t p i j _ => product_bracket b hb hF t p i j)
    (fun y => φ y • form) (hφ.smul contDiff_const) 0 1
  simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, jac] using hi

theorem hits_identity [Nonempty ι] [∀ i, Nonempty (K i)] : HitsIdentity K R := by
  obtain ⟨n, b, hb⟩ := exists_frame_basis (K := K) (R := R)
  exact hits_of_basis b hb

end IdentitySystem.Fixed
