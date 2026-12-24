/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.JointWord

/-! # Auxiliary fields projecting to zero at every scale -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ, E × F) (E × F)}
  {Φ : F × ℝ → E × F → F} {x : F} {n : ℕ}
local notation "J" => 𝓘(ℝ,E × F)
local notation "P" => F × ℝ
local notation "D" => E × F

variable {β : Type*} (w : β → Word ι)
  (c : ∀ i, ContDiff ℝ ∞ (fun z : (F × ℝ) × (E × F) => ((Y z.1 i).val z.2 : E × F)))
  (e : ContDiff ℝ ∞ Φ.uncurry)

/-- The difference between the rescaled lifted bracket word and the word in the target system. -/
def nullValue (V : ι → VectorForm.Field 𝓘(ℝ, F) F)
    (Y : F × ℝ → ι → VectorForm.Field J (D)) (Φ : (P) → (D) → F)
    (n : ℕ) (p : P) (j : β) (z : D) : D :=
  p.2^(n-(w j).length) • coordinateWord (Y p) (w j) z -
    (0,coordinateWord V (w j) (Φ p z))

include c e in
theorem null_smooth (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (n : ℕ) (j : β) :
    ContDiff ℝ ∞ (fun z : (P) × (D) => nullValue w V Y Φ n z.1 j z.2) := by
  have g : ContDiff ℝ ∞ (coordinateWord V (w j)) :=
    contMDiff_vectorSpace_iff_contDiff.mp ((w j).eval V).property
  exact (((contDiff_snd.comp contDiff_fst).pow _).smul (eval_joint c (w j))).sub
    ((contDiff_const (c:=(0:E))).prodMk (g.comp e))

/-- The lifted family enlarged by the field differences that vanish after projection. -/
def augment (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (n : ℕ) (p : P) :
    ι ⊕ β → VectorForm.Field J (D) :=
  Sum.elim (Y p) (fun j => ⟨nullValue w V Y Φ n p j,contMDiff_vectorSpace_iff_contDiff.mpr
    (freeze (f:=fun a => nullValue w V Y Φ n a j) p (null_smooth w c e V n j))⟩)

theorem augment_smooth (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (n : ℕ) (i : ι ⊕ β) :
    ContDiff ℝ ∞ (fun z : (P) × (D) => ((augment w c e V n z.1 i).val z.2 : D)) := by
  rcases i with i|j
  · exact c i
  exact null_smooth w c e V n j

theorem augment_map (l : ∀ j, (w j).length ≤ n) (p : P)
    (h : ScaledMap (Y p) V (Φ p) p.2)
    (d : ∀ z v, fderiv ℝ (Φ p) z (0, v) = p.2 ^ n • v) :
    Zoom (augment w c e V n p) (pad V) (Φ p) p.2 univ := by
  refine ⟨h.smooth,isOpen_univ,?_⟩
  rintro (i|j) z _
  · exact h.push i z
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (Φ p) z (nullValue w V Y Φ n p j z) = p.2 • (0:F)
  rw [nullValue,map_sub,map_smul,d,scale_word h,smul_smul,← pow_add,
    Nat.sub_add_cancel (l j),sub_self,smul_zero]
end
end LiYau.Varying
