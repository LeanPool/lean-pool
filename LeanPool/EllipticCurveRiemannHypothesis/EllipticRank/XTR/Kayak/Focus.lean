/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Kayak.Mix

/-! # Focused gates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

variable {U : NSA.Obj.{0}}

open scoped Classical in
/-- Supported operation on S columns not controlled by the exterior. -/
def Focus (g : HPerm (Packet U)) (S : HFinset U) :=
  Preserves g S ∧ ∀ x i, i ∉ S → g x i = x i

open scoped Classical in
theorem Focus.pure {g : HPerm (Packet U)} {S} (m : Focus g S) : Pure g S :=
  ⟨m.1,.inr m.2⟩

open scoped Classical in
theorem Focus.mono {g : HPerm (Packet U)} {S T} (m : Focus g S) (n : S ⊆ T) : Focus g T := by
  obtain ⟨p,h⟩ := m
  refine ⟨fun x y => ⟨fun a i it => ?_,fun a i it => ?_⟩,
    fun _ _ e => h _ _ (fun u => e (n u))⟩
  · by_cases e : i ∈ S
    · exact (p x y).mp (fun _ j => a _ (n j)) i e
    · rw [← h x i e, ← h y i e]; exact a i it
  · by_cases e : i ∈ S
    · exact (p x y).mpr (fun _ j => a _ (n j)) i e
    · rw [h x i e,h y i e]; exact a i it

open scoped Classical in
/-- Permutative support. -/
def Local (p : HPerm U) (S : HFinset U) := ∀ i, i ∉ S → p i = i

open scoped Classical in
theorem Local.sewFocus {p : HPerm U} {S} (m : Local p S) : Focus (sew p) S := by
  unfold Local at m; unfold Focus Preserves
  standardize with m
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
  have e i (k : i ∉ S) : p.symm i = i := p.symm_apply_eq.mpr (m i k).symm
  refine ⟨fun x y => ⟨fun h i k => ?_, fun h i k => ?_⟩,
    fun x i k => by rw [e i k]⟩
  · have a : p i ∈ S := by by_contra n; exact n (by rw [p.injective (m _ n)]; exact k)
    simpa using h _ a
  · apply h; by_contra n; exact n (by rw [p.symm.injective (e _ n)]; exact k)

open scoped Classical in
theorem Focus.compatible {g} (m : Focus g deck) : compatible (align g) := by
  generalize d : deck = s at m
  unfold Kayak.compatible
  rw [d]; unfold Focus Preserves at m
  standardize with m
  intro x z
  ext r i
  · simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, CompTriple.comp_eq,
        Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, id_eq]
    split
    · next a => exact (m.1 _ _).mpr (by simp +contextual) _ a
    · next a => rw [m.2 _ _ a]; simp [a]
  · rfl

end OAI.NumberTheory.RankCircuits.XTR.Kayak
