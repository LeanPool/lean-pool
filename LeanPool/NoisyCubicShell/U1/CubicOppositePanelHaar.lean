/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelDual
public import LeanPool.NoisyCubicShell.U1.CubicGroundHaarLaw

/-! # Cubic Opposite Panel Haar -/

@[expose] public section

namespace U1.Chi
open Submodule
noncomputable section
attribute [local instance] Classical.propDecidable

instance lowerPanelSpan_finite (R : ℕ) : Module.Finite F₂ (lowerPanelSpan R) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

instance upperPanelSpan_finite (R : ℕ) : Module.Finite F₂ (upperPanelSpan R) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

instance lowerPanelDual_finite (R : ℕ) : Finite (LowerPanelDual R) :=
  Module.finite_of_finite F₂

instance upperPanelDual_finite (R : ℕ) : Finite (UpperPanelDual R) :=
  Module.finite_of_finite F₂

instance oppositePanelDual_finite (R : ℕ) : Finite (OppositePanelDual R) :=
  Module.finite_of_finite F₂

/-- The uniform joint clean law is supported exactly on the matching-key pairs. -/
theorem oppositePanelHaar_pair (R : ℕ) (f : LowerPanelDual R) (g : UpperPanelDual R) :
    projectedUniform (oppositePanelDualRestrict R) (f, g) =
      if f (lowerPanelKey R) = g (upperPanelKey R) then
        1 / (Nat.card (OppositePanelDual R) : ℝ)
      else 0 :=
  by
  rw [projectedUniform_linear, mem_range_oppositePanelDualRestrict]
  rw [Nat.card_congr
      (LinearEquiv.ofInjective _ (oppositePanelDualRestrict_injective R)).symm.toEquiv]
  by_cases h : f (lowerPanelKey R) = g (upperPanelKey R) <;> simp [h]

private theorem keyUniform {V : Type*} [AddCommGroup V] [Module F₂ V]
    [Finite (Module.Dual F₂ V)] (v : V) (hv : v ≠ 0) (b : F₂) :
    projectedUniform (fun f : Module.Dual F₂ V => f v) b = 1 / 2 :=
  by
  let e := Module.Dual.eval F₂ V v
  have he : e ≠ 0 := fun h => hv ((Module.eval_apply_eq_zero_iff F₂ v).mp h)
  change projectedUniform e b = _
  rw [projectedUniform_linear, Module.Dual.range_eq_top_of_ne_zero he,
    ite_eq_left Submodule.mem_top, Nat.card_congr Submodule.topEquiv.toEquiv]
  norm_num [Nat.card_eq_fintype_card, ZMod.card]

theorem lowerPanelHaar_key (R : ℕ) (b : F₂) :
    projectedUniform (fun f : LowerPanelDual R => f (lowerPanelKey R)) b = 1 / 2 :=
  keyUniform _ (fun h => pow_ne_zero _ oppositePanelRatio_ne_zero (congrArg Subtype.val h)) b

theorem upperPanelHaar_key (R : ℕ) (b : F₂) :
    projectedUniform (fun g : UpperPanelDual R => g (upperPanelKey R)) b = 1 / 2 :=
  keyUniform _ (fun h => pow_ne_zero _ oppositePanelRatio_ne_zero (congrArg Subtype.val h)) b

/-- In the actual joint clean law either key bit has probability one half. -/
theorem oppositePanelHaar_key (R : ℕ) (b : F₂) :
    projectedUniform (fun l : OppositePanelDual R => l (oppositePanelKey R)) b = 1 / 2 :=
  keyUniform _ (fun h => pow_ne_zero _ oppositePanelRatio_ne_zero (congrArg Subtype.val h)) b

/-- At each fixed key, a joint character is precisely a pair from the two key fibers. -/
def oppositePanelDualKeyFiberEquiv (R : ℕ) (b : F₂) :
    { l : OppositePanelDual R // l (oppositePanelKey R) = b } ≃
      { f : LowerPanelDual R // f (lowerPanelKey R) = b } ×
        { g : UpperPanelDual R // g (upperPanelKey R) = b } :=
  by
  let restrict :
    { l : OppositePanelDual R // l (oppositePanelKey R) = b } →
      { f : LowerPanelDual R // f (lowerPanelKey R) = b } ×
        { g : UpperPanelDual R // g (upperPanelKey R) = b } :=
    fun l =>
    let hleft := (oppositePanelDualRestrict_leftKey R l.val).trans l.property
    (⟨(oppositePanelDualRestrict R l.val).1, hleft⟩,
      ⟨(oppositePanelDualRestrict R l.val).2,
        (oppositePanelDualRestrict_keys_eq R l.val).symm.trans hleft⟩)
  refine Equiv.ofBijective restrict ⟨?_, ?_⟩
  · intro l l' h
    apply Subtype.ext
    apply oppositePanelDualRestrict_injective R
    exact Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)
  · intro p
    have hcompat := p.1.property.trans p.2.property.symm
    obtain ⟨l, hl⟩ := (oppositePanelDualEquiv R).surjective ⟨(p.1.val, p.2.val), hcompat⟩
    have hp : oppositePanelDualRestrict R l = (p.1.val, p.2.val) := congrArg Subtype.val hl
    have hkey : l (oppositePanelKey R) = b :=
      by
      rw [← oppositePanelDualRestrict_leftKey R]
      exact (congrArg (fun a => a.1 (lowerPanelKey R)) hp).trans p.1.property
    exact
      ⟨⟨l, hkey⟩,
        Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))⟩

private theorem projectedUniform_injective {A B : Type*} (f : A → B)
    (hf : Function.Injective f) (y : B) :
    projectedUniform f y = if y ∈ Set.range f then 1 / (Nat.card A : ℝ) else 0 :=
  by
  unfold projectedUniform
  by_cases h : y ∈ Set.range f
  · rw [ite_eq_left h]
    obtain ⟨a, ha⟩ := h
    have hcard : Nat.card { a : A // f a = y } = 1 :=
      by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨⟨a, ha⟩, fun u => Subtype.ext ?_⟩
      exact hf (u.property.trans ha.symm)
    rw [hcard, Nat.cast_one]
  · let : IsEmpty { a : A // f a = y } := ⟨fun u => h ⟨u.val, u.property⟩⟩
    simp [h]

private theorem keyFiber_card {A : Type*} [Finite A] [Nonempty A] (f : A → F₂) (b : F₂)
    (h : projectedUniform f b = 1 / 2) :
    (Nat.card { a : A // f a = b } : ℝ) = (Nat.card A : ℝ) / 2 :=
  by
  have hcard : (Nat.card A : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := A)).ne'
  unfold projectedUniform at h
  rw [div_eq_iff hcard] at h
  linarith

private theorem projectedUniform_subtype {A : Type*} (p : A → Prop) (x : A) :
    projectedUniform (Subtype.val : Subtype p → A) x =
      if p x then 1 / (Nat.card (Subtype p) : ℝ) else 0 :=
  by
  rw [projectedUniform_injective _ Subtype.val_injective]
  have hrange : x ∈ Set.range (Subtype.val : Subtype p → A) ↔ p x :=
    ⟨fun ⟨y, h⟩ => h ▸ y.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  rw [hrange]

/-- The actual lower conditional mass at a matching character is twice its unconditional mass.
-/
theorem lowerPanelHaar_conditioned (R : ℕ) (b : F₂) (f : LowerPanelDual R) :
    projectedUniform (Subtype.val : { l : LowerPanelDual R // l (lowerPanelKey R) = b } → _)
        f =
      if f (lowerPanelKey R) = b then 2 / (Nat.card (LowerPanelDual R) : ℝ) else 0 :=
  by
  rw [projectedUniform_subtype, keyFiber_card _ _ (lowerPanelHaar_key R b)]
  simp [div_div_eq_mul_div]

/-- The actual upper conditional mass at a matching character is twice its unconditional mass.
-/
theorem upperPanelHaar_conditioned (R : ℕ) (b : F₂) (g : UpperPanelDual R) :
    projectedUniform (Subtype.val : { l : UpperPanelDual R // l (upperPanelKey R) = b } → _)
        g =
      if g (upperPanelKey R) = b then 2 / (Nat.card (UpperPanelDual R) : ℝ) else 0 :=
  by
  rw [projectedUniform_subtype, keyFiber_card _ _ (upperPanelHaar_key R b)]
  simp [div_div_eq_mul_div]

/-- Uniform clean lower and upper characters factor conditionally on the actual common key. -/
theorem oppositePanelHaar_conditioned (R : ℕ) (b : F₂) (f : LowerPanelDual R)
    (g : UpperPanelDual R) :
    projectedUniform
        (fun l : { l : OppositePanelDual R // l (oppositePanelKey R) = b } =>
          oppositePanelDualRestrict R l.val)
        (f, g) =
      projectedUniform (Subtype.val : { l : LowerPanelDual R // l (lowerPanelKey R) = b } → _)
          f *
        projectedUniform
          (Subtype.val : { l : UpperPanelDual R // l (upperPanelKey R) = b } → _) g :=
  by
  let restrict := fun l : { l : OppositePanelDual R // l (oppositePanelKey R) = b } =>
    oppositePanelDualRestrict R l.val
  change projectedUniform restrict (f, g) = _
  have hrestrict : Function.Injective restrict :=
    (oppositePanelDualRestrict_injective R).comp Subtype.val_injective
  rw [projectedUniform_injective restrict hrestrict, lowerPanelHaar_conditioned,
    upperPanelHaar_conditioned]
  have hmem :
    (f, g) ∈ Set.range restrict ↔ f (lowerPanelKey R) = b ∧ g (upperPanelKey R) = b :=
    by
    constructor
    · rintro ⟨l, hl⟩
      have hleft := (oppositePanelDualRestrict_leftKey R l.val).trans l.property
      have hright := (oppositePanelDualRestrict_keys_eq R l.val).symm.trans hleft
      exact
        ⟨(congrArg (fun p => p.1 (lowerPanelKey R)) hl.symm).trans hleft,
          (congrArg (fun p => p.2 (upperPanelKey R)) hl.symm).trans hright⟩
    · rintro ⟨hf, hg⟩
      obtain ⟨l, hl⟩ := (oppositePanelDualKeyFiberEquiv R b).surjective (⟨f, hf⟩, ⟨g, hg⟩)
      exact ⟨l, Prod.ext (congrArg (fun p => p.1.val) hl) (congrArg (fun p => p.2.val) hl)⟩
  rw [hmem, Nat.card_congr (oppositePanelDualKeyFiberEquiv R b), Nat.card_prod, Nat.cast_mul,
    keyFiber_card _ _ (lowerPanelHaar_key R b), keyFiber_card _ _ (upperPanelHaar_key R b)]
  by_cases hf : f (lowerPanelKey R) = b <;> by_cases hg : g (upperPanelKey R) = b
  all_goals simp [hf, hg, div_mul_div_comm, div_div_eq_mul_div]

end
end U1.Chi
