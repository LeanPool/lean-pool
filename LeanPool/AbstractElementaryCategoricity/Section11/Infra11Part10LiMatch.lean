/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:654-669
- step: extend a prescribed match of fewer than µ coordinates to a bijection of sets of size µ.
- excerpt: aec.tex 4500 "Both full root complements have size µ, and the prescribed match uses
  fewer than µ coordinates. Extend that match to a bijection of root complements. ... At nonroot
  labels extend the prescribed matches of marked coordinates to bijections of the full pieces,
  whose sizes are µ."
- note: pre-decomposition of `infra_11_10_tb_leaf_iso` (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

/-- A match `a i ↦ b i` of fewer than `µ` points extends to a bijection `A ≃ B` of sets of size
`µ` (aec.tex 4500). -/
theorem infra_11_10_li_match {α β : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (A : Set α)
    (B : Set β) (hA : #A = μ) (hB : #B = μ) {ι : Type u} (hι : #ι < μ) (a : ι → α) (b : ι → β)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hai : Function.Injective a)
    (hbi : Function.Injective b) :
    ∃ e : A ≃ B, ∀ i, (e ⟨a i, ha i⟩ : β) = b i := by
  classical
  -- the matched points of `A` and of `B`, each in bijection with `ι`
  let pA : A → Prop := fun x => ∃ i, a i = x.val
  let pB : B → Prop := fun y => ∃ i, b i = y.val
  let eA : ι ≃ {x : A // pA x} := Equiv.ofBijective (fun i => ⟨⟨a i, ha i⟩, i, rfl⟩)
    ⟨fun i j h => hai (congrArg (fun x : {x : A // pA x} => x.val.val) h),
      fun ⟨x, i, hi⟩ => ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩
  let eB : ι ≃ {y : B // pB y} := Equiv.ofBijective (fun i => ⟨⟨b i, hb i⟩, i, rfl⟩)
    ⟨fun i j h => hbi (congrArg (fun y : {y : B // pB y} => y.val.val) h),
      fun ⟨y, i, hi⟩ => ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩
  -- "Both full ... have size µ, and the prescribed match uses fewer than µ coordinates": the
  -- unmatched remainders both have size µ.
  have hAinf : Infinite A := Cardinal.infinite_iff.mpr (hA ▸ hμ)
  have hBinf : Infinite B := Cardinal.infinite_iff.mpr (hB ▸ hμ)
  have hcA : #{x : A // ¬ pA x} = μ := by
    have h := Cardinal.mk_compl_of_infinite {x : A | pA x}
      (by rw [hA]; exact (Cardinal.mk_congr eA.symm).trans_lt hι)
    exact h.trans hA
  have hcB : #{y : B // ¬ pB y} = μ := by
    have h := Cardinal.mk_compl_of_infinite {y : B | pB y}
      (by rw [hB]; exact (Cardinal.mk_congr eB.symm).trans_lt hι)
    exact h.trans hB
  obtain ⟨eC⟩ : Nonempty ({x : A // ¬ pA x} ≃ {y : B // ¬ pB y}) :=
    Cardinal.eq.mp (hcA.trans hcB.symm)
  refine ⟨(Equiv.sumCompl pA).symm.trans
    ((Equiv.sumCongr (eA.symm.trans eB) eC).trans (Equiv.sumCompl pB)), fun i => ?_⟩
  have hp : pA ⟨a i, ha i⟩ := ⟨i, rfl⟩
  simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hp, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl]
  have : eA.symm ⟨⟨a i, ha i⟩, hp⟩ = i := eA.symm_apply_eq.mpr rfl
  rw [this]
  rfl

end
end AEC
