/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.RingProperties.P67.Def

/-! # Database of Ring Theory logic entry 000032 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000032`: a von Neumann regular ring is Bézout.

Every finitely generated left ideal of a von Neumann regular ring is principal: it suffices
to handle a two-generator ideal `R ∙ a + R ∙ b`. Replace `a` by an idempotent `e` with
`R ∙ a = R ∙ e`, then replace `b` by `c := b - b * e` (so `c * e = 0`) and `c` in turn by an
idempotent `h` with `h * e = 0`. Then `g := e + h` generates the whole thing.

DART states the conclusion two-sidedly ("Bezout on the left and right"). Since `P14` is a
`SymmetricRingProperty` and this statement is generic in `R`, the right-handed conclusion
`P67.right R` is `T32` instantiated at `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T32 : P14 R → P67.left R ∧ P67.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P14, P67, RingProperty.left]
  intro hreg
  constructor
  apply Submodule.fg_induction
  · exact fun x => ⟨⟨x, rfl⟩⟩
  · rintro _ _ _ _ ⟨⟨a, rfl⟩⟩ ⟨⟨b, rfl⟩⟩
    -- Idempotent `e` generating `R ∙ a`.
    obtain ⟨e, he', hae, hea, -⟩ := exists_isIdempotentElem_span_singleton_eq hreg a
    have he : e * e = e := he'
    -- `c := b - b * e` satisfies `c * e = 0`; replace it by an idempotent `h`.
    obtain ⟨h, hh', hch, hca, -⟩ := exists_isIdempotentElem_span_singleton_eq hreg (b - b * e)
    have hh : h * h = h := hh'
    set c : R := b - b * e with hc
    have hce : c * e = 0 := by
      rw [hc]; calc (b - b * e) * e = b * e - b * (e * e) := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring
    -- `h` lies in `R ∙ c`, hence `h * e = 0`.
    obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1 hca
    have hwe : h * e = 0 := by
      rw [← hw]; change w * c * e = 0
      rw [mul_assoc, hce, mul_zero]
    refine ⟨⟨e + h, le_antisymm ?_ ?_⟩⟩
    · -- `R ∙ a ⊔ R ∙ b ≤ R ∙ (e + h)`
      refine sup_le ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem]
        refine Submodule.mem_span_singleton.2 ⟨a * (e - e * h), ?_⟩
        change a * (e - e * h) * (e + h) = a
        calc a * (e - e * h) * (e + h)
            = a * (e * e + e * h - e * (h * e) - e * (h * h)) := by noncomm_ring
          _ = a * e := by rw [he, hh, hwe]; noncomm_ring
          _ = a := hae
      · rw [Submodule.span_singleton_le_iff_mem]
        refine Submodule.mem_span_singleton.2 ⟨c * h + b * (e - e * h), ?_⟩
        change (c * h + b * (e - e * h)) * (e + h) = b
        have h1 : c * h * (e + h) = c := by
          calc c * h * (e + h) = c * (h * e) + c * (h * h) := by noncomm_ring
            _ = c := by rw [hwe, hh, mul_zero, zero_add]; exact hch
        have h2 : b * (e - e * h) * (e + h) = b * e := by
          calc b * (e - e * h) * (e + h)
              = b * (e * e + e * h - e * (h * e) - e * (h * h)) := by noncomm_ring
            _ = b * e := by rw [he, hh, hwe]; noncomm_ring
        calc (c * h + b * (e - e * h)) * (e + h)
            = c * h * (e + h) + b * (e - e * h) * (e + h) := by noncomm_ring
          _ = c + b * e := by rw [h1, h2]
          _ = b := by rw [hc]; noncomm_ring
    · -- `R ∙ (e + h) ≤ R ∙ a ⊔ R ∙ b`
      rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.add_mem _ (Submodule.mem_sup_left hea) ?_
      -- `h = w * c = w * b - w * b * e`, and `e ∈ R ∙ a`, so `h ∈ R ∙ a ⊔ R ∙ b`.
      have : h = w * b + (-(w * b)) * e := by
        rw [← hw]; change w * c = w * b + (-(w * b)) * e
        rw [hc]; noncomm_ring
      rw [this]
      refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
      · exact Submodule.mem_span_singleton.2 ⟨w, by simp⟩
      · exact Submodule.smul_mem _ _ hea

end DartLean
