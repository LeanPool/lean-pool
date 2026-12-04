/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import LeanPool.Dart.Proofs.RingProperties.P92.Def
public import LeanPool.Dart.Proofs.RingProperties.P110.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.Kasch
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

/-! # Database of Ring Theory logic entry 000460 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- `P110` (the CS condition, stated only for *nonzero* left ideals) gives `IsCSRing` outright:
the missing case `N = ⊥` is witnessed by `D = ⊥`, which is a direct summand (`IsCompl ⊥ ⊤`) and
in which `⊥` is vacuously essential. -/
theorem isCSRing_of_P110 {R : Type u} [Ring R] (h : P110.left R) : IsCSRing R := by
  intro N
  rcases eq_or_ne N ⊥ with rfl | hN
  · exact ⟨⊥, ⟨⊤, isCompl_bot_top⟩, le_rfl, fun K hK hK0 => absurd (le_bot_iff.mp hK) hK0⟩
  · exact h N hN

/-- **The one missing step of `T460`**: Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003),
Proposition 1.46, p. 25: *"`R` left Kasch ⟹ `R` is a right C2 ring"*.  Here it is used in the
form required by DART's mixed-side rule, i.e. mirrored onto `Rᵐᵒᵖ`.

Proof (N&Y): a summand `D` of `R_R` is `eR` for an idempotent `e`
(`exists_isIdempotentElem_span_eq_of_isCompl`), and an isomorphism `f : I ≃ D` carries `e` to an
`a` with `I = aR` and `r(a) = r(e)` (the annihilators match because `f` is injective and
`f (e * t) = a * t`).  From `r(e) ⊆ r(a)` we get `a * e = a`, and `exists_mul_eq_of_kasch` — the
Kasch step — produces `b` with `b * a = e`.  Then `a * b * a = a * e = a`, so `a * b` is an
idempotent generating the same right ideal as `a`, i.e. `I = (a * b) R` is a summand. -/
theorem T460_C2 (hkasch : P81.left R) :
    ∀ I D : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, (∃ D' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, IsCompl D D') →
      Nonempty (I ≃ₗ[Rᵐᵒᵖ] D) → ∃ I' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, IsCompl I I' := by
  rintro I D ⟨D', hD⟩ ⟨f⟩
  obtain ⟨ε, hε, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  obtain ⟨e, rfl⟩ : ∃ e : R, ε = MulOpposite.op e := ⟨ε.unop, rfl⟩
  have hεmem : MulOpposite.op e ∈ Ideal.span ({MulOpposite.op e} : Set Rᵐᵒᵖ) :=
    Ideal.subset_span rfl
  have he : IsIdempotentElem e :=
    MulOpposite.op_injective (show MulOpposite.op (e * e) = MulOpposite.op e from hε)
  -- `a` is the image of the generating idempotent under `f.symm`; it generates `I`.
  obtain ⟨a, ha⟩ : ∃ a : R,
      ((f.symm ⟨MulOpposite.op e, hεmem⟩ : I) : Rᵐᵒᵖ) = MulOpposite.op a :=
    ⟨_, (MulOpposite.op_unop _).symm⟩
  -- `f.symm` is injective and `Rᵐᵒᵖ`-linear, so `a` and `e` have the same right annihilator.
  have key0 : ∀ s : Rᵐᵒᵖ, s * MulOpposite.op a = 0 ↔ s * MulOpposite.op e = 0 := by
    intro s
    have h1 : s * MulOpposite.op a = ((s • f.symm ⟨MulOpposite.op e, hεmem⟩ : I) : Rᵐᵒᵖ) := by
      rw [Submodule.coe_smul, ha, smul_eq_mul]
    have h2 : s * MulOpposite.op e =
        ((s • (⟨MulOpposite.op e, hεmem⟩ : Ideal.span ({MulOpposite.op e} : Set Rᵐᵒᵖ)) :
          Ideal.span ({MulOpposite.op e} : Set Rᵐᵒᵖ)) : Rᵐᵒᵖ) := by
      rw [Submodule.coe_smul, smul_eq_mul]
    rw [h1, h2, Submodule.coe_eq_zero, Submodule.coe_eq_zero, ← map_smul,
      f.symm.map_eq_zero_iff]
  have key : ∀ t : R, a * t = 0 ↔ e * t = 0 := by
    intro t
    have h := key0 (MulOpposite.op t)
    rw [show MulOpposite.op t * MulOpposite.op a = MulOpposite.op (a * t) from rfl,
      show MulOpposite.op t * MulOpposite.op e = MulOpposite.op (e * t) from rfl,
      MulOpposite.op_eq_zero_iff, MulOpposite.op_eq_zero_iff] at h
    exact h
  have hae : a * e = a := by
    have h0 : a * (1 - e) = 0 := (key (1 - e)).mpr (by rw [mul_sub, mul_one, he.eq, sub_self])
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  obtain ⟨b, hb⟩ := exists_mul_eq_of_kasch hkasch he hae fun x hx => (key x).mp hx
  have hgg : a * b * a = a := by rw [mul_assoc, hb, hae]
  have hab : a * b * (a * b) = a * b := by rw [← mul_assoc, hgg]
  have hidem : IsIdempotentElem (MulOpposite.op (a * b)) :=
    show MulOpposite.op (a * b) * MulOpposite.op (a * b) = MulOpposite.op (a * b) from
      congrArg MulOpposite.op hab
  -- `I = a R = (a * b) R`, and the latter is a summand because `a * b` is idempotent.
  have hIa : I = Ideal.span {MulOpposite.op a} := by
    refine le_antisymm (fun y hy => ?_) ?_
    · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (f ⟨y, hy⟩).property
      have hw : f ⟨y, hy⟩ = s • ⟨MulOpposite.op e, hεmem⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_smul, smul_eq_mul, hs]
      have hy' : (⟨y, hy⟩ : I) = s • f.symm ⟨MulOpposite.op e, hεmem⟩ := by
        rw [← map_smul, ← hw, LinearEquiv.symm_apply_apply]
      have : y = s * MulOpposite.op a := by
        have := congrArg (fun z : I => (z : Rᵐᵒᵖ)) hy'
        simpa [Submodule.coe_smul, ha, smul_eq_mul] using this
      exact Ideal.mem_span_singleton'.mpr ⟨s, this.symm⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact ha ▸ (f.symm ⟨MulOpposite.op e, hεmem⟩).property
  have hIab : I = Ideal.span {MulOpposite.op (a * b)} := by
    rw [hIa]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op a, congrArg MulOpposite.op hgg⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op b, rfl⟩
  exact ⟨_, hIab ▸ isCompl_span_singleton_idempotent hidem⟩

/-- DART `LOG_000460`: *"ring is CS on the left AND ring is Kasch on the right `===>` ring is
continuous on the left."*

**Handedness — this is a genuinely mixed-side rule, and the source confirms it.**
`PROP_000110` (CS) has side `2` ("on the left") and `PROP_000092` (continuous) also has side `2`,
while `PROP_000081` (Kasch) has side `3` ("on the right").  `.right := toPred Rᵐᵒᵖ` mechanically,
so DART's side `2` is this repo's `.left` and side `3` is `.right` directly (see the corrected
note in `T417`'s docstring): the faithful transcription is
`P110.left R ∧ P81.right R → P92.left R`, proved below as `T460` from the mirror
`T460_mirror : P110.right R ∧ P81.left R → P92.right R`, i.e. the two hypotheses genuinely
    live on
*opposite* sides and must not be collapsed to a single side.  **Verified against the literature:**
Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 4.10, p. 84: *"A ring `R` is left CS and right
Kasch if and only if `R` is a semiperfect left continuous ring with `Sʳ ⊆ᵉˢˢ R_R`."*  The mixed
sidedness is real, not a transcription error, and DART's rule is the (weaker) forward half of
that equivalence.  (N&Y also note there, citing Björk's Example 2.5, that a left CS right Kasch
ring need not be left PF — so the row cannot be strengthened in that direction.)

**Both hypotheses are load-bearing and they split cleanly.**  Left continuity is `C1` (= the CS
condition) plus `C2`.  The CS hypothesis *is* the `C1` conjunct (`isCSRing_of_P110`), and the
Kasch hypothesis supplies `C2` and nothing else, by N&Y Proposition 1.46 (`T460_C2`).  So the
entire mathematical content of the row is Proposition 1.46; neither hypothesis is redundant. -/
theorem T460_mirror : P110.right R ∧ P81.left R → P92.right R := by
  rintro ⟨hcs, hkasch⟩
  exact ⟨isCSRing_of_P110 (R := Rᵐᵒᵖ) hcs, T460_C2 hkasch⟩

/-- DART `LOG_000460` transcribed literally (side `2` on `P110`/`P92`, side `3` on `P81`). -/
@[dart_ring_theorem]
theorem T460 : P110.left R ∧ P81.right R → P92.left R := fun ⟨h110, h81⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T460_mirror (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp h110, h81⟩)

end DartLean
