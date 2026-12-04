/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.StableRange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


/-!
# Cleanness of `End K W` for a finite-dimensional vector space (equivalently of `Mₙ(D)`)

This file closes the last gap of `RingTheorems/T101` ("semiperfect ⟹ clean", Nicholson 1977):
the endomorphism ring of a finite-dimensional vector space over a division ring is **clean**,
i.e. every endomorphism is the sum of an idempotent and an automorphism.

Everything here is deliberately kept in its own namespace `DartLean.MatrixClean` and in its own
file, so that it does not collide with the shared helper modules.

## The proof

Let `f : End K W`, `N := ker f`, `I := range f`, and let `C` be a complement of `N`, so
`finrank C = finrank I` by rank-nullity.

The key geometric input is the **common complement theorem**
(`MatrixClean.exists_isCompl_isCompl`): two subspaces of a vector space with the same finite
dimension admit a *common* complement. Applied to `C` and `I` it produces `Q` with
`IsCompl Q C` and `IsCompl Q I`.

Let `πN : W →ₗ N` be the projection onto `N` along `C`. Its restriction `ρ := πN ∘ Q.subtype`
is injective (`ker πN = C` and `Q ⊓ C = ⊥`) between spaces of equal dimension
(`finrank Q = finrank W - finrank I = finrank N`), hence an isomorphism `Q ≃ₗ N`; write
`σ : N ≃ₗ Q` for its inverse. Put

* `p := Q.subtype ∘ σ ∘ πN`.

Then `p` is idempotent, because `πN (σ k) = ρ (σ k) = k` for `k : N`, so
`p (p w) = σ (πN (σ (πN w))) = σ (πN w) = p w`.

And `f - p` is injective: if `f w = p w` then `f w ∈ I ⊓ Q = ⊥`, so `f w = 0` *and* `p w = 0`;
the first gives `w ∈ N` (so `πN w = w`), the second gives `σ (πN w) = 0`, hence `w = 0`.
By finite-dimensionality `f - p` is bijective, so a unit, and `f = p + (f - p)` is clean.

The common complement theorem itself is proved by enlarging a subspace `T` disjoint from both
`A` and `B` until `T ⊔ A = ⊤` or `T ⊔ B = ⊤`: as long as both are proper, a vector space is not
the union of the two proper subspaces `T ⊔ A` and `T ⊔ B`
(`MatrixClean.exists_notMem_of_ne_top`), and adjoining a vector outside both keeps `T` disjoint
from `A` and from `B` while raising `finrank T`. A dimension count then upgrades the remaining
disjointness to complementarity.

## References

* W. K. Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. **229**
  (1977), 269–278 (Prop. 1.8: semiperfect ⟹ clean).
* V. P. Camillo, D. Khurana, *A characterization of unit regular rings*, Comm. Algebra **29**
  (2001), 2293–2295 (the general "unit regular ⟹ clean"; the matrix case proved here is the
  special case that `T101` needs, and is proved directly, without Camillo–Khurana).
-/

@[expose] public section

namespace DartLean

namespace MatrixClean

open Module Submodule LinearMap

variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]

/-! ## The common complement theorem -/

/-- A module is never the union of two proper submodules: if `A ≠ ⊤` and `B ≠ ⊤` there is a
vector outside both. (The usual group-theoretic argument: pick `x ∉ A` and `y ∉ B`; if neither
works, `x + y` does.) -/
theorem exists_notMem_of_ne_top {A B : Submodule K W} (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ∃ v : W, v ∉ A ∧ v ∉ B := by
  obtain ⟨x, hx⟩ : ∃ x : W, x ∉ A := by
    by_contra h
    push Not at h
    exact hA (Submodule.eq_top_iff'.mpr h)
  obtain ⟨y, hy⟩ : ∃ y : W, y ∉ B := by
    by_contra h
    push Not at h
    exact hB (Submodule.eq_top_iff'.mpr h)
  by_cases hxB : x ∈ B
  · by_cases hyA : y ∈ A
    · refine ⟨x + y, fun h ↦ hx ?_, fun h ↦ hy ?_⟩
      · simpa using A.sub_mem h hyA
      · simpa using B.sub_mem h hxB
    · exact ⟨y, hyA, hy⟩
  · exact ⟨x, hx, hxB⟩

/-- Adjoining a vector outside `T ⊔ P` to `T` preserves disjointness from `P`. -/
theorem disjoint_sup_span_singleton {T P : Submodule K W} {v : W} (hv : v ∉ T ⊔ P)
    (h : Disjoint T P) : Disjoint (T ⊔ Submodule.span K {v}) P := by
  rw [Submodule.disjoint_def]
  rintro z hz hzP
  rw [Submodule.mem_sup] at hz
  obtain ⟨t, ht, s, hs, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, add_zero] at hzP ⊢
    exact (Submodule.disjoint_def.mp h) t ht hzP
  · refine absurd ?_ hv
    have hcv : c • v ∈ T ⊔ P := by
      have hrw : c • v = -t + (t + c • v) := by abel
      rw [hrw]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.mem_sup_left ht))
        (Submodule.mem_sup_right hzP)
    have := (T ⊔ P).smul_mem c⁻¹ hcv
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Enlarge a subspace disjoint from both `A` and `B` until it is a complement of one of them. -/
private theorem exists_disjoint_sup_eq_top [FiniteDimensional K W] (A B : Submodule K W) :
    ∀ (n : ℕ) (T : Submodule K W), finrank K W ≤ finrank K T + n →
      Disjoint T A → Disjoint T B →
      ∃ T' : Submodule K W, Disjoint T' A ∧ Disjoint T' B ∧ (T' ⊔ A = ⊤ ∨ T' ⊔ B = ⊤) := by
  intro n
  induction n with
  | zero =>
    intro T hT h1 h2
    have hTop : T = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le T) (by omega))
    exact ⟨T, h1, h2, Or.inl (by simp [hTop])⟩
  | succ n ih =>
    intro T hT h1 h2
    by_cases hA : T ⊔ A = ⊤
    · exact ⟨T, h1, h2, Or.inl hA⟩
    by_cases hB : T ⊔ B = ⊤
    · exact ⟨T, h1, h2, Or.inr hB⟩
    obtain ⟨v, hvA, hvB⟩ := exists_notMem_of_ne_top hA hB
    have hvT : v ∉ T := fun h ↦ hvA (Submodule.mem_sup_left h)
    have hrank : finrank K (T ⊔ Submodule.span K {v} : Submodule K W) = finrank K T + 1 :=
      Submodule.finrank_sup_span_singleton hvT
    exact ih _ (by omega) (disjoint_sup_span_singleton hvA h1)
      (disjoint_sup_span_singleton hvB h2)

/-- **The common complement theorem**: two subspaces of a finite-dimensional vector space over a
division ring having the same dimension admit a common complement. -/
theorem exists_isCompl_isCompl [FiniteDimensional K W] (A B : Submodule K W)
    (h : finrank K A = finrank K B) : ∃ T : Submodule K W, IsCompl T A ∧ IsCompl T B := by
  obtain ⟨T, h1, h2, hor⟩ :=
    exists_disjoint_sup_eq_top A B (finrank K W) ⊥ (by simp) (by simp) (by simp)
  rcases hor with hAtop | hBtop
  · have hcA : IsCompl T A := ⟨h1, codisjoint_iff.mpr hAtop⟩
    have hsum : finrank K T + finrank K A = finrank K W :=
      Submodule.finrank_add_eq_of_isCompl hcA
    exact ⟨T, hcA, (Submodule.isCompl_iff_disjoint T B (by omega)).mpr h2⟩
  · have hcB : IsCompl T B := ⟨h2, codisjoint_iff.mpr hBtop⟩
    have hsum : finrank K T + finrank K B = finrank K W :=
      Submodule.finrank_add_eq_of_isCompl hcB
    exact ⟨T, (Submodule.isCompl_iff_disjoint T A (by omega)).mpr h1, hcB⟩

/-! ## Cleanness of the endomorphism ring -/

/-- **The endomorphism ring of a finite-dimensional vector space over a division ring is clean**:
every `f : End K W` is the sum of an idempotent and an automorphism.

Via `matrixRingEquivModuleEnd` this says exactly that every matrix ring `Mₙ(D)` over a division
ring is clean — the Artin–Wedderburn half of Nicholson's "semiperfect ⟹ clean". See the module
docstring for the construction. -/
theorem isClean_moduleEnd (K W : Type*) [DivisionRing K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] : IsClean (Module.End K W) := by
  intro f
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hrn : finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) = finrank K W :=
    LinearMap.finrank_range_add_finrank_ker f
  have hkC : finrank K (LinearMap.ker f) + finrank K C = finrank K W :=
    Submodule.finrank_add_eq_of_isCompl hC
  have hdim : finrank K C = finrank K (LinearMap.range f) := by omega
  obtain ⟨Q, hQC, hQI⟩ := exists_isCompl_isCompl C (LinearMap.range f) hdim
  have hQsum : finrank K Q + finrank K (LinearMap.range f) = finrank K W :=
    Submodule.finrank_add_eq_of_isCompl hQI
  have hQrank : finrank K Q = finrank K (LinearMap.ker f) := by omega
  -- the projection onto `ker f` along `C`
  set πN : W →ₗ[K] (LinearMap.ker f) := Submodule.projectionOnto (LinearMap.ker f) C hC with hπN
  set ρ : Q →ₗ[K] (LinearMap.ker f) := πN ∘ₗ Q.subtype with hρ
  have hρapp : ∀ q : Q, ρ q = πN (q : W) := fun _ ↦ rfl
  have hρinj : Function.Injective ρ := by
    intro x y hxy
    have h0 : ρ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [hρapp] at h0
    have hmem : ((x - y : Q) : W) ∈ C :=
      (Submodule.projectionOnto_apply_eq_zero_iff hC).mp h0
    have hzero : ((x - y : Q) : W) = 0 :=
      Submodule.disjoint_def.mp hQC.disjoint _ (x - y).property hmem
    have : (x - y : Q) = 0 := Submodule.coe_eq_zero.mp hzero
    exact sub_eq_zero.mp this
  set σ : (LinearMap.ker f) ≃ₗ[K] Q :=
    (LinearMap.linearEquivOfInjective ρ hρinj hQrank).symm with hσdef
  have hσ : ∀ k : LinearMap.ker f, πN ((σ k : W)) = k := by
    intro k
    have h := (LinearMap.linearEquivOfInjective ρ hρinj hQrank).apply_symm_apply k
    rw [LinearMap.linearEquivOfInjective_apply, hρapp] at h
    rw [hσdef]
    exact h
  -- the idempotent
  set p : Module.End K W := Q.subtype ∘ₗ (σ : (LinearMap.ker f) →ₗ[K] Q) ∘ₗ πN with hpdef
  have hpapp : ∀ w : W, p w = ((σ (πN w) : Q) : W) := fun _ ↦ rfl
  have hidem : IsIdempotentElem p := by
    ext w
    change p (p w) = p w
    calc p (p w) = ((σ (πN (p w)) : Q) : W) := hpapp _
      _ = ((σ (πN ((σ (πN w) : Q) : W)) : Q) : W) := by rw [hpapp w]
      _ = ((σ (πN w) : Q) : W) := by rw [hσ]
      _ = p w := (hpapp w).symm
  -- `f - p` is injective, hence a unit
  have hinj : Function.Injective (f - p) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw0 : f w - p w = 0 := hw
    have hw' : f w = p w := sub_eq_zero.mp hw0
    have h1 : f w ∈ LinearMap.range f := ⟨w, rfl⟩
    have h2 : f w ∈ Q := by rw [hw', hpapp]; exact (σ (πN w)).property
    have h3 : f w = 0 := Submodule.disjoint_def.mp hQI.disjoint _ h2 h1
    have hker : w ∈ LinearMap.ker f := h3
    have hpw : p w = 0 := by rw [← hw', h3]
    rw [hpapp] at hpw
    have hσ0 : σ (πN w) = 0 := Submodule.coe_eq_zero.mp hpw
    have h4 : πN w = 0 := by
      have := congrArg σ.symm hσ0
      simpa using this
    have hwC : w ∈ C := (Submodule.projectionOnto_apply_eq_zero_iff hC).mp h4
    exact Submodule.disjoint_def.mp hC.disjoint _ hker hwC
  have hunit : IsUnit (f - p) := by
    rw [Module.End.isUnit_iff]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨p, f - p, hidem, hunit, by abel⟩

end MatrixClean

end DartLean
