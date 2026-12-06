/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

-- Modified for Lean Pool.

module

public import LeanPool.HuangJafari.Factorization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.NNRat.Lemmas

/-! # Clearing denominators in numerical semigroup extensions -/

@[expose] public section

open scoped BigOperators NNRat

namespace HuangJafari

theorem map_closure_eq {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (A : Set M) :
    (AddSubmonoid.closure A).map f = AddSubmonoid.closure (f '' A) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hle : AddSubmonoid.closure A ≤ (AddSubmonoid.closure (f '' A)).comap f :=
      AddSubmonoid.closure_le.mpr fun a ha ↦ AddSubmonoid.subset_closure ⟨a, ha, rfl⟩
    exact hle hx
  · apply AddSubmonoid.closure_le.mpr
    intro y hy
    rcases hy with ⟨a, ha, rfl⟩
    exact ⟨a, AddSubmonoid.subset_closure ha, rfl⟩

theorem isApery_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {f : M →+ N} (hf : Function.Injective f) (S S' : AddSubmonoid M) (w : M) :
    IsApery (S.map f) (S'.map f) (f w) ↔ IsApery S S' w := by
  constructor
  · rintro ⟨hw, hap⟩
    refine ⟨?_, fun s₁ hs₁ s₂ hs₂ hsum ↦ ?_⟩
    · rcases hw with ⟨w', hw', hfw⟩
      exact hf hfw ▸ hw'
    · have h0 : f s₁ = 0 :=
        hap (f s₁) ⟨s₁, hs₁, rfl⟩ (f s₂) ⟨s₂, hs₂, rfl⟩ (by rw [← map_add, hsum])
      exact hf (by simpa using h0)
  · rintro ⟨hw, hap⟩
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hsum
    have hsum' : s₁ + s₂ = w := hf (by simpa [map_add] using hsum)
    simp [hap s₁ hs₁ s₂ hs₂ hsum']

theorem isMinimalApery_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {f : M →+ N} (hf : Function.Injective f) (S S' : AddSubmonoid M) (x : M) :
    IsMinimalApery (S.map f) (S'.map f) (f x) ↔ IsMinimalApery S S' x := by
  constructor
  · rintro ⟨hap, hne, hmin⟩
    refine ⟨(isApery_map_iff hf S S' x).mp hap, fun hx0 ↦ hne (by simp [hx0]), ?_⟩
    intro p₁ hp₁ p₂ hp₂ hsum
    rcases hmin (f p₁) ⟨p₁, hp₁, rfl⟩ (f p₂) ⟨p₂, hp₂, rfl⟩ (by rw [← map_add, hsum]) with h | h
    · exact Or.inl (hf h)
    · exact Or.inr (hf h)
  · rintro ⟨hap, hne, hmin⟩
    refine ⟨(isApery_map_iff hf S S' x).mpr hap, fun hfx ↦ hne (hf (by simpa using hfx)), ?_⟩
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hsum
    rcases hmin p₁ hp₁ p₂ hp₂ (hf (by simpa [map_add] using hsum)) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem isFlatAlg_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {f : M →+ N} (hf : Function.Injective f) (S S' : AddSubmonoid M) :
    IsFlatAlg (S.map f) (S'.map f) ↔ IsFlatAlg S S' := by
  constructor
  · rintro ⟨hle, huniq⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hle ⟨x, hx, rfl⟩ with ⟨y, hy, hfy⟩
      exact hf hfy ▸ hy
    · rcases huniq (f x) ⟨x, hx, rfl⟩ with ⟨⟨tN, wN⟩, ⟨⟨s₀, hs₀, rfl⟩, hwN, hsumN⟩, huniqN⟩
      rcases hwN.1 with ⟨w, hw', rfl⟩
      have hw : IsApery S S' w := (isApery_map_iff hf S S' w).mp hwN
      have hsum : s₀ + w = x := hf (by simpa [map_add] using hsumN)
      refine ⟨(s₀, w), ⟨hs₀, hw, hsum⟩, ?_⟩
      rintro ⟨s₀', w'⟩ ⟨hs₀', hw', hsum'⟩
      have hN := huniqN (f s₀', f w')
        ⟨⟨s₀', hs₀', rfl⟩, (isApery_map_iff hf S S' w').mpr hw', by rw [← map_add, hsum']⟩
      exact Prod.ext (hf (Prod.mk.inj hN |>.1)) (hf (Prod.mk.inj hN |>.2))
  · rintro ⟨hle, huniq⟩
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, hle hx, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases huniq x hx with ⟨⟨s₀, w⟩, ⟨hs₀, hw, hsum⟩, huniqM⟩
    refine ⟨(f s₀, f w),
      ⟨⟨s₀, hs₀, rfl⟩, (isApery_map_iff hf S S' w).mpr hw, by rw [← map_add, hsum]⟩, ?_⟩
    rintro ⟨tN, wN⟩ ⟨⟨s₀', hs₀', rfl⟩, hwN, hsumN⟩
    rcases hwN.1 with ⟨w', _, rfl⟩
    have hw' : IsApery S S' w' := (isApery_map_iff hf S S' w').mp hwN
    have hM := huniqM (s₀', w') ⟨hs₀', hw', hf (by simpa [map_add] using hsumN)⟩
    exact Prod.ext (congrArg f (Prod.mk.inj hM |>.1)) (congrArg f (Prod.mk.inj hM |>.2))

theorem isMinimalEnumeration_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {n : ℕ} {f : M →+ N} (hf : Function.Injective f) (S S' : AddSubmonoid M) (s : Fin n → M) :
    IsMinimalEnumeration (S.map f) (S'.map f) (f ∘ s) ↔ IsMinimalEnumeration S S' s := by
  constructor
  · rintro ⟨hinj, hrange⟩
    refine ⟨fun i j hij ↦ hinj (congrArg f hij), ?_⟩
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hfi : (f ∘ s) i ∈ Set.range (f ∘ s) := ⟨i, rfl⟩
      rw [hrange] at hfi
      exact (isMinimalApery_map_iff hf S S' (s i)).mp hfi
    · intro hx
      have hfx : f x ∈ Set.range (f ∘ s) := by
        rw [hrange]
        exact (isMinimalApery_map_iff hf S S' x).mpr hx
      rcases hfx with ⟨i, hi⟩
      exact ⟨i, hf hi⟩
  · rintro ⟨hinj, hrange⟩
    refine ⟨hf.comp hinj, ?_⟩
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      have hsi : IsMinimalApery S S' (s i) := by
        change s i ∈ minimalAperySet S S'
        rw [← hrange]
        exact ⟨i, rfl⟩
      exact (isMinimalApery_map_iff hf S S' (s i)).mpr hsi
    · intro hy
      rcases hy.1.1 with ⟨x, _, rfl⟩
      have hx : x ∈ minimalAperySet S S' := (isMinimalApery_map_iff hf S S' x).mp hy
      rw [← hrange] at hx
      rcases hx with ⟨i, rfl⟩
      exact ⟨i, rfl⟩

theorem isRectangle_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {n : ℕ} {f : M →+ N} (hf : Function.Injective f)
    (S S' : AddSubmonoid M) (s : Fin n → M) (β : Fin n → ℕ) :
    IsRectangle (S.map f) (S'.map f) (f ∘ s) β ↔ IsRectangle S S' s β := by
  have hmap_sum : ∀ ℓ : Fin n → ℕ, (∑ i : Fin n, ℓ i • (f ∘ s) i) = f (∑ i : Fin n, ℓ i • s i) := by
    intro ℓ
    simp [map_sum, map_nsmul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun w hw ↦ ?_, fun ℓ hℓ ↦ ?_⟩
    · rcases h1 (f w) ((isApery_map_iff hf S S' w).mpr hw) with ⟨ℓ, ⟨hℓbox, hℓsum⟩, huniq⟩
      refine ⟨ℓ, ⟨hℓbox, hf (by simpa [hmap_sum] using hℓsum)⟩, fun ℓ' ⟨hℓ'box, hℓ'sum⟩ ↦ ?_⟩
      exact huniq ℓ' ⟨hℓ'box, by rw [hmap_sum, hℓ'sum]⟩
    · exact (isApery_map_iff hf S S' _).mp (by simpa [hmap_sum] using h2 ℓ hℓ)
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy ↦ ?_, fun ℓ hℓ ↦ ?_⟩
    · rcases hy.1 with ⟨w, _, rfl⟩
      rcases h1 w ((isApery_map_iff hf S S' w).mp hy) with ⟨ℓ, ⟨hℓbox, hℓsum⟩, huniq⟩
      refine ⟨ℓ, ⟨hℓbox, by rw [hmap_sum, hℓsum]⟩, fun ℓ' ⟨hℓ'box, hℓ'sum⟩ ↦ ?_⟩
      exact huniq ℓ' ⟨hℓ'box, hf (by simpa [hmap_sum] using hℓ'sum)⟩
    · rw [hmap_sum]
      exact (isApery_map_iff hf S S' _).mpr (h2 ℓ hℓ)

theorem isRectangleFactorization_map_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {n : ℕ} {f : M →+ N} (hf : Function.Injective f)
    (S : AddSubmonoid M) (s : Fin n → M) (β : Fin n → ℕ)
    (t : Fin n → M) (B : Fin n → Fin n → ℕ) :
    IsRectangleFactorization (S.map f) (f ∘ s) β (f ∘ t) B ↔
      IsRectangleFactorization S s β t B := by
  constructor
  · intro h i
    rcases h i with ⟨⟨ti', hti', hfti⟩, hbox, hdiag, heq⟩
    refine ⟨hf hfti ▸ hti', hbox, hdiag, ?_⟩
    apply hf
    simpa [map_add, map_sum, map_nsmul] using heq
  · intro h i
    rcases h i with ⟨hti, hbox, hdiag, heq⟩
    refine ⟨⟨t i, hti, rfl⟩, hbox, hdiag, ?_⟩
    simpa [map_add, map_sum, map_nsmul] using congrArg f heq

/-- Exact equivalence between Huang–Jafari Question 2 over `(ℚ≥0, +)` (`FlatRectangleNonSingular`)
and over `(ℕ, +)` (`FlatRectangleNonSingularNat`) by clearing denominators. -/
theorem flatRectangleNonSingular_iff_nat :
    FlatRectangleNonSingular ↔ FlatRectangleNonSingularNat := by
  constructor
  · intro hQ S S' hS hS' hflat n s β hs hrect t B hfact
    let f : ℕ →+ ℚ≥0 := Nat.castAddMonoidHom ℚ≥0
    have hf : Function.Injective f := Nat.cast_injective
    have hSQ : IsNumericalSemigroup (S.map f) := by
      rcases hS with ⟨G, hGne, hGpos, rfl⟩
      refine ⟨G.image f, hGne.image f, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
        exact Nat.cast_pos.mpr (hGpos g hg)
      · rw [Finset.coe_image, map_closure_eq]
    have hS'Q : IsNumericalSemigroup (S'.map f) := by
      rcases hS' with ⟨G', hG'ne, hG'pos, rfl⟩
      refine ⟨G'.image f, hG'ne.image f, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
        exact Nat.cast_pos.mpr (hG'pos g hg)
      · rw [Finset.coe_image, map_closure_eq]
    exact hQ (S.map f) (S'.map f) hSQ hS'Q
      ((isFlatAlg_map_iff hf S S').mpr hflat)
      n (f ∘ s) β
      ((isMinimalEnumeration_map_iff hf S S' s).mpr hs)
      ((isRectangle_map_iff hf S S' s β).mpr hrect)
      (f ∘ t) B
      ((isRectangleFactorization_map_iff hf S s β t B).mpr hfact)
  · intro hN S S' ⟨G, hGne, hGpos, hGcl⟩ ⟨G', hG'ne, hG'pos, hG'cl⟩ hflat n s β hs hrect t B hfact
    let D : ℕ := ∏ q ∈ G ∪ G', q.den
    have hDpos : 0 < D := Finset.prod_pos fun q _ ↦ q.den_pos
    have hDne : (D : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
    let fD : ℕ →+ ℚ≥0 :=
      { toFun := fun k ↦ (k : ℚ≥0) / (D : ℚ≥0)
        map_zero' := by simp
        map_add' := fun a b ↦ by push_cast; exact add_div (a : ℚ≥0) (b : ℚ≥0) (D : ℚ≥0) }
    have hfD : Function.Injective fD := by
      intro a b hab
      have h1 : (a : ℚ≥0) = (b : ℚ≥0) := (div_left_inj₀ hDne).mp hab
      exact Nat.cast_injective h1
    let scale : ℚ≥0 → ℕ := fun q ↦ q.num * (D / q.den)
    have hscale_eq : ∀ q ∈ G ∪ G', fD (scale q) = q := by
      intro q hq
      have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem (fun x ↦ x.den) hq
      let k : ℕ := D / q.den
      have hmul : q.den * k = D := Nat.mul_div_cancel' hdvd
      have hk_pos : 0 < k := by
        by_contra h0
        have h0' : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', mul_zero] at hmul
        exact Nat.ne_of_gt hDpos hmul.symm
      have hk_ne : (k : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
      change ((q.num * k : ℕ) : ℚ≥0) / (D : ℚ≥0) = q
      rw [← hmul]
      push_cast
      rw [mul_div_mul_right (q.num : ℚ≥0) (q.den : ℚ≥0) hk_ne]
      exact NNRat.num_div_den q
    have hscale_pos : ∀ q ∈ G ∪ G', 0 < q → 0 < scale q := by
      intro q hq hqpos
      have hfq : fD (scale q) = q := hscale_eq q hq
      by_contra h0
      have h0' : scale q = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', map_zero] at hfq
      exact (ne_of_gt hqpos) hfq.symm
    let GN : Finset ℕ := G.image scale
    let G'N : Finset ℕ := G'.image scale
    let SN : AddSubmonoid ℕ := AddSubmonoid.closure (GN : Set ℕ)
    let S'N : AddSubmonoid ℕ := AddSubmonoid.closure (G'N : Set ℕ)
    have hSN_num : IsNumericalSemigroup SN := by
      refine ⟨GN, hGne.image scale, ?_, rfl⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      exact hscale_pos q (Finset.mem_union_left G' hq) (hGpos q hq)
    have hS'N_num : IsNumericalSemigroup S'N := by
      refine ⟨G'N, hG'ne.image scale, ?_, rfl⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      exact hscale_pos q (Finset.mem_union_right G hq) (hG'pos q hq)
    have hSN_map : SN.map fD = S := by
      dsimp [SN, GN]
      rw [Finset.coe_image, map_closure_eq, ← Set.image_comp]
      have himg : (fD ∘ scale) '' (G : Set ℚ≥0) = (G : Set ℚ≥0) := by
        ext x
        constructor
        · rintro ⟨q, hq, rfl⟩
          simpa [Function.comp] using (hscale_eq q (Finset.mem_union_left G' hq)).symm ▸ hq
        · intro hx
          exact ⟨x, hx, hscale_eq x (Finset.mem_union_left G' hx)⟩
      rw [himg, hGcl]
    have hS'N_map : S'N.map fD = S' := by
      dsimp [S'N, G'N]
      rw [Finset.coe_image, map_closure_eq, ← Set.image_comp]
      have himg : (fD ∘ scale) '' (G' : Set ℚ≥0) = (G' : Set ℚ≥0) := by
        ext x
        constructor
        · rintro ⟨q, hq, rfl⟩
          simpa [Function.comp] using (hscale_eq q (Finset.mem_union_right G hq)).symm ▸ hq
        · intro hx
          exact ⟨x, hx, hscale_eq x (Finset.mem_union_right G hx)⟩
      rw [himg, hG'cl]
    subst hSN_map hS'N_map
    have hs_mem : ∀ i : Fin n, ∃ k ∈ S'N, fD k = s i := fun i ↦ by
      have hi : IsMinimalApery (SN.map fD) (S'N.map fD) (s i) := by
        change s i ∈ minimalAperySet (SN.map fD) (S'N.map fD)
        rw [← hs.2]
        exact ⟨i, rfl⟩
      exact hi.1.1
    have ht_mem : ∀ i : Fin n, ∃ k ∈ SN, fD k = t i := fun i ↦ (hfact i).1
    let sN : Fin n → ℕ := fun i ↦ Classical.choose (hs_mem i)
    let tN : Fin n → ℕ := fun i ↦ Classical.choose (ht_mem i)
    have hsN_eq : fD ∘ sN = s := funext fun i ↦ (Classical.choose_spec (hs_mem i)).2
    have htN_eq : fD ∘ tN = t := funext fun i ↦ (Classical.choose_spec (ht_mem i)).2
    rw [← hsN_eq] at hs hrect hfact
    rw [← htN_eq] at hfact
    exact hN SN S'N hSN_num hS'N_num
      ((isFlatAlg_map_iff hfD SN S'N).mp hflat)
      n sN β
      ((isMinimalEnumeration_map_iff hfD SN S'N sN).mp hs)
      ((isRectangle_map_iff hfD SN S'N sN β).mp hrect)
      tN B
      ((isRectangleFactorization_map_iff hfD SN sN β tN B).mp hfact)

end HuangJafari
