/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Rational
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight

/-! # Spanning families for nonadapted native group data -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Transport

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {e : Basis ι ℚ L} {f : Basis κ ℚ M}
    {s d H K : ℕ} {u : ℝ} {U : Submodule ℚ L}

lemma Spanned.mono (h : Spanned e H U) (hk : H ≤ K) : Spanned e K U := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (h.ge.trans (Submodule.span_mono ?_))
  exact fun x hx => ⟨fun i => (hx.1 i).mono hk, hx.2⟩

lemma Spanned.image (h : Spanned e H U) (T : L →ₗ[ℚ] M)
    (hb : ∀ x ∈ boundedSet e H, T x ∈ boundedSet f K) : Spanned f K (U.map T) := by
  have he := congrArg (Submodule.map T) h
  rw [Submodule.map_span] at he
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (he.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hb x hx.1, x, hx.2, rfl⟩

lemma Spanned.linear [Fintype ι] (h : Spanned e H U) (T : L →ₗ[ℚ] M)
    (hu : 0 ≤ u) (hd : (Fintype.card ι : ℝ) ≤ u) (hh : (H : ℝ) ≤ Real.exp u)
    (hT : ∀ i k, rationalLogHeight (f.repr (T (e i)) k) ≤ u) :
    Spanned f ⌈Real.exp ((u + 2) ^ 4)⌉₊ (U.map T) :=
  h.image T (fun x hx k => rationalHeightLE_ceil_exp (linearMap_coordinate_logHeight
    e f T hu hd hT x (fun i => rationalLogHeight_le_of_height (hx i) hh) k))

lemma Spanned.rebase [Fintype ι] (h : Spanned e H U) (b : Basis κ ℚ L)
    (hu : 0 ≤ u) (hd : (Fintype.card ι : ℝ) ≤ u) (hh : (H : ℝ) ≤ Real.exp u)
    (hb : ∀ i k, rationalLogHeight (b.repr (e i) k) ≤ u) :
    Spanned b ⌈Real.exp ((u + 2) ^ 4)⌉₊ U := by
  simpa using h.linear (f := b) LinearMap.id hu hd hh hb

lemma Spanned.adapted (S : Set ι) (hH : 1 ≤ H) :
    Spanned e H (Submodule.span ℚ (e '' S)) := by
  classical
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (Submodule.span_mono ?_)
  intro x hx
  refine ⟨?_, Submodule.subset_span hx⟩
  obtain ⟨i, _, rfl⟩ := hx
  intro j
  rw [Basis.repr_self, Finsupp.single_apply]
  split
  · exact rationalHeightLE_one hH
  exact rationalHeightLE_zero hH

lemma Spanned.adapted_image (S : Set ι) (T : L →ₗ[ℚ] M)
    (hT : ∀ i k, RationalHeightLE (f.repr (T (e i)) k) H) :
    Spanned f H ((Submodule.span ℚ (e '' S)).map T) := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
  conv_lhs => rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  exact ⟨hT i, e i, Submodule.subset_span (Set.mem_image_of_mem e hi), rfl⟩

variable (D : RationalFilteredNilmanifold L s d)

private lemma zero_eq_one : D.filtration.layer 0 = D.filtration.layer 1 := by
  rw [D.filtration.one_eq_top]
  exact top_unique (D.filtration.one_eq_top ▸ D.filtration.antitone (by decide : 0 ≤ 1))

theorem native_spanned (hD : D.GeometryComplexityLE u) (j : ℕ) :
    Spanned D.basis ⌈Real.exp u⌉₊ (D.filtration.layer j) := by
  have h (j : ℕ) (hj : 1 ≤ j) : Spanned D.basis ⌈Real.exp u⌉₊ (D.filtration.layer j) := by
    obtain ⟨b, hb⟩ := D.exists_positive_layer_basis j hj hD
    exact span_inter_eq_of_spanning_family _ b b.span_eq _
      (fun i k => rationalHeightLE_ceil_exp (hb i k))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_eq_one]
    exact h _ le_rfl
  exact h _ hj

theorem native_image_spanned (hD : D.GeometryComplexityLE u) (T : L →ₗ[ℚ] M)
    (hT : ∀ i k, rationalLogHeight (f.repr (T (D.basis i)) k) ≤ u) (j : ℕ) :
    Spanned f ⌈Real.exp ((u + 2) ^ 4)⌉₊ ((D.filtration.layer j).map T) := by
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hd : (Fintype.card (Fin d) : ℝ) ≤ u := by simpa using hD.1
  have h (j : ℕ) (hj : 1 ≤ j) :
      Spanned f ⌈Real.exp ((u + 2) ^ 4)⌉₊ ((D.filtration.layer j).map T) := by
    obtain ⟨b, hb⟩ := D.exists_positive_layer_basis j hj hD
    have hs := congrArg (Submodule.map (D.filtration.layer j).subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hs
    refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
    conv_lhs => rw [← hs, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨fun k => rationalHeightLE_ceil_exp (linearMap_coordinate_logHeight
      D.basis f T hu hd hT (b i : L) (hb i) k), b i, (b i).property, rfl⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_eq_one]
    exact h _ le_rfl
  exact h _ hj

end Chowla.Transport
