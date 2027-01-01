/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.GroupTheory.Schreier
public import LeanPool.MandelbrotLocalConnectivity.PunctA

/-! # Generators of the fundamental group of a covering with finitely many sheets (Schreier) -/

public section

open Set Filter Topology CategoryTheory unitInterval
open scoped Finset

namespace MLC.Punct
open MLC.CovF MLC.SCov
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X}

/-- a class of loops lifts to a path -/
lemma exists_end (hf : IsCoveringMap f) (y : Y) (g : FundamentalGroup X (f y)) :
    ∃ (z : Y) (γ : Path (f y) (f y)) (δ : Path y z),
      f z = f y ∧ (∀ t, f (δ t) = γ t) ∧ g = End.of (cl γ) :=
  by
  obtain ⟨g⟩ := g
  obtain ⟨γ, rfl⟩ := cl_surj g
  obtain ⟨Γ, h1, h2⟩ := hf.exists_path_lifts γ.toContinuousMap y γ.source
  exact ⟨Γ 1, γ, ⟨Γ, h2, rfl⟩, (congrFun h1 1).trans γ.target, congrFun h1, rfl⟩

/-- two loops whose lifts have the same end point differ by the image of a loop -/
lemma end_eq (hf : IsCoveringMap f) {y z : Y} {γ γ' : Path (f y) (f y)} {δ δ' : Path y z}
    (h : ∀ t, f (δ t) = γ t) (h' : ∀ t, f (δ' t) = γ' t) :
    (End.of (cl γ) : FundamentalGroup X (f y))⁻¹ * End.of (cl γ') ∈
      (FundamentalGroup.map (⟨f, hf.continuous⟩ : C(Y, X)) y).range :=
  by
  refine ⟨End.of (cl (δ'.trans δ.symm)), ?_⟩
  have : (δ'.trans δ.symm).map hf.continuous = γ'.trans γ.symm :=
    Path.ext
      (funext fun t =>
        by
        change f ((δ'.trans δ.symm) t) = (γ'.trans γ.symm) t
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs
        exacts [h' _, h _])
  exact congrArg (fun p => (End.of (cl p) : FundamentalGroup X (f y))) this

lemma clo_map {G K : Type} [Group G] [Group K] [DecidableEq K] (e : G ≃* K) {T : Finset G}
    (h : Subgroup.closure (T : Set G) = ⊤) :
    Subgroup.closure ((T.image e : Finset K) : Set K) = ⊤ :=
  by
  have h5 := congrArg (Subgroup.map e.toMonoidHom) h
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.2 e.surjective] at h5
  rw [Finset.coe_image]; exact h5

/-- **Schreier's bound for a covering** -/
theorem gen_cover (hf : IsCoveringMap f) [PathConnectedSpace Y] {q D : ℕ} (hX : Gen q X)
    (hD : ∀ x, (f ⁻¹' { x }).encard ≤ D) : Gen (D * q) Y := by
  classical
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨S, hS, hS'⟩ := gen_at hX (f y)
  let φ := FundamentalGroup.map (⟨f, hf.continuous⟩ : C(Y, X)) y
  have hφ : Function.Injective φ := fun a b h =>
    End.ext (hf.injective_path_homotopic_map y y (congrArg End.asHom h))
  choose z γ δ h1 h2 h3 using exists_end hf y
  have hfin : (f ⁻¹' {f y}).Finite := finite_of_encard_le_coe (hD _)
  have : Finite (f ⁻¹' {f y}) := hfin
  let e : FundamentalGroup X (f y) ⧸ φ.range → f ⁻¹' {f y} := fun u => ⟨z u.out, h1 _⟩
  have he : Function.Injective e := fun u v h =>
    by
    have hz : z u.out = z v.out := congrArg Subtype.val h
    have key :
      ∀ (w : Y) (_ : w = z u.out) (d : Path y w),
        (∀ t, f (d t) = γ v.out t) →
          (End.of (cl (γ u.out)) : FundamentalGroup X (f y))⁻¹ * End.of (cl (γ v.out)) ∈
            φ.range :=
      by rintro w rfl d hd; exact end_eq hf (h2 _) hd
    have h4 := key _ hz.symm (δ v.out) (h2 _)
    rw [← h3, ← h3] at h4
    rw [← u.out_eq, ← v.out_eq]; exact QuotientGroup.eq.2 h4
  have : Finite (FundamentalGroup X (f y) ⧸ φ.range) := Finite.of_injective e he
  have : φ.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hidx : φ.range.index ≤ D :=
    by
    refine (Nat.card_le_card_of_injective e he).trans ?_
    have := hD (f y)
    rw [← hfin.cast_ncard_eq, Nat.cast_le] at this
    rwa [Nat.card_coe_set_eq]
  obtain ⟨T, hT, hT'⟩ := Subgroup.exists_finset_card_le_mul φ.range hS'
  let ψ : φ.range ≃* FundamentalGroup Y y := (MonoidHom.ofInjective hφ).symm
  refine
    ⟨inferInstance, y, T.image ψ,
      Finset.card_image_le.trans (hT.trans (Nat.mul_le_mul hidx hS)), clo_map ψ hT'⟩

end MLC.Punct
