/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SfC
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import LeanPool.MandelbrotLocalConnectivity.SfA

/-!
# Surfaces cut along disjoint proper arcs: the count of the faces

Let `T` be path connected and cut by `N` center lines of disjoint strips into faces, and let
`H₁(T)` have at most `r` generators.

* `Strips.hgen_face`: `H₁` of each face has at most `r` generators;
* `Strips.count`: `N + V₁ + 1 ≤ r + V`, where `V` is the number of faces and `V₁` the number of
  faces whose fundamental group has a nonzero homomorphism to `ℚ`.

This replaces the additivity of the Euler characteristic, and needs no triangulation, no universal
covering and no freeness.
-/

@[expose] public section

open Set Topology Function
open scoped unitInterval Finset

noncomputable section
namespace MLC.Sf

/-- additive functions on a group -/
def addHom (G : Type) [Group G] : Submodule ℚ (G → ℚ) where
  carrier := {f | ∀ g h, f (g * h) = f g + f h}
  add_mem' {f f'} hf hf' g h := by simp only [Pi.add_apply, hf g h, hf' g h]; ring
  zero_mem' g h := by simp
  smul_mem' c f hf g h := by simp only [Pi.smul_apply, hf g h, smul_add]

/--
the dimension of the space of homomorphisms to `ℚ` is at most the number of generators of the
abelianization
-/
lemma finrank_addHom {G : Type} [Group G] {r : ℕ}
    (h :
      ∃ s : Finset (Group.Abelianization G),
        #s ≤ r ∧ Subgroup.closure (s : Set (Group.Abelianization G)) = ⊤) :
    FiniteDimensional ℚ (addHom G) ∧ Module.finrank ℚ (addHom G) ≤ r :=
  by
  obtain ⟨s, hs, hs'⟩ := h
  let l : Group.Abelianization G → G := surjInv (QuotientGroup.mk'_surjective _)
  have hl : ∀ a, Group.Abelianization.of (l a) = a := surjInv_eq _
  let Φ : addHom G →ₗ[ℚ] (s → ℚ) :=
    { toFun := fun f a => f.val (l a), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  have hΦ : Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    let F : G →* Multiplicative ℚ :=
      MonoidHom.mk' (fun g => .ofAdd (f.val g)) fun g h => by rw [f.property g h]; rfl
    have h1 : (⊤ : Subgroup (Group.Abelianization G)) ≤ (Group.Abelianization.lift F).ker :=
      by
      rw [← hs', Subgroup.closure_le]
      intro a ha
      change Group.Abelianization.lift F a = 1
      rw [← hl a, Group.Abelianization.lift_apply_of]
      exact congrArg Multiplicative.ofAdd (congrFun hf ⟨a, ha⟩)
    refine Subtype.ext (funext fun g => ?_)
    have h2 := h1 (Subgroup.mem_top (Group.Abelianization.of g))
    rw [MonoidHom.mem_ker, Group.Abelianization.lift_apply_of] at h2
    exact Multiplicative.ofAdd.injective h2
  refine
    ⟨Module.Finite.of_injective Φ hΦ,
      (LinearMap.finrank_le_finrank_of_injective hΦ).trans ?_⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hs

lemma rank_lt {V W : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] (Θ : V →ₗ[ℚ] W) (hs : Surjective Θ) {x : V} (hx : x ≠ 0)
    (h : Θ x = 0) : Module.finrank ℚ W < Module.finrank ℚ V :=
  by
  have : Nontrivial (LinearMap.ker Θ) := ⟨⟨⟨x, h⟩, 0, fun e => hx (congrArg Subtype.val e)⟩⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker Θ
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
  have : 0 < Module.finrank ℚ (LinearMap.ker Θ) := Module.finrank_pos
  omega

namespace Strips
variable {T : Type} [TopologicalSpace T] {N : ℕ} (X : Strips T N)

/-- each face has a side -/
lemma face_side [LocallyPathConnectedSpace T] [PreconnectedSpace T] (hN : 0 < N)
    (v : X.Face) : ∃ i s, X.S i s ⊆ v.val :=
  by
  have h0 : v.val ≠ univ := fun h => v.sub (h ▸ mem_univ (X.B (⟨0, hN⟩, 0, 0))) ⟨_, rfl, rfl⟩
  have h1 : ¬IsClosed v.val := fun h =>
    by
    rcases isClopen_iff.1 ⟨h, v.isOpen⟩ with h | h
    · exact v.pc.nonempty.ne_empty h
    · exact h0 h
  obtain ⟨x, hx, hxv⟩ : ∃ x ∈ closure v.val, x ∉ v.val := by
    by_contra h; push Not at h; exact h1 (closure_subset_iff_isClosed.1 h)
  have hL : x ∈ X.L := by
    by_contra h
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ (X.face h).isOpen (X.mem_face h)
    exact hxv (Face.uniq X hy hy' ▸ X.mem_face h)
  obtain ⟨⟨i, z⟩, -, rfl⟩ := hL
  obtain ⟨_, ⟨⟨i, t, y⟩, -, rfl⟩, hy⟩ := mem_closure_iff.1 hx _ X.emb.isOpen_range ⟨_, rfl⟩
  have h2 : y ≠ 0 := fun h => v.sub hy ⟨_, h, rfl⟩
  obtain ⟨s, hs⟩ := exists_sg h2
  exact ⟨i, s, X.S_face ⟨_, ⟨rfl, hs⟩, rfl⟩ hy⟩

/-- the face at a side of a strip -/
def fc (i : Fin N) (s : Bool) : X.Face := X.face (X.S_sub i s (X.m_mem i s))

lemma S_fc (i : Fin N) (s : Bool) : X.S i s ⊆ (X.fc i s).val :=
    X.S_face (X.m_mem i s) (X.mem_face _)

lemma fc_eq {i : Fin N} {s : Bool} {v : X.Face} (h : X.S i s ⊆ v.val) : X.fc i s = v :=
  Face.uniq X (X.S_fc i s (X.m_mem i s)) (h (X.m_mem i s))

lemma fc_surj [LocallyPathConnectedSpace T] [PreconnectedSpace T] (hN : 0 < N) :
    Surjective fun p : Fin N × Bool => X.fc p.1 p.2 := fun v =>
  by
  obtain ⟨i, s, h⟩ := X.face_side hN v
  exact ⟨(i, s), X.fc_eq h⟩

/-- paths from the base points to the sides -/
lemma exists_κ (a : ∀ v : X.Face, v.val) :
    Nonempty (∀ (v : X.Face) (i s) (h : X.m i s ∈ v.val), Path (a v) ⟨X.m i s, h⟩) :=
  ⟨fun v i s h => by
    have := isPathConnected_iff_pathConnectedSpace.1 v.pc
    exact PathConnectedSpace.somePath _ _⟩

/-- **The first homology of a face** is a direct summand of that of `T`. -/
theorem hgen_face [LocallyPathConnectedSpace T] {r : ℕ} (h : HGen r T) (v : X.Face) :
    HGen r v.val := by
  classical
  have ha : ∀ v : X.Face, Nonempty v.val := fun v => v.pc.nonempty.to_subtype
  let a : ∀ v : X.Face, v.val := fun v => (ha v).some
  obtain ⟨κ⟩ := X.exists_κ a
  let K := Group.Abelianization (FundamentalGroup v.val (a v))
  obtain ⟨F, hF, -⟩ :=
    X.ext a κ (update (fun _ => (1 : _ →* K)) v Group.Abelianization.of) 1
  refine
    ⟨isPathConnected_iff_pathConnectedSpace.1 v.pc, a v,
      gens_map (Group.Abelianization.lift (F.hom (a v : T))) (fun g => ?_) (h.at (a v : T))⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  refine
    ⟨Group.Abelianization.of
        (.fromPath (Path.Homotopic.Quotient.mk (γ.map continuous_subtypeVal))),
      ?_⟩
  rw [Group.Abelianization.lift_apply_of, Coc.hom_mk, hF v γ, update_self, hγ]; rfl

variable {X} in
/-- the fundamental group of the face has a nonzero homomorphism to `ℚ` -/
def Face.NT (v : X.Face) : Prop :=
  ∃ (y : v.val) (φ : FundamentalGroup v.val y →* Multiplicative ℚ), φ ≠ 1

/-- **The count.** -/
theorem count [LocallyPathConnectedSpace T] {r : ℕ} (h : HGen r T) (hN : 0 < N) : Finite X.Face ∧
    N + Nat.card {v : X.Face // v.NT} + 1 ≤ r + Nat.card X.Face := by
  classical
  have := h.1
  have hfin : Finite X.Face := Finite.of_surjective _ (X.fc_surj hN)
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite X.Face
  obtain ⟨x₀, hs⟩ := h.2
  obtain ⟨f1, f2⟩ := finrank_addHom hs
  -- base points and homomorphisms
  have ha : ∀ v : X.Face, ∃ (y : v.val) (φ : FundamentalGroup v.val y →* Multiplicative ℚ),
      v.NT → φ ≠ 1 := fun v => by
    by_cases hv : v.NT
    · obtain ⟨y, φ, hφ⟩ := hv; exact ⟨y, φ, fun _ => hφ⟩
    · exact ⟨v.pc.nonempty.to_subtype.some, 1, fun h => absurd h hv⟩
  choose a φ hφ using ha
  obtain ⟨κ⟩ := X.exists_κ a
  have hℓ : ∀ v : X.Face, ∃ γ : Path (a v) (a v), v.NT → φ v (.fromPath
      (Path.Homotopic.Quotient.mk γ)) ≠ 1 := fun v => by
    by_cases hv : v.NT
    · obtain ⟨g, hg⟩ : ∃ g, φ v g ≠ 1 := by
        by_contra hc
        push Not at hc
        exact hφ v hv (MonoidHom.ext hc)
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
      exact ⟨γ, fun _ h => hg (by rw [hγ] at h; exact h)⟩
    · exact ⟨.refl _, fun h => absurd h hv⟩
  choose ℓ hℓ using hℓ
  let c : ∀ v : X.Face, Path x₀ (a v : T) := fun v => PathConnectedSpace.somePath _ _
  have hm : ∀ i s, X.m i s ∈ (X.fc i s).val := fun i s => X.mem_face _
  let q : ∀ i s, Path x₀ (X.m i s) := fun i s => (c (X.fc i s)).trans ((κ _ i s (hm i s)).map
      continuous_subtypeVal)
  let e : Fin N → FundamentalGroup T x₀ := fun i => .fromPath (Path.Homotopic.Quotient.mk (((q i
      false).trans (X.cross i)).trans (q i true).symm))
  let e' : X.Face → FundamentalGroup T x₀ := fun v => .fromPath (Path.Homotopic.Quotient.mk (((c
      v).trans ((ℓ v).map continuous_subtypeVal)).trans (c v).symm))
  let Θ : (addHom (FundamentalGroup T x₀) × (X.Face → ℚ)) →ₗ[ℚ] ((Fin N → ℚ) × ({v : X.Face //
      v.NT} → ℚ)) :=
    { toFun := fun p => (fun i => p.1.val (e i) + p.2 (X.fc i true) - p.2 (X.fc i false),
        fun v => p.1.val (e' v))
      map_add' := fun p p' => Prod.ext (funext fun i => by simp; ring) (funext fun v => by simp)
      map_smul' := fun t p => Prod.ext (funext fun i => by simp; ring) (funext fun v => by simp) }
  have hsurj : Surjective Θ := fun ⟨w, z⟩ => by
    -- prescribed values
    let t : X.Face → ℚ := fun v => if hv : v.NT then z ⟨v, hv⟩ / (φ v (.fromPath
        (Path.Homotopic.Quotient.mk (ℓ v)))).toAdd else 0
    let ψ : ∀ v : X.Face, FundamentalGroup v.val (a v) →* Multiplicative ℚ := fun v =>
        (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (t v))).comp (φ v)
    obtain ⟨F, h1, ⟨u, h2⟩, h3⟩ := X.ext a κ ψ fun i => .ofAdd (w i)
    refine ⟨(⟨fun g => (F.hom x₀ g).toAdd, fun g h => by
      change (F.hom x₀ (g * h)).toAdd = _
      rw [map_mul]
      rfl⟩, fun v => (F.c (c v)).toAdd + (u v).toAdd),
      Prod.ext (funext fun i => ?_) (funext fun v => ?_)⟩
    · change (F.hom x₀ (e i)).toAdd + ((F.c (c _)).toAdd + (u _).toAdd) - ((F.c (c _)).toAdd + (u
        _).toAdd) = w i
      rw [Coc.hom_mk, F.trans, F.trans, F.symm, F.trans, F.trans, h2, h2, h3]
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]; ring
    · change (F.hom x₀ (e' v)).toAdd = z v
      rw [Coc.hom_mk, F.trans, F.trans, F.symm, h1]
      change _ + t v * (φ v _).toAdd + _ = _
      have h4 : (φ v.val (.fromPath (Path.Homotopic.Quotient.mk (ℓ v)))).toAdd ≠ 0 :=
          fun h => hℓ v v.property h
      simp only [t, dite_eq_left v.property, toAdd_inv, div_mul_cancel₀ _ h4]; ring
  have h1 := rank_lt Θ hsurj (x := (0, fun _ => 1)) (fun h => one_ne_zero (congrFun (congrArg
      Prod.snd h) (X.fc ⟨0, hN⟩ true)))
    (Prod.ext (funext fun i => by simp [Θ]) (funext fun v => by simp [Θ]))
  have h2 : Module.finrank ℚ ((Fin N → ℚ) × ({v : X.Face // v.NT} → ℚ)) = N + Nat.card {v : X.Face
      // v.NT} := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
        Nat.card_eq_fintype_card]
  have h3 : Module.finrank ℚ (addHom (FundamentalGroup T x₀) × (X.Face → ℚ)) = Module.finrank ℚ
      (addHom (FundamentalGroup T x₀)) + Nat.card X.Face := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  omega

end Strips
end MLC.Sf
