/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverCountA

/-! ## C4. The subgroup carried by disjoint pieces and paths -/

@[expose] public section

open Set Filter Topology Function CategoryTheory
open scoped Finset

noncomputable section
namespace MLC.SCov

/-- carried paths are continuous -/
lemma Car.cont {X ι ε : Type} [TopologicalSpace X] {S : Set X} {Q : ι → Set X}
    {E : ε → unitInterval → X} (hE : ∀ k, Continuous (E k)) {a : unitInterval → X}
    (h : Car S Q E a) : Continuous a := by
  induction h with
  | piece k a h _ => exact h
  | edge k => exact hE k
  | comp a b hab _ _ iha ihb => exact join_cont iha ihb hab
  | htp a b _ h _ => obtain ⟨-, b', -, rfl, -⟩ := h; exact b'.continuous

/-- a homotopy with fixed ends fixes the ends -/
lemma Hom.ends_eq {X : Type} [TopologicalSpace X] {S : Set X} {a b : unitInterval → X}
    (h : Hom S {a 0} {a 1} a b) : b 0 = a 0 ∧ b 1 = a 1 :=
  by
  obtain ⟨H, -, -, h3, h4, -, h6⟩ := h.exists_map
  exact ⟨by rw [← h6]; exact h3 1, by rw [← h6]; exact h4 1⟩

/-- the class of a path as an arrow of the fundamental groupoid -/
def ar {Y : Type} [TopologicalSpace Y] {x y : Y} (γ : Path x y) :
    FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
  Path.Homotopic.Quotient.mk γ

section
variable {Y : Type} [TopologicalSpace Y]

lemma ar_trans {x y z : Y} (γ : Path x y) (γ' : Path y z) : ar (γ.trans γ') = ar γ ≫ ar γ' := rfl

lemma ar_eq {x y : Y} {γ γ' : Path x y} (h : γ.Homotopic γ') : ar γ = ar γ' :=
  Path.Homotopic.Quotient.eq.2 h

/-- the loop `t z · α · (t z')⁻¹` -/
def lp {x₀ : Y} (t : ∀ z : Y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk z)
    {z z' : Y} (α : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z') :
    FundamentalGroup Y x₀ :=
  End.of (t z ≫ α ≫ Groupoid.inv (t z'))

lemma lp_comp {x₀ : Y} (t : ∀ z : Y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk z)
    {z z' z'' : Y} (α : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z')
    (β : FundamentalGroupoid.mk z' ⟶ FundamentalGroupoid.mk z'') :
    lp t (α ≫ β) = lp t β * lp t α :=
  by
  refine End.ext ?_
  change
    t z ≫ (α ≫ β) ≫ Groupoid.inv (t z'') =
      (t z ≫ α ≫ Groupoid.inv (t z')) ≫ (t z' ≫ β ≫ Groupoid.inv (t z''))
  simp

lemma conj_aux {C D : Type} [Groupoid.{0} C] [Groupoid.{0} D] (F : C ⥤ D) {a : D}
    {q u u' : C} (θ : a ⟶ F.obj q) (p : q ⟶ u) (p' : q ⟶ u') (δ : u ⟶ u') :
    (θ ≫ F.map p) ≫ F.map δ ≫ Groupoid.inv (θ ≫ F.map p') =
      θ ≫ F.map (p ≫ δ ≫ Groupoid.inv p') ≫ Groupoid.inv θ :=
  by simp

/--
**One piece.** The paths in an embedded piece give a subgroup with as many generators as the
fundamental group of the piece.
-/
lemma piece_gen {P : Type} [TopologicalSpace P] [PathConnectedSpace Y] (j : C(P, Y))
    (hj : IsEmbedding j) {r : ℕ} (hP : Gen r P) (x₀ : Y) :
    ∃ s : Finset (FundamentalGroup Y x₀),
      #s ≤ r ∧
        ∃ t : ∀ z : Y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk z,
          ∀ z z' (γ : Path z z'),
            (∀ y, γ y ∈ range j) →
              lp t (ar γ) ∈ Subgroup.closure (s : Set (FundamentalGroup Y x₀)) :=
  by
  classical
  obtain ⟨hpc, q, s₀, hs, hc⟩ := hP
  let F := FundamentalGroupoid.map j
  let θ : FundamentalGroupoid.mk x₀ ⟶ F.obj (FundamentalGroupoid.mk q) :=
    ar (PathConnectedSpace.somePath x₀ (j q))
  let p : ∀ u : P, FundamentalGroupoid.mk q ⟶ FundamentalGroupoid.mk u := fun u =>
    ar (PathConnectedSpace.somePath q u)
  let φ₀ : FundamentalGroup P q → FundamentalGroup Y x₀ := fun ℓ =>
    End.of (θ ≫ F.map ℓ.asHom ≫ Groupoid.inv θ)
  have hφ : ∀ a b, φ₀ (a * b) = φ₀ a * φ₀ b := fun a b =>
    by
    refine End.ext ?_
    change
      θ ≫ F.map (b.asHom ≫ a.asHom) ≫ Groupoid.inv θ =
        (θ ≫ F.map b.asHom ≫ Groupoid.inv θ) ≫ (θ ≫ F.map a.asHom ≫ Groupoid.inv θ)
    rw [F.map_comp]; simp
  let φ : FundamentalGroup P q →* FundamentalGroup Y x₀ := MonoidHom.mk' φ₀ hφ
  refine ⟨s₀.image φ, Finset.card_image_le.trans hs, ?_⟩
  have hrange :
    ∀ ℓ, φ ℓ ∈ Subgroup.closure ((s₀.image φ : Finset _) : Set (FundamentalGroup Y x₀)) :=
    fun ℓ => by
      rw [Finset.coe_image, ← MonoidHom.map_closure, hc]
      exact ⟨ℓ, mem_univ _, rfl⟩
  have ht :
    ∀ z : Y,
      ∃ t : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk z,
        ∀ u (h : z = j u), t ≫ eqToHom (by rw [h]; rfl) = θ ≫ F.map (p u) :=
    fun z => by
    by_cases hz : z ∈ range j
    · obtain ⟨u, rfl⟩ := hz
      refine ⟨θ ≫ F.map (p u), fun u' h => ?_⟩
      obtain rfl := hj.injective h
      exact Category.comp_id _
    · exact ⟨ar (PathConnectedSpace.somePath x₀ z), fun u h => absurd ⟨u, h.symm⟩ hz⟩
  choose t ht using ht
  have ht' : ∀ u, t (j u) = θ ≫ F.map (p u) := fun u =>
    (Category.comp_id _).symm.trans (ht _ u rfl)
  refine ⟨t, fun z z' γ hγ => ?_⟩
  obtain ⟨u, rfl⟩ : z ∈ range j := by simpa using hγ 0
  obtain ⟨u', rfl⟩ : z' ∈ range j := by simpa using hγ 1
  choose γ' hγ' using hγ
  have hc' : Continuous γ' :=
    hj.continuous_iff.2 (by rw [show ⇑j ∘ γ' = γ from funext hγ']; exact γ.continuous)
  let δ : Path u u' :=
    ⟨⟨γ', hc'⟩, hj.injective ((hγ' 0).trans γ.source),
      hj.injective ((hγ' 1).trans γ.target)⟩
  have e1 : ar γ = F.map (ar δ) :=
    by
    change Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (δ.map j.continuous)
    congr 1; ext y; exact (hγ' y).symm
  have e2 : lp t (ar γ) = φ (End.of (p u ≫ ar δ ≫ Groupoid.inv (p u'))) :=
    by
    refine End.ext ?_
    change
      t (j u) ≫ ar γ ≫ Groupoid.inv (t (j u')) =
        θ ≫ F.map (p u ≫ ar δ ≫ Groupoid.inv (p u')) ≫ Groupoid.inv θ
    rw [e1, ht', ht']; exact conj_aux F θ _ _ _
  rw [e2]; exact hrange _

/--
**The subgroup carried by the pieces and paths** has at most as many generators as the pieces
together, and one for each path. Here the pieces have to be disjoint: the connecting paths
`t z` are chosen once for each piece. -/
theorem carrier [PathConnectedSpace Y] {ι ε : Type} [Fintype ι] [Fintype ε] (Q : ι → Set Y)
    (E : ε → unitInterval → Y) (hE : ∀ k, Continuous (E k)) (r : ι → ℕ)
    (hQ :
      ∀ k,
        Q k = ∅ ∨
          ∃ (P : Type) (_ : TopologicalSpace P) (j : C(P, Y)),
            IsEmbedding j ∧ range j = Q k ∧ Gen (r k) P)
    (hd : ∀ k l, k ≠ l → Disjoint (Q k) (Q l)) (x₀ : Y) :
    ∃ s : Finset (FundamentalGroup Y x₀),
      #s ≤ ∑ k, r k + Fintype.card ε ∧
        ∃ t : ∀ z : Y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk z,
          ∀ a,
            Car univ Q E a →
              ∀ z z' (γ : Path z z'),
                ⇑γ = a → lp t (ar γ) ∈ Subgroup.closure (s : Set (FundamentalGroup Y x₀)) :=
  by
  classical
  have h1 :
    ∀ k,
      ∃ s : Finset (FundamentalGroup Y x₀),
        #s ≤ r k ∧
          ∃ t : ∀ z : Y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk z,
            ∀ z z' (γ : Path z z'),
              (∀ y, γ y ∈ Q k) →
                lp t (ar γ) ∈ Subgroup.closure (s : Set (FundamentalGroup Y x₀)) :=
    fun k => by
    rcases hQ k with h | ⟨P, _, j, hj, h, hG⟩
    · exact
        ⟨∅, by simp, fun z => ar (PathConnectedSpace.somePath x₀ z), fun z z' γ hγ =>
          absurd (hγ 0) (by simp [h])⟩
    · rw [← h]; exact piece_gen j hj hG x₀
  choose s hs t ht using h1
  have h2 :
    ∀ z : Y,
      ∃ u : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk z,
        ∀ k, z ∈ Q k → u = t k z :=
    fun z => by
    by_cases hz : ∃ k, z ∈ Q k
    · obtain ⟨k, hk⟩ := hz
      refine ⟨t k z, fun l hl => ?_⟩
      by_cases hkl : k = l
      · rw [hkl]
      · exact absurd hl (disjoint_left.1 (hd k l hkl) hk)
    · exact ⟨ar (PathConnectedSpace.somePath x₀ z), fun k hk => absurd ⟨k, hk⟩ hz⟩
  choose u hu using h2
  let pe : ∀ k, Path (E k 0) (E k 1) := fun k => ⟨⟨E k, hE k⟩, rfl, rfl⟩
  let S : Finset (FundamentalGroup Y x₀) :=
    (Finset.univ.biUnion s) ∪ Finset.univ.image fun k => lp u (ar (pe k))
  refine ⟨S, ?_, u, fun a ha => ?_⟩
  · refine
      (Finset.card_union_le _ _).trans
        (add_le_add (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => hs k))
          (Finset.card_image_le.trans (by simp)))
  induction ha with
  | piece k a hac haQ =>
    rintro z z' γ rfl
    have e : lp u (ar γ) = lp (t k) (ar γ) := by
      rw [lp, lp, hu z k (by simpa using haQ 0), hu z' k (by simpa using haQ 1)]
    rw [e]
    refine Subgroup.closure_mono ?_ (ht k z z' γ haQ)
    exact
      Finset.coe_subset.2
        ((Finset.subset_biUnion_of_mem s (Finset.mem_univ k)).trans
          Finset.subset_union_left)
  | edge k =>
    intro z z' γ h
    obtain rfl : z = E k 0 := by rw [← h]; exact γ.source.symm
    obtain rfl : z' = E k 1 := by rw [← h]; exact γ.target.symm
    obtain rfl : γ = pe k := Path.ext h
    exact
      Subgroup.subset_closure
        (Finset.mem_coe.2
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  | comp a b hab ha hb iha ihb =>
    intro z z' γ h
    have hca : Continuous a := ha.cont hE
    have hcb : Continuous b := hb.cont hE
    obtain rfl : z = a 0 := by rw [← join_zero a b, ← h]; exact γ.source.symm
    obtain rfl : z' = b 1 := by rw [← join_one a b, ← h]; exact γ.target.symm
    let γ₁ : Path (a 0) (a 1) := ⟨⟨a, hca⟩, rfl, rfl⟩
    let γ₂ : Path (a 1) (b 1) := ⟨⟨b, hcb⟩, hab.symm, rfl⟩
    have e : γ = γ₁.trans γ₂ := by
      refine Path.ext ?_
      rw [h]; funext y
      rw [Path.trans_apply, join]
      split_ifs with h3
      · exact congrArg a (projIcc_of_mem _ _)
      · exact congrArg b (projIcc_of_mem _ _)
    rw [e, ar_trans, lp_comp]
    exact mul_mem (ihb _ _ γ₂ rfl) (iha _ _ γ₁ rfl)
  | htp a b ha hab iha =>
    intro z z' γ h
    have hca : Continuous a := ha.cont hE
    have h4 := hab.ends_eq
    obtain rfl : z = a 0 := by rw [← h4.1, ← h]; exact γ.source.symm
    obtain rfl : z' = a 1 := by rw [← h4.2, ← h]; exact γ.target.symm
    let γ₁ : Path (a 0) (a 1) := ⟨⟨a, hca⟩, rfl, rfl⟩
    have : ar γ = ar γ₁ :=
      (ar_eq
          (Hom.homotopic (S := univ) (B := {a 0}) (B' := {a 1}) (γ := γ₁) (γ' := γ)
            subset_rfl subset_rfl (by rw [h]; exact hab))).symm
    rw [this]; exact iha _ _ γ₁ rfl

/-! ## C5. The fundamental group of a circle -/

lemma gen_circle : Gen 1 (AddCircle (1 : ℝ)) :=
  by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine
    ⟨inferInstance, 0,
      {(AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))).symm (Multiplicative.ofAdd 1)},
      by simp, ?_⟩
  rw [Finset.coe_singleton, eq_top_iff]
  intro g _
  rw [← (AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))).symm_apply_apply g]
  generalize AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ)) g = n
  rw [Subgroup.mem_closure_singleton]
  refine ⟨Multiplicative.toAdd n, ?_⟩
  rw [← map_zpow, ← ofAdd_zsmul]; simp

/-- a circle is an embedded copy of `ℝ/ℤ` -/
lemma circle_emb [T2Space Y] {f : ℝ → Y} (hf : Continuous f) (hp : ∀ s, f (s + 1) = f s)
    (hi : ∀ s s', f s = f s' → ∃ m : ℤ, s' = s + m) :
    ∃ (P : Type) (_ : TopologicalSpace P) (j : C(P, Y)),
      IsEmbedding j ∧ range j = range f ∧ Gen 1 P :=
  by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hper : Function.Periodic f 1 := hp
  have hc : Continuous hper.lift := continuous_coinduced_dom.2 hf
  have hinj : Injective hper.lift := by
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | H s =>
      induction b using QuotientAddGroup.induction_on with
      | H s' =>
        intro h
        obtain ⟨m, rfl⟩ := hi s s' h
        exact
          (QuotientAddGroup.eq.2 ⟨m, by simp⟩ :
            (s : AddCircle (1 : ℝ)) = ((s + m : ℝ) : AddCircle (1 : ℝ)))
  refine
    ⟨AddCircle (1 : ℝ), inferInstance, ⟨hper.lift, hc⟩,
      (hc.isClosedEmbedding hinj).isEmbedding, ?_, gen_circle⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    induction a using QuotientAddGroup.induction_on with
    | H s => exact ⟨s, rfl⟩
  · rintro _ ⟨s, rfl⟩; exact ⟨(s : AddCircle (1 : ℝ)), rfl⟩

end
end MLC.SCov
