/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CovFactA

/-! # Generators of fundamental groups: gluing and homotopy

`vk`: if a space is the union of two open sets with path connected intersection, the loops in the
two sets generate the fundamental group (the easy half of the theorem of Seifert and van Kampen).
-/

@[expose] public section

open Set Filter Topology CategoryTheory unitInterval
open scoped Finset

namespace MLC.Punct
open MLC.CovF MLC.SCov
variable {X : Type} [TopologicalSpace X]

/-- the classes of paths from `x₀` to `x` that are, up to `H`, paths in `U` or in `V` -/
def Red (U V : Set X) {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) (x : X)
    (g : pt x₀ ⟶ pt x) : Prop :=
  ∃ c : Path x₀ x,
    (range c ⊆ U ∨ range c ⊆ V) ∧ (End.of (g ≫ inv (cl c)) : FundamentalGroup X x₀) ∈ H

lemma cl_symm {a b : X} (γ : Path a b) : cl γ.symm = inv (cl γ) := by
  rw [← Groupoid.inv_eq_inv]; rfl

lemma gr1 {C : Type} [Groupoid.{0} C] {a b c : C} (g : a ⟶ b) (s : b ⟶ c) (d : a ⟶ b)
    {u : a ⟶ c} (h : u = d ≫ s) : (g ≫ s) ≫ inv u = g ≫ inv d := by subst h; simp

lemma gr2 {C : Type} [Groupoid.{0} C] {a b : C} (g c q : a ⟶ b) {w : a ⟶ a}
    (h : w = c ≫ inv q) : (g ≫ inv c) ≫ w = g ≫ inv q := by subst h; simp

lemma mem_comp {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} {a b : pt x₀ ⟶ pt x₀}
    (ha : (End.of a : FundamentalGroup X x₀) ∈ H)
    (hb : (End.of b : FundamentalGroup X x₀) ∈ H) :
    (End.of (a ≫ b) : FundamentalGroup X x₀) ∈ H :=
  H.mul_mem hb ha

variable {U V : Set X} {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}

lemma Red.step (h0 : x₀ ∈ U ∩ V) (hc : IsPathConnected (U ∩ V))
    (hH :
      ∀ γ : Path x₀ x₀,
        range γ ⊆ U ∨ range γ ⊆ V → (End.of (cl γ) : FundamentalGroup X x₀) ∈ H)
    {x x' : X} {g : pt x₀ ⟶ pt x} (h : Red U V H x g) (s : Path x x')
    (hs : range s ⊆ U ∨ range s ⊆ V) : Red U V H x' (g ≫ cl s) :=
  by
  obtain ⟨c, hc1, hc2⟩ := h
  have same :
    ∀ W : Set X, (W = U ∨ W = V) → range c ⊆ W → range s ⊆ W → Red U V H x' (g ≫ cl s) :=
    fun W hW h1 h2 =>
    by
    refine
      ⟨c.trans s, ?_, by
        rwa [show (g ≫ cl s) ≫ inv (cl (c.trans s)) = g ≫ inv (cl c) from gr1 _ _ _ rfl]⟩
    have : range (c.trans s) ⊆ W := by rw [Path.trans_range]; exact union_subset h1 h2
    rcases hW with rfl | rfl
    exacts [Or.inl this, Or.inr this]
  have diff :
    ∀ W W' : Set X,
      (W = U ∨ W = V) →
        (W' = U ∨ W' = V) →
          U ∩ V ⊆ W →
            U ∩ V ⊆ W' → x ∈ U ∩ V → range c ⊆ W' → range s ⊆ W → Red U V H x' (g ≫ cl s) :=
    fun W W' hW hW' i1 i2 hx h1 h2 =>
    by
    obtain ⟨q, hq⟩ := hc.joinedIn x₀ h0 x hx
    have hq' : range q ⊆ U ∩ V := by rintro _ ⟨t, rfl⟩; exact hq t
    refine ⟨q.trans s, ?_, ?_⟩
    · have : range (q.trans s) ⊆ W := by rw [Path.trans_range]; exact union_subset (hq'.trans i1) h2
      rcases hW with rfl | rfl
      exacts [Or.inl this, Or.inr this]
    · have h3 : range (c.trans q.symm) ⊆ W' := by
        rw [Path.trans_range, Path.symm_range]
        exact union_subset h1 (hq'.trans i2)
      have h4 :=
        mem_comp hc2
          (hH (c.trans q.symm)
            (by rcases hW' with rfl | rfl; exacts [Or.inl h3, Or.inr h3]))
      rwa [show (g ≫ cl s) ≫ inv (cl (q.trans s)) = (g ≫ inv (cl c)) ≫ cl (c.trans q.symm)
          from (gr1 _ _ _ rfl).trans (gr2 g (cl c) (cl q) (by rw [cl_trans, cl_symm])).symm]
  have hxc : x ∈ range c := ⟨1, c.target⟩
  have hxs : x ∈ range s := ⟨0, s.source⟩
  rcases hc1 with h1 | h1 <;> rcases hs with h2 | h2
  · exact same U (Or.inl rfl) h1 h2
  · exact
      diff V U (Or.inr rfl) (Or.inl rfl) inter_subset_right inter_subset_left
        ⟨h1 hxc, h2 hxs⟩ h1 h2
  · exact
      diff U V (Or.inl rfl) (Or.inr rfl) inter_subset_left inter_subset_right
        ⟨h2 hxs, h1 hxc⟩ h1 h2
  · exact same V (Or.inr rfl) h1 h2

/-- **The loops in `U` and in `V` generate** -/
theorem vk (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (h0 : x₀ ∈ U ∩ V)
    (hc : IsPathConnected (U ∩ V))
    (hH :
      ∀ γ : Path x₀ x₀,
        range γ ⊆ U ∨ range γ ⊆ V → (End.of (cl γ) : FundamentalGroup X x₀) ∈ H) :
    H = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨g⟩ := g
  obtain ⟨γ, rfl⟩ := cl_surj g
  obtain ⟨t, t0, tm, ⟨N, hN⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun b : Bool =>
      γ ⁻¹' (if b then U else V))
      (fun b => by cases b; exacts [hV.preimage γ.continuous, hU.preimage γ.continuous])
      (fun s _ => by
        rcases (hUV ▸ mem_univ (γ s) : γ s ∈ U ∪ V) with h | h
        · exact mem_iUnion.2 ⟨true, by simpa using h⟩
        · exact mem_iUnion.2 ⟨false, by simpa using h⟩)
  have hR : ∀ n, Red U V H (γ (t n)) (cl (ini γ (t n))) := fun n => by
    induction n with
    |
      zero =>
      refine ⟨ini γ (t 0), Or.inl ?_, by rw [IsIso.hom_inv_id]; exact H.one_mem⟩
      rintro _ ⟨s, rfl⟩
      have : ini γ (t 0) s = x₀ := by simp [ini, Path.subpath, t0]
      rw [this]; exact h0.1
    | succ n ih =>
      rw [ini_trans γ (t n) (t (n + 1))]
      refine ih.step h0 hc hH _ ?_
      obtain ⟨b, hb⟩ := ht n
      rw [Path.range_subpath_of_le _ _ _ (tm n.le_succ), image_subset_iff, image_subset_iff]
      cases b
      exacts [Or.inr (by simpa using hb), Or.inl (by simpa using hb)]
  have key :
    ∀ (x' : X) (_ : x' = x₀) (δ : Path x₀ x'),
      (∀ s, δ s = γ s) → Red U V H x' (cl δ) → Red U V H x₀ (cl γ) :=
    by rintro x' rfl δ h h'; rwa [show δ = γ from Path.ext (funext h)] at h'
  obtain ⟨c, h1, h2⟩ :=
    key _ (by rw [hN N le_rfl]; exact γ.target) _
      (fun s => by simp [ini, Path.subpath, hN N le_rfl]) (hR N)
  have := mem_comp h2 (hH c h1)
  simpa using this

/-- generators at a given base point -/
lemma gen_at {r : ℕ} (h : Gen r X) (x : X) :
    ∃ s : Finset (FundamentalGroup X x),
      #s ≤ r ∧ Subgroup.closure (s : Set (FundamentalGroup X x)) = ⊤ :=
  by
  classical
  obtain ⟨_, y, s, hs, hs'⟩ := h
  let e : FundamentalGroup X y ≃* FundamentalGroup X x :=
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  refine ⟨s.image e, Finset.card_image_le.trans hs, ?_⟩
  have h1 := congrArg (Subgroup.map e.toMonoidHom) hs'
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.2 e.surjective] at h1
  rw [Finset.coe_image]; exact h1

/-- a loop in a subset, as a loop of the subspace -/
lemma loop_mem {A B : Set X} (hAB : A ⊆ B) {x₀ : X} (hA : x₀ ∈ A)
    {s : Finset (FundamentalGroup A ⟨x₀, hA⟩)}
    (hs : Subgroup.closure (s : Set (FundamentalGroup A ⟨x₀, hA⟩)) = ⊤)
    {H : Subgroup (FundamentalGroup B ⟨x₀, hAB hA⟩)}
    (hH :
      ∀ g ∈ s,
        FundamentalGroup.map ⟨inclusion hAB, continuous_inclusion hAB⟩ ⟨x₀, hA⟩ g ∈ H)
    (γ : Path (⟨x₀, hAB hA⟩ : B) ⟨x₀, hAB hA⟩) (hγ : ∀ t, (γ t : X) ∈ A) :
    (End.of (cl γ) : FundamentalGroup B ⟨x₀, hAB hA⟩) ∈ H :=
  by
  let δ : Path (⟨x₀, hA⟩ : A) ⟨x₀, hA⟩ :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩, by simp, by simp⟩
  have h1 :
    (⊤ : Subgroup (FundamentalGroup A ⟨x₀, hA⟩)) ≤
      H.comap (FundamentalGroup.map ⟨inclusion hAB, continuous_inclusion hAB⟩ ⟨x₀, hA⟩) :=
    by rw [← hs, Subgroup.closure_le]; exact hH
  exact h1 (Subgroup.mem_top (End.of (cl δ)))

/-- **Gluing** -/
theorem gen_union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hc : IsPathConnected (A ∩ B)) {r s : ℕ} (h1 : Gen r A) (h2 : Gen s B) :
    Gen (r + s) ↥(A ∪ B) := by
  classical
  obtain ⟨x₀, ha, hb⟩ := hc.nonempty
  have hpc : PathConnectedSpace ↥(A ∪ B) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((isPathConnected_iff_pathConnectedSpace.2 h1.1).union
        (isPathConnected_iff_pathConnectedSpace.2 h2.1) ⟨x₀, ha, hb⟩)
  obtain ⟨S, hS, hS'⟩ := gen_at h1 ⟨x₀, ha⟩
  obtain ⟨T, hT, hT'⟩ := gen_at h2 ⟨x₀, hb⟩
  let i :=
    FundamentalGroup.map
      (⟨inclusion subset_union_left, continuous_inclusion subset_union_left⟩ :
        C(A, ↥(A ∪ B)))
      ⟨x₀, ha⟩
  let j :=
    FundamentalGroup.map
      (⟨inclusion subset_union_right, continuous_inclusion subset_union_right⟩ :
        C(B, ↥(A ∪ B)))
      ⟨x₀, hb⟩
  refine
    ⟨hpc, ⟨x₀, Or.inl ha⟩, S.image i ∪ T.image j,
      (Finset.card_union_le _ _).trans
        (add_le_add (Finset.card_image_le.trans hS) (Finset.card_image_le.trans hT)),
      ?_⟩
  refine
    vk (U := Subtype.val ⁻¹' A) (V := Subtype.val ⁻¹' B)
      (hA.preimage continuous_subtypeVal) (hB.preimage continuous_subtypeVal)
      (eq_univ_of_forall fun x => x.property) ⟨ha, hb⟩
      (hc.preimage_coe (inter_subset_left.trans subset_union_left)) fun γ hγ => ?_
  rcases hγ with hγ | hγ
  · exact
      loop_mem subset_union_left ha hS'
        (fun g hg =>
          Subgroup.subset_closure
            (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem i hg))))
        γ fun t => hγ ⟨t, rfl⟩
  · exact
      loop_mem subset_union_right hb hT'
        (fun g hg =>
          Subgroup.subset_closure
            (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem j hg))))
        γ fun t => hγ ⟨t, rfl⟩

end MLC.Punct
