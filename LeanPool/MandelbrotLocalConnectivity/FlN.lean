/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlJ
public import LeanPool.MandelbrotLocalConnectivity.PbCA
public import LeanPool.MandelbrotLocalConnectivity.PlanarPairs
public import LeanPool.MandelbrotLocalConnectivity.RgI

/-!
# The bushes of `z² + c` satisfy `Bush` and `Flowers`

`notes-review/Bounds-blueprint.md`, package A6d.

*The picture:* "the component `Y_s` of `f^{-s}(𝔅)` at the bush `B_i` stays in the little filled
Julia set of the level before, which contains no other bush". *In Lean:* a **cage** (`Cage c P B
D`): `f` permutes the continua `B i`, `i ∈ ℤ/P`,
`0 ∈ B 0`; `B i ⊆ D i`, `D i` meets no other `B j`; and `D i`, `-D i` are disjoint and contain
`f⁻¹(D (i+1))` for `i ≠ 0`, `f⁻¹(D 1) ⊆ D 0`. From this alone, with `Yc s i` = the component of
`f^{-s}(⋃ B)` that contains `B i`:

* `Cage.sub_D`: `Yc s i ⊆ D i`; `Cage.img`: `f(Yc (s+1) i) = Yc s (i+1)`; `Cage.cut`: `Yc s i ∩
  f^{-s'}(⋃ B) = Yc s' i` for `s' ≤ s`; `f` is injective on `Yc s i` for `i ≠ 0`.
* `Cage.bush`: **`Bush` for every bush `B a`**, with `F = f^P`, `V = {G_c < 1}`.

`cage_first`, `cage_chain`: the bushes of a level `J` of a chain have a cage: `D i = f^i(Kn c (n
(J-1)))`, and `D 0 = ℂ` for `J = 1`. `bush_chain` (the bush of `0`), `bush_chain_all` (every
bush), `flowers_chain`, `petals_bush` (levels `1 ≤ J < N`): the instances.

General topology: `comp_onto` (a component of the preimage is mapped onto a component, for open
proper maps), `comp_full`, `full_iUnion`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.Fl
open MLC.FinOrb MLC.Delay MLC.HC MLC.Funnel MLC.CoverFacts

/-! ## Topology -/

/-- **a component of the preimage of a compact set is mapped onto a component** -/
theorem comp_onto {g : ℂ → ℂ} (hg : IsOpenMap g) (hp : IsProperMap g) {A : Set ℂ}
    (hA : IsCompact A) {x : ℂ} (hx : g x ∈ A) :
    g '' connectedComponentIn (g ⁻¹' A) x = connectedComponentIn A (g x) :=
  by
  have hc := hp.continuous
  refine
    Subset.antisymm
      ((isPreconnected_connectedComponentIn.image _
            hc.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hx))
        (image_subset_iff.2 (connectedComponentIn_subset _ _)))
      fun w hw => ?_
  by_contra hcon
  set Z := g ⁻¹' A with hZ
  have hZc : IsCompact Z := hp.isCompact_preimage hA
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZc
  have h1 : Disjoint (connectedComponent (⟨x, hx⟩ : Z)) {z : Z | g z = w} :=
    disjoint_left.2 fun z hz hz' =>
      hcon ⟨z, by rw [connectedComponentIn_eq_image (show x ∈ Z from hx)]; exact
          mem_image_of_mem _ hz, hz'⟩
  rw [connectedComponent_eq_iInter_isClopen] at h1
  have h2 : IsCompact {z : Z | g z = w} :=
    (isClosed_singleton.preimage (hc.comp continuous_subtypeVal)).isCompact
  obtain ⟨F, hFc, hFx, hF⟩ :
    ∃ F : Set Z, IsClopen F ∧ (⟨x, hx⟩ : Z) ∈ F ∧ ∀ z ∈ F, g z ≠ w :=
    by
    obtain ⟨T, hT⟩ :=
      h2.elim_finite_subfamily_closed
        (fun s : { s : Set Z // IsClopen s ∧ (⟨x, hx⟩ : Z) ∈ s } => (s : Set Z))
        (fun s => s.property.1.isClosed) h1.symm
    exact
      ⟨⋂ s ∈ T, (s : Set Z), isClopen_biInter_finset fun s _ => s.property.1,
        mem_iInter₂.2 fun s _ => s.property.2, fun z hz hzN => disjoint_left.1 hT hzN hz⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hFc.2
  have h3 : IsClosed (g '' (Subtype.val '' (Subtype.val ⁻¹' O : Set Z))) :=
    ((hFc.1.isCompact.image continuous_subtypeVal).image hc).isClosed
  obtain ⟨u, hu, ⟨v, hv, rfl⟩, hu'⟩ :=
    isPreconnected_connectedComponentIn (F := A) (x := g x) _ _ (hg O hO) h3.isOpen_compl
      (fun u hu =>
        by
        by_cases h : u ∈ g '' (Subtype.val '' (Subtype.val ⁻¹' O : Set Z))
        · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h; exact .inl ⟨z, hz, rfl⟩
        · exact .inr h)
      ⟨g x, mem_connectedComponentIn hx, x, hFx, rfl⟩
      ⟨w, hw, by rintro ⟨_, ⟨z, hz, rfl⟩, e⟩; exact hF z hz e⟩
  have huA : g v ∈ A := connectedComponentIn_subset _ _ hu
  exact hu' ⟨v, ⟨⟨v, huA⟩, hv, rfl⟩, rfl⟩

/-- a component of a full compact set is full -/
theorem comp_full {K : Set ℂ} (hK : IsCompact K) (hf : IsPreconnected Kᶜ) (x : ℂ) :
    IsPreconnected (connectedComponentIn K x)ᶜ :=
  by
  by_cases hx : x ∈ K
  swap; · rw [connectedComponentIn_eq_empty hx, compl_empty]; exact isPreconnected_univ
  have hX : IsCompact (connectedComponentIn K x) :=
    hK.of_isClosed_subset (Bd.closed_comp hK.isClosed) (connectedComponentIn_subset _ _)
  refine PlaneArcs.conn_of_unbounded hX fun v hv hb => ?_
  set X := connectedComponentIn K x with hXd
  set V := connectedComponentIn Xᶜ v
  have hvV : v ∈ V := mem_connectedComponentIn hv
  have hXK : X ⊆ K := connectedComponentIn_subset _ _
  have hVK : V ⊆ K := fun u hu => by
    by_contra huK
    have h1 : Kᶜ ⊆ V :=
      by
      rw [show V = connectedComponentIn Xᶜ u from connectedComponentIn_eq hu]
      exact hf.subset_connectedComponentIn huK (compl_subset_compl.2 hXK)
    exact
      NormedSpace.unbounded_univ ℝ ℂ
        ((hK.isBounded.union (hb.subset h1)).subset (by rw [union_compl_self]))
  obtain ⟨q, hq⟩ : (frontier V).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨v, hvV⟩, fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)⟩
  have hqX : q ∈ X := frontier_comp_subset hX.isClosed v hq
  have h2 : IsPreconnected (insert q V) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset (frontier_subset_closure hq) subset_closure)
  have h3 : insert q V ⊆ X :=
    by
    rw [hXd, connectedComponentIn_eq hqX]
    exact h2.subset_connectedComponentIn (mem_insert _ _) (insert_subset (hXK hqX) hVK)
  exact hv (h3 (mem_insert_of_mem _ hvV))

/--
a map that is injective and without critical points on a compact set is injective near it -/
lemma nhd_inj {G : ℂ → ℂ} (hG : Differentiable ℂ G) {A : Set ℂ} (hA : IsCompact A)
    (hi : InjOn G A) (hd : ∀ z ∈ A, deriv G z ≠ 0) : ∃ O, IsOpen O ∧ A ⊆ O ∧ InjOn G O :=
  by
  obtain ⟨t, h1, h2⟩ :=
    hi.exists_mem_nhdsSet hA (fun x _ => hG.continuous.continuousAt) fun x hx =>
      by
      obtain ⟨V, v1, v2, -, v3⟩ :=
        inj_near isOpen_univ hG.differentiableOn (mem_univ x) (hd x hx)
      exact ⟨V, v1.mem_nhds v2, v3⟩
  obtain ⟨O, o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 h1
  exact ⟨O, o1, o2, h2.mono o3⟩

/-! ## Cages -/

/-- A cycle of full compact sets in closed neighborhoods with controlled quadratic preimages. -/
structure Cage (c : ℂ) (P : ℕ) [NeZero P] (B D : ZMod P → Set ℂ) : Prop where
  cpt : ∀ i, IsCompact (B i)
  conn : ∀ i, IsConnected (B i)
  full : ∀ i, IsPreconnected (B i)ᶜ
  nontriv : ∀ i, (B i).Nontrivial
  img : ∀ i, f c '' B i = B (i + 1)
  zero : (0 : ℂ) ∈ B 0
  sub : ∀ i, B i ⊆ D i
  off : ∀ i j, i ≠ j → Disjoint (B i) (D j)
  clo : ∀ i, IsClosed (D i)
  pre0 : f c ⁻¹' D (0 + 1) ⊆ D 0
  pre : ∀ i, i ≠ 0 → ∀ z, f c z ∈ D (i + 1) → z ∈ D i ∨ -z ∈ D i
  neg : ∀ i, i ≠ 0 → ∀ z ∈ D i, -z ∉ D i

variable {c : ℂ} {P : ℕ} [NeZero P] {B D : ZMod P → Set ℂ}

/-- the component of `f^{-s}(⋃ B)` that contains `B i` -/
noncomputable def Yc (c : ℂ) (B : ZMod P → Set ℂ) (s : ℕ) (i : ZMod P) : Set ℂ :=
  connectedComponentIn ((f c)^[s] ⁻¹' ⋃ j, B j) ((f c)^[i.val] 0)

namespace Cage
variable (H : Cage c P B D)
include H

lemma iter_mem (l : ℕ) {i : ZMod P} {z : ℂ} (hz : z ∈ B i) : (f c)^[l] z ∈ B (i + l) := by
  induction l with
  | zero => simpa using hz
  | succ l ih => rw [iterate_succ_apply', Nat.cast_succ, ← add_assoc, ← H.img]; exact
      mem_image_of_mem _ ih

lemma pt (i : ZMod P) : (f c)^[i.val] 0 ∈ B i := by
  have := H.iter_mem i.val H.zero; rwa [zero_add, ZMod.natCast_zmod_val] at this

lemma b_pre (s : ℕ) (i : ZMod P) : B i ⊆ (f c)^[s] ⁻¹' ⋃ j, B j := fun _ hz =>
  mem_iUnion.2 ⟨_, H.iter_mem s hz⟩

lemma mono (s : ℕ) : (f c)^[s] ⁻¹' (⋃ j, B j) ⊆ (f c)^[s + 1] ⁻¹' ⋃ j, B j := fun z hz => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz
  rw [mem_preimage, iterate_succ_apply']; exact mem_iUnion.2 ⟨_, H.img j ▸ mem_image_of_mem _ hj⟩

lemma cpt' : IsCompact (⋃ j, B j) := isCompact_iUnion H.cpt
lemma cpt_s (s : ℕ) : IsCompact ((f c)^[s] ⁻¹' ⋃ j, B j) :=
  (Pb.proper_iter c s).isCompact_preimage H.cpt'
lemma disj {i j : ZMod P} (h : i ≠ j) : Disjoint (B i) (B j) := (H.off i j h).mono_right (H.sub j)

lemma ys_eq {s : ℕ} {i : ZMod P} {x : ℂ} (hx : x ∈ B i) :
    connectedComponentIn ((f c)^[s] ⁻¹' ⋃ j, B j) x = Yc c B s i :=
  connectedComponentIn_eq
    ((H.conn i).isPreconnected.subset_connectedComponentIn hx (H.b_pre s i) (H.pt i))

lemma b_sub (s : ℕ) (i : ZMod P) : B i ⊆ Yc c B s i :=
  (H.conn i).isPreconnected.subset_connectedComponentIn (H.pt i) (H.b_pre s i)
lemma cpt_y (s : ℕ) (i : ZMod P) : IsCompact (Yc c B s i) :=
  (H.cpt_s s).of_isClosed_subset (Bd.closed_comp (H.cpt_s s).isClosed)
    (connectedComponentIn_subset _ _)

/-- the components of `⋃ B` -/
lemma comp_b {i : ZMod P} {x : ℂ} (hx : x ∈ B i) :
    connectedComponentIn (⋃ j, B j) x = B i :=
  by
  have hm : x ∈ ⋃ j, B j := mem_iUnion.2 ⟨i, hx⟩
  refine
    Subset.antisymm ?_
      ((H.conn i).isPreconnected.subset_connectedComponentIn hx (subset_iUnion _ i))
  have h1 : IsClosed (⋃ j ∈ {j | j ≠ i}, B j) :=
    (toFinite _).isClosed_biUnion fun j _ => (H.cpt j).isClosed
  have hd : Disjoint (B i) (⋃ j ∈ {j | j ≠ i}, B j) :=
    disjoint_iUnion₂_right.2 fun j hj => H.disj (Ne.symm hj)
  refine
    (isPreconnected_iff_subset_of_disjoint_closed.1
          (isPreconnected_connectedComponentIn (F := ⋃ j, B j) (x := x)) _ _
          (H.cpt i).isClosed h1 (fun z hz => ?_)
          (by rw [hd.inter_eq, inter_empty])).resolve_right
      fun h => disjoint_left.1 hd hx (h (mem_connectedComponentIn hm))
  obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz)
  by_cases e : j = i
  · exact .inl (e ▸ hj)
  · exact .inr (mem_biUnion (s := {j | j ≠ i}) e hj)

lemma y_zero (i : ZMod P) : Yc c B 0 i = B i := H.comp_b (H.pt i)

/-- (Y-a), one step -/
lemma img_y (s : ℕ) (i : ZMod P) : f c '' Yc c B (s + 1) i = Yc c B s (i + 1) :=
  by
  have h1 : f c ((f c)^[i.val] 0) ∈ B (i + 1) := H.img i ▸ mem_image_of_mem _ (H.pt i)
  have h2 :=
    comp_onto (g := f c) (Pseudo.isOpenMap_iter c 1) (Height.isProperMap_f c) (H.cpt_s s)
      (H.b_pre s _ h1)
  rw [H.ys_eq h1] at h2
  exact h2

lemma img_iter (l s : ℕ) (i : ZMod P) :
    (f c)^[l] '' Yc c B (s + l) i = Yc c B s (i + l) := by
  induction l generalizing i with
  | zero => simp
  | succ l ih =>
    rw [iterate_succ, image_comp, ← add_assoc, H.img_y, ih, Nat.cast_succ]; congr 1;
    ring

/-- **the picture**: the components stay in the cage -/
theorem sub_D (s : ℕ) (i : ZMod P) : Yc c B s i ⊆ D i := by
  induction s generalizing i with
  | zero => rw [H.y_zero]; exact H.sub i
  | succ s
    ih =>
    have h1 : ∀ z ∈ Yc c B (s + 1) i, f c z ∈ D (i + 1) := fun z hz =>
      ih _ (H.img_y s i ▸ mem_image_of_mem _ hz)
    by_cases hi : i = 0
    · subst hi; exact fun z hz => H.pre0 (h1 z hz)
    · refine
        (isPreconnected_iff_subset_of_disjoint_closed.1
              (isPreconnected_connectedComponentIn (F := (f c)^[s + 1] ⁻¹' ⋃ j, B j) (x :=
                (f c)^[i.val] 0))
              _ (Neg.neg ⁻¹' D i) (H.clo i) ((H.clo i).preimage continuous_neg)
              (fun z hz => H.pre i hi z (h1 z hz)) ?_).resolve_right
          fun h => H.neg i hi _ (H.sub i (H.pt i)) (h (H.b_sub (s + 1) i (H.pt i)))
      exact eq_empty_of_forall_notMem fun z hz => H.neg i hi z hz.2.1 hz.2.2

lemma zero_y {s : ℕ} {i : ZMod P} (h : (0 : ℂ) ∈ Yc c B s i) : i = 0 := by
  by_contra hi; exact disjoint_left.1 (H.off 0 i (Ne.symm hi)) H.zero (H.sub_D s i h)

lemma inj_y {s : ℕ} {i : ZMod P} (hi : i ≠ 0) : InjOn (f c) (Yc c B s i) := fun x hx y hy e => by
  rcases Rg.f_sq.1 e with h | h
  · exact h
  · exact absurd (h ▸ H.sub_D s i hx) (H.neg i hi _ (H.sub_D s i hy))

/--
an iterate is injective, and without critical points, up to the passage through the index `0`
-/
lemma inj_iter (l s : ℕ) (i : ZMod P) (h : ∀ m < l, i + (m : ZMod P) ≠ 0) :
    InjOn (f c)^[l] (Yc c B (s + l) i) ∧ ∀ z ∈ Yc c B (s + l) i, deriv (f c)^[l] z ≠ 0 :=
  by
  refine ⟨?_, fun z hz => iter_deriv_ne fun m hm e => h m hm ?_⟩
  · induction l generalizing i with
    | zero => exact injOn_id _
    | succ l ih =>
      have h1 : i ≠ 0 := by simpa using h 0 (by omega)
      rw [iterate_succ, ← add_assoc]
      exact
        (ih (i + 1) fun m hm => by have := h (m + 1) (by omega); rwa [Nat.cast_succ,
            add_comm (m : ZMod P), ← add_assoc] at this).comp
          (H.inj_y h1) fun z hz => H.img_y _ _ ▸ mem_image_of_mem _ hz
  · obtain ⟨r, rfl⟩ : ∃ r, l = r + m := ⟨l - m, by omega⟩
    refine H.zero_y (s := s + r) ?_
    rw [← H.img_iter m, ← e, add_assoc]; exact mem_image_of_mem _ hz

lemma pre_y {s : ℕ} {i : ZMod P} {z : ℂ} (h : f c z ∈ Yc c B s (i + 1)) :
    z ∈ Yc c B (s + 1) i ∨ -z ∈ Yc c B (s + 1) i :=
  by
  rw [← H.img_y] at h
  obtain ⟨x, hx, e⟩ := h
  rcases Rg.f_sq.1 e with h | h
  · exact .inl (h ▸ hx)
  · exact .inr (h ▸ hx)

/-- the preimage of the component of the critical value is connected -/
lemma pre_y0 {s : ℕ} {z : ℂ} (h : f c z ∈ Yc c B s (0 + 1)) : z ∈ Yc c B (s + 1) 0 :=
  by
  have hc : f c 0 ∈ B (0 + 1) := H.img 0 ▸ mem_image_of_mem _ H.zero
  have h1 : IsPreconnected (f c ⁻¹' Yc c B s (0 + 1)) :=
    Rg.pre_conn isPreconnected_connectedComponentIn
      (by have := H.b_sub s _ hc; rwa [show f c 0 = c by simp [f]] at this)
  rw [← H.ys_eq H.zero]
  exact
    h1.subset_connectedComponentIn (H.b_sub s _ hc)
      (fun x (hx : f c x ∈ Yc c B s (0 + 1)) =>
        (connectedComponentIn_subset _ _ hx : f c x ∈ (f c)^[s] ⁻¹' ⋃ j, B j))
      h

/-- **(Y-b)**: `Yc s i` contains no other component of an earlier preimage -/
theorem cut {s' s : ℕ} (hs : s' ≤ s) {i : ZMod P} {z : ℂ} (hz : z ∈ Yc c B s i)
    (h : (f c)^[s'] z ∈ ⋃ j, B j) : z ∈ Yc c B s' i := by
  induction s' generalizing s i z with
  | zero =>
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rw [H.y_zero]
    by_cases e : j = i
    · exact e ▸ hj
    · exact absurd (H.sub_D s i hz) (disjoint_left.1 (H.off j i e) hj)
  | succ s' ih =>
    obtain ⟨s, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have h1 :=
      ih (s := s) (by omega) (i := i + 1) (z := f c z) (H.img_y s i ▸ mem_image_of_mem _ hz)
        h
    by_cases hi : i = 0
    · subst hi; exact H.pre_y0 h1
    · exact
        (H.pre_y h1).resolve_right fun h2 => H.neg i hi z (H.sub_D _ i hz) (H.sub_D _ i h2)

lemma y_mono {s s' : ℕ} (h : s ≤ s') (i : ZMod P) : Yc c B s i ⊆ Yc c B s' i :=
  connectedComponentIn_mono _
    (monotone_nat_of_le_succ (f := fun s => (f c)^[s] ⁻¹' ⋃ j, B j) H.mono h)

lemma full_s (s : ℕ) : IsPreconnected ((f c)^[s] ⁻¹' ⋃ j, B j)ᶜ := by
  induction s with
  | zero => exact Sides.full_iUnion H.cpt H.full fun i j => H.disj
  | succ s ih =>
    obtain ⟨R, hR⟩ := (H.cpt_s s).isBounded.subset_ball 0
    exact
      PlanarPairs.isPreconnected_preimage (a := c) (H.cpt_s s).isClosed.isOpen_compl ih
        (ρ := R) fun z hz h => absurd (mem_ball_zero_iff.1 (hR h)) (not_lt.2 hz)

/-- the components of `f^{-s}(⋃ B)` are mapped onto the `B j` -/
lemma comp_s (s : ℕ) {x : ℂ} (hx : x ∈ (f c)^[s] ⁻¹' ⋃ j, B j) :
    ∃ j, (f c)^[s] '' connectedComponentIn ((f c)^[s] ⁻¹' ⋃ j, B j) x = B j :=
  by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  exact
    ⟨j, by
      rw [comp_onto (Pseudo.isOpenMap_iter c s) (Pb.proper_iter c s) H.cpt' hx,
        H.comp_b hj]⟩

lemma fin_s (s : ℕ) :
    (connectedComponentIn ((f c)^[s] ⁻¹' ⋃ j, B j) '' ((f c)^[s] ⁻¹' ⋃ j, B j)).Finite :=
  by
  have h1 : ((f c)^[s] ⁻¹' range fun i : ZMod P => (f c)^[i.val] 0).Finite :=
    RayL.finite_pre c s (finite_range _)
  refine (h1.image (connectedComponentIn ((f c)^[s] ⁻¹' ⋃ j, B j))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj⟩ := H.comp_s s hx
  obtain ⟨z, hz, e⟩ :
    (f c)^[j.val] 0 ∈ (f c)^[s] '' connectedComponentIn ((f c)^[s] ⁻¹' ⋃ j, B j) x :=
    hj ▸ H.pt j
  exact ⟨z, ⟨j, e.symm⟩, (connectedComponentIn_eq hz).symm⟩

lemma gr {i : ZMod P} {z : ℂ} (hz : z ∈ B i) : Gr c z = 0 :=
  ArmWire.Gr_zero_of_inv one_pos H.cpt'
    (fun w hw => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨j + 1, H.img j ▸ mem_image_of_mem _ hj⟩)
    z (mem_iUnion.2 ⟨i, hz⟩)

/-- the critical point of `f^P` in the bush `B a` -/
lemma exists_crit (a : ZMod P) : ∃ c₀ ∈ B a, (f c)^[(-a).val] c₀ = 0 :=
  by
  have h := H.img_iter (-a).val 0 a
  have h1 : (0 : ℂ) ∈ Yc c B 0 (a + (-a).val) := by
    rw [H.y_zero, ZMod.natCast_zmod_val, add_neg_cancel]; exact H.zero
  rw [← h] at h1
  obtain ⟨x, hx, e⟩ := h1
  refine ⟨x, ?_, e⟩
  rw [← H.y_zero]
  exact
    H.cut (Nat.zero_le _) hx
      (mem_iUnion.2
        ⟨a, by
          -- `f^l` is injective on `Yc l a`, and `0` has a preimage in `B a`
          have h2 : ∀ (l : ℕ) (i : ZMod P), B (i + l) ⊆ (f c)^[l] '' B i := fun l => by
            induction l with
            | zero => intro i; simp
            | succ l ih =>
              intro i w hw
              rw [Nat.cast_succ, add_comm (l : ZMod P), ← add_assoc] at hw
              obtain ⟨u, hu, rfl⟩ := ih (i + 1) hw
              obtain ⟨v, hv, rfl⟩ := H.img i ▸ hu
              exact ⟨v, hv, by rw [iterate_succ_apply]⟩
          obtain ⟨y, hy, ey⟩ :=
            h2 (-a).val a (by rw [ZMod.natCast_zmod_val, add_neg_cancel]; exact H.zero)
          have h3 :=
            (H.inj_iter (-a).val 0 a fun m hm e => ?_).1 hx (H.b_sub _ a hy)
              (e.trans ey.symm)
          · exact h3 ▸ hy
          · have h4 : (m : ZMod P) = -a := by linear_combination e
            have h5 := congrArg ZMod.val h4
            rw [ZMod.val_natCast_of_lt (hm.trans (-a).val_lt)] at h5; omega⟩)

/-- **A6d.** Every bush of a cage satisfies `Bush`, for `F = f^P`. -/
theorem bush {a : ZMod P} {b₀ c₀ : ℂ} (hb : b₀ ∈ B a) (hc : c₀ ∈ B a) (hc' : (f c)^[(-a).val] c₀ =
    0) : Bush (f c)^[P] (Om c 0) (⋃ j, B j) b₀ c₀ := by
  have h0 : Gr c 0 = 0 := H.gr H.zero
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hd : ∀ k, Differentiable ℂ (f c)^[k] := fun k => (differentiable_f c).iterate k
  have hK : ∀ k, Kk (f c)^[P] (⋃ j, B j) k = (f c)^[P * k] ⁻¹' ⋃ j, B j := fun k => by rw [Kk,
      ← iterate_mul]
  have hY : ∀ k, Yk (f c)^[P] (⋃ j, B j) b₀ k = Yc c B (P * k) a := fun k => by rw [Yk,
      ← iterate_mul, H.ys_eq hb]
  have haP : a + (P : ZMod P) = a := by simp
  have hB : ∀ i : ZMod P, MapsTo (f c)^[P] (B i) (B i) := fun i z hz => by
      have := H.iter_mem P hz; rwa [show i + (P : ZMod P) = i by simp] at this
  have hV : ∀ z, z ∈ Om c 0 ↔ Gr c z < 1 := fun z => by rw [mem_Om, neg_zero, Real.rpow_zero]
  refine
    { entire := hd P, isOpen := isOpen_Om c 0, bdd := Om_bdd c 0, conn := fun k => ?_, pull :=
        fun z hz => ?_, cpt := H.cpt', sub := fun z hz => ?_, inv := fun z hz => ?_
      fin := fun k => by rw [hK]; exact H.fin_s _
      full := fun k x _ => by rw [hK]; exact comp_full (H.cpt_s _) (H.full_s _) x
      nontriv := fun k x hx => ?_
      critv := fun z _ h => ?_
      mem := mem_iUnion.2 ⟨a, hb⟩, binv := ?_, c_mem := ?_, img := fun k => ?_, step :=
          fun k => ?_, deg := fun k => ?_ }
  · have e : Uk (f c)^[P] (Om c 0) k = Om c (P * k : ℕ) := by rw [← Uk_poly c (P * k), Uk, Uk,
      iterate_mul]
    rw [e]; exact ⟨⟨0, by rw [mem_Om, h0]; positivity⟩, Om_conn h0 _⟩
  · have h1 : Gr c ((f c)^[P] z) < 1 := (hV _).1 hz
    rw [Gr_iter] at h1
    refine (hV z).2 (lt_of_le_of_lt ?_ h1)
    nlinarith [Gr_nonneg c z, one_le_pow₀ (M₀ := ℝ) (a := 2) (n := P) (by norm_num)]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact (hV _).2 (by rw [H.gr (hB j hj)]; exact one_pos)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz; exact mem_iUnion.2 ⟨j, hB j hj⟩
  · rw [hK] at hx ⊢
    obtain ⟨j, hj⟩ := H.comp_s _ hx
    have h1 : ((f c)^[P * k] '' connectedComponentIn ((f c)^[P * k] ⁻¹' ⋃ j, B j) x).Nontrivial :=
        hj ▸ H.nontriv j
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h2⟩ := h1
    exact ⟨u, hu, v, hv, fun e => h2 (e ▸ rfl)⟩
  · obtain ⟨i, hi, e⟩ : ∃ i < P, (f c)^[i] z = 0 := by by_contra! h1; exact iter_deriv_ne h1 h
    obtain ⟨r, hr⟩ : ∃ r, P = r + i := ⟨P - i, by omega⟩
    rw [show (f c)^[P] z = (f c)^[r] 0 by conv_lhs => rw [hr]
                                          rw [iterate_add_apply, e]]
    exact mem_iUnion.2 ⟨_, H.iter_mem r H.zero⟩
  · rw [hY, mul_zero, H.y_zero]; exact hB a hb
  · rw [hY, mul_zero, H.y_zero]; exact hc
  · rw [hY, hY, Nat.mul_succ, H.img_iter, haP]
  · rw [hY, hY, hK]
    exact Subset.antisymm (fun z hz => H.cut (Nat.mul_le_mul_left P (Nat.le_succ k)) hz.1 hz.2)
        fun z hz => ⟨H.y_mono (Nat.mul_le_mul_left P (Nat.le_succ k)) a hz,
        connectedComponentIn_subset _ _ hz⟩
  · -- `f^P = f^r ∘ f ∘ f^l`, where `f^l` maps `B a` to `B 0`
    set l := (-a).val with hl
    have hlP : l < P := (-a).val_lt
    have hla : a + (l : ZMod P) = 0 := by rw [hl, ZMod.natCast_zmod_val, add_neg_cancel]
    obtain ⟨r, hr⟩ : ∃ r, P = r + 1 + l := ⟨P - 1 - l, by omega⟩
    set s := P * k with hs
    have hs' : P * (k + 1) = s + r + 1 + l := by rw [Nat.mul_succ]; omega
    have e : ∀ z, (f c)^[P] z = (f c)^[r] (f c ((f c)^[l] z)) := fun z => by
      conv_lhs => rw [hr]
      rw [iterate_add_apply, iterate_succ_apply]
    obtain ⟨i1, i2⟩ := H.inj_iter l (s + r + 1) a fun m hm h => by
      have h4 : (m : ZMod P) = -a := by linear_combination h
      have h5 := congrArg ZMod.val h4
      rw [ZMod.val_natCast_of_lt (hm.trans hlP)] at h5; omega
    obtain ⟨j1, j2⟩ := H.inj_iter r s (0 + 1) fun m hm h => by
      have h4 : ((m + 1 : ℕ) : ZMod P) = 0 := by push_cast; linear_combination h
      exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h4)) (by omega)
    obtain ⟨M, m1, m2, m3⟩ := nhd_inj (hd l) (H.cpt_y _ _) i1 i2
    obtain ⟨M', n1, n2, n3⟩ := nhd_inj (hd r) (H.cpt_y _ _) j1 j2
    have hMd := fun z hz => Koebe.deriv_ne_zero_of_injOn m1 (hd l).differentiableOn m3 (a := z) hz
    have hMd' := fun z hz => Koebe.deriv_ne_zero_of_injOn n1 (hd r).differentiableOn n3 (a := z) hz
    have hf : Continuous (f c) := (differentiable_f c).continuous
    refine ⟨M ∩ (f c)^[l] ⁻¹' (f c ⁻¹' M'), m1.inter ((n1.preimage hf).preimage (hd
        l).continuous), fun z hz => ?_, fun w => ?_, ?_⟩
    · rw [hY, hs'] at hz
      refine ⟨m2 hz, n2 ?_⟩
      have h1 := H.img_iter l (s + r + 1) a ▸ mem_image_of_mem _ hz
      rw [hla] at h1
      exact H.img_y _ _ ▸ mem_image_of_mem _ h1
    · have h1 : InjOn (f c)^[l] {z ∈ M ∩ (f c)^[l] ⁻¹' (f c ⁻¹' M') | (f c)^[P] z = w} :=
        m3.mono fun z hz => hz.1.1
      rw [← h1.encard_image]
      rcases ((f c)^[l] '' {z ∈ M ∩ (f c)^[l] ⁻¹' (f c ⁻¹' M') | (f c)^[P] z =
          w}).eq_empty_or_nonempty with h2 | ⟨_, u, ⟨⟨-, hu⟩, hu'⟩, rfl⟩
      · rw [h2]; simp
      · refine (encard_le_encard (t := {(f c)^[l] u, -(f c)^[l] u}) ?_).trans ((encard_insert_le _
          _).trans (by rw [encard_singleton]; norm_num))
        rintro _ ⟨v, ⟨⟨-, hv⟩, hv'⟩, rfl⟩
        rw [e] at hu' hv'
        exact Rg.f_sq.1 (n3 hv hu (hv'.trans hu'.symm))
    · have hder : ∀ z, deriv (f c)^[P] z = deriv (f c)^[r] (f c ((f c)^[l] z)) * (2 * (f c)^[l]
        z * deriv (f c)^[l] z) := fun z => by
        rw [show (f c)^[P] = fun z => (f c)^[r] (f c ((f c)^[l] z)) from funext e]
        exact ((hd r _).hasDerivAt.comp z ((hda _).comp z (hd l z).hasDerivAt)).deriv
      ext z; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [hder] at h3
        have h4 := (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (hMd' _ h2))).resolve_right
            (hMd _ h1)
        have h5 : (f c)^[l] z = 0 := by simpa using h4
        exact m3 h1 (m2 (H.b_sub _ a hc)) (h5.trans hc'.symm)
      · rintro rfl
        refine ⟨⟨m2 (H.b_sub _ a hc), ?_⟩, by rw [hder, hc']; simp⟩
        rw [mem_preimage, hc', mem_preimage]
        exact n2 (H.b_sub _ _ (H.img 0 ▸ mem_image_of_mem _ H.zero))

/-- `Y_0` is the bush -/
lemma yk_zero {a : ZMod P} {b₀ : ℂ} (hb : b₀ ∈ B a) (F : ℂ → ℂ) :
    Yk F (⋃ j, B j) b₀ 0 = B a :=
  H.comp_b hb

end Cage

/-! ## The bushes of a chain -/

section
open MLC.Rg
open MLC.Tun (Kn)
open MLC.Nc (Chain)
variable {N J : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma chain_lt (C : Chain c N n t t' ρ y) {i j : ℕ} (h : i < j) (hj : j ≤ N) : n i < n j := by
  obtain ⟨y', K, S⟩ := exists_nst C; exact S.mono h hj

/-- `f` permutes, with indices modulo the period -/
lemma cast_cong {m : ℕ} [NeZero m] (i : ZMod m) : (i.val + 1) % m = (i + 1).val % m := by
  have h1 : (i + 1).val ≡ i.val + 1 [MOD m] := by rw [← ZMod.natCast_eq_natCast_iff]; simp
  exact h1.symm

lemma lit_iUnion (C : Chain c J n t t' ρ y) [NeZero (n (J - 1))] :
    PBw.Lit c (n J) = ⋃ i : ZMod (n (J - 1)), Bsh c (n (J - 1)) (n J) i.val :=
  by
  rw [lit_eq C]; ext z; simp only [mem_iUnion, Finset.mem_range, exists_prop]; constructor
  · rintro ⟨i, hi, hz⟩; exact ⟨(i : ZMod (n (J - 1))), by rwa [ZMod.val_natCast_of_lt hi]⟩
  · rintro ⟨i, hz⟩; exact ⟨_, i.val_lt, hz⟩

/--
**the bushes of a level have a cage**: the little sets of the level before, and the plane for the
first level
-/
theorem cage_chain (C : Chain c J n t t' ρ y) [NeZero (n (J - 1))] :
    ∃ D, Cage c (n (J - 1)) (fun i => Bsh c (n (J - 1)) (n J) i.val) D :=
  by
  have himg :
    ∀ i : ZMod (n (J - 1)),
      f c '' Bsh c (n (J - 1)) (n J) i.val = Bsh c (n (J - 1)) (n J) (i + 1).val :=
    fun i => by
    rw [bsh_img C, ← bsh_mod c _ _ (i.val + 1), ← bsh_mod c _ _ (i + 1).val, cast_cong]
  have hzero : (0 : ℂ) ∈ Bsh c (n (J - 1)) (n J) (0 : ZMod (n (J - 1))).val :=
    (bsh_zero C _).2 (by simp)
  rcases Nat.lt_or_ge J 2 with hJ | hJ
  · have hJ1 : J = 1 := by have := C.pos; omega
    have hP : n (J - 1) = 1 := by rw [hJ1]; exact C.zero
    have hs : ∀ i j : ZMod (n (J - 1)), i = j := fun i j =>
      ZMod.val_injective _ (by have := i.val_lt; have := j.val_lt; omega)
    exact
      ⟨fun _ => univ, fun i => (bsh_cont C _).1, fun i => (bsh_cont C _).2.1, fun i =>
        (bsh_cont C _).2.2.1, fun i => (bsh_cont C _).2.2.2, himg, hzero, fun _ =>
        subset_univ _, fun i j h => absurd (hs i j) h, fun _ => isClosed_univ, fun _ _ =>
        mem_univ _, fun i h => absurd (hs i 0) h, fun i h => absurd (hs i 0) h⟩
  · obtain ⟨-, -, hm, ⟨K, T⟩, -, h0, -⟩ := lvl_facts (chain_pred C hJ)
    have hD :
      ∀ i : ZMod (n (J - 1)),
        f c '' ((f c)^[i.val] '' Kn c (n (J - 1))) =
          (f c)^[(i + 1).val] '' Kn c (n (J - 1)) :=
      fun i => by
      rw [← image_comp, ← iterate_succ' (f c), Rg.image_mod T.cyc (i.val + 1),
        Rg.image_mod T.cyc (i + 1).val, cast_cong]
    refine
      ⟨fun i => (f c)^[i.val] '' Kn c (n (J - 1)), fun i => (bsh_cont C _).1, fun i =>
        (bsh_cont C _).2.1, fun i => (bsh_cont C _).2.2.1, fun i => (bsh_cont C _).2.2.2,
        himg, hzero, fun i => ?_, fun i j h => ?_, fun i => (T.cpt_i _).isClosed,
        fun z hz => ?_, fun i _ z hz => ?_, fun i hi z hz hz' => ?_⟩
    · have := bsh_sub C hJ i.val; rwa [Nat.mod_eq_of_lt i.val_lt] at this
    · refine disjoint_left.2 fun x hx hx' => h (ZMod.val_injective _ ?_)
      have := bsh_only C hJ j.val_lt ⟨x, hx, hx'⟩
      rwa [Nat.mod_eq_of_lt i.val_lt] at this
    · rw [mem_preimage, ← hD, ZMod.val_zero, iterate_zero, image_id] at hz
      rw [ZMod.val_zero, iterate_zero, image_id]
      obtain ⟨x, hx, e⟩ := hz
      rcases Rg.f_sq.1 e with rfl | rfl
      · exact hx
      · have := T.neg hx; rwa [neg_neg] at this
    · rw [← hD] at hz
      obtain ⟨x, hx, e⟩ := hz
      rcases Rg.f_sq.1 e with rfl | rfl
      · exact .inl hx
      · exact .inr hx
    · have h1 : 0 < i.val := Nat.pos_of_ne_zero fun h => hi ((ZMod.val_eq_zero i).1 h)
      have h2 := T.inj_f h1 i.val_lt hz hz' (Rg.f_neg z).symm
      have h3 : z = 0 := by linear_combination h2 / 2
      rw [h3] at hz
      have :=
        (T.meet 0 i.val h1 i.val_lt 0 (by rw [iterate_zero, image_id]; exact T.zero) hz).2
      rw [iter_add] at this; exact h0 _ this.symm

/--
**A6d: `Bush` for `z² + c`**, the bush that contains the critical point: `F = f^P`, `P = n (J-1)`,
`𝔅` = all little sets of period `n J`.
-/
theorem bush_chain (C : Chain c J n t t' ρ y) :
    Bush (f c)^[n (J - 1)] (Om c 0) (PBw.Lit c (n J)) 0 0 :=
  by
  have : NeZero (n (J - 1)) := ⟨(lvl_facts C).1.ne'⟩
  obtain ⟨D, H⟩ := cage_chain C
  rw [lit_iUnion C]
  exact H.bush H.zero H.zero (by simp)

/-- `Y_0` = the bush of the critical point -/
theorem yk_chain (C : Chain c J n t t' ρ y) (F : ℂ → ℂ) :
    Yk F (PBw.Lit c (n J)) 0 0 = Bsh c (n (J - 1)) (n J) 0 :=
  bsh_comp C ((bsh_zero C 0).2 (Nat.zero_mod _))

lemma pet_sub (C : Chain c N n t t' ρ y) (k : ℕ) :
    (f c)^[k] '' Kn c (n N) ⊆ Bsh c (n (N - 1)) (n N) k := fun _ hz =>
  (mem_bsh' C).2 ⟨k, rfl, hz⟩

/-- the bushes of an inner level are in those of an outer level -/
lemma bsh_nest (hJ : 1 ≤ J) (hN : J ≤ N) :
    Chain c N n t t' ρ y → ∀ k, Bsh c (n (N - 1)) (n N) k ⊆ Bsh c (n (J - 1)) (n J) k := by
  induction N, hN using Nat.le_induction with
  | base => exact fun _ _ => Subset.rfl
  | succ M hM ih =>
    intro C k
    have C' : Chain c M n t t' ρ y := chain_pred C (by omega)
    refine Subset.trans ?_ (ih C' k)
    have h1 := (bsh_sub C (by omega) k).trans (pet_sub C' _)
    rwa [show M + 1 - 1 = M by omega, ← bsh_mod c _ _ (k % n M),
      Nat.mod_mod_of_dvd _ (lvl_facts C').2.1, bsh_mod] at h1

/-- the first levels of a chain -/
lemma chain_le (hJ : 1 ≤ J) (hN : J ≤ N) : Chain c N n t t' ρ y → Chain c J n t t' ρ y := by
  induction N, hN using Nat.le_induction with
  | base => exact id
  | succ M hM ih => exact fun C => ih (chain_pred C (by omega))

variable {p : ℕ} [NeZero p]

/--
**A6d: `Flowers` for `z² + c`**: the bushes of level `N` in the bush of `0` of level `J < N`
-/
theorem flowers_chain (C : Chain c N n t t' ρ y) (hJ : 1 ≤ J) (hN : J < N)
    (hp : p * n (J - 1) = n (N - 1)) :
    Flowers (f c)^[n (J - 1)] (Yk (f c)^[n (J - 1)] (PBw.Lit c (n J)) 0 0) 0 p fun i =>
      Bsh c (n (N - 1)) (n N) (n (J - 1) * i.val) :=
  by
  have CJ := chain_le hJ hN.le C
  have hP : 0 < n (J - 1) := (lvl_facts CJ).1
  have hlt : ∀ i : ZMod p, n (J - 1) * i.val < n (N - 1) := fun i => by
    rw [← hp, mul_comm p]; exact Nat.mul_lt_mul_of_pos_left i.val_lt hP
  have himg :
    ∀ l k, (f c)^[l] '' Bsh c (n (N - 1)) (n N) k = Bsh c (n (N - 1)) (n N) (k + l) :=
    fun l => by
    induction l with
    | zero => intro k; simp
    | succ l ih => intro k; rw [iterate_succ', image_comp, ih, bsh_img C]; rfl
  rw [yk_chain CJ]
  refine
    { two_le := ?_, cpt := fun i => (bsh_cont C _).1, conn := fun i => (bsh_cont C _).2.1,
      full := fun i => (bsh_cont C _).2.2.1, nontriv := fun i => (bsh_cont C _).2.2.2
      disj := fun i j hij => bsh_disj C ?_, sub := fun i => ?_, cyc := fun i => ?_,
      crit := (bsh_zero C _).2 (by simp) }
  · have h1 : n (J - 1) < n (N - 1) := chain_lt C (by omega) (by omega)
    by_contra h2
    have h3 : p = 1 := by have := NeZero.ne p; omega
    rw [h3, one_mul] at hp; omega
  · rw [Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt j)]
    exact fun e => hij (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hP e))
  · refine (bsh_nest hJ hN.le C _).trans ?_
    rw [← bsh_mod c _ _ (n (J - 1) * i.val), Nat.mul_mod_right]
  · rw [himg, ← bsh_mod c _ _ (n (J - 1) * i.val + n (J - 1)), ←
      bsh_mod c _ _ (n (J - 1) * (i + 1).val)]
    congr 1
    have h2 :=
      (show (i.val + 1) ≡ (i + 1).val [MOD p] from cast_cong i).mul_left' (n (J - 1))
    rw [mul_comm (n (J - 1)) p, hp] at h2
    exact h2

/-- the petals, in the same bush -/
theorem petals_bush (C : Chain c N n t t' ρ y) (hJ : 1 ≤ J) (hN : J < N)
    (hp : p * n (J - 1) = n (N - 1)) :
    Petals (p := p) (f c)^[n (J - 1)] (Yk (f c)^[n (J - 1)] (PBw.Lit c (n J)) 0 0)
      (fun i => Bsh c (n (N - 1)) (n N) (n (J - 1) * i.val))
      (fun i => (f c)^[n (J - 1) * i.val] '' Kn c (n (N - 1))) 0 :=
  by
  have CJ := chain_le hJ hN.le C
  have C' := chain_pred C (by omega : 2 ≤ N)
  refine petals_chain C (by omega) (lvl_facts CJ).1 hp fun i => ?_
  rw [yk_chain CJ]
  refine (pet_sub C' _).trans ((bsh_nest hJ (by omega) C' _).trans ?_)
  rw [← bsh_mod c _ _ (n (J - 1) * i), Nat.mul_mod_right]
end
end MLC.Fl
