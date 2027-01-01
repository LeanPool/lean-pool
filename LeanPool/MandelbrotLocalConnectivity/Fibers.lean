/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Sides
public import LeanPool.MandelbrotLocalConnectivity.Crossing
public import LeanPool.MandelbrotLocalConnectivity.PrimModel
public import LeanPool.MandelbrotLocalConnectivity.Reduction
public import LeanPool.MandelbrotLocalConnectivity.NoTwins
public import LeanPool.MandelbrotLocalConnectivity.Assembly

/-! # Fibers and small copies ([Jas26a, Appendix B]; the field `fiber` of `Accepted`)

* `lemma_B_16`: [Jas26a, Lemma B.16] for a family of simple tunings (Definition B.1 is
  `SimpleTuning`).
* `fiber_of_accepted`: the field `fiber` of `Accepted`, for any `T : TuningData`; `fiber_open`:
  the same with neighborhoods open in `M` (hypothesis `hB16` of `Quad.corollary_10_1`).

No NEW hypothesis is used. The accepted ones are `ExtMap`, `Rays`, "`M` is connected", `SchFacts`,
`Copies` or `TuningImage`, `McMullen81` or `NonRep`, the field `level_mem` of `Accepted`, and, for
open neighborhoods only, `Janiszewski` and `StarFact`.

THE PROOF IS NOT THE PAPER'S. The paper shows `F(τ(c)) ⊂ τ(M)` with the rational lamination of the
center (Lemmas B.4 to B.14, from Inou-Kiwi). Here Milnor's description of a small copy is used
instead [Mil00b, Section 8]: `c` is in the copy iff `c` is in
the wake and the orbit of `c` under `f_c^n` stays in a closed region bounded by four rational
dynamic rays. On a connected set of parameters with only repelling cycles and infinite critical
orbit, these rays move continuously and the orbit
never meets them, so the condition holds at all points of the set or at none (`stay`,
`copy_stable`). The set of points not separated from `c` is connected (`rfiber_conn`, proved) and
consists of such parameters (`rfiber_sub`), so it lies in the copy.
Propositions B.8, B.11, Lemma B.12 and the equality in Proposition B.15 are not needed and are not
proved here.

NO CIRCULARITY: triviality of fibers is assumed only for parameters with a non-repelling cycle and
for Misiurewicz parameters (`SchFacts`, `NonRep`), never for the point `c` under consideration. -/

@[expose] public section

section
open Set Filter Topology Metric
open MLC.Pseudo (closure_comp conn_ext compl_comp_preconn)
open MLC.Crossing (ExtMap rayG cut)

namespace MLC.Fib

/-! ## 1. Cutting a continuum by closed sets that meet it in one point -/

/-- A closed piece of a connected set that meets the closed rest in one point is connected.
-/
lemma conn_of_cut {K A B : Set ℂ} {v : ℂ} (hK : IsPreconnected K) (hA : IsClosed A)
    (hB : IsClosed B) (h : K = A ∪ B) (hv : A ∩ B = { v }) : IsPreconnected A :=
  by
  have hvA : v ∈ A := (hv.symm.subset rfl).1
  have key :
    ∀ t t' : Set ℂ,
      IsClosed t →
        IsClosed t' → A ⊆ t ∪ t' → (A ∩ t').Nonempty → v ∈ t → (A ∩ (t ∩ t')).Nonempty :=
    by
    intro t t' ht ht' hs hn hvt
    obtain ⟨w, hw, hw1, hw2⟩ :=
      isPreconnected_closed_iff.1 hK ((A ∩ t) ∪ B) (A ∩ t') ((hA.inter ht).union hB)
        (hA.inter ht')
        (by
          rw [h]; rintro x (hx | hx)
          · rcases hs hx with h1 | h1
            exacts [Or.inl (Or.inl ⟨hx, h1⟩), Or.inr ⟨hx, h1⟩]
          · exact Or.inl (Or.inr hx))
        ⟨v, h ▸ Or.inl hvA, Or.inl ⟨hvA, hvt⟩⟩
        (hn.mono fun x hx => ⟨h ▸ Or.inl (And.left hx), hx⟩)
    refine ⟨w, hw2.1, ?_, hw2.2⟩
    rcases hw1 with h1 | h1
    · exact h1.2
    · have : w ∈ ({ v } : Set ℂ) := hv ▸ ⟨hw2.1, h1⟩
      rw [mem_singleton_iff.1 this]; exact hvt
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hs hn hn'
  rcases hs hvA with h1 | h1
  · exact key t t' ht ht' hs hn' h1
  · rw [inter_comm t t']; exact key t' t ht' ht (by rwa [union_comm]) hn h1

/--
`L` is a closed set that meets `M` exactly in `v`; the only property of a ray pair that is needed.
-/
def Line (L : Set ℂ) (v : ℂ) : Prop :=
  IsClosed L ∧ M ∩ L = { v }

/-- the closed side of `L` that contains `c` -/
noncomputable def side (L : Set ℂ) (c : ℂ) : Set ℂ := connectedComponentIn Lᶜ c ∪ L

lemma isClosed_side {L : Set ℂ} (hL : IsClosed L) (c : ℂ) : IsClosed (side L c) := by
  refine isClosed_of_closure_subset ?_
  rw [side, closure_union, hL.closure_eq]
  exact union_subset (closure_comp hL c) subset_union_right

lemma cut_conn {K L : Set ℂ} {v c : ℂ} (hKM : K ⊆ M) (hK : IsPreconnected K)
    (hKc : IsClosed K) (hL : Line L v) (hc : c ∈ K) : IsPreconnected (K ∩ side L c) :=
  by
  have hKL : ∀ x ∈ K, x ∈ L → x = v := fun x hx h =>
    by
    have : x ∈ M ∩ L := ⟨hKM hx, h⟩
    rw [hL.2] at this; exact this
  by_cases hv : v ∈ K
  · have hvL : v ∈ L := (hL.2.symm.subset rfl).2
    refine
      conn_of_cut (B := K \ connectedComponentIn Lᶜ c) (v := v) hK
        (hKc.inter (isClosed_side hL.1 c))
        (hKc.sdiff hL.1.isOpen_compl.connectedComponentIn) ?_ ?_
    · ext x; simp only [side, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    · ext x; simp only [side, mem_union, mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2 | h2⟩, h3⟩
        exacts [absurd h2 h3.2, hKL x h1 h2]
      · rintro rfl
        exact ⟨⟨hv, Or.inr hvL⟩, hv, fun h => connectedComponentIn_subset _ _ h hvL⟩
  · have h1 : K ⊆ connectedComponentIn Lᶜ c :=
      hK.subset_connectedComponentIn hc fun x hx h => hv (hKL x hx h ▸ hx)
    have h2 : K ⊆ side L c := h1.trans subset_union_left
    rwa [inter_eq_left.2 h2]

section
variable (hM : IsConnected M) {c : ℂ} (hc : c ∈ M)
include hM hc

lemma sides_conn {ι : Type*} (s : Finset ι) (L : ι → Set ℂ) (v : ι → ℂ)
    (h : ∀ i ∈ s, Line (L i) (v i) ∧ c ∉ L i) :
    IsPreconnected (M ∩ ⋂ i ∈ s, side (L i) c) ∧ IsClosed (M ∩ ⋂ i ∈ s, side (L i) c) := by
  classical
    induction s using Finset.induction_on with
  | empty => simpa using ⟨hM.isPreconnected, isClosed_M⟩
  | insert i s hi
    ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨h3, -⟩ := h i (Finset.mem_insert_self _ _)
    have e :
      M ∩ ⋂ j ∈ insert i s, side (L j) c = (M ∩ ⋂ j ∈ s, side (L j) c) ∩ side (L i) c := by
      rw [Finset.set_biInter_insert]; ext x; simp only [mem_inter_iff]; tauto
    rw [e]
    refine
      ⟨cut_conn inter_subset_left h1 h2 h3 ⟨hc, mem_iInter₂.2 fun j hj => Or.inl ?_⟩,
        h2.inter (isClosed_side h3.1 c)⟩
    exact mem_connectedComponentIn (h j (Finset.mem_insert_of_mem hj)).2

/--
**"Trivial fiber implies local connectivity"** [Sch04, Prop. 3.5], proved: if each other point of
`M` is separated from `c` by a line that avoids both, then `c` has arbitrarily small connected
neighborhoods in `M`
(finite intersections of closed sides; closed sides stay connected because a line meets `M` in one
point only).
-/
theorem lcAt_of_lines (h : ∀ y ∈ M, y ≠ c → ∃ L v, Line L v ∧ c ∉ L ∧ y ∉ side L c) :
    LCAt ⟨c, hc⟩ := by
  classical
  intro U hU
  obtain ⟨W, hW, hcW, hWU⟩ : ∃ W : Set ℂ, IsOpen W ∧ c ∈ W ∧ ∀ x : M, (x : ℂ) ∈ W → x ∈ U :=
    by
    obtain ⟨t, ht, h2⟩ := mem_nhds_subtype _ _ _ |>.1 hU
    obtain ⟨W, h3, h4, h5⟩ := _root_.mem_nhds_iff.1 ht
    exact ⟨W, h4, h5, fun x hx => h2 (h3 hx)⟩
  choose! L v h1 h2 h3 using h
  have hK : IsCompact (M \ W) := isCompact_M.diff hW
  obtain ⟨s, hs, hs'⟩ :=
    hK.elim_nhds_subcover (fun y => (side (L y) c)ᶜ) fun y hy =>
      (isClosed_side (h1 y hy.1 fun e => hy.2 (e ▸ hcW)).1 c).isOpen_compl.mem_nhds
        (h3 y hy.1 fun e => hy.2 (e ▸ hcW))
  have hsc : ∀ y ∈ s, Line (L y) (v y) ∧ c ∉ L y := fun y hy =>
    have hne : y ≠ c := fun e => (hs y hy).2 (e ▸ hcW)
    ⟨h1 y (hs y hy).1 hne, h2 y (hs y hy).1 hne⟩
  obtain ⟨k1, -⟩ := sides_conn hM hc s L v hsc
  refine
    ⟨Subtype.val ⁻¹' (M ∩ ⋂ i ∈ s, side (L i) c), ?_, fun x hx => hWU x ?_,
      ⟨⟨c, hc⟩, hc,
        mem_iInter₂.2 fun y hy => Or.inl (mem_connectedComponentIn (hsc y hy).2)⟩,
      ?_⟩
  · have h4 : (⋂ y ∈ s, connectedComponentIn (L y)ᶜ c) ∈ 𝓝 c :=
      (Filter.biInter_finset_mem s).2 fun y hy =>
        ((hsc y hy).1.1.isOpen_compl.connectedComponentIn).mem_nhds
          (mem_connectedComponentIn (hsc y hy).2)
    refine
      mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds h4) fun x hx =>
        ⟨x.property, ?_⟩
    exact mem_iInter₂.2 fun y hy => Or.inl (mem_iInter₂.1 hx y hy)
  · by_contra hxW
    obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (hs' ⟨x.property, hxW⟩)
    exact hy' (mem_iInter₂.1 hx.2 y hy)
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, ←
      inter_assoc, inter_self]
    exact k1

/-- The points of `M` that no line of a given family separates from `c` form a connected set. -/
theorem fiber_conn (𝓛 : Set (Set ℂ)) (h𝓛 : ∀ L ∈ 𝓛, c ∉ L ∧ ∃ v, Line L v) : IsPreconnected (M ∩ ⋂
    L ∈ 𝓛, side L c) := by
  classical
  choose! hcL v hv using h𝓛
  have hcl : ∀ L : 𝓛, IsClosed (M ∩ side L c) := fun L => isClosed_M.inter (isClosed_side (hv L
      L.property).1 c)
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro t t' ht ht' hs hd
  set F := M ∩ ⋂ L ∈ 𝓛, side L c with hF
  have hFc : IsCompact F := isCompact_M.of_isClosed_subset (isClosed_M.inter (isClosed_biInter fun
      L hL => isClosed_side (hv L hL).1 c)) inter_subset_left
  have hdis : Disjoint (F ∩ t) (F ∩ t') := by
    rw [Set.disjoint_iff_inter_eq_empty, ← hd]; ext x; simp only [mem_inter_iff]; tauto
  obtain ⟨O, O', hO, hO', h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact (hFc.inter_right ht)
      (hFc.inter_right ht') hdis
  -- finitely many sides suffice to stay in `O ∪ O'`
  obtain ⟨s, hs'⟩ : ∃ s : Finset 𝓛, (M ∩ ⋂ L ∈ s, side (L : Set ℂ) c) ⊆ O ∪ O' := by
    have h4 : (M \ (O ∪ O')) ∩ ⋂ L : 𝓛, side (L : Set ℂ) c = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hx1, hx2⟩, hx3⟩
      have hxF : x ∈ F := ⟨hx1, mem_iInter₂.2 fun L hL => mem_iInter.1 hx3 ⟨L, hL⟩⟩
      rcases hs hxF with h | h
      exacts [hx2 (Or.inl (h1 ⟨hxF, h⟩)), hx2 (Or.inr (h2 ⟨hxF, h⟩))]
    obtain ⟨s, h5⟩ := (isCompact_M.diff (hO.union hO')).elim_finite_subfamily_closed (fun L : 𝓛 =>
        side (L : Set ℂ) c) (fun L => isClosed_side (hv L L.property).1 c)
        (Set.disjoint_iff_inter_eq_empty.2 h4)
    refine ⟨s, fun x hx => ?_⟩
    by_contra h6
    exact Set.disjoint_left.1 h5 ⟨hx.1, h6⟩ hx.2
  obtain ⟨k1, -⟩ := sides_conn hM hc s (fun L : 𝓛 => (L : Set ℂ)) (fun L => v L) fun L _ => ⟨hv L
      L.property, hcL L L.property⟩
  have hFs : F ⊆ M ∩ ⋂ L ∈ s, side (L : Set ℂ) c := fun x hx => ⟨hx.1, mem_iInter₂.2 fun L _ =>
      mem_iInter₂.1 hx.2 L L.property⟩
  have hOO : M ∩ (⋂ L ∈ s, side (L : Set ℂ) c) ∩ (O ∩ O') = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.1 h3, inter_empty]
  rcases (isPreconnected_iff_subset_of_disjoint.1 k1) O O' hO hO' hs' hOO with h | h
  · left; intro x hx
    rcases hs hx with h6 | h6
    · exact h6
    · exact absurd (h2 ⟨hx, h6⟩) fun h7 => Set.disjoint_left.1 h3 (h (hFs hx)) h7
  · right; intro x hx
    rcases hs hx with h6 | h6
    · exact absurd (h1 ⟨hx, h6⟩) fun h7 => Set.disjoint_left.1 h3 h7 (h (hFs hx))
    · exact h6

end
end MLC.Fib
end

section
open Set Filter Topology Metric
open MLC.Pseudo (closure_comp conn_ext compl_comp_preconn)

namespace MLC.Fib

/-! ## 2. The open version -/

section
variable (hJ : Janiszewski) (hM : IsConnected M) (hMc : IsPreconnected (Mᶜ : Set ℂ)) {c : ℂ}
  (hc : c ∈ M) {L : ℂ → Set ℂ}
include hJ hM hMc hc

omit hc in
/-- the inductive step of `open_conn`: all the points `v` lie inside, so that the outer sides are
pairwise disjoint -/
lemma open_step {F : Finset ℂ} (hF : F.Nontrivial) (hL : ∀ v ∈ F, Line (L v) v ∧ c ∉ L v ∧
    IsConnected (L v)) (hd : ∀ v ∈ F, ∀ u ∈ F, u ≠ v → Disjoint (L v) (L u))
    (hin : ∀ v ∈ F, ∀ u ∈ F, u ≠ v → v ∈ connectedComponentIn (L u)ᶜ c)
    (ih : ∀ v ∈ F, IsPreconnected (M ∩ ⋂ u ∈ F.erase v, connectedComponentIn (L u)ᶜ c)) :
    IsPreconnected (M ∩ ⋂ u ∈ F, connectedComponentIn (L u)ᶜ c) := by
  classical
  set D : ℂ → Set ℂ := fun u => connectedComponentIn (L u)ᶜ c with hD
  have hDo : ∀ u ∈ F, IsOpen (D u) := fun u hu => (hL u hu).1.1.isOpen_compl.connectedComponentIn
  have hvL : ∀ v ∈ F, v ∈ M ∧ v ∈ L v := fun v hv => (hL v hv).1.2.symm.subset rfl
  have hvD : ∀ v ∈ F, v ∉ D v := fun v hv h => connectedComponentIn_subset _ _ h (hvL v hv).2
  -- the outer sides
  have hout : ∀ v ∈ F, ∀ u ∈ F, u ≠ v → (D v)ᶜ ⊆ D u := fun v hv u hu huv => by
    have h1 : L u ⊆ D v := by
      rw [hD]; simp only
      rw [connectedComponentIn_eq (hin u hu v hv huv.symm)]
      exact (hL u hu).2.2.isPreconnected.subset_connectedComponentIn (hvL u hu).2 (hd u hu v hv
          huv.symm).subset_compl_right
    have h2 : IsPreconnected (D v)ᶜ := compl_comp_preconn (hL v hv).1.1 (hL v hv).2.2 c
    have h3 := h2.subset_connectedComponentIn (F := (L u)ᶜ) (hvD v hv) fun x hx hxu => hx (h1 hxu)
    rwa [← connectedComponentIn_eq (hin v hv u hu huv)] at h3
  set N : ℂ → Set ℂ := fun v => M \ D v with hN
  have hNc : ∀ v ∈ F, IsPreconnected (N v) := fun v hv => by
    refine conn_of_cut (K := M) (B := M ∩ side (L v) c) (v := v) hM.isPreconnected
        (isClosed_M.sdiff (hDo v hv)) (isClosed_M.inter (isClosed_side (hL v hv).1.1 c)) ?_ ?_
    · ext x; simp only [hN, side, mem_union, mem_inter_iff, Set.mem_sdiff, hD]; tauto
    · ext x; simp only [hN, side, mem_union, mem_inter_iff, Set.mem_sdiff, hD, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3 | h3⟩
        · exact absurd h3 h2
        · have : x ∈ M ∩ L v := ⟨h1, h3⟩
          rw [(hL v hv).1.2] at this; exact this
      · rintro rfl; exact ⟨⟨(hvL x hv).1, hvD x hv⟩, (hvL x hv).1, Or.inr (hvL x hv).2⟩
  set E := M ∩ ⋂ u ∈ F, D u with hE
  set NN := ⋃ v ∈ F, N v with hNN
  have hMEN : ∀ x ∈ M, x ∈ E ∨ x ∈ NN := fun x hx => by
    by_cases h : ∀ u ∈ F, x ∈ D u
    · exact Or.inl ⟨hx, mem_iInter₂.2 h⟩
    · push Not at h; obtain ⟨u, hu, h⟩ := h; exact Or.inr (mem_iUnion₂.2 ⟨u, hu, hx, h⟩)
  have hEN : ∀ x ∈ E, x ∉ NN := fun x hx h => by
    obtain ⟨u, hu, h⟩ := mem_iUnion₂.1 h; exact h.2 (mem_iInter₂.1 hx.2 u hu)
  have hGo : IsOpen (⋂ u ∈ F, D u) := isOpen_biInter_finset hDo
  -- each part of a partition of `E` touches each outer side
  have touch : ∀ U V : Set ℂ, IsOpen U → IsOpen V → E ⊆ U ∪ V → E ∩ (U ∩ V) = ∅ → (E ∩ U).Nonempty
      → ∀ v ∈ F, ∀ O : Set ℂ, IsOpen O → N v ⊆ O → (E ∩ U ∩ O).Nonempty := by
    intro U V hU hV hs hdUV hne v hv O hO hNO
    by_contra hcon
    have hY : M ∩ ⋂ u ∈ F.erase v, D u = E ∪ N v := by
      ext x; constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : x ∈ D v
        · refine Or.inl ⟨h1, mem_iInter₂.2 fun u hu => ?_⟩
          by_cases huv : u = v
          · rw [huv]; exact h3
          · exact mem_iInter₂.1 h2 u (Finset.mem_erase.2 ⟨huv, hu⟩)
        · exact Or.inr ⟨h1, h3⟩
      · rintro (h | h)
        · exact ⟨h.1, mem_iInter₂.2 fun u hu => mem_iInter₂.1 h.2 u (Finset.mem_of_mem_erase hu)⟩
        · exact ⟨h.1, mem_iInter₂.2 fun u hu => hout v hv u (Finset.mem_of_mem_erase hu)
            (Finset.ne_of_mem_erase hu) h.2⟩
    have hYc := ih v hv
    rw [hY] at hYc
    obtain ⟨x, hx1, hx2, hx3⟩ := hYc (U ∩ ⋂ u ∈ F, D u) (V ∪ O) (hU.inter hGo) (hV.union hO)
      (by
        rintro x (h | h)
        · rcases hs h with h1 | h1
          exacts [Or.inl ⟨h1, h.2⟩, Or.inr (Or.inl h1)]
        · exact Or.inr (Or.inr (hNO h)))
      (hne.mono fun x (hx : x ∈ E ∩ U) => ⟨Or.inl hx.1, hx.2, hx.1.2⟩)
      ⟨v, Or.inr ⟨(hvL v hv).1, hvD v hv⟩, Or.inr (hNO ⟨(hvL v hv).1, hvD v hv⟩)⟩
    have hxE : x ∈ E := by
      rcases hx1 with h | h
      · exact h
      · exact absurd (mem_iInter₂.1 hx2.2 v hv) h.2
    rcases hx3 with h | h
    · have : x ∈ E ∩ (U ∩ V) := ⟨hxE, hx2.1, h⟩
      rw [hdUV] at this; exact this
    · exact hcon ⟨x, ⟨hxE, hx2.1⟩, h⟩
  -- a part of a partition together with the outer sides is a continuum
  have cont : ∀ U V : Set ℂ, IsOpen U → IsOpen V → E ⊆ U ∪ V → E ∩ (U ∩ V) = ∅ → (E ∩ U).Nonempty
      → IsPreconnected (E ∩ U ∪ NN) := by
    intro U V hU hV hs hdUV hne O O' hO hO' hs' hn hn'
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    obtain ⟨v₀, hv₀⟩ := hF.nonempty
    -- if the part in `O₁` is nonempty, all outer sides are in `O₁`
    have aux : ∀ O₁ O₂ : Set ℂ, IsOpen O₁ → IsOpen O₂ → E ∩ U ∪ NN ⊆ O₁ ∪ O₂ → (E ∩ U ∪ NN)
        ∩ (O₁ ∩ O₂) = ∅ → (E ∩ U ∩ O₁).Nonempty → NN ∩ O₂ = ∅ := by
      intro O₁ O₂ h1 h2 h3 h4 h5
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hx2⟩
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
      have hNv : N v ⊆ NN := fun y hy => mem_iUnion₂.2 ⟨v, hv, hy⟩
      have h6 : N v ⊆ O₂ := by
        rcases isPreconnected_iff_subset_of_disjoint.1 (hNc v hv) O₁ O₂ h1 h2 (fun y hy => h3
            (Or.inr (hNv hy)))
          (by rw [eq_empty_iff_forall_notMem] at h4 ⊢; exact fun y hy => h4 y ⟨Or.inr (hNv hy.1),
              hy.2⟩) with h | h
        · exact absurd (h4 ▸ ⟨Or.inr hx, h hxv, hx2⟩ : x ∈ (∅ : Set ℂ)) (notMem_empty x)
        · exact h
      obtain ⟨y, ⟨hy1, hy2, hy3⟩, hy4⟩ := touch (U ∩ O₁) (V ∪ O₂) (hU.inter h1) (hV.union h2)
        (fun y hy => by
          rcases hs hy with h | h
          · rcases h3 (Or.inl ⟨hy, h⟩) with h' | h'
            exacts [Or.inl ⟨h, h'⟩, Or.inr (Or.inr h')]
          · exact Or.inr (Or.inl h))
        (by
          rw [eq_empty_iff_forall_notMem] at h4 hdUV ⊢
          rintro y ⟨hy, ⟨hy1, hy2⟩, hy3 | hy3⟩
          exacts [hdUV y ⟨hy, hy1, hy3⟩, h4 y ⟨Or.inl ⟨hy, hy1⟩, hy2, hy3⟩])
        (h5.mono fun y (hy : y ∈ E ∩ U ∩ O₁) => ⟨hy.1.1, hy.1.2, hy.2⟩) v hv O₂ h2 h6
      have : y ∈ (E ∩ U ∪ NN) ∩ (O₁ ∩ O₂) := ⟨Or.inl ⟨hy1, hy2⟩, hy3, hy4⟩
      rw [h4] at this; exact this
    have hNNv : v₀ ∈ NN := mem_iUnion₂.2 ⟨v₀, hv₀, (hvL v₀ hv₀).1, hvD v₀ hv₀⟩
    have hs'' : E ∩ U ∪ NN ⊆ O' ∪ O := fun x hx => (hs' hx).symm
    have hcon' : (E ∩ U ∪ NN) ∩ (O' ∩ O) = ∅ := by rwa [inter_comm O' O]
    by_cases h1 : (E ∩ U ∩ O).Nonempty <;> by_cases h2 : (E ∩ U ∩ O').Nonempty
    · have k1 := aux O O' hO hO' hs' hcon h1
      have k2 := aux O' O hO' hO hs'' hcon' h2
      rcases hs' (Or.inr hNNv) with h | h
      · exact absurd (k2 ▸ ⟨hNNv, h⟩ : v₀ ∈ (∅ : Set ℂ)) (notMem_empty _)
      · exact absurd (k1 ▸ ⟨hNNv, h⟩ : v₀ ∈ (∅ : Set ℂ)) (notMem_empty _)
    · have k1 := aux O O' hO hO' hs' hcon h1
      obtain ⟨x, hx | hx, hx'⟩ := hn'
      · exact h2 ⟨x, hx, hx'⟩
      · exact absurd (k1 ▸ ⟨hx, hx'⟩ : x ∈ (∅ : Set ℂ)) (notMem_empty _)
    · have k1 := aux O' O hO' hO hs'' hcon' h2
      obtain ⟨x, hx | hx, hx'⟩ := hn
      · exact h1 ⟨x, hx, hx'⟩
      · exact absurd (k1 ▸ ⟨hx, hx'⟩ : x ∈ (∅ : Set ℂ)) (notMem_empty _)
    · obtain ⟨x, hx⟩ := hne
      rcases hs' (Or.inl hx) with h | h
      exacts [h1 ⟨x, hx, h⟩, h2 ⟨x, hx, h⟩]
  -- Janiszewski
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hs hdUV
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨x, hx, hxU⟩, y, hy, hyV⟩ := hcon
  have hxV := (hs hx).resolve_left hxU
  have hyU := (hs hy).resolve_right hyV
  have hs' : E ⊆ V ∪ U := by rwa [union_comm]
  have hdVU : E ∩ (V ∩ U) = ∅ := by rwa [inter_comm V U]
  have cl : ∀ U V : Set ℂ, IsOpen V → E ⊆ U ∪ V → E ∩ (U ∩ V) = ∅ → IsCompact (E ∩ U ∪ NN) := by
    intro U V hV hs hd
    have : E ∩ U ∪ NN = M \ (V ∩ ⋂ u ∈ F, D u) := by
      ext w; constructor
      · rintro (h | h)
        · exact ⟨h.1.1, fun h' => (eq_empty_iff_forall_notMem.1 hd w) ⟨h.1, h.2, h'.1⟩⟩
        · obtain ⟨u, hu, h1, h2⟩ := mem_iUnion₂.1 h
          exact ⟨h1, fun h' => h2 (mem_iInter₂.1 h'.2 u hu)⟩
      · rintro ⟨h1, h2⟩
        rcases hMEN w h1 with h | h
        · exact Or.inl ⟨h, (hs h).resolve_right fun h3 => h2 ⟨h3, h.2⟩⟩
        · exact Or.inr h
    rw [this]; exact isCompact_M.diff (hV.inter hGo)
  have hP := cl U V hV hs hdUV
  have hQ := cl V U hU hs' hdVU
  have hPQ : E ∩ U ∪ NN ∪ (E ∩ V ∪ NN) = M := by
    ext w; constructor
    · rintro ((h | h) | (h | h))
      · exact h.1.1
      · obtain ⟨u, -, h1, -⟩ := mem_iUnion₂.1 h; exact h1
      · exact h.1.1
      · obtain ⟨u, -, h1, -⟩ := mem_iUnion₂.1 h; exact h1
    · intro h
      rcases hMEN w h with h1 | h1
      · rcases hs h1 with h2 | h2
        exacts [Or.inl (Or.inl ⟨h1, h2⟩), Or.inr (Or.inl ⟨h1, h2⟩)]
      · exact Or.inl (Or.inr h1)
  have hNNc := hJ _ _ hP hQ (cont U V hU hV hs hdUV ⟨y, hy, hyU⟩) (cont V U hV hU hs' hdVU ⟨x, hx,
      hxV⟩) (by rwa [hPQ])
  have hPN : (E ∩ U ∪ NN) ∩ (E ∩ V ∪ NN) = NN := by
    ext w; constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact absurd (⟨h.1, h.2, h'.2⟩ : w ∈ E ∩ (U ∩ V)) (eq_empty_iff_forall_notMem.1 hdUV w)
      all_goals assumption
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  rw [hPN] at hNNc
  obtain ⟨v, hv, u, hu, huv⟩ := hF
  -- `NN` is the disjoint union of the closed sets `N v` and the rest
  obtain ⟨w, hw, hw1, hw2⟩ := hNNc (D v) (⋂ u ∈ F.erase v, D u) (hDo v hv) (isOpen_biInter_finset
      fun u hu => hDo u (Finset.mem_of_mem_erase hu))
    (fun w hw => by
      obtain ⟨u', hu', h1, h2⟩ := mem_iUnion₂.1 hw
      by_cases h3 : u' = v
      · right; subst h3
        exact mem_iInter₂.2 fun u hu => hout u' hu' u (Finset.mem_of_mem_erase hu)
            (Finset.ne_of_mem_erase hu) h2
      · left; exact hout u' hu' v hv (Ne.symm h3) h2)
    ⟨u, mem_iUnion₂.2 ⟨u, hu, (hvL u hu).1, hvD u hu⟩, hin u hu v hv huv⟩
    ⟨v, mem_iUnion₂.2 ⟨v, hv, (hvL v hv).1, hvD v hv⟩, mem_iInter₂.2 fun u hu => hin v hv u
        (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)⟩
  obtain ⟨u', hu', h1, h2⟩ := mem_iUnion₂.1 hw
  by_cases h3 : u' = v
  · exact h2 (h3 ▸ hw1)
  · exact h2 (mem_iInter₂.1 hw2 u' (Finset.mem_erase.2 ⟨h3, hu'⟩))

/--
If no single line disconnects the part of `M` on the open side of `c`, then finitely many of them
do not either.
-/
theorem open_conn (F : Finset ℂ) (hL : ∀ v ∈ F, Line (L v) v ∧ c ∉ L v ∧ IsConnected (L v))
    (hd : ∀ v ∈ F, ∀ u ∈ F, u ≠ v → Disjoint (L v) (L u))
    (h1 : ∀ v ∈ F, IsPreconnected (M ∩ connectedComponentIn (L v)ᶜ c)) :
    IsPreconnected (M ∩ ⋂ u ∈ F, connectedComponentIn (L u)ᶜ c) := by
  classical
    induction F using Finset.strongInduction with
  | H F
    ih =>
    have ih' :
      ∀ v ∈ F, IsPreconnected (M ∩ ⋂ u ∈ F.erase v, connectedComponentIn (L u)ᶜ c) :=
      fun v hv =>
      ih _ (Finset.erase_ssubset hv) (fun u hu => hL u (Finset.mem_of_mem_erase hu))
        (fun u hu w hw => hd u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw))
        fun u hu => h1 u (Finset.mem_of_mem_erase hu)
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simpa using hM.isPreconnected
    by_cases hin : ∀ v ∈ F, v ∈ ⋂ u ∈ F.erase v, connectedComponentIn (L u)ᶜ c
    · rcases Finset.eq_singleton_or_nontrivial hne.choose_spec with h | h
      · rw [h]; simpa using h1 _ hne.choose_spec
      · exact
          open_step hJ hM hMc h hL hd
            (fun v hv u hu huv => mem_iInter₂.1 (hin v hv) u (Finset.mem_erase.2 ⟨huv, hu⟩))
            ih'
    · push Not at hin
      obtain ⟨v, hv, hv'⟩ := hin
      have h2 :
        M ∩ ⋂ u ∈ F, connectedComponentIn (L u)ᶜ c =
          M ∩ ⋂ u ∈ F.erase v, connectedComponentIn (L u)ᶜ c :=
        by
        refine
          Subset.antisymm
            (fun x hx =>
              ⟨hx.1,
                mem_iInter₂.2 fun u hu =>
                  mem_iInter₂.1 hx.2 u (Finset.mem_of_mem_erase hu)⟩)
            fun x hx => ⟨hx.1, mem_iInter₂.2 fun u hu => ?_⟩
        by_cases huv : u = v
        · subst huv
          refine
            (ih' u hv).subset_connectedComponentIn (F := (L u)ᶜ)
              ⟨hc,
                mem_iInter₂.2 fun w hw =>
                  mem_connectedComponentIn (hL w (Finset.mem_of_mem_erase hw)).2.1⟩
              (fun y hy hyL => hv' ?_) hx
          have : y ∈ M ∩ L u := ⟨hy.1, hyL⟩
          rw [(hL u hv).1.2, mem_singleton_iff] at this
          exact this ▸ hy.2
        · exact mem_iInter₂.1 hx.2 u (Finset.mem_erase.2 ⟨huv, hu⟩)
      rw [h2]; exact ih' v hv

end
end MLC.Fib
end

section
open Set Filter Topology Metric Complex
open MLC.Thurston (z)
open MLC.Pseudo (Rays Lands withEnd withEnd_zero withEnd_ne graph contin_unique
  separated_const closure_comp f_iter_diff)

namespace MLC.Fib

/-! ## 3. Parameters all of whose cycles repel, and the motion of finitely many rays over them -/

/-- all cycles of `f_c` repel -/
def AllRep (c : ℂ) : Prop := ∀ n : ℕ, 0 < n → ∀ w, (f c)^[n] w = w → 1 < ‖deriv (f c)^[n] w‖

/--
`M_rep` of [Jas26a, Appendix B.1]: every cycle of `f_c` repels and the orbit of `0` is infinite.
-/
def Mrep : Set ℂ :=
  {c | c ∈ M ∧ AllRep c ∧ (range (z c)).Infinite}

/-- `θ` is eventually periodic under doubling, that is, rational. -/
def IsRat (θ : ℝ) : Prop := ∃ l k : ℕ, 0 < k ∧ ∃ n : ℤ, 2 ^ (l + k) * θ = 2 ^ l * θ + n

lemma finite_of_per {c : ℂ} {j k : ℕ} (hk : 0 < k) (h : (f c)^[k] (z c j) = z c j) :
    (range (z c)).Finite :=
  by
  refine ((finite_Iio (j + k)).image (z c)).subset ?_
  rintro _ ⟨n, rfl⟩
  rcases Nat.lt_or_ge n j with h1 | h1
  · exact ⟨n, show n < j + k by omega, rfl⟩
  · refine ⟨(n - j) % k + j, show _ < j + k by have := Nat.mod_lt (n - j) hk; omega, ?_⟩
    have h2 :=
      Function.IsPeriodicPt.iterate_mod_apply
        (show Function.IsPeriodicPt (f c) k (z c j) from h) (n - j)
    have h3 : ∀ m, (f c)^[m] (z c j) = z c (m + j) := fun m =>
      (Function.iterate_add_apply _ _ _ _).symm
    rw [h3, h3, Nat.sub_add_cancel h1] at h2
    exact h2

variable {R : ℂ → ℝ → ℝ → ℂ}

/--
At a parameter of `M_rep` each rational ray lands at a point whose orbit ends on a repelling
cycle, misses `0`, and which is not on the orbit of `0`.
-/
lemma landing (hR : Rays R) {c : ℂ} (hc : c ∈ Mrep) {θ : ℝ} {l k : ℕ} (hk : 0 < k)
    (hn : ∃ n : ℤ, 2 ^ (l + k) * θ = 2 ^ l * θ + n) :
    ∃ w,
      Lands R c θ w ∧
        (∀ i, (f c)^[i] w ≠ 0) ∧
          (∀ i, z c i ≠ w) ∧
            ∀ L ≥ l,
              ∀ m > 0,
                (f c)^[L + k * m] w = (f c)^[L] w ∧
                  1 < ‖deriv (f c)^[k * m] ((f c)^[L] w)‖ :=
  by
  obtain ⟨hcM, hrep, hinf⟩ := hc
  obtain ⟨w, hw⟩ := hR.land c hcM θ l k hk hn
  obtain ⟨n, hn⟩ := hn
  have main : ∀ L ≥ l, (f c)^[k] ((f c)^[L] w) = (f c)^[L] w :=
    by
    intro L hL
    obtain ⟨y, h1, h2, -⟩ :=
      hR.land_per c hcM (2 ^ L * θ) k hk
        ⟨2 ^ (L - l) * n,
          by
          have e : (2 : ℝ) ^ L = 2 ^ (L - l) * 2 ^ l := by rw [← pow_add]; congr 1; omega
          push_cast
          calc
            (2 : ℝ) ^ k * (2 ^ L * θ) = 2 ^ (L - l) * (2 ^ (l + k) * θ) := by
              rw [e, pow_add]; ring
            _ = _ := by rw [hn, e]; ring⟩
    rwa [h1.unique (hw.image hR hcM L)] at h2
  have orb : ∀ i j, z c i = (f c)^[j] w → False := fun i j h =>
    by
    refine hinf (finite_of_per (j := l + i) hk ?_)
    have h1 : z c (l + i) = (f c)^[l + j] w := by
      rw [show z c (l + i) = (f c)^[l] (z c i) from Function.iterate_add_apply _ _ _ _, h, ←
        Function.iterate_add_apply]
    rw [h1]; exact main _ (by omega)
  refine ⟨w, hw, fun i h => orb 0 i h.symm, fun i h => orb i 0 h, fun L hL m hm => ?_⟩
  have h1 : (f c)^[k * m] ((f c)^[L] w) = (f c)^[L] w := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed (main L hL) m
  exact ⟨by rw [add_comm, Function.iterate_add_apply, h1], hrep _ (Nat.mul_pos hk hm) _ h1⟩

/-- points of the filled Julia set are on no ray -/
lemma orbit_ne_ray (hR : Rays R) {c : ℂ} (hc : c ∈ M) (i : ℕ) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    z c i ≠ R c θ t := fun h =>
  by
  refine
    hR.esc c hc θ t ht
      (h ▸ (show Bornology.IsBounded (range fun n : ℕ => (f c)^[n] 0) from hc).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨n + i, Function.iterate_add_apply _ _ _ _⟩

section
variable {N : Set ℂ} {Θ : Finset ℝ}

/-- The motion of the graph over a connected subset `N` of `M_rep`. -/
theorem graph_motion (hN : IsPreconnected N) (hNR : N ⊆ Mrep) (hR : Rays R)
    (hΘ : ∀ θ ∈ Θ, IsRat θ) :
    ∃ (𝒢 : Type) (_ : TopologicalSpace 𝒢) (_ : CompactSpace 𝒢) (Φ : N × 𝒢 → ℂ),
      Continuous Φ ∧
        (∀ s s' x y, Φ (s, x) = Φ (s, y) → Φ (s', x) = Φ (s', y)) ∧
          ∀ s : N, (range fun x => Φ (s, x)) = graph R Θ s :=
  by
  choose! l k hlk using hΘ
  exact
    Pseudo.graph_motion_of hN (fun c hc => (hNR hc).1) hR hlk fun θ h c =>
      let ⟨w, h1, h2, _, h3⟩ := landing hR (hNR c.property) (hlk θ h).1 (hlk θ h).2;
      ⟨w, h1, h2, h3⟩

/--
the component, in the complement of the graph, of the point of potential `1/2` on the ray of angle
`s`
-/
noncomputable def piece (R : ℂ → ℝ → ℝ → ℂ) (Θ : Finset ℝ) (s : ℝ) (c : ℂ) : Set ℂ :=
  connectedComponentIn (graph R Θ c)ᶜ (R c s (1 / 2))

lemma isClosed_graph (hR : Rays R) (hΘ : ∀ θ ∈ Θ, IsRat θ) {c : ℂ} (hc : c ∈ Mrep) :
    IsClosed (graph R Θ c) :=
  by
  obtain ⟨𝒢, _, _, Ψ, h1, -, h3⟩ :=
    graph_motion (N := { c }) isPreconnected_singleton (singleton_subset_iff.2 hc) hR hΘ
  rw [← h3 ⟨c, rfl⟩]
  exact (isCompact_range (h1.comp (by fun_prop))).isClosed

lemma orbit_notMem_graph (hR : Rays R) (hΘ : ∀ θ ∈ Θ, IsRat θ) {c : ℂ} (hc : c ∈ Mrep)
    (i : ℕ) : z c i ∉ graph R Θ c :=
  by
  rintro (⟨θ, h⟩ | ⟨θ, h, ⟨t, h1, -, h2⟩ | h1⟩)
  · exact orbit_ne_ray hR hc.1 i θ one_pos h
  · exact orbit_ne_ray hR hc.1 i θ h1 h2
  · obtain ⟨l, k, hk, hn⟩ := hΘ θ h
    obtain ⟨w, h2, -, h3, -⟩ := landing hR hc hk hn
    exact h3 i (h1.unique h2)

lemma base_notMem_graph (hR : Rays R) (hΘ : ∀ θ ∈ Θ, IsRat θ) {s : ℝ}
    (hs : ∀ θ ∈ Θ, ∀ n : ℤ, s ≠ θ + n) {c : ℂ} (hc : c ∈ Mrep) :
    R c s (1 / 2) ∉ graph R Θ c :=
  by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  rintro (⟨θ, h⟩ | ⟨θ, h, ⟨t, h1, -, h3⟩ | h1⟩)
  · have := ((hR.inj c hc.1 _ _ _ _ h2 one_pos).1 h).1; norm_num at this
  · obtain ⟨-, n, hn⟩ := (hR.inj c hc.1 _ _ _ _ h1 h2).1 h3.symm
    exact hs θ h n hn
  · obtain ⟨l, k, hk, hn⟩ := hΘ θ h
    obtain ⟨w, h3, -, -, h4⟩ := landing hR hc hk hn
    have h5 := h1.unique h3
    refine hR.esc c hc.1 s _ h2 ?_
    rw [h5]
    have h6 := (h4 l le_rfl 1 one_pos).1
    rw [mul_one] at h6
    refine ((finite_Iio (l + k)).image fun i => (f c)^[i] w).isBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n (l + k) with h7 | h7
      · exact ⟨n, h7, rfl⟩
      · have h8 : (f c)^[n] w = (f c)^[n - k] w :=
          by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + (l + k) := ⟨n - (l + k), by omega⟩
          rw [Function.iterate_add_apply, h6, ← Function.iterate_add_apply]; congr 1; omega
        simp only [h8]; exact ih (n - k) (by omega)

/--
**The combinatorial position of the critical orbit is constant on connected subsets of `M_rep`**:
if `f_c^i(0)` lies in the closed piece at one parameter of `N`, it does at all. (This replaces
Lemma B.3, last assertion, and Proposition B.11 of the paper.) -/
theorem stay (hN : IsPreconnected N) (hNR : N ⊆ Mrep) (hR : Rays R) (hΘ : ∀ θ ∈ Θ, IsRat θ)
    {s : ℝ} (hs : ∀ θ ∈ Θ, ∀ n : ℤ, s ≠ θ + n) {c y : ℂ} (hc : c ∈ N) (hy : y ∈ N) (i : ℕ)
    (h : z c i ∈ closure (piece R Θ s c)) : z y i ∈ closure (piece R Θ s y) :=
  by
  have : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 hN
  obtain ⟨𝒢, _, _, Ψ, h1, h2, h3⟩ := graph_motion hN hNR hR hΘ
  refine subset_closure ?_
  by_contra hcon
  have hin : ∀ (s' : N) x, Ψ (s', x) ∈ graph R Θ s' := fun s' x => h3 s' ▸ mem_range_self x
  have :=
    separated_const h1 h2 (u := fun s' : N => R s' s (1 / 2)) (v := fun s' : N => z s' i)
      (hR.cont.comp_continuous (f := fun s' : N => ((s' : ℂ), s, (1 / 2 : ℝ))) (by fun_prop)
        fun s' => ⟨(hNR s'.property).1, mem_univ _, show (0 : ℝ) < 1 / 2 by norm_num⟩)
      ((MLC.Thurston.continuous_z i).comp continuous_subtypeVal)
      (fun s' x hx => base_notMem_graph hR hΘ hs (hNR s'.property) (hx ▸ hin s' x))
      (fun s' x hx => orbit_notMem_graph hR hΘ (hNR s'.property) i (hx ▸ hin s' x)) (s₀ := ⟨y, hy⟩)
      (by rw [h3]; exact hcon) ⟨c, hc⟩
  rw [h3] at this
  exact
    ((closure_comp (isClosed_graph hR hΘ (hNR hc)) _ h).resolve_right
        (orbit_notMem_graph hR hΘ (hNR hc) i) |>
      this)

end
end MLC.Fib
end

section
open Set Filter Topology Metric Complex
open MLC.Thurston (z)
open MLC.Pseudo (Rays Lands closure_comp conn_ext)
open MLC.Crossing (ExtMap rayG cut rayG_notMem isClosed_cut isClosed_ray continuousOn_rayG
  norm_exp_ray)
open MLC.Quad (LocConnAt)

namespace MLC.Fib

/-! ## 4. Parameter rays, separation, fibers -/

variable {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ}

/-- the parameter ray of angle `θ` lands at `v` -/
def PLands (Φ : ℂ → ℂ) (θ : ℝ) (v : ℂ) : Prop := Tendsto (rayG Φ θ) (𝓝[>] 0) (𝓝 v)

/--
`c` and `y` are separated by a **rational parameter ray pair**: two parameter rays with rational
angles, landing at a common point `v`, such that `c`, `y` are not on their union with `v` and lie
in different components
of its complement [Sch04, Definition 3.1, first kind of separation line]. -/
def Sep (Φ : ℂ → ℂ) (c y : ℂ) : Prop :=
  ∃ θ θ' v,
    IsRat θ ∧
      IsRat θ' ∧
        v ∈ M ∧
          PLands Φ θ v ∧
            PLands Φ θ' v ∧
              c ∉ cut Φ θ θ' v ∧
                y ∉ cut Φ θ θ' v ∧ y ∉ connectedComponentIn (cut Φ θ θ' v)ᶜ c

/--
`c` and `y` are separated by two rational parameter rays that land at boundary points `v`, `v'` of
one component `U` of the interior of `M`, together with an arc in `U` from `v` to `v'` [Sch04,
Definition 3.1, second kind].
-/
def Sep₂ (Φ : ℂ → ℂ) (c y : ℂ) : Prop :=
  ∃ θ θ' v v' u,
    ∃ A : Set ℂ,
      IsRat θ ∧
        IsRat θ' ∧
          PLands Φ θ v ∧
            PLands Φ θ' v' ∧
              u ∈ interior M ∧
                v ∈ frontier (connectedComponentIn (interior M) u) ∧
                  v' ∈ frontier (connectedComponentIn (interior M) u) ∧
                    MLC.Prim.Arc v v' A ∧
                      A \ { v, v' } ⊆ connectedComponentIn (interior M) u ∧
                        (let L := rayG Φ θ '' Ioi 0 ∪ rayG Φ θ' '' Ioi 0 ∪ A
                        c ∉ L ∧ y ∉ L ∧ y ∉ connectedComponentIn Lᶜ c)

/--
**The fiber** of `c`: the points of `M` that no separation line separates from `c` [Sch04,
Definition 3.2].
-/
def Fiber (Φ : ℂ → ℂ) (c : ℂ) : Set ℂ :=
  {y | y ∈ M ∧ ¬Sep Φ c y ∧ ¬Sep₂ Φ c y}

/-- the points that ray pairs alone do not separate from `c`; it contains the fiber -/
def RFiber (Φ : ℂ → ℂ) (c : ℂ) : Set ℂ := {y | y ∈ M ∧ ¬ Sep Φ c y}

lemma fiber_sub (c : ℂ) : Fiber Φ c ⊆ RFiber Φ c := fun _ h => ⟨h.1, h.2.1⟩

lemma mem_fiber {c : ℂ} (hc : c ∈ M) : c ∈ Fiber Φ c :=
  by
  refine ⟨hc, ?_, ?_⟩
  · rintro ⟨θ, θ', v, -, -, -, -, -, h1, -, h2⟩; exact h2 (mem_connectedComponentIn h1)
  · rintro ⟨θ, θ', v, v', u, A, -, -, -, -, -, -, -, -, -, h1, -, h2⟩;
    exact h2 (mem_connectedComponentIn h1)

lemma Sep.symm {c y : ℂ} (h : Sep Φ c y) : Sep Φ y c := by
  obtain ⟨θ, θ', v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨θ, θ', v, h1, h2, h3, h4, h5, h7, h6, fun h => h8 ?_⟩
  rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn h7

section
variable (hΦ : ExtMap Φ)
include hΦ

lemma line_cut {θ θ' : ℝ} {v : ℂ} (hv : v ∈ M) (h : PLands Φ θ v) (h' : PLands Φ θ' v) :
    Line (cut Φ θ θ' v) v := by
  refine ⟨isClosed_cut hΦ h h', ?_⟩
  ext x; constructor
  · rintro ⟨hx, (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | h1⟩
    exacts [absurd hx (rayG_notMem hΦ _ ht), absurd hx (rayG_notMem hΦ _ ht), h1]
  · rintro rfl; exact ⟨hv, Or.inr rfl⟩

lemma Sep.line {c y : ℂ} (h : Sep Φ c y) : ∃ L v, Line L v ∧ c ∉ L ∧ y ∉ side L c := by
  obtain ⟨θ, θ', v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨_, v, line_cut hΦ h3 h4 h5, h6, fun h => h.elim h8 h7⟩

/--
The set of points not separated from `c` by ray pairs is connected (the part of [Sch04, Lemma
3.4(1)] that is needed).
-/
theorem rfiber_conn (hM : IsConnected M) {c : ℂ} (hc : c ∈ M) :
    IsPreconnected (RFiber Φ c) :=
  by
  have :=
    fiber_conn hM hc
      {L |
        ∃ θ θ' v,
          IsRat θ ∧
            IsRat θ' ∧
              v ∈ M ∧ PLands Φ θ v ∧ PLands Φ θ' v ∧ c ∉ cut Φ θ θ' v ∧ L = cut Φ θ θ' v}
      (by rintro _ ⟨θ, θ', v, -, -, h3, h4, h5, h6, rfl⟩; exact ⟨h6, v, line_cut hΦ h3 h4 h5⟩)
  convert this using 1
  ext y; constructor
  · rintro ⟨hy, hs⟩
    refine ⟨hy, mem_iInter₂.2 ?_⟩
    rintro _ ⟨θ, θ', v, h1, h2, h3, h4, h5, h6, rfl⟩
    by_contra h
    rw [side, mem_union, not_or] at h
    exact hs ⟨θ, θ', v, h1, h2, h3, h4, h5, h6, h.2, h.1⟩
  · rintro ⟨hy, hs⟩
    refine ⟨hy, ?_⟩
    rintro ⟨θ, θ', v, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact (mem_iInter₂.1 hs _ ⟨θ, θ', v, h1, h2, h3, h4, h5, h6, rfl⟩).elim h8 h7

/-- Triviality for ray pairs implies local connectivity. -/
theorem lcAt_of_rfiber (hM : IsConnected M) {c : ℂ} (hc : c ∈ M) (h : RFiber Φ c ⊆ { c }) :
    LCAt ⟨c, hc⟩ :=
  lcAt_of_lines hM hc fun y hy hne =>
    (by_contra fun h1 => hne (h ⟨hy, h1⟩) : Sep Φ c y).line hΦ

end

/-! ## 5. Small copies, after Milnor -/

/--
The data of a nontrivial orbit portrait of ray period `n` that the description of its small copy
uses: its characteristic angles `0 < t < t' < 1`, of period exactly `n` under doubling, and its
root `r`, the parabolic parameter at which the
parameter rays of angles `t`, `t'` land [Mil00b, Theorems 1.2, 3.1]. -/
structure Portrait (Φ : ℂ → ℂ) (n : ℕ) (t t' : ℝ) (r : ℂ) : Prop where
  two_le : 2 ≤ n
  pos : 0 < t
  lt : t < t'
  lt_one : t' < 1
  per : ∃ m : ℤ, 2 ^ n * t = t + m
  per' : ∃ m : ℤ, 2 ^ n * t' = t' + m
  exact : ∀ k, 0 < k → k < n → ∀ m : ℤ, 2 ^ k * t ≠ t + m
  root_mem : r ∈ M
  lands : PLands Φ t r
  lands' : PLands Φ t' r
  root : ¬AllRep r

open Classical in
/--
the angles `t₋, t₊, t₋ + ℓ/2^n, t₊ - ℓ/2^n`, `ℓ = t₊ - t₋`, of the four rays that bound `S'`
[Mil00b, Lemma 8.1]
-/
noncomputable def four (n : ℕ) (t t' : ℝ) : Finset ℝ :=
  {t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n}

/-- an angle between `t₋` and `t₋ + ℓ/2^n`; its ray lies in `S'` -/
noncomputable def mid (n : ℕ) (t t' : ℝ) : ℝ := t + (t' - t) / 2 ^ (n + 1)

/--
**The small copy `P * M`** [Mil00b, Section 8, definition after Lemma 8.1]: the root `r`, and the
`c ∈ M` in the wake (the component, not containing `0`, of the complement of the two parameter
rays that land at `r`) for which
the orbit of the critical value `c` under `f_c^n` stays in the closure of `S'_c`, the region
between the pair of dynamic rays of angles `t₋, t₊` and the pair of angles `t₋ + ℓ/2^n, t₊ -
ℓ/2^n`.
Here `S'_c` is cut off at the equipotential of level `1`, which changes nothing for points of
`K(f_c)`: `piece` is the component, in the complement of the four rays and the equipotential, of a
point on a ray of `S'_c`.
-/
def copyM (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) (n : ℕ) (t t' : ℝ) (r : ℂ) : Set ℂ :=
  {c |
    c ∈ M ∧
      (c = r ∨
        (c ∉ cut Φ t t' r ∧
          c ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0 ∧
            ∀ k : ℕ, z c (k * n + 1) ∈ closure (piece R (four n t t') (mid n t t') c)))}

lemma isRat_shift {n : ℕ} (hn : 0 < n) {t x : ℝ} (ht : ∃ m : ℤ, 2 ^ n * t = t + m)
    (hx : ∃ m : ℤ, 2 ^ n * x = t + m) : IsRat x :=
  by
  obtain ⟨m, hm⟩ := ht; obtain ⟨m', hm'⟩ := hx
  refine ⟨n, n, hn, m + (2 ^ n - 1) * m', ?_⟩
  rw [pow_add, mul_assoc, hm']; push_cast; linear_combination hm

section
variable {n : ℕ} {t t' : ℝ} {r : ℂ} (hP : Portrait Φ n t t' r)
include hP

lemma four_rat : ∀ θ ∈ four n t t', IsRat θ := by
  obtain ⟨m, hm⟩ := hP.per; obtain ⟨m', hm'⟩ := hP.per'
  have hn : 0 < n := by have := hP.two_le; omega
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  intro θ hθ
  simp only [four, Finset.mem_insert, Finset.mem_singleton] at hθ
  rcases hθ with rfl | rfl | rfl | rfl
  · exact isRat_shift hn hP.per hP.per
  · exact isRat_shift hn hP.per' hP.per'
  · exact isRat_shift hn hP.per' ⟨m, by field_simp; linear_combination hm⟩
  · exact isRat_shift hn hP.per ⟨m', by field_simp; linear_combination hm'⟩

lemma mid_ne : ∀ θ ∈ four n t t', ∀ k : ℤ, mid n t t' ≠ θ + k :=
  by
  have h1 := hP.pos; have h2 := hP.lt; have h3 := hP.lt_one
  have h4 : (4 : ℝ) ≤ 2 ^ n := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hP.two_le
  set e := (t' - t) / 2 ^ (n + 1) with he
  have h5 : (t' - t) / 2 ^ n = 2 * e := by rw [he, pow_succ]; field_simp
  have h6 : 0 < e := div_pos (by linarith) (by positivity)
  have h7 : 8 * e ≤ t' - t := by
    rw [he, pow_succ, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  intro θ hθ k hk
  simp only [four, Finset.mem_insert, Finset.mem_singleton, h5] at hθ
  have h8 : mid n t t' = t + e := rfl
  rw [h8] at hk
  have h9 : (k : ℝ) < 1 ∧ (-1 : ℝ) < k ∧ (k : ℝ) ≠ 0 := by
    rcases hθ with rfl | rfl | rfl | rfl <;>
          refine ⟨by linarith, by linarith, fun h => ?_⟩ <;>
        rw [h] at hk <;>
      linarith
  have a1 : k < 1 := by exact_mod_cast h9.1
  have a2 : -1 < k := by exact_mod_cast h9.2.1
  exact
    h9.2.2
      (by
        have : k = 0 := by omega
        rw [this]; simp)

/--
**A connected set of parameters with only repelling cycles and infinite critical orbit that meets
a small copy lies in it.** This replaces Propositions B.8 and B.11 and the last part of the proof
of Proposition B.15.
-/
theorem copy_stable (hΦ : ExtMap Φ) (hR : Rays R) {N : Set ℂ} (hN : IsPreconnected N)
    (hNR : N ⊆ Mrep) {c : ℂ} (hc : c ∈ N) (hcC : c ∈ copyM Φ R n t t' r) :
    N ⊆ copyM Φ R n t t' r := by
  intro y hy
  have hr : ∀ x ∈ N, x ≠ r := fun x hx h => hP.root (h ▸ (hNR hx).2.1)
  have hcut : ∀ x ∈ N, x ∉ cut Φ t t' r := fun x hx h =>
    by
    have : x ∈ M ∩ cut Φ t t' r := ⟨(hNR hx).1, h⟩
    rw [(line_cut hΦ hP.root_mem hP.lands hP.lands').2] at this
    exact hr x hx this
  obtain ⟨-, h2, h3⟩ := hcC.2.resolve_left (hr c hc)
  refine
    ⟨(hNR hy).1,
      Or.inr
        ⟨hcut y hy, fun h => h2 ?_, fun k =>
          stay hN hNR hR (four_rat hP) (mid_ne hP) hc hy _ (h3 k)⟩⟩
  have h4 := hN.subset_connectedComponentIn hy (F := (cut Φ t t' r)ᶜ) hcut hc
  rwa [← connectedComponentIn_eq h] at h4

end
end MLC.Fib
end

section
open Set Filter Topology Metric Complex MeasureTheory
open MLC.Thurston (z)
open MLC.Pseudo (Rays Lands closure_comp conn_ext)
open MLC.Crossing (ExtMap rayG cut rayG_notMem isClosed_cut isClosed_ray continuousOn_rayG
  norm_exp_ray)
open MLC.Quad (LocConnAt)

namespace MLC.Fib

variable {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ}

/-! ## 6. The accepted facts on fibers -/

/-- the set of parameters with an attracting cycle; its components are the hyperbolic components -/
def Att : Set ℂ := {c | HasAttractingCycle c}

/-- `c` lies in the closure of a hyperbolic component -/
def InHyp (c : ℂ) : Prop := ∃ a ∈ Att, c ∈ closure (connectedComponentIn Att a)

/-- `c` is a Misiurewicz parameter: `0` is strictly preperiodic -/
def Mis (c : ℂ) : Prop := (∃ l k : ℕ, 0 < k ∧ z c (l + k) = z c l) ∧ ∀ i, 0 < i → z c i ≠ 0

/-- Facts on fibers from Schleicher's papers. ALL FIELDS ARE ACCEPTED. None of them is about a
parameter all of whose cycles repel and whose critical orbit is infinite, except as the point from
which a point of another kind is separated.
* `clo`: a parameter of `M` has a non-repelling cycle iff it lies in the closure of a hyperbolic
  component [Mil00b, Theorem 6.5 and its proof; DH84] (proved as Lemma B.2 in [Jas26a] from the
  same source);
* `hyp`: a parameter outside the closures of all hyperbolic components is separated by a rational
  ray pair from each point in the closure of a hyperbolic component [Sch04, Corollary 5.3: such
  points have trivial fibers;
  that ray pairs suffice for a point outside is stated in Sch04 after Definition 3.1 and in the
  proof of Proposition 7.4, and in Sch99, Section 3, p. 6: "Any parameter which is not on the
  closure of a hyperbolic component can be separated from any hyperbolic component by a periodic
  ray pair, so its fiber can simply be constructed using periodic parameter ray pairs only"];
* `mis`: a Misiurewicz point is separated by a rational ray pair from every other point of `M`
  [Sch04, Theorem 6.4, trivial fiber; ray pairs suffice by the same remark, as the point is not in
  the closure of a hyperbolic component]. -/
structure SchFacts (Φ : ℂ → ℂ) : Prop where
  clo : ∀ c ∈ M, ¬ AllRep c ↔ InHyp c
  hyp : ∀ c ∈ M, ¬ InHyp c → ∀ y ∈ M, InHyp y → Sep Φ c y
  mis : ∀ v ∈ M, Mis v → ∀ y ∈ M, y ≠ v → Sep Φ v y

/-- An infinite critical orbit fails only at Misiurewicz parameters, if all cycles repel. -/
lemma mis_of_not {c : ℂ} (hcM : c ∈ M) (h : c ∉ Mrep) (hr : AllRep c) : Mis c :=
  by
  have hfin : ¬(range (z c)).Infinite := fun hi => h ⟨hcM, hr, hi⟩
  constructor
  · by_contra hcon
    push Not at hcon
    refine hfin (infinite_range_of_injective ?_)
    intro i j hij
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact
        absurd (by rw [Nat.add_sub_cancel' h1.le]; exact hij.symm)
          (hcon i (j - i) (by omega))
    · exact h1
    · exact
        absurd (by rw [Nat.add_sub_cancel' h1.le]; exact hij) (hcon j (i - j) (by omega))
  · intro i hi h0
    have h1 := hr i hi 0 h0
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h2 : deriv (f c)^[j + 1] 0 = 0 :=
      by
      have h3 : HasDerivAt (f c) 0 0 :=
        by
        have h4 : HasDerivAt (fun x : ℂ => x ^ 2 + c) (((2 : ℕ) : ℂ) * 0 ^ (2 - 1)) 0 :=
          (hasDerivAt_pow 2 (0 : ℂ)).add_const c
        rw [show ((2 : ℕ) : ℂ) * 0 ^ (2 - 1) = 0 by simp] at h4
        exact h4
      rw [Function.iterate_succ]
      have h4 := ((MLC.Pseudo.f_iter_diff c j) (f c 0)).hasDerivAt.comp (0 : ℂ) h3
      rw [h4.deriv, mul_zero]
    rw [h2, norm_zero] at h1; linarith

section
variable (hΦ : ExtMap Φ) (hR : Rays R) (hM : IsConnected M) (hS : SchFacts Φ)
include hΦ hR hM hS

omit hΦ hR hM in
/--
Points of other kinds are separated from a point of `M_rep` by ray pairs (Lemma B.3, first part).
-/
lemma rfiber_sub {c : ℂ} (hc : c ∈ Mrep) : RFiber Φ c ⊆ Mrep := fun y hy =>
  by
  by_contra h
  by_cases hr : AllRep y
  · have hne : c ≠ y := fun e => h (e ▸ hc)
    exact hy.2 (hS.mis y hy.1 (mis_of_not hy.1 h hr) c hc.1 hne).symm
  · exact
      hy.2
        (hS.hyp c hc.1 (fun h1 => (hS.clo c hc.1).2 h1 hc.2.1) y hy.1
          ((hS.clo y hy.1).1 hr))

/--
**The step that must not be circular**: the fiber of a point of `M_rep` in a small copy lies in
the copy. Nothing is assumed about the fiber of `c`. (First step of [Sch99, Corollary 3.2]; the
inclusion `F(τ(c)) ⊂ τ(M)` in Proposition B.15.)
-/
theorem rfiber_sub_copy {c : ℂ} (hc : c ∈ Mrep) {n : ℕ} {t t' : ℝ} {r : ℂ}
    (hP : Portrait Φ n t t' r) (h : c ∈ copyM Φ R n t t' r) :
    RFiber Φ c ⊆ copyM Φ R n t t' r :=
  copy_stable hP hΦ hR (rfiber_conn hΦ hM hc.1) (rfiber_sub hS hc)
    (fiber_sub c (mem_fiber hc.1)) h

/--
If small copies around `c ∈ M_rep` have only `c` in common, ray pairs separate `c` from all other
points of `M`.
-/
theorem rfiber_trivial {c : ℂ} (hc : c ∈ Mrep) {J : Type*} {C : J → Set ℂ}
    (hC : ∀ j, ∃ n t t' r, Portrait Φ n t t' r ∧ C j = copyM Φ R n t t' r)
    (hcC : ∀ j, c ∈ C j) (h : ∀ y ∈ M, (∀ j, y ∈ C j) → y = c) : RFiber Φ c ⊆ { c } :=
  fun y hy =>
  h y hy.1 fun j => by
    obtain ⟨n, t, t', r, hP, e⟩ := hC j
    rw [e]; exact rfiber_sub_copy hΦ hR hM hS hc hP (e ▸ hcC j) hy

end

/-! ## 7. Open neighborhoods -/

/-- finitely many parameter rays with their landing point `v` -/
noncomputable def pstar (Φ : ℂ → ℂ) (Θ : Finset ℝ) (v : ℂ) : Set ℂ :=
  { v } ∪ ⋃ θ ∈ Θ, rayG Φ θ '' Ioi 0

/--
ACCEPTED: at a point `v` at which a rational parameter ray lands, finitely many rational rays
land, and each component of the complement of the star they form with `v` meets `M` in a connected
set: `M \ {v}` has as many components as there are rays at
`v` [Sch04, Corollary 5.4 (roots of components of period `> 1`) and Corollary 6.5 (Misiurewicz
points)]; for `v = 1/4`, `M \ {1/4}` is connected [Mil00b, Corollary 9.3, for the zero portrait];
finiteness: [Sch00, Theorem 1.1]. Used only for neighborhoods that are open in `M`.
-/
def StarFact (Φ : ℂ → ℂ) : Prop :=
  ∀ v ∈ M,
    (∃ θ, IsRat θ ∧ PLands Φ θ v) →
      ∃ Θ : Finset ℝ,
        (∀ θ ∈ Θ, PLands Φ θ v) ∧
          (∀ θ, IsRat θ → PLands Φ θ v → ∃ k : ℤ, θ + k ∈ Θ) ∧
            ∀ x ∈ M, x ≠ v → IsPreconnected (M ∩ connectedComponentIn (pstar Φ Θ v)ᶜ x)

lemma rayG_eq {θ θ' : ℝ} (h : exp (2 * Real.pi * I * θ) = exp (2 * Real.pi * I * θ')) :
    rayG Φ θ = rayG Φ θ' := by funext G; simp only [rayG, Complex.exp_add, h]

lemma rayG_add (θ : ℝ) (k : ℤ) : rayG Φ (θ + k) = rayG Φ θ := rayG_eq (by
  push_cast;
      rw [mul_add, Complex.exp_add,
        show 2 * (Real.pi : ℂ) * I * (k : ℂ) = k * (2 * Real.pi * I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one])

section
variable (hΦ : ExtMap Φ)
include hΦ

lemma rayG_meet {θ θ' : ℝ} {x : ℂ} (h : x ∈ rayG Φ θ '' Ioi 0)
    (h' : x ∈ rayG Φ θ' '' Ioi 0) : rayG Φ θ = rayG Φ θ' :=
  by
  obtain ⟨G, hG, rfl⟩ := h; obtain ⟨G', hG', h⟩ := h'
  have h1 :
    ∀ θ G : ℝ, G ∈ Ioi (0 : ℝ) → exp (G + 2 * Real.pi * I * θ) ∈ {w : ℂ | 1 < ‖w‖} :=
    fun θ G hG => by rw [mem_ofPred_eq, norm_exp_ray]; exact Real.one_lt_exp_iff.2 hG
  have h2 := hΦ.inj (h1 θ' G' hG') (h1 θ G hG) h
  have h3 : G' = G := by
    have := congrArg norm h2
    rw [norm_exp_ray, norm_exp_ray] at this; exact Real.exp_injective this
  subst h3
  rw [Complex.exp_add, Complex.exp_add] at h2
  exact rayG_eq (mul_left_cancel₀ (exp_ne_zero _) h2).symm

lemma pstar_facts {Θ : Finset ℝ} {v : ℂ} (hv : v ∈ M) (h : ∀ θ ∈ Θ, PLands Φ θ v) :
    Line (pstar Φ Θ v) v ∧ IsConnected (pstar Φ Θ v) :=
  by
  have e : pstar Φ Θ v = { v } ∪ ⋃ θ ∈ Θ, (rayG Φ θ '' Ioi 0 ∪ { v }) :=
    by
    ext x; simp only [pstar, mem_union, mem_singleton_iff, mem_iUnion₂, exists_prop]
    constructor
    · rintro (h | ⟨θ, h1, h2⟩)
      exacts [Or.inl h, Or.inr ⟨θ, h1, Or.inl h2⟩]
    · rintro (h | ⟨θ, h1, h2 | h2⟩)
      exacts [Or.inl h, Or.inr ⟨θ, h1, h2⟩, Or.inl h2]
  refine ⟨⟨?_, ?_⟩, ⟨v, Or.inl rfl⟩, ?_⟩
  · rw [e];
    exact
      isClosed_singleton.union
        (Θ.finite_toSet.isClosed_biUnion fun θ hθ => isClosed_ray hΦ (h θ hθ))
  · ext x; constructor
    · rintro ⟨hx, h1 | h1⟩
      · exact h1
      · obtain ⟨θ, -, G, hG, rfl⟩ := mem_iUnion₂.1 h1
        exact absurd hx (rayG_notMem hΦ _ hG)
    · rintro rfl; exact ⟨hv, Or.inl rfl⟩
  · rw [e]
    refine isPreconnected_of_forall v fun x hx => ?_
    rcases hx with hx | hx
    · exact ⟨{ v }, subset_union_left, rfl, hx, isPreconnected_singleton⟩
    · obtain ⟨θ, hθ, hx⟩ := mem_iUnion₂.1 hx
      refine
        ⟨rayG Φ θ '' Ioi 0 ∪ { v }, fun y hy => Or.inr (mem_iUnion₂.2 ⟨θ, hθ, hy⟩),
          Or.inr rfl, hx, ?_⟩
      have h1 : IsPreconnected (rayG Φ θ '' Ioi 0) :=
        isPreconnected_Ioi.image _ (continuousOn_rayG hΦ θ)
      refine
        h1.subset_closure subset_union_left
          (union_subset subset_closure (singleton_subset_iff.2 ?_))
      exact
        mem_closure_of_tendsto (h θ hθ)
          (by filter_upwards [self_mem_nhdsWithin] with G hG using ⟨G, hG, rfl⟩)

/-- the complement of `M` is connected -/
lemma compl_conn : IsPreconnected (Mᶜ : Set ℂ) := by
  rw [← hΦ.image]
  have h : {w : ℂ | 1 < ‖w‖} = (closedBall 0 1)ᶜ := by ext w; simp
  exact (h ▸ (conn_ext one_pos).isPreconnected).image _ hΦ.diff.continuousOn

/--
**[Sch04, Proposition 3.5], open form.** If ray pairs separate `c` from all other points of `M`,
then `c` has arbitrarily small neighborhoods in `M` that are connected and relatively open. The
published proof does not say why what remains after
"removing the finitely many cut boundaries" is connected; here this comes from `StarFact` and
Janiszewski's theorem, by cutting along all rays at each cut point.
-/
theorem locConnAt_of_rfiber (hJ : Janiszewski) (hSt : StarFact Φ) (hM : IsConnected M)
    {c : ℂ} (hc : c ∈ M) (h : RFiber Φ c ⊆ { c }) : LocConnAt c := by
  classical
  intro U hU
  obtain ⟨W, hWU, hW, hcW⟩ := _root_.mem_nhds_iff.1 hU
  have hsep : ∀ y ∈ M \ W, Sep Φ c y := fun y hy =>
    by_contra fun h1 => hy.2 ((h ⟨hy.1, h1⟩ : y = c) ▸ hcW)
  choose! θ θ' v s1 s2 s3 s4 s5 s6 s7 s8 using hsep
  have hSt' :
    ∀ v,
      ∃ Θ : Finset ℝ,
        v ∈ M →
          (∃ θ, IsRat θ ∧ PLands Φ θ v) →
            (∀ θ ∈ Θ, PLands Φ θ v) ∧
              (∀ θ, IsRat θ → PLands Φ θ v → ∃ k : ℤ, θ + k ∈ Θ) ∧
                ∀ x ∈ M,
                  x ≠ v → IsPreconnected (M ∩ connectedComponentIn (pstar Φ Θ v)ᶜ x) :=
    fun v => by
    by_cases h1 : v ∈ M ∧ ∃ θ, IsRat θ ∧ PLands Φ θ v
    · obtain ⟨Θ, h2⟩ := hSt v h1.1 h1.2; exact ⟨Θ, fun _ _ => h2⟩
    · exact ⟨∅, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose Θ hΘ using hSt'
  set L : ℂ → Set ℂ := fun v => pstar Φ (Θ v) v with hL
  have hfac :
    ∀ y ∈ M \ W,
      Line (L (v y)) (v y) ∧
        c ∉ L (v y) ∧
          IsConnected (L (v y)) ∧
            IsPreconnected (M ∩ connectedComponentIn (L (v y))ᶜ c) ∧ y ∉ side (L (v y)) c :=
    fun y hy =>
    by
    obtain ⟨k1, k2, k3⟩ := hΘ (v y) (s3 y hy) ⟨θ y, s1 y hy, s4 y hy⟩
    obtain ⟨k4, k5⟩ := pstar_facts hΦ (s3 y hy) k1
    have hcv : c ≠ v y := fun e => s6 y hy (Or.inr e)
    have hyv : y ≠ v y := fun e => s7 y hy (Or.inr e)
    have hnot : ∀ x ∈ M, x ≠ v y → x ∉ L (v y) := fun x hx hne h1 =>
      by
      have : x ∈ M ∩ L (v y) := ⟨hx, h1⟩
      rw [k4.2] at this; exact hne this
    have hsub : cut Φ (θ y) (θ' y) (v y) ⊆ L (v y) :=
      by
      obtain ⟨m, hm⟩ := k2 _ (s1 y hy) (s4 y hy);
      obtain ⟨m', hm'⟩ := k2 _ (s2 y hy) (s5 y hy)
      rintro x ((hx | hx) | hx)
      · exact Or.inr (mem_iUnion₂.2 ⟨_, hm, by rwa [rayG_add]⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨_, hm', by rwa [rayG_add]⟩)
      · exact Or.inl hx
    refine ⟨k4, hnot c hc hcv, k5, k3 c hc hcv, fun h1 => ?_⟩
    rcases h1 with h1 | h1
    · exact s8 y hy (connectedComponentIn_mono _ (compl_subset_compl.2 hsub) h1)
    · exact hnot y hy.1 hyv h1
  obtain ⟨s, hs, hs'⟩ :=
    (isCompact_M.diff hW).elim_nhds_subcover (fun y => (side (L (v y)) c)ᶜ) fun y hy =>
      (isClosed_side (hfac y hy).1.1 c).isOpen_compl.mem_nhds (hfac y hy).2.2.2.2
  have hF : ∀ w ∈ s.image v, ∃ y ∈ M \ W, v y = w := fun w hw => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw; exact ⟨y, hs y hy, rfl⟩
  refine
    ⟨⋂ w ∈ s.image v, connectedComponentIn (L w)ᶜ c, isOpen_biInter_finset fun w hw => ?_,
      mem_iInter₂.2 fun w hw => ?_, fun x hx => hWU ?_,
      open_conn hJ hM (compl_conn hΦ) hc (s.image v) (fun w hw => ?_)
        (fun w hw u hu huw => ?_) fun w hw => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hF w hw; exact (hfac y hy).1.1.isOpen_compl.connectedComponentIn
  · obtain ⟨y, hy, rfl⟩ := hF w hw; exact mem_connectedComponentIn (hfac y hy).2.1
  · by_contra hxW
    obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (hs' ⟨hx.1, hxW⟩)
    exact hy' (Or.inl (mem_iInter₂.1 hx.2 (v y) (Finset.mem_image_of_mem v hy)))
  · obtain ⟨y, hy, rfl⟩ := hF w hw;
    exact ⟨(hfac y hy).1, (hfac y hy).2.1, (hfac y hy).2.2.1⟩
  · obtain ⟨y, hy, rfl⟩ := hF w hw; obtain ⟨y', hy', rfl⟩ := hF u hu
    have k1 := (hΘ (v y) (s3 y hy) ⟨θ y, s1 y hy, s4 y hy⟩).1
    have k2 := (hΘ (v y') (s3 y' hy') ⟨θ y', s1 y' hy', s4 y' hy'⟩).1
    rw [Set.disjoint_left]
    rintro x (h1 | h1) (h2 | h2)
    · exact huw ((mem_singleton_iff.1 h2).symm.trans (mem_singleton_iff.1 h1))
    · obtain ⟨a, -, G, hG, e⟩ := mem_iUnion₂.1 h2
      exact rayG_notMem hΦ a hG (by rw [e, mem_singleton_iff.1 h1]; exact s3 y hy)
    · obtain ⟨a, -, G, hG, e⟩ := mem_iUnion₂.1 h1
      exact rayG_notMem hΦ a hG (by rw [e, mem_singleton_iff.1 h2]; exact s3 y' hy')
    · obtain ⟨a, ha, h3⟩ := mem_iUnion₂.1 h1; obtain ⟨b, hb, h4⟩ := mem_iUnion₂.1 h2
      have h5 := k1 a ha; have h6 := k2 b hb
      unfold PLands at h5 h6
      rw [rayG_meet hΦ h3 h4] at h5
      exact huw (tendsto_nhds_unique h6 h5)
  · obtain ⟨y, hy, rfl⟩ := hF w hw; exact (hfac y hy).2.2.2.1

end

/-! ## 8. Simple tunings and Lemma B.16 -/

/--
`ψ` is a hybrid conjugacy from `g`, near the compact set `K`, to `f_y` near its filled Julia set;
this is the body of `HC.Hyb` with the conjugacy as an argument.
-/
def HybVia (ψ : ℂ → ℂ) (g : ℂ → ℂ) (K : Set ℂ) (y : ℂ) : Prop :=
  ∃ (N : Set ℂ) (H : ℝ),
    IsOpen N ∧
      K ⊆ N ∧
        ContinuousOn ψ N ∧
          InjOn ψ N ∧
            (∀ z ∈ N,
                ∀ᶠ r in 𝓝[>] (0 : ℝ),
                  ∀ a b,
                    dist a z = r → dist b z = r → dist (ψ a) (ψ z) ≤ H * dist (ψ b) (ψ z)) ∧
              (∀ᵐ z ∂(volume.restrict N), 0 < (fderiv ℝ ψ z).det) ∧
                (∀ z ∈ N, g z ∈ N → ψ (g z) = f y (ψ z)) ∧
                  ψ '' K = {z | Bornology.IsBounded (range fun n : ℕ => (f y)^[n] z)} ∧
                    ∀ᵐ z ∂(volume.restrict K), DifferentiableAt ℂ ψ z

lemma hyb_iff {g : ℂ → ℂ} {K : Set ℂ} {y : ℂ} : HC.Hyb g K y ↔ ∃ ψ, HybVia ψ g K y :=
  ⟨fun ⟨N, ψ, H, h⟩ => ⟨ψ, N, H, h⟩, fun ⟨ψ, N, H, h⟩ => ⟨N, ψ, H, h⟩⟩

/--
**A simple tuning of period `p`** [Jas26a, Definition B.1]: a homeomorphism `τ` of `M` onto a
subset of `M`; `τ(0)` is the center of a hyperbolic component `H` of period `p > 1`, `τ(1/4)` its
root (the point of `closure H` at which the multiplier is `1`);
and for `c ≠ 1/4`, `b = τ(c)`, the map `f_b^p` has a quadratic-like restriction `U' → U` with
connected filled Julia set `B ∋ 0` that `ψ` conjugates to `f_c`, such that, for the point `β₀ ∈ B`
with `ψ(β₀)` the landing point of the ray of `f_c` of angle `0`,
two of the sets `f_b^i(B)`, `0 ≤ i < p`, are disjoint or meet exactly in `f_b^i(β₀) = f_b^j(β₀)`.
-/
structure SimpleTuning (R : ℂ → ℝ → ℝ → ℂ) (τ : M → M) (p : ℕ) : Prop where
  cont : Continuous τ
  inj : Function.Injective τ
  one_lt : 1 < p
  center : z (τ ⟨0, zero_mem_M⟩) p = 0 ∧ ∀ k, 0 < k → k < p → z (τ ⟨0, zero_mem_M⟩) k ≠ 0
  root :
    ((τ ⟨1 / 4, quarter_mem_M⟩ : M) : ℂ) ∈
        closure (connectedComponentIn Att (τ ⟨0, zero_mem_M⟩)) ∧
      ∃ w,
        (f (τ ⟨1 / 4, quarter_mem_M⟩))^[p] w = w ∧
          deriv (f (τ ⟨1 / 4, quarter_mem_M⟩))^[p] w = 1
  ren :
    ∀ c : M,
      (c : ℂ) ≠ 1 / 4 →
        ∃ U' U ψ β,
          HC.QL (f (τ c))^[p] U' U ∧
            (0 : ℂ) ∈ HC.Kf (f (τ c))^[p] U' ∧
              IsConnected (HC.Kf (f (τ c))^[p] U') ∧
                HybVia ψ (f (τ c))^[p] (HC.Kf (f (τ c))^[p] U') c ∧
                  β ∈ HC.Kf (f (τ c))^[p] U' ∧
                    Lands R c 0 (ψ β) ∧
                      ∀ i j,
                        i < p →
                          j < p →
                            i ≠ j →
                              (f (τ c))^[i] '' HC.Kf (f (τ c))^[p] U' ∩
                                    (f (τ c))^[j] '' HC.Kf (f (τ c))^[p] U' =
                                  ∅ ∨
                                ((f (τ c))^[i] '' HC.Kf (f (τ c))^[p] U' ∩
                                      (f (τ c))^[j] '' HC.Kf (f (τ c))^[p] U' =
                                    {(f (τ c))^[i] β} ∧
                                  (f (τ c))^[i] β = (f (τ c))^[j] β)

/--
ACCEPTED: **the image of a tuning is Milnor's small copy.** For each hyperbolic component of
period `p > 1` there is exactly one tuning map of period `p` that sends the main component to it
[Sch99, Theorem 2.3, with Definition 2.2, after Douady-Hubbard and
Haïssinsky], and the image of this map, for the component with root `r_P`, is the set `P * M` of
the `P`-renormalizable parameters [Mil00b, Theorem 8.2 and the definition before it, after
Douady-Hubbard].
-/
def TuningImage (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop :=
  ∀ τ p,
    SimpleTuning R τ p →
      ∃ t t',
        Portrait Φ p t t' (τ ⟨1 / 4, quarter_mem_M⟩ : M) ∧
          Subtype.val '' range τ = copyM Φ R p t t' (τ ⟨1 / 4, quarter_mem_M⟩ : M)

/--
ACCEPTED, for parameters with a non-repelling cycle only: the fiber is trivial [Sch04, Corollary
5.3, with `SchFacts.clo`], and `M` is locally connected there [Hub93, Theorem I.C, Yoccoz; if the
cycle is attracting, `c` is an interior point].
-/
def NonRep (Φ : ℂ → ℂ) : Prop :=
  ∀ c : M, ¬AllRep c → Fiber Φ c = {(c : ℂ)} ∧ LCAt c

section
variable (hΦ : ExtMap Φ) (hR : Rays R) (hM : IsConnected M) (hS : SchFacts Φ)
  (hN : NonRep Φ) (hT : TuningImage Φ R)
include hΦ hR hM hS hN hT

/--
**[Jas26a, Lemma B.16]**: if simple tunings `τ_j` have images that contain `c` and have only `c`
in common, then the fiber of `c` is trivial and `M` is locally connected at `c`. The neighborhoods
can be taken connected and relatively open if all cycles
of `f_c` repel (the paper claims this without the restriction). -/
theorem lemma_B_16 {J : Type*} (c : M) (τ : J → M → M) (p : J → ℕ)
    (hτ : ∀ j, SimpleTuning R (τ j) (p j)) (hc : ∀ j, c ∈ range (τ j))
    (h : ⋂ j, range (τ j) = { c }) :
    Fiber Φ c = {(c : ℂ)} ∧ LCAt c ∧ (AllRep c → Janiszewski → StarFact Φ → LocConnAt c) :=
  by
  by_cases hr : AllRep c
  swap; · exact ⟨(hN c hr).1, (hN c hr).2, fun h => absurd h hr⟩
  have key : RFiber Φ c ⊆ {(c : ℂ)} :=
    by
    by_cases hcR : (c : ℂ) ∈ Mrep
    · refine
        rfiber_trivial hΦ hR hM hS hcR (C := fun j => Subtype.val '' range (τ j))
          (fun j => ?_) (fun j => ⟨c, hc j, rfl⟩) fun y hy hyC => ?_
      · obtain ⟨t, t', h1, h2⟩ := hT _ _ (hτ j); exact ⟨_, t, t', _, h1, h2⟩
      · have h1 : (⟨y, hy⟩ : M) ∈ ⋂ j, range (τ j) :=
          mem_iInter.2 fun j => by
            obtain ⟨x, hx, e⟩ := hyC j
            rwa [show (⟨y, hy⟩ : M) = x from Subtype.ext e.symm]
        rw [h] at h1; exact congrArg Subtype.val (mem_singleton_iff.1 h1)
    · exact fun y hy =>
        by_contra fun hne => hy.2 (hS.mis _ c.property (mis_of_not c.property hcR hr) y hy.1 hne)
  exact
    ⟨Subset.antisymm ((fiber_sub _).trans key) (singleton_subset_iff.2 (mem_fiber c.property)),
      lcAt_of_rfiber hΦ hM c.property key, fun _ hJ hSt =>
      locConnAt_of_rfiber hΦ hJ hSt hM c.property key⟩

end

/-! ## 9. The field `fiber` of `Accepted` -/

/--
PROVED where used (`Tn.Sys.copies`): **the small copies of `T` are Milnor's**: the copy of each
nonempty word is `P * M` for a nontrivial orbit portrait `P`. For one letter this is [Mil00b,
Theorem 8.2] (Douady-Hubbard, Haïssinsky); for words it is the associative law
`(P * Q) * c = P * (Q * c)` in the same theorem. -/
def Copies (T : TuningData) (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop :=
  ∀ w : List T.P,
    w ≠ [] → ∃ n t t' r, Portrait Φ n t t' r ∧ Subtype.val '' T.copy w = copyM Φ R n t t' r

/--
ACCEPTED: at an infinitely renormalizable parameter all cycles repel, and the closure of the
critical orbit contains no periodic point [McM94, Theorem 8.1 (1) and (4)].
-/
def McMullen81 : Prop :=
  ∀ c ∈ M,
    (renPeriods c).Infinite →
      AllRep c ∧ ∀ w ∈ closure (range (z c)), ∀ n : ℕ, 0 < n → (f c)^[n] w ≠ w

end MLC.Fib
end
