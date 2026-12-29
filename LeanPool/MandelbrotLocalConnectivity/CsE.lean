/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtE
public import LeanPool.MandelbrotLocalConnectivity.PtE
public import LeanPool.MandelbrotLocalConnectivity.CsB

/-!
# The degree on a disk is the size of an orbit; the frame exists

* **`FrameS.orbit_deg`** (in place of `Surf.Frame.comp_deg`): the orbit of a sheet under the local
  monodromy group over `B_i` has `FrameS.deg` elements. `deg` is the LARGEST number of points in a
  fibre; it is
  attained over the base point, because `F 0 ∘ ⋯ ∘ F (n-1)` is open: near any fibre with `m`
  points in the disk there is one with at least `m` points over the slit plane, and there the
  points are labelled by the orbit.
* `FrameS.prim_dk`: the primary disks are among the disks `dk i x`.
* **`exists_frameS`** (compare `Surf.exists_frame`): the frame exists inside every neighborhood of
  the islands of the base, if these are full. `Plane.full`: they are, for the coordinates of a
  tower.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw

namespace FrameS
variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} (R : FrameS F x₀ K n)

/--
the points of the disk of `x` over a point of `B_i` in the slit plane are labelled by the orbit of
`x`
-/
lemma fib_orbit (i : ZMod p) (x : R.Sheet) {w : ℂ} (hw : w ∈ Sq (R.a i) R.δ ∩ Om R.P) :
    (R.dk i x).val.2 ∩ R.G ⁻¹' { w } =
      (fun y => R.slit.s y w) '' MulAction.orbit (Subgroup.closure (R.gens i)) x :=
  by
  have hs : ∀ y : R.Sheet, R.slit.s y w ∈ (R.dk i y).val.2 := fun y =>
    by
    have h1 : IsPreconnected (R.slit.s y '' (Sq (R.a i) R.δ ∩ Om R.P)) :=
      (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).1.image _
        ((R.slit.s_cont y).mono inter_subset_right)
    exact
      h1.subset_connectedComponentIn (F := ft F 0 n ⁻¹' R.W i) (x := R.pt i y)
        ⟨R.c i, R.c_mem i, rfl⟩
        (by
          rintro _ ⟨u, hu, rfl⟩
          change R.G _ ∈ Sq (R.a i) R.δ
          rw [R.slit.s_right y hu.2]; exact hu.1)
        ⟨w, hw, rfl⟩
  ext e; constructor
  · rintro ⟨h1, h2⟩
    have h2' : R.G e = w := h2
    obtain ⟨y, hy⟩ := R.slit.exists_label (e := e) (by rw [h2']; exact hw.2)
    rw [h2'] at hy
    refine ⟨y, (R.dk_eq i x y).1 ?_, hy⟩
    have h3 := hs y
    rw [hy] at h3
    have h4 :
      connectedComponentIn (ft F 0 n ⁻¹' R.W i) (R.pt i x) =
        connectedComponentIn (ft F 0 n ⁻¹' R.W i) (R.pt i y) :=
      (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h3).symm
    exact Subtype.ext (congrArg (Prod.mk i) h4)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, R.slit.s_right y hw.2⟩
    rw [(R.dk_eq i x y).2 hy]; exact hs y

/-- **The size of an orbit is the degree on the disk.** -/
theorem orbit_deg (i : ZMod p) (x : R.Sheet) :
    (MulAction.orbit (Subgroup.closure (R.gens i)) x).ncard = R.deg (R.dk i x) :=
  by
  have hcard :
    ∀ w ∈ Sq (R.a i) R.δ ∩ Om R.P,
      ((R.dk i x).val.2 ∩ R.G ⁻¹' { w }).ncard =
        (MulAction.orbit (Subgroup.closure (R.gens i)) x).ncard :=
    fun w hw => by
    rw [R.fib_orbit i x hw]
    exact ncard_image_of_injective _ fun u v h => R.slit.s_inj hw.2 h
  have hG : ∀ w, R.G ⁻¹' {R.Ψ w} = ft F 0 n ⁻¹' { w } := fun w => by
    ext z
    simp only [mem_preimage, mem_singleton_iff, G, R.Ψ.injective.eq_iff]
  refine le_antisymm ?_ (ciSup_le fun w => ?_)
  · rw [← hcard _ (R.c_mem i)]
    have := R.fib_le_deg (R.dk i x) (R.Ψ.symm (R.c i))
    rwa [← hG, Homeomorph.apply_symm_apply] at this
  · -- disjoint neighborhoods of the points of the fibre
    set Y := (R.dk i x).val.2 with hY
    have oY : IsOpen Y := ((R.dk i x).cell R).isOpen
    have hf := ((R.dk i x).fib R w).1
    set A := Y ∩ ft F 0 n ⁻¹' { w } with hA
    rcases A.eq_empty_or_nonempty with h0 | hne
    · rw [h0, ncard_empty]; exact Nat.zero_le _
    obtain ⟨V, hV, hVd⟩ := hf.t2_separation
    have hO : IsOpen (⋂ a ∈ A, R.G '' (V a ∩ Y)) :=
      hf.isOpen_biInter fun a _ => R.isOpenMap_G _ ((hV a).2.inter oY)
    have hw : R.Ψ w ∈ ⋂ a ∈ A, R.G '' (V a ∩ Y) :=
      mem_iInter₂.2 fun a ha => ⟨a, ⟨(hV a).1, ha.1⟩, congrArg R.Ψ ha.2⟩
    obtain ⟨w', hw', hwO⟩ := (dense_Om R.slit.fin).inter_open_nonempty _ hO ⟨_, hw⟩
    have h1 : ∀ a ∈ A, ∃ e ∈ V a ∩ Y, R.G e = w' := fun a ha => mem_iInter₂.1 hw' a ha
    choose! e he1 he2 using h1
    have hSq : w' ∈ Sq (R.a i) R.δ :=
      by
      obtain ⟨a, ha⟩ := hne
      rw [← he2 a ha]
      exact (connectedComponentIn_subset _ _ (he1 a ha).2 : e a ∈ ft F 0 n ⁻¹' R.W i)
    have hfin : (Y ∩ R.G ⁻¹' { w' }).Finite :=
      by
      have h2 := ((R.dk i x).fib R (R.Ψ.symm w')).1
      rwa [← hG, Homeomorph.apply_symm_apply] at h2
    rw [← hcard w' ⟨hSq, hwO⟩]
    refine
      ncard_le_ncard_of_injOn e (fun a ha => ⟨(he1 a ha).2, he2 a ha⟩)
        (fun a ha b hb h => ?_) hfin
    by_contra hab
    exact disjoint_left.1 (hVd ha hb hab) (he1 a ha).1 (h ▸ (he1 b hb).1)

end FrameS

/-! ## The frame exists -/

section Exists
variable {F : ℕ → ℂ → ℂ} {x : ℕ → ℂ} {p : ℕ} [NeZero p] {K : ℕ → ZMod p → Set ℂ}

/--
**The disks `B_i` and the normal form exist**, inside any given neighborhood `O'` of the islands
of the base.
-/
theorem exists_frameS (hF : ∀ k, Dbl (F k) (x k)) (hC : CycS F x K)
    (full : ∀ i, IsPreconnected (K 0 i)ᶜ) (n : ℕ) {O' : Set ℂ} (hO' : IsOpen O')
    (hKO : ∀ i, K 0 i ⊆ O') : ∃ R : FrameS F x K n, ∀ i, R.W i ⊆ O' :=
  by
  set L := K 0
  let O : ZMod p → Set ℂ := fun i =>
    O' ∩ ⋂ j ∈ {j | j ≠ i}, {z | infDist z (L i) < infDist z (L j)}
  have hO : ∀ i, IsOpen (O i) := fun i =>
    hO'.inter
      ((toFinite _).isOpen_biInter fun j _ =>
        isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _))
  have hLO : ∀ i, L i ⊆ O i := fun i z hz =>
    ⟨hKO _ hz,
      mem_iInter₂.2 fun j hj =>
        by
        change infDist z (L i) < infDist z (L j)
        rw [infDist_zero_of_mem hz]
        exact
          ((hC.compact 0 j).isClosed.notMem_iff_infDist_pos (hC.conn 0 j).nonempty).1
            fun h => disjoint_left.1 (hC.disj 0 j i hj) h hz⟩
  have hdis : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    disjoint_left.2 fun z h1 h2 =>
      by
      have a1 : infDist z (L i) < infDist z (L j) := mem_iInter₂.1 h1.2 j hij.symm
      have a2 : infDist z (L j) < infDist z (L i) := mem_iInter₂.1 h2.2 i hij
      exact lt_asymm a1 a2
  have h :
    ∀ i,
      ∃ β : OpenPartialHomeomorph ℂ ℂ, β.source = univ ∧ β.target ⊆ O i ∧ L i ⊆ β.target :=
    fun i => by
    obtain ⟨x, hx⟩ := (hC.conn 0 i).nonempty
    obtain ⟨β, r, pr, sg, h⟩ :=
      collapseFact (L i) (O i) x (hC.compact 0 i) (hC.conn 0 i) (full i) hx (hO i) (hLO i)
    refine ⟨β, h.source, h.target, h.core.trans ?_⟩
    rintro _ ⟨w, -, rfl⟩; exact β.map_source (h.source ▸ mem_univ _)
  choose β h1 h2 h3 using h
  have hr : ∀ i, range (β i) = (β i).target := fun i => by
    rw [← image_univ, ← h1 i, (β i).image_source_eq_target]
  obtain ⟨Ψ, a, δ, hδ, h4, h5, h6, h7⟩ :=
    normal_form (W := fun i => (β i).target) (K := L)
      (fun i => ⟨β i, (β i).isOpenEmbedding (h1 i), hr i⟩)
      (fun i j hij => (hdis i j hij).mono (h2 i) (h2 j)) (hC.compact 0) h3
      (finite_CVS F x n)
  obtain ⟨b, -, hb⟩ :=
    (dense_Om ((finite_CVS F x n).image Ψ)).inter_open_nonempty univ isOpen_univ
      univ_nonempty
  exact
    ⟨⟨hF, hC, Ψ, a, δ, hδ, h4, h6, h7, b, hb⟩, fun i =>
      (h5 i).trans ((h2 i).trans inter_subset_left)⟩

/-- the islands in the coordinates of a tower are full -/
lemma Plane.full {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
    {r : ℕ → ℂ → ℂ} (H : Plane U C fs F x K r) (T : Tw.Tower p U C fs is) (k : ℕ)
    (i : ZMod p) : IsPreconnected (K k i)ᶜ :=
  by
  have h := T.holes k
  rw [← H.img k i]
  obtain ⟨s, hs, h1⟩ :=
    exists_lt_subset_ball
      ((h.compact i).image_of_continuousOn ((H.hol k).continuousOn.mono (h.sub i))).isClosed
      ((image_mono (h.sub i)).trans (H.bij k).image_eq.le : r k '' C k i ⊆ ball 0 1)
  have h2 : closedBall (0 : ℂ) (max s (1 / 2)) ⊆ ball 0 1 :=
    closedBall_subset_ball (max_lt hs (by norm_num))
  exact
    Pt.full_image h.open' (H.hol k) (H.bij k).injOn (h.compact i) (h.sub i) (h.full i)
      (h1.trans
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _))))
      (h2.trans (H.bij k).image_eq.ge)
      (Pseudo.conn_ext (lt_max_of_lt_right (by norm_num))).isPreconnected
      isBounded_closedBall

end Exists
end MLC.Ct
