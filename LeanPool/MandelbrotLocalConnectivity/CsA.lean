/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtM
public import LeanPool.MandelbrotLocalConnectivity.CtH

/-!
# The composed maps of the frame of a tower

`notes-review/AL-average.md`, section 3 (package "Count"). `MLC/CsA.lean` to `MLC/CsE.lean` are
the versions of `MLC/Surface.lean`, sections 8, 10, 11, 12, for `Ct.FrameS` in place of
`Surf.Frame`.

* `ft_finite_pre`, `ft_locHomeo`, `ft_cov`, `ft_isOpenMap`: `F 0 ∘ ⋯ ∘ F (n-1)` is a covering off
  its critical values `CVS F x n`.
* **`FrameS.lev`** (compare `Surf.level`): over ANY disjoint disks `W'` around the islands of the
  base, a component of the preimage of `W' i` is a disk, and it contains exactly one component of
  the preimage
  of `K 0 i`. This does not use `F⁻¹(K 1) = K 0`. What does use it in `Surface.lean` is only
  "`K_j` is a whole component of the preimage of `⋃ K`" (`prim_aux`, `prim_comp`, `tower`,
  `card_fiber`), and this is false
  for flowers. In its place: the disk that contains `K n j` (`FrameS.prim`), and the degree
  `FrameS.deg` as the largest number of points of a fibre (`orbit_deg`, `MLC/CsE.lean`).
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw

section Maps
variable {F : ℕ → ℂ → ℂ} {x : ℕ → ℂ}

lemma ft_comp (n : ℕ) : ft F 0 (n + 1) = ft F 0 n ∘ F n := by ext z; simp only [ft_succ, zero_add,
    comp_apply]

lemma finite_CVS (F : ℕ → ℂ → ℂ) (x : ℕ → ℂ) (n : ℕ) : (CVS F x n).Finite :=
  (finite_lt_nat n).image _

variable (hF : ∀ k, Dbl (F k) (x k))
include hF

lemma ft_finite_pre {T : Set ℂ} (hT : T.Finite) (n : ℕ) : (ft F 0 n ⁻¹' T).Finite := by
  induction n with
  | zero => exact hT
  | succ n ih => rw [ft_comp, preimage_comp]; exact (hF n).finite_pre ih 1

lemma ft_locHomeo (n : ℕ) : IsLocalHomeomorphOn (ft F 0 n) (ft F 0 n ⁻¹' (CVS F x n)ᶜ) := by
  induction n with
  | zero => exact (Homeomorph.refl ℂ).isLocalHomeomorph.isLocalHomeomorphOn
  | succ n ih =>
    have e : ∀ z, ft F 0 (n + 1) z = ft F 0 n (F n z) := fun z => congrFun (ft_comp n) z
    have h1 : IsLocalHomeomorphOn (F n) (ft F 0 (n + 1) ⁻¹' (CVS F x (n + 1))ᶜ) := by
      refine (hF n).locHomeo.mono ?_
      rintro z hz rfl; exact hz ⟨n, Nat.lt_succ_self n, rfl⟩
    have h2 : MapsTo (F n) (ft F 0 (n + 1) ⁻¹' (CVS F x (n + 1))ᶜ) (ft F 0 n ⁻¹' (CVS F x n)ᶜ) := by
      rintro z hz ⟨k, hk, h⟩; exact hz ⟨k, Nat.lt_succ_of_lt hk, h.trans (e z).symm⟩
    have := ih.comp h1 h2
    rwa [← ft_comp] at this

/-- `F 0 ∘ ⋯ ∘ F (n-1)` is a covering off its critical values. -/
lemma ft_cov (n : ℕ) : IsCoveringMapOn (ft F 0 n) (CVS F x n)ᶜ :=
  by
  refine
    (ft_proper hF 0 n).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun w _ => ?_)
      fun z hz => ?_
  · exact ft_finite_pre hF (finite_singleton w) n
  · obtain ⟨e, h1, h2⟩ := ft_locHomeo hF n z hz
    exact ⟨e, h1, h2⟩

lemma ft_isOpenMap (n : ℕ) : IsOpenMap (ft F 0 n) := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih => rw [ft_comp]; exact ih.comp (hF n).isOpenMap

end Maps

namespace FrameS
variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} (R : FrameS F x₀ K n)

include R in
/--
**Every component of the preimage of a disk `W' i` is a disk, and contains exactly one component
of the preimage of `K 0 i`.**
-/
theorem lev {W' : ZMod p → Set ℂ} (N : Nbds (K 0) W') (i : ZMod p) :
    ∀ (n : ℕ) (z : ℂ),
      ft F 0 n z ∈ W' i →
        Cell (connectedComponentIn (ft F 0 n ⁻¹' W' i) z) ∧
          IsConnected (connectedComponentIn (ft F 0 n ⁻¹' W' i) z ∩ ft F 0 n ⁻¹' K 0 i) :=
  by
  intro n
  induction n with
  | zero =>
    intro z hz
    have h1 : connectedComponentIn (ft F 0 0 ⁻¹' W' i) z = W' i :=
      (N.cell i).conn.isPreconnected.connectedComponentIn hz
    rw [h1]
    refine ⟨N.cell i, ?_⟩
    have : W' i ∩ ft F 0 0 ⁻¹' K 0 i = K 0 i := inter_eq_right.2 (N.sub i)
    rw [this]; exact R.cyc.conn 0 i
  | succ n ih =>
    intro z hz
    have hz' : ft F 0 n (F n z) ∈ W' i := by rwa [ft_succ, zero_add] at hz
    obtain ⟨h1, h2⟩ := ih (F n z) hz'
    rw [pre_succ, pre_succ, cc_pre (R.dbl n).cont hz']
    set D := connectedComponentIn (ft F 0 n ⁻¹' W' i) (F n z)
    obtain ⟨h3, h4⟩ := (R.dbl n).step h1 (mem_connectedComponentIn hz')
    refine ⟨h3, ?_⟩
    rcases h4 with ⟨-, -, s, hs, hs1, hs2⟩ | ⟨-, hv, h5⟩
    · have :
        connectedComponentIn (F n ⁻¹' D) z ∩ F n ⁻¹' (ft F 0 n ⁻¹' K 0 i) =
          s '' (D ∩ ft F 0 n ⁻¹' K 0 i) :=
        by
        rw [← hs2]; ext y; constructor
        · rintro ⟨⟨w, hw, rfl⟩, hy⟩
          rw [mem_preimage, hs1 w hw] at hy; exact ⟨w, ⟨hw, hy⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hy⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, by rwa [mem_preimage, hs1 w hw]⟩
      rw [this]; exact h2.image s (hs.mono inter_subset_left)
    · -- the critical value is in the disk, so it is in the island `i`
      have h6 := R.crit_ft n
      rw [ft_succ, zero_add] at h6
      have h7 : ((n : ℕ) + 1 : ZMod p) = i :=
        by
        by_contra hne
        exact
          disjoint_left.1 (N.disj _ _ hne) (N.sub _ h6)
            (connectedComponentIn_subset (ft F 0 n ⁻¹' W' i) (F n z) hv)
      rw [h7] at h6
      rw [h5, ← preimage_inter]
      exact ⟨⟨x₀ n, hv, h6⟩, (R.dbl n).pre_conn h2.isPreconnected ⟨hv, h6⟩⟩

/--
the preimage of `K 0 i` in a disk over `B_i`: connected and not empty. (In place of
`Surf.Frame.comp`.)
-/
lemma Disk.core_conn (Y : R.Disk) : IsConnected (Y.val.2 ∩ ft F 0 n ⁻¹' K 0 Y.val.1) :=
  by
  obtain ⟨z, hz, h⟩ := Y.property
  rw [← h]
  exact (R.lev R.nbds _ n z hz).2

/-- **The combinatorics does not depend on the disks.** Compare `Surf.Frame.disk_indep`. -/
theorem disk_indep {W' : ZMod p → Set ℂ} (N : Nbds (K 0) W') (hW : ∀ i, W' i ⊆ R.W i)
    (Y : R.Disk) :
    (∃ z ∈ Y.val.2, ft F 0 n z ∈ W' Y.val.1) ∧
      ∀ z ∈ Y.val.2,
        ∀ w ∈ Y.val.2,
          ft F 0 n z ∈ W' Y.val.1 →
            ft F 0 n w ∈ W' Y.val.1 →
              connectedComponentIn (ft F 0 n ⁻¹' W' Y.val.1) z =
                connectedComponentIn (ft F 0 n ⁻¹' W' Y.val.1) w :=
  by
  have hc := Y.core_conn R
  obtain ⟨⟨i, D⟩, u, hu, h⟩ := Y
  simp only at hu h hc ⊢
  subst h
  have hsub :
    connectedComponentIn (ft F 0 n ⁻¹' R.W i) u ∩ ft F 0 n ⁻¹' K 0 i ⊆ ft F 0 n ⁻¹' W' i :=
    fun z hz => N.sub i hz.2
  refine ⟨?_, fun z hz w hw hz' hw' => ?_⟩
  · obtain ⟨z, hz⟩ := hc.nonempty; exact ⟨z, hz.1, hsub hz⟩
  · have key :
      ∀ z ∈ connectedComponentIn (ft F 0 n ⁻¹' R.W i) u,
        ft F 0 n z ∈ W' i →
          connectedComponentIn (ft F 0 n ⁻¹' W' i) z =
            connectedComponentIn (ft F 0 n ⁻¹' W' i) hc.nonempty.some :=
      fun z hz hz' =>
      by
      obtain ⟨v, hv1, hv2⟩ := (R.lev N i n z hz').2.nonempty
      have h1 :
        connectedComponentIn (ft F 0 n ⁻¹' W' i) z ⊆
          connectedComponentIn (ft F 0 n ⁻¹' R.W i) u :=
        by
        rw [connectedComponentIn_eq hz]
        exact connectedComponentIn_mono _ (preimage_mono (hW i))
      rw [connectedComponentIn_eq hv1]
      exact
        connectedComponentIn_eq
          (hc.isPreconnected.subset_connectedComponentIn ⟨h1 hv1, hv2⟩ hsub
            hc.nonempty.some_mem)
    rw [key z hz hz', key w hw hw']

end FrameS
end MLC.Ct
