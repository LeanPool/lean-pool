/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeOverlayMass
public import LeanPool.NoisyCubicShell.U1.ThermalGeometricBridge

/-! # Cubic Native Bridge Tail -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A distance check in the torus using the original reflected physical sites and
an unwrapped signed displacement, not the coordinates of canonical residues. -/
def torusPhysicalNear (N R : ℕ) (p q : TorusSite N) : Prop :=
  ∃ d : Site, cubicShort R d ∧ -q = (-p) + torusProject N d

theorem torusPhysicalNear_mono (N : ℕ) {R S : ℕ} {p q : TorusSite N} (h : R ≤ S) :
    torusPhysicalNear N R p q → torusPhysicalNear N S p q := fun ⟨d, hd, he⟩ =>
  ⟨d, cubicShort_mono h hd, he⟩

theorem cubicShort_negate {R : ℕ} {d : Site} (hd : cubicShort R d) : cubicShort R (-d) :=
  by
  intro i
  have hh := hd i
  rw [cubicAxis_neg]
  omega

theorem torusPhysicalNear_of_fill_hits (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (S : Finset (TorusSmallSpec N ell)) (U V : TorusSmallSpec N ell) (hU : U ∈ S) (hV : V ∈ S)
    (p q : TorusSite N) (hp : torusSmallFill N ell hEll U p ≠ 0)
    (hq : torusSmallFill N ell hEll V q ≠ 0)
    (hc :
      Relation.ReflTransGen (shortEdgeIn N (torusGasSupport N ell S)) (torusSmallRoot N ell U)
        (torusSmallRoot N ell V)) :
    torusPhysicalNear N (3 * (torusGasSupport N ell S).card) p q :=
  by
  let T := torusGasSupport N ell S
  let a := torusSmallRoot N ell U
  let b := torusSmallRoot N ell V
  have ha : a ∈ T := torusSpecies_support_le N ell hU (torusSmallRoot_mem N ell U)
  obtain ⟨xs, hpath⟩ := exists_speciesPath_of_reachable (shortTorusCheckEdge N) T a b ha hc
  obtain ⟨d, hd, hde⟩ := shortTorusPath_lift N T a b xs hpath
  have hlen : xs.length ≤ T.card :=
    by
    have h :=
      card_le_card
        (show xs.toFinset ⊆ T from fun x hx => hpath.members x (List.mem_toFinset.mp hx))
    rwa [List.toFinset_card_of_nodup hpath.nodup] at h
  obtain ⟨e, he, heq⟩ := torusSmallFill_local N ell hEll U p hp
  obtain ⟨f, hf, hfq⟩ := torusSmallFill_local N ell hEll V q hq
  have hcm₁ := card_le_card (torusSpecies_support_le N ell hU)
  have hcm₂ := card_le_card (torusSpecies_support_le N ell hV)
  change U.val.card ≤ T.card at hcm₁
  change V.val.card ≤ T.card at hcm₂
  have hm : xs.length + V.val.card + U.val.card ≤ 3 * T.card := by omega
  refine
    ⟨d + f + (-e),
      cubicShort_mono hm (cubicShort_add (cubicShort_add hd hf) (cubicShort_negate he)), ?_⟩
  change -p = a.2 + torusProject N e at heq
  change -q = b.2 + torusProject N f at hfq
  rw [hfq, hde, heq, map_add, map_add, map_neg]
  abel

/-- Root candidates for an observed physical site are exactly the possible
signed locations in its mass-radius neighborhood, with both types included. -/
theorem torusSmallRoot_mem_possibleFillRoots (N : ℕ) [NeZero N] (ell : ℕ)
    (hEll : 2 * ell + 1 ≤ N) (U : TorusSmallSpec N ell) (p : TorusSite N)
    (h : torusSmallFill N ell hEll U p ≠ 0) (m : ℕ) (hm : U.val.card ≤ m) :
    torusSmallRoot N ell U ∈ possibleFillRoots N m p :=
  by
  obtain ⟨d, hd, he⟩ := torusSmallFill_local N ell hEll U p h
  obtain ⟨i, hi⟩ := cubicCenteredVector_covers m d (cubicShort_mono hm hd)
  let a := torusSmallRoot N ell U
  refine mem_image.mpr ⟨(a.1, i), mem_univ _, Prod.ext rfl ?_⟩
  change -p - torusProject N (cubicCenteredVector m i) = a.2
  rw [hi, he, add_sub_cancel_right]

/-- The deterministic census family for connected colored overlays of fixed
observable-rooted size. It does not inspect the second observed region. -/
def torusRootedOverlays (N : ℕ) [NeZero N] (m : ℕ) (p : TorusSite N) :
    Finset (Finset (TypedTorusCheck N)) :=
  univ.filter
    (fun T =>
      T.card = m ∧
        ∃ a ∈ possibleFillRoots N m p,
          a ∈ T ∧ ∀ b ∈ T, Relation.ReflTransGen (shortEdgeIn N T) a b)

theorem torusRootedOverlays_card (N : ℕ) [NeZero N] (m : ℕ) (p : TorusSite N) :
    (torusRootedOverlays N m p).card≤157464^m := by
  let F := torusRootedOverlays N m p
  by_cases hm : 0<m
  · let W := possibleFillRoots N m p
    let K (a : TypedTorusCheck N) :=
      F.filter (fun T => a ∈ T ∧ ∀ b ∈ T, Relation.ReflTransGen (shortEdgeIn N T) a b)
    have hS : F ⊆ W.biUnion K := by
      intro T hT
      obtain ⟨a,ha,hTa,hTc⟩ := (mem_filter.mp hT).2.2
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hT,hTa,hTc⟩⟩
    calc
      F.card ≤ (W.biUnion K).card := card_le_card hS
      _ ≤ ∑ a ∈ W,(K a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ W,2916^m := sum_le_sum fun a _ => by
        have h := torusRootedContour_census N a m (K a) (fun T hT => by
          obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hT
          exact ⟨(mem_filter.mp h₁).2.1,h₂,h₃⟩)
        refine h.trans ?_
        rw [pow_mul,show (54:ℕ)^2=2916 from rfl]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      _ = W.card*2916^m := by simp
      _ ≤ 54^m*2916^m := Nat.mul_le_mul_right _ (possibleFillRoots_exponential N m p hm)
      _ = 157464^m := by rw [←mul_pow]; rfl
  · have hF : F=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro T hT
      obtain ⟨hs,a,_,hTa,_⟩ := (mem_filter.mp hT).2
      have ht := card_pos.mpr (show T.Nonempty from ⟨a,hTa⟩)
      omega
    change F.card≤_
    simp [hF]

/-- Every physical bridge in two valid native gases exhibits a large connected
typed overlay, whose possible locations depend only on the first observed site. -/
theorem torusBridge_overlay {W : Type*} (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (p : TorusSite N) (q : W → TorusSite N) (M : ℕ)
    (hFar : ∀ w, ¬torusPhysicalNear N (3 * M) p (q w))
    (G : Finset (TorusSmallSpec N ell) × Finset (TorusSmallSpec N ell))
    (hG₁ :
      pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val) G.1)
    (hG₂ :
      pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val) G.2)
    (hBridge :
      clusterBridge (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
        (torusSmallFill N ell hEll) p q G) :
    ∃ T : Finset (TypedTorusCheck N),
      M ≤ T.card ∧ T ∈ torusRootedOverlays N T.card p ∧ torusOverlayOccupied N ell T G :=
  by
  let S := G.1 ∪ G.2
  rcases hBridge with bad | ⟨V, hV, ⟨U, hU, hUp, hPath⟩, w, hVq⟩
  · exact False.elim (bad ⟨hG₁, hG₂⟩)
  let X := torusReachSpecies N ell S U
  let T := torusGasSupport N ell X
  let a := torusSmallRoot N ell U
  let b := torusSmallRoot N ell V
  have hUX : U ∈ X := mem_filter.mpr ⟨hU, .refl⟩
  have hVX : V ∈ X := (torusReachSpecies_walk_inside N ell S U V hU hPath).1
  obtain ⟨ha, hConn⟩ :=
    torusReachSpecies_support_connected N ell S U hU a (torusSmallRoot_mem N ell U)
  have hb : b ∈ T := torusSpecies_support_le N ell hVX (torusSmallRoot_mem N ell V)
  have hNear :=
    torusPhysicalNear_of_fill_hits N ell hEll X U V hUX hVX p (q w) hUp hVq (hConn b hb)
  change torusPhysicalNear N (3 * T.card) p (q w) at hNear
  have hM : M ≤ T.card := by
    by_contra hn
    exact hFar w (torusPhysicalNear_mono N (by omega) hNear)
  refine ⟨T, hM, mem_filter.mpr ⟨mem_univ _, rfl, a, ?_, ha, hConn⟩, ?_⟩
  · exact
      torusSmallRoot_mem_possibleFillRoots N ell hEll U p hUp T.card
        (card_le_card (torusSpecies_support_le N ell hUX))
  · exact torusOverlayOccupied_of_subunion N ell G hG₁ hG₂ X (filter_subset _ _)

end
end U1.Chi
