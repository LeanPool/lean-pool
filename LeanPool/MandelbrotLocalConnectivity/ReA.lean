/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgH
public import LeanPool.MandelbrotLocalConnectivity.TnCC

/-! # The end of Part B, I: two parameters in `∂M` are enough

Package B15 of `notes-review/PartB-blueprint.md`; paper proof: `notes-review/PartB-proof-2.md`, 1.2.

* `Vg`, `WidthAt`, `WidLe`, `BddW`: the hypothesis "the widths of all levels are bounded";
* `PartB'`: two parameters of `∂M` in the same copies, both with bounded widths, are equal;
  `PartB`: bounded widths imply `Wr.DLFib`;
* `int_copy`: a component of the interior of `M` that contains a point of a small copy with
  infinite critical orbit is in the copy;
* `two_frontier`: if `c` is not alone in its copies, there are two points of `∂M` in the same
  copies as `c`;
* **`partB_of : PartB' → PartB`**; `dlfib_of`: for one `b`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.PBw

/-! ## 1. The hypothesis and the goal -/

/-- the domain in which the widths are measured -/
def Vg (c : ℂ) : Set ℂ := {z | FinOrb.Gr c z < 1}
/-- `w` is the width of `V \ 𝒦` at `B` -/
def WidthAt (V 𝒦 B : Set ℂ) (w : ℝ) : Prop := ∃ h P, Height.AnnularCover V 𝒦 B h P ∧ w = 1 / h
/-- **W**: the widths of all levels of `c` are at most `K` -/
def WidLe (c : ℂ) (K : ℝ) : Prop := ∀ p ∈ renPeriods c, ∃ w ≤ K, WidthAt (Vg c) (Lit c p) (Bu c p) w
/-- the widths of all levels of `c` are bounded -/
def BddW (c : ℂ) : Prop := ∃ K : ℝ, WidLe c K
/-- `PartB'` for one bound of the relative periods -/
def PartBAt (b : ℕ) : Prop :=
  ∀ c c' : M,
    (c : ℂ) ∈ frontier M →
      (c' : ℂ) ∈ frontier M →
        Wr.SatFrom 0 c →
          TuningData.FeigType (renPeriods c) b →
            Wr.SameCopies c c' → BddW c → BddW c' → c' = c
/--
**the target of Part B**: two parameters of `∂M` in the same copies, with bounded widths, are equal
-/
def PartB' : Prop :=
  ∀ (b : ℕ) (c c' : M),
    (c : ℂ) ∈ frontier M →
      (c' : ℂ) ∈ frontier M →
        Wr.SatFrom 0 c →
          TuningData.FeigType (renPeriods c) b →
            Wr.SameCopies c c' → BddW c → BddW c' → c' = c
/-- bounded widths imply that a parameter is alone in its copies -/
def PartB : Prop :=
  ∀ b,
    (∀ c : M, Wr.SatFrom 0 c → TuningData.FeigType (renPeriods c) b → BddW c) → Wr.DLFib b

end MLC.PBw

namespace MLC.Re
open MLC.HC MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.WakeD MLC.Tn MLC.PBw
open MLC.Tun (Po Co)
open MLC.Btt (Phi Rb)
open MLC.Thurston (z)
open MLC.Crossing (cut rayG)

variable {n : ℕ} {t t' : ℝ} {r c : ℂ}

/-! ## 2. Components of the interior of `M` -/

/-- a root is a boundary point -/
lemma root_off (P : Po n t t' r) : r ∉ interior M := fun h => by
  have h1 := (P.lands : Tendsto _ _ _).eventually (isOpen_interior.mem_nhds h)
  obtain ⟨u, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact Crossing.rayG_notMem itf.ext t h3 (interior_subset h2)

/--
**a component of the interior of `M` with a point of the copy whose critical orbit is infinite is
in the copy**
-/
theorem int_copy (P : Po n t t' r) (hc : c ∈ interior M) (hC : c ∈ Co n t t' r)
    (hi : ∀ i m, 0 < m → (f c)^[m] (z c i) ≠ z c i) :
    connectedComponentIn (interior M) c ⊆ Co n t t' r :=
  by
  set B := connectedComponentIn (interior M) c
  have hBo : IsOpen B := isOpen_interior.connectedComponentIn
  have hcB : c ∈ B := mem_connectedComponentIn hc
  have hBi : B ⊆ interior M := connectedComponentIn_subset _ _
  have hB : B ⊆ M := hBi.trans interior_subset
  have hBr : ∀ x ∈ B, x ≠ r := fun x hx e => root_off P (e ▸ hBi hx)
  have hBcut : B ⊆ (cut Phi t t' r)ᶜ := fun x hx h =>
    hBr x hx
      (by
        have h2 : x ∈ M ∩ cut Phi t t' r := ⟨hB hx, h⟩
        rwa [(line_cut itf.ext P.root_mem P.lands P.lands').2] at h2)
  have hBc : IsPreconnected B := isPreconnected_connectedComponentIn
  obtain ⟨hcW, hck⟩ := (co_iff P (hB hcB) (hBr c hcB)).1 hC
  have hBW : B ⊆ WP Phi t t' r := by
    rw [WP, connectedComponentIn_eq hcW]; exact hBc.subset_connectedComponentIn hcB hBcut
  have hn := npos P
  set Z : ℕ → Set ℂ := fun k => {c : ℂ | z c ((k + 2) * n + 1) = z c ((k + 1) * n + 1)}
  have hZ : ∀ k, (Z k).Finite := fun k => pre_finite (by nlinarith)
  have hcZ : ∀ k, c ∉ Z k := fun k h =>
    hi ((k + 1) * n + 1) n hn
      (by
        refine Eq.trans ?_ (show z c ((k + 2) * n + 1) = z c ((k + 1) * n + 1) from h)
        change (f c)^[n] ((f c)^[(k + 1) * n + 1] 0) = (f c)^[(k + 2) * n + 1] 0
        rw [← Function.iterate_add_apply]; congr 1; ring)
  have key : ∀ k, ∀ x ∈ B \ Z k, z x (k * n + 1) ∈ closure (S4 n t t' x) := fun k =>
    by
    have hcont :
      ∀ c, Tendsto (fun b : ℂ => (b, z b (k * n + 1))) (𝓝 c) (𝓝 (c, z c (k * n + 1))) :=
      fun c => (continuous_id.prodMk (z_cont _)).tendsto c
    set A₁ := {c | ∀ᶠ b in 𝓝 c, b ∈ M → z b (k * n + 1) ∉ closure (S4 n t t' b)}
    set A₂ := {c | ∀ᶠ b in 𝓝 c, b ∈ M → z b (k * n + 1) ∈ S4 n t t' b}
    have o1 : IsOpen A₁ := isOpen_iff_mem_nhds.2 fun c hc => eventually_eventually_nhds.2 hc
    have o2 : IsOpen A₂ := isOpen_iff_mem_nhds.2 fun c hc => eventually_eventually_nhds.2 hc
    have m1 : ∀ x ∈ B, z x (k * n + 1) ∉ closure (S4 n t t' x) → x ∈ A₁ := fun x hx h =>
      (hcont x).eventually (far P (hB hx) (hBW hx) (z_fill (hB hx) _) h)
    have m2 : ∀ x ∈ B \ Z k, z x (k * n + 1) ∈ closure (S4 n t t' x) → x ∈ A₂ :=
      fun x hx h =>
      (hcont x).eventually
        (inn P (hB hx.1) (hBW hx.1) (s4_of_clos P (hB hx.1) (hBW hx.1) hx.2 h))
    have e1 : ∀ x ∈ B, x ∈ A₁ → z x (k * n + 1) ∉ closure (S4 n t t' x) := fun x hx h =>
      (show ∀ᶠ b in 𝓝 x, b ∈ M → z b (k * n + 1) ∉ closure (S4 n t t' b) from
            h).self_of_nhds
        (hB hx)
    have e2 : ∀ x ∈ B, x ∈ A₂ → z x (k * n + 1) ∈ S4 n t t' x := fun x hx h =>
      (show ∀ᶠ b in 𝓝 x, b ∈ M → z b (k * n + 1) ∈ S4 n t t' b from h).self_of_nhds (hB hx)
    have hconn : IsPreconnected (B \ Z k) := Surf.isPreconnected_sdiff_finite hBo hBc (hZ k)
    have h3 : B \ Z k ⊆ A₂ ∩ B :=
      hconn.subset_left_of_subset_union (o2.inter hBo) (o1.inter hBo)
        (disjoint_left.2 fun x a1 a2 => e1 x a1.2 a2.1 (subset_closure (e2 x a1.2 a1.1)))
        (fun x hx =>
          (em (z x (k * n + 1) ∈ closure (S4 n t t' x))).elim
            (fun h => Or.inl ⟨m2 x hx h, hx.1⟩) fun h => Or.inr ⟨m1 x hx.1 h, hx.1⟩)
        ⟨c, ⟨hcB, hcZ k⟩, m2 c ⟨hcB, hcZ k⟩ (hck k), hcB⟩
    exact fun x hx => subset_closure (e2 x hx.1 (h3 hx).1)
  have h4 : B \ ⋃ k, Z k ⊆ Co n t t' r := fun x hx =>
    (co_iff P (hB hx.1) (hBr x hx.1)).2
      ⟨hBW hx.1, fun k => key k x ⟨hx.1, fun h => hx.2 (mem_iUnion.2 ⟨k, h⟩)⟩⟩
  have h5 : Dense (⋃ k, Z k)ᶜ := (countable_iUnion fun k => (hZ k).countable).dense_compl ℝ
  exact
    (h5.open_subset_closure_inter hBo).trans
      ((closure_mono (by rwa [sdiff_eq] at h4)).trans (co_closed P).closure_subset)

/-! ## 3. Two points of `∂M` -/

/--
**a parameter that is not alone in its small copies shares them with two different points of `∂M`**
-/
theorem two_frontier {c c' : M} (hi : (renPeriods c).Infinite) (h : Wr.SameCopies c c')
    (hne : c' ≠ c) :
    ∃ x x' : M,
      (x : ℂ) ∈ frontier M ∧
        (x' : ℂ) ∈ frontier M ∧ x' ≠ x ∧ Wr.SameCopies c x ∧ Wr.SameCopies c x' :=
  by
  set F : Set ℂ := {x | x ∈ M ∧ Wr.SameCopies c x}
  have hFc : IsClosed F :=
    by
    have e :
      F =
        M ∩
          ⋂ (n : ℕ) (t : ℝ) (t' : ℝ) (r : ℂ) (_ : Po n t t' r) (_ : (c : ℂ) ∈ Co n t t' r),
            Co n t t' r :=
      by ext x; simp only [F, Wr.SameCopies, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact
      isClosed_M.inter
        (isClosed_iInter fun n =>
          isClosed_iInter fun t =>
            isClosed_iInter fun t' =>
              isClosed_iInter fun r =>
                isClosed_iInter fun P => isClosed_iInter fun _ => co_closed P)
  have hfr : frontier F ⊆ frontier M := fun x hx =>
    by
    have hxF : x ∈ F := hFc.frontier_subset hx
    refine ⟨subset_closure hxF.1, fun hxi => hx.2 ?_⟩
    have h1 : (renPeriods x).Infinite := by
      rw [show renPeriods x = renPeriods c from
          Rg.same_periods (c' := ⟨x, hxF.1⟩) hi hxF.2];
      exact hi
    refine
      mem_interior.2
        ⟨connectedComponentIn (interior M) x, fun y hy =>
          ⟨interior_subset (connectedComponentIn_subset _ _ hy), fun n t t' r P hc => ?_⟩,
          isOpen_interior.connectedComponentIn, mem_connectedComponentIn hxi⟩
    exact int_copy P hxi (hxF.2 n t t' r P hc) (Fbr.mcM81 h1).2 hy
  have hbd : Bornology.IsBounded F :=
    (isBounded_closedBall.subset M_subset).subset fun x hx => hx.1
  have hcF : (c : ℂ) ∈ F := ⟨c.property, fun _ _ _ _ _ h => h⟩
  have hns : ¬(frontier F).Subsingleton := fun hs =>
    by
    rcases (interior F).eq_empty_or_nonempty with h0 | h0
    · have e : F = frontier F := by rw [hFc.frontier_eq, h0, sdiff_empty]
      exact hne (Subtype.ext (hs (e ▸ (⟨c'.property, h⟩ : (c' : ℂ) ∈ F)) (e ▸ hcF)))
    · exact
        no_finite isOpen_interior (hbd.subset interior_subset) h0 hs.finite
          frontier_interior_subset
  obtain ⟨x, hx, x', hx', hxx⟩ := not_subsingleton_iff.1 hns
  have a := hFc.frontier_subset hx
  have a' := hFc.frontier_subset hx'
  exact
    ⟨⟨x, a.1⟩, ⟨x', a'.1⟩, hfr hx, hfr hx', fun e => hxx (congrArg Subtype.val e).symm, a.2,
      a'.2⟩

/-- for one `b`; only parameters with the combinatorics of the theorem need bounded widths
-/
theorem dlfib_of {b : ℕ} (h : PartBAt b)
    (hB : ∀ c : M, Wr.SatFrom 0 c → TuningData.FeigType (renPeriods c) b → BddW c) :
    Wr.DLFib b := fun c c' hs hF hS => by
  by_contra hne
  have hi := Ck.infinite_of hF
  obtain ⟨x, x', h1, h2, h3, h4, h5⟩ := two_frontier hi hS hne
  have s := Rg.same_satFrom hi h4 hs
  have F := Rg.same_feig h4 hF
  exact
    h3
      (h x x' h1 h2 s F (Rg.same_trans (Rg.same_symm hi h4) h5) (hB x s F)
        (hB x' (Rg.same_satFrom hi h5 hs) (Rg.same_feig h5 hF)))

/-- **B15** -/
theorem partB_of (h : PartB') : PartB := fun b hB => dlfib_of (h b) hB

end MLC.Re
