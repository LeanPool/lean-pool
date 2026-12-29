/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimGrid
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapSlideGlue
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapPlan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Tile
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialStars

/-!
# Replacing attaching loops by edge paths

Each short arc of the original loop lies in two open stars. On any
simplex meeting this overlap both endpoints of the new edge belong
to that simplex. Interpolation there is continuous for the weak
topology by the quotient on the overlap. Throughout the slide each
coordinate of the new point vanishes wherever the old one did.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

variable {K L F : Type u} {D : Simplices K L}

namespace CapSlide

private def line (a b : K) (s : I) : K → ℝ :=
  Tile.wt a (1 - (s : ℝ)) + Tile.wt b (s : ℝ)

private theorem segment (a b : K) (s t : I) (y : ↥(D.star a ∩ D.star b))
    (l : L) (hy : y.val.val ∈ D.simplex l) :
    Nerve.blend t (line a b s) y.val.val ∈ D.simplex l := by
  have ha : a ∈ D.face l := by_contra fun hn => ne_of_gt y.property.1 (hy.2.2 _ hn)
  have hb : b ∈ D.face l := by_contra fun hn => ne_of_gt y.property.2 (hy.2.2 _ hn)
  have he : line a b s ∈ D.simplex l := by
    simpa only [line, Tile.wt_zero, add_zero] using Tile.mem ha hb ha
      (sub_nonneg.mpr s.property.2) s.property.1 (le_refl (0 : ℝ)) (by ring)
  exact D.convex l he hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

private def slide (D : Simplices K L) (a b : K) :
    C((I × I) × ↥(D.star a ∩ D.star b), D.Space) := by
  let S := D.star a ∩ D.star b
  let f (z : (I × I) × S) : D.Space :=
    ⟨Nerve.blend z.1.2 (line a b z.1.1) z.2.val.val, by
      obtain ⟨l, hl⟩ := z.2.val.property
      exact ⟨l, segment a b _ _ _ l hl⟩⟩
  refine ⟨f, ?_⟩
  apply (D.restrictQuotient S ((D.opened a).inter (D.opened b))).continuous_lift_prod_right
  let e : (Σ l, ↥(D.chart l ⁻¹' S) × (I × I)) ≃ₜ
      (I × I) × (Σ l, ↥(D.chart l ⁻¹' S)) :=
    Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)
  apply e.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro l
  let g (z : ↥(D.chart l ⁻¹' S) × (I × I)) := f (z.2, D.restrictChart S l z.1)
  apply Tile.continuous_tile l g
  · have hs : Continuous (fun z : ↥(D.chart l ⁻¹' S) × (I × I) => (z.2.1 : ℝ)) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
    exact Nerve.blend_continuous (continuous_snd.comp continuous_snd)
      ((Tile.continuous_wt a (continuous_const.sub hs)).add (Tile.continuous_wt b hs))
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst))
  · exact fun z => segment a b z.2.1 z.2.2 (D.restrictChart S l z.1) l z.1.val.property

private theorem path (r : C(Period.S, D.Space)) {n : ℕ} (g : RimGrid n) (p : Fin n → K)
    (sub : ∀ i s, r (g.arc i s) ∈ D.star (p i) ∩ D.star (p (g.next i))) :
    ∃ (s : C(Period.S, D.Space)) (H : s.Homotopy r),
      (∀ i t, (s (g.arc i t)).val = Tile.wt (p i) (1 - (t : ℝ)) +
        Tile.wt (p (g.next i)) (t : ℝ)) ∧
      ∀ t z k, H (t, z) ∈ D.star k → r z ∈ D.star k := by
  let f (i : Fin n) : C(I × I, D.Space) :=
    (slide D (p i) (p (g.next i))).comp
      ⟨fun z => (z, ⟨r (g.arc i z.1), sub i z.1⟩), continuous_id.prodMk
        ((r.continuous.comp ((g.arc i).continuous.comp continuous_fst)).subtype_mk _)⟩
  have formula (i : Fin n) (s t : I) :
      (f i (s, t)).val = Nerve.blend t (line (p i) (p (g.next i)) s) (r (g.arc i s)).val := rfl
  have join (i : Fin n) (t : I) : f i (1, t) = f (g.next i) (0, t) := by
    apply Simplices.Space.ext
    simp [formula, line, g.joins]
  obtain ⟨G, eq⟩ := g.glueInterval f join
  let s : C(Period.S, D.Space) := ⟨fun z => G (0, z),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have last (z : Period.S) : G (1, z) = r z := by
    obtain ⟨i, u, rfl⟩ := g.onto z
    apply Simplices.Space.ext
    rw [eq, formula]
    funext k
    simp [Nerve.blend]
  refine ⟨s, ⟨G, fun _ => rfl, last⟩, ?_, ?_⟩
  · intro i t
    change (G (0, g.arc i t)).val = _
    rw [eq, formula]
    funext k
    simp [Nerve.blend, line]
  · intro t z k hz
    obtain ⟨i, u, rfl⟩ := g.onto z
    change 0 < (G (t, g.arc i u)).val k at hz
    rw [eq, formula] at hz
    by_contra hn
    have ha : k ≠ p i := fun e => hn (e.symm ▸ (sub i u).1)
    have hb : k ≠ p (g.next i) := fun e => hn (e.symm ▸ (sub i u).2)
    obtain ⟨l, hl⟩ := (r (g.arc i u)).property
    have zero : (r (g.arc i u)).val k = 0 := le_antisymm (not_lt.mp hn) (hl.1 k)
    simp [Nerve.blend, line, Tile.wt, ha, hb, zero] at hz

end CapSlide

theorem capSlide (r : F → C(Period.S, D.Space)) :
    ∃ (P : CapPlan D F) (s : F → C(Period.S, D.Space)) (H : ∀ j, (s j).Homotopy (r j)),
      (∀ j i t, (s j ((P.grid j).arc i t)).val = Tile.wt (P.p j i) (1 - (t : ℝ)) +
        Tile.wt (P.p j ((P.grid j).next i)) (t : ℝ)) ∧
      ∀ j t z k, H j (t, z) ∈ D.star k → r j z ∈ D.star k := by
  choose n g p sub using fun j => rimGrid (fun k => r j ⁻¹' D.star k)
    (fun k => (D.opened k).preimage (r j).continuous) (fun z => D.covered (r j z))
  have edge (j : F) (i : Fin (n j)) :
      ∃ l, p j i ∈ D.face l ∧ p j ((g j).next i) ∈ D.face l := by
    obtain ⟨l, h⟩ := D.support (r j ((g j).arc i 0))
    exact ⟨l, h _ (sub j i 0).1, h _ (sub j i 0).2⟩
  choose s H eq hs using fun j => CapSlide.path (r j) (g j) (p j) (sub j)
  exact ⟨⟨n, g, p, edge⟩, s, H, eq, hs⟩

end WhiteheadDirect
