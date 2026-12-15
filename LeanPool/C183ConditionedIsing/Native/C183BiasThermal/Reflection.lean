/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Phase.Compare
public import LeanPool.C183ConditionedIsing.Native.C183Color.Symmetry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Bias-preserving spatial inversion of the literal short-empty families.
The bond map reverses edge direction and has a distinct dual-vertex center.
Pockets are transported by their actual gradients and a common zero outside
the union of two small projections, not by equivariance of a chosen root. -/

@[expose] public section

noncomputable section
open Finset C183Cold C183Dipole C183Walls C183Color C183Phase
namespace C183BiasThermal

variable {L : ℕ} [NeZero L]

open scoped Classical in
private def flipPt (c p : Point L) : Point L := (c.1-p.1,c.2-p.2)

open scoped Classical in
omit [NeZero L] in
private theorem flipPt_inv (c : Point L) : Function.Involutive (flipPt c) := by
  rintro ⟨x,y⟩
  simp [flipPt,sub_sub_cancel]

open scoped Classical in
private def bondCenter (c : Point L) (d : Bool) : Point L :=
  if d then (c.1,c.2-1) else (c.1-1,c.2)

open scoped Classical in
private def flipBond (c : Point L) (e : Bond L) : Bond L :=
  (e.1,flipPt (bondCenter c e.1) e.2)

open scoped Classical in
omit [NeZero L] in
private theorem flipBond_inv (c : Point L) : Function.Involutive (flipBond c) := by
  rintro ⟨d,p⟩
  exact Prod.ext rfl (flipPt_inv (bondCenter c d) p)

open scoped Classical in
private def flipDual (c p : Point L) : Point L := flipPt (c.1-1,c.2-1) p

open scoped Classical in
omit [NeZero L] in
private theorem flipDual_inv (c : Point L) : Function.Involutive (flipDual c) :=
  flipPt_inv _

open scoped Classical in
private def dualOther (e : Bond L) : Point L :=
  if e.1 then (e.2.1-1,e.2.2) else (e.2.1,e.2.2-1)

open scoped Classical in
omit [NeZero L] in
private theorem flip_dual_launch (c : Point L) (e : Bond L) :
    flipDual c e.2=dualOther (flipBond c e) := by
  obtain ⟨d,x,y⟩ := e
  cases d <;> simp [flipDual,flipBond,bondCenter,flipPt,dualOther] <;> abel

open scoped Classical in
omit [NeZero L] in
private theorem flip_dual_other (c : Point L) (e : Bond L) :
    flipDual c (dualOther e)=(flipBond c e).2 := by
  have h := congrArg (flipDual c) (flip_dual_launch c (flipBond c e))
  rw [flipDual_inv c,flipBond_inv c] at h
  exact h.symm

open scoped Classical in
omit [NeZero L] in
private theorem flip_incident (c : Point L) (e : Bond L) (p : Point L) :
    incident (flipBond c e) (flipDual c p) ↔ incident e p := by
  change (flipDual c p=(flipBond c e).2 ∨ flipDual c p=dualOther (flipBond c e)) ↔
    (p=e.2 ∨ p=dualOther e)
  rw [←flip_dual_launch,←flip_dual_other]
  simp only [(flipDual_inv c).injective.eq_iff,or_comm]

open scoped Classical in
omit [NeZero L] in
private theorem flip_meet (c : Point L) (e f : Bond L) :
    meet (flipBond c e) (flipBond c f) ↔ meet e f := by
  constructor
  · rintro ⟨p,he,hf⟩
    have hs : flipDual c (flipDual c p)=p := flipDual_inv c _
    exact ⟨flipDual c p,(flip_incident c e _).1 (hs.symm ▸ he),
      (flip_incident c f _).1 (hs.symm ▸ hf)⟩
  · rintro ⟨p,he,hf⟩
    exact ⟨flipDual c p,(flip_incident c e p).2 he,(flip_incident c f p).2 hf⟩

open scoped Classical in
private def gridFlip (c : Point L) (u : Grid L) : Grid L :=
  fun x y => u (c.1-x) (c.2-y)

open scoped Classical in
private def gridFlux (u : Grid L) (e : Bond L) : F₂ :=
  if e.1 then vertical u e.2.1 e.2.2 else horizontal u e.2.1 e.2.2

open scoped Classical in
private theorem two_sub_rev : ∀ a b : F₂, a-b=b-a := by decide

open scoped Classical in
omit [NeZero L] in
private theorem grid_flux_flip (c : Point L) (u : Grid L) (e : Bond L) :
    gridFlux (gridFlip c u) e=gridFlux u (flipBond c e) := by
  obtain ⟨d,x,y⟩ := e
  have hx : c.1-(x+1)=c.1-1-x := by abel
  have hx' : c.1-1-x+1=c.1-x := by abel
  have hy : c.2-(y+1)=c.2-1-y := by abel
  have hy' : c.2-1-y+1=c.2-y := by abel
  cases d
  · simp only [gridFlux,flipBond,flipPt,bondCenter,Bool.false_eq_true,ite_false,
      horizontal,gridFlip,hx,hx']
    exact two_sub_rev _ _
  · simp only [gridFlux,flipBond,flipPt,bondCenter,ite_true,
      vertical,gridFlip,hy,hy']
    exact two_sub_rev _ _

open scoped Classical in
private theorem physical_flux_flip (c : Point L) (s : Mark L) (e : Bond L) :
    flux (reflectThermal c s) (flipBond (siteCenter c) e)=flux s e := by
  let b := reflection (siteCenter c) s
  have hi := same_cuts_same_flux (C183Skeleton.inverted_same_cuts b) (flipBond (siteCenter c) e)
  change flux (invert b) (flipBond (siteCenter c) e) = gridFlux (bits s) e
  rw [hi]
  change gridFlux (gridFlip (siteCenter c) (bits s)) (flipBond (siteCenter c) e)=_
  rw [grid_flux_flip,flipBond_inv]

open scoped Classical in
private def activeMap (c : Point L) (s : Mark L) :
    Active s ≃ Active (reflectThermal c s) where
  toFun e := ⟨flipBond (siteCenter c) e.val,by rw [physical_flux_flip]; exact e.property⟩
  invFun e := ⟨flipBond (siteCenter c) e.val,by
    intro he
    have h := physical_flux_flip c s (flipBond (siteCenter c) e.val)
    rw [flipBond_inv,he] at h
    exact e.property h⟩
  left_inv e := Subtype.ext (flipBond_inv _ _)
  right_inv e := Subtype.ext (flipBond_inv _ _)

open scoped Classical in
private theorem eqvgen_map {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (e : A → B) (h : ∀ a b, R a b → S (e a) (e b)) {a b : A}
    (p : Relation.EqvGen R a b) : Relation.EqvGen S (e a) (e b) := by
  induction p with
  | rel a b h' => exact .rel _ _ (h a b h')
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

open scoped Classical in
private def wallMap (c : Point L) (s : Mark L) : Wall s ≃ Wall (reflectThermal c s) :=
  Quotient.congr (activeMap c s) (fun a b=>by
    constructor
    · intro h
      exact eqvgen_map (activeMap c s) (fun x y q => (flip_meet _ x.val y.val).2 q) h
    · intro h
      have r (x y : Active (reflectThermal c s)) (q : meet x.val y.val) :
          meet ((activeMap c s).symm x).val ((activeMap c s).symm y).val :=
        (flip_meet (siteCenter c) x.val y.val).2 q
      have h' := eqvgen_map (S:=fun x y : Active s => meet x.val y.val)
        (activeMap c s).symm r h
      change Relation.EqvGen (fun x y : Active s => meet x.val y.val) a b
      simpa only [Equiv.symm_apply_apply] using h')

open scoped Classical in
private theorem wallMap_of (c : Point L) (s : Mark L) (e : Active s) :
    wallMap c s (wallOf s e) = wallOf (reflectThermal c s) (activeMap c s e) := rfl

open scoped Classical in
private theorem wall_member_flip (c : Point L) (s : Mark L) (w : Wall s) (e : Bond L) :
    flipBond (siteCenter c) e∈wallBonds (reflectThermal c s) (wallMap c s w) ↔ e∈wallBonds s w := by
  rw [mem_wall,mem_wall]
  constructor
  · rintro ⟨he,h⟩
    have he' : flux s e≠0 := by rwa [physical_flux_flip] at he
    refine ⟨he', (wallMap c s).injective ?_⟩
    rw [wallMap_of]
    exact h
  · rintro ⟨he,rfl⟩
    exact ⟨(activeMap c s ⟨e,he⟩).property,(wallMap_of c s ⟨e,he⟩).symm⟩

open scoped Classical in
private theorem wall_card_flip (c : Point L) (s : Mark L) (w : Wall s) :
    (wallBonds (reflectThermal c s) (wallMap c s w)).card=(wallBonds s w).card := by
  let f := (flipBond_inv (siteCenter c)).toPerm (flipBond (siteCenter c))
  have hm : wallBonds (reflectThermal c s) (wallMap c s w)=(wallBonds s w).map f.toEmbedding := by
    ext e
    constructor
    · intro he
      have h1 : flipBond (siteCenter c) (flipBond (siteCenter c) e) = e := flipBond_inv _ _
      have hm : flipBond (siteCenter c) e∈wallBonds s w :=
        (wall_member_flip c s w _).1 (h1.symm ▸ he)
      exact mem_map.mpr ⟨_,hm,h1⟩
    · intro he
      obtain ⟨j,hj,hr⟩ := mem_map.mp he
      have jflip : flipBond (siteCenter c) j=e := hr
      exact jflip ▸ (wall_member_flip c s w j).2 hj
  rw [hm,card_map]

open scoped Classical in
private theorem short_flip {R : ℕ} (c : Point L) (s : Mark L) (h : shortOnly R s) :
    shortOnly R (reflectThermal c s) := by
  intro w
  obtain ⟨v,rfl⟩ := (wallMap c s).surjective w
  rw [wall_card_flip]
  exact h v

open scoped Classical in
private theorem pocket_flux {s : Mark L} (w : Wall s) (h : (wallBonds s w).card < L) (e : Bond L) :
    gridFlux (pocket s w h) e = restrict s w e := by
  obtain ⟨d,x,y⟩ := e
  cases d
  · change horizontal (pocket s w h) x y=_
    rw [(pocket_spec s w h).1]
    rfl
  · change vertical (pocket s w h) x y=_
    rw [(pocket_spec s w h).2.1]
    rfl

open scoped Classical in
private theorem pocket_flip (c : Point L) (s : Mark L) (w : Wall s) {R : ℕ}
    (small : 2 * R < L) (h : (wallBonds s w).card < R)
    (h' : (wallBonds (reflectThermal c s) (wallMap c s w)).card < R) :
    pocket (reflectThermal c s) (wallMap c s w) (h'.trans (by omega)) =
      gridFlip (siteCenter c) (pocket s w (h.trans (by omega))) := by
  let S := reflectThermal c s
  let W := wallMap c s w
  let A := pocket s w (h.trans (by omega))
  let B := pocket S W (h'.trans (by omega))
  change B=gridFlip (siteCenter c) A
  have grad (e : Bond L) : gridFlux B e=gridFlux (gridFlip (siteCenter c) A) e := by
    rw [grid_flux_flip,pocket_flux,pocket_flux]
    let j := flipBond (siteCenter c) e
    have hj : flipBond (siteCenter c) j=e := flipBond_inv _ _
    have occ : e∈wallBonds S W ↔ j∈wallBonds s w := by
      rw [←hj,wall_member_flip]
    have v : flux S e=flux s j := by
      rw [←hj,physical_flux_flip]
    unfold C183Walls.restrict
    change (if e∈wallBonds S W then flux S e else 0) =
      (if j∈wallBonds s w then flux s j else 0)
    rw [v]
    exact if_congr occ rfl rfl
  have hh : horizontal B=horizontal (gridFlip (siteCenter c) A) := by
    funext x y
    exact grad (false,(x,y))
  have vv : vertical B=vertical (gridFlip (siteCenter c) A) := by
    funext x y
    exact grad (true,(x,y))
  have constDiff := gradient_constant B (gridFlip (siteCenter c) A) hh vv
  let P := (columns s w).image (fun x=>(siteCenter c).1-x)
  let Q := columns S W
  have hp : P.card<R := (card_image_le.trans card_image_le).trans_lt h
  have hq : Q.card<R := card_image_le.trans_lt h'
  have hsize : (P∪Q).card<L := (card_union_le _ _).trans_lt (by omega)
  obtain ⟨x,hx⟩ : ∃ x : ZMod L, x∉P∪Q := by
    by_contra! hn
    rw [eq_univ_of_forall hn,card_univ,ZMod.card] at hsize
    exact (lt_irrefl _ hsize)
  have hnP : (siteCenter c).1-x∉columns s w := by
    intro hin
    apply hx
    exact mem_union_left Q (mem_image.mpr ⟨_,hin,sub_sub_cancel ..⟩)
  have hnQ : x∉Q := fun hin=>hx (mem_union_right P hin)
  have zero : B x 0-gridFlip (siteCenter c) A x 0=0 := by
    change B x 0-A ((siteCenter c).1-x) ((siteCenter c).2-0)=0
    have Pb : B x 0=0 :=
      (pocket_spec S W (h'.trans (by omega))).2.2 _ _ (Or.inl hnQ)
    have Pa : A ((siteCenter c).1-x) ((siteCenter c).2-0)=0 :=
      (pocket_spec s w (h.trans (by omega))).2.2 _ _ (Or.inl hnP)
    rw [Pb,Pa,sub_zero]
  funext u v
  exact sub_eq_zero.mp ((constDiff u v).trans ((constDiff x 0).symm.trans zero))

open scoped Classical in
private theorem filled_flip (c : Point L) (s : Mark L) {R : ℕ} (r : R ≤ L)
    (small : 2 * R < L) (h : shortOnly R s) :
    filled (reflectThermal c s) r (short_flip c s h) =
      gridFlip (siteCenter c) (filled s r h) := by
  funext x y
  unfold filled gridFlip
  simp only [Finset.sum_apply]
  apply Fintype.sum_equiv (wallMap c s).symm
  intro w
  obtain ⟨v,rfl⟩ := (wallMap c s).surjective w
  rw [Equiv.symm_apply_apply]
  exact congrFun (congrFun (pocket_flip c s v small (h v) (short_flip c s h _)) x) y

open scoped Classical in
private theorem empty_forward (c : Point L) (s : Mark L) {R : ℕ} (r : R ≤ L)
    (small : 2 * R < L) (b : Bool) (h : emptyOf r s b) :
    emptyOf r (reflectThermal c s) (!b) := by
  obtain ⟨short,bg⟩ := h
  let sh := short_flip c s short
  refine ⟨sh,?_⟩
  apply bval_inj
  rw [background,bval_decode]
  have p := spin_reconstruct s r short (siteCenter c).1 (siteCenter c).2
  rw [bg] at p
  have I := congrFun (congrFun (inverted_bits (reflection (siteCenter c) s)) 0) 0
  change bits (reflectThermal c s) 0 0 =
    bits s ((siteCenter c).1-0) ((siteCenter c).2-0)+1 at I
  rw [I,filled_flip c s r small short]
  simp only [gridFlip,sub_zero,p]
  have q : bval (!b)=bval b+1 := by cases b <;> decide
  rw [q]
  abel

open scoped Classical in
private theorem empty_iff (c : Point L) (s : Mark L) {R : ℕ} (r : R ≤ L)
    (small : 2 * R < L) (b : Bool) :
    emptyOf r (reflectThermal c s) b ↔ emptyOf r s (!b) := by
  constructor
  · intro h
    have out := empty_forward c (reflectThermal c s) r small b h
    rwa [reflect_thermal_involutive] at out
  · intro h
    simpa only [Bool.not_not] using empty_forward c s r small (!b) h

open scoped Classical in
/-- The original biased-law spatial inversion swaps the actual canonical
short-empty Gibbs masses, with the same winding cutoff and ground normalization. -/
theorem actual_empty_mass_space_swap (c : Point L) (β J t : ℝ) (a : Mark L)
    {R : ℕ} (r : R ≤ L) (small : 2 * R < L) (b : Bool) :
    emptyMass β J t (reflection c a) r b=emptyMass β J t a r (!b) := by
  unfold emptyMass
  let E := (reflect_thermal_involutive c).toPerm (reflectThermal c)
  rw [←Equiv.sum_comp E (fun s=>if emptyOf r s b then coldWeight β J t (reflection c a) s else 0)]
  apply sum_congr rfl
  intro s _
  change (if emptyOf r (reflectThermal c s) b then
    coldWeight β J t (reflection c a) (reflectThermal c s) else 0)=_
  rw [if_congr (empty_iff c s r small b) rfl rfl]
  unfold coldWeight
  rw [reflected_native_exponent]

open scoped Classical in
/-- Actual empty thermal log odds, not strict full-sector odds, are odd
under the bias-preserving spatial reflection of the marks. -/
theorem actual_empty_log_space_odd (c : Point L) (β J t : ℝ) (a : Mark L)
    {R : ℕ} (r : R ≤ L) (small : 2 * R < L) :
    actualEmptyLogOdds β J t (reflection c a) r= -actualEmptyLogOdds β J t a r := by
  rw [actual_empty_log_odds_is_two_log_masses,actual_empty_log_odds_is_two_log_masses,
    actual_empty_mass_space_swap c β J t a r small true,
    actual_empty_mass_space_swap c β J t a r small false]
  exact (neg_sub _ _).symm

end C183BiasThermal
