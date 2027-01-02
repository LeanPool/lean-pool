/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Pack.Density
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Cone

/-! # Printable paints and their striped flags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Pas

open NSA Growth

/-- Internal real-valued functions on the object `S`. -/
abbrev Paint (S : Obj.{0}) : Obj := S ⟶ᵢ fixed ℝ

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {S : Obj.{0}} [HIdx S] [Nonempty S]

/-- The internal number of distinct values taken by the paint `f`. -/
@[internal] def tones (f : Paint S) : ℝˢ := ★ᵢ[S]((Finset.univ.image f).card)

variable (G) in
/-- A paint is printable if it takes at most `G.v` distinct values and every value has absolute
value at most `G.v`. -/
def Printable (f : Paint S) := tones f ≤ G.v ∧ ∀ i, |f i| ≤ G.v

@[legal] theorem legal_printable : Legal (@Printable G) := by
  rw [show @Printable G = fun {S} [HIdx S] (f : Paint S) =>
        tones f ≤ G.v ∧ ★[u := G.v](∀ i, |f i| ≤ u)
      by
        funext S _ f;apply propext;unfold Printable;apply and_congr_right;intro _
        generalize G.v = u
        standardize;rfl]
  legal

/-- The hyperfinite set of values taken by the paint `f`. -/
@[internal] def specks (f : Paint S) : HFinset ℝˢ := ★ᵢ[S](Finset.univ.image f)

omit [Nonempty S] in
lemma mem_specks {f : Paint S} {x : ℝˢ} : x ∈ specks f ↔ ∃ i, f i = x := by
  standardize
  simp

/-- The grain whose points are the values of a printable paint `f`. -/
def printGrain (f : Paint S) (hp : Printable G f) : Grain G where
  points := specks f
  light := by
    refine ⟨?_⟩
    have eq : (HFinset.card (specks f) : ℝˢ) = tones f := by standardize; congr!
    trop [hp.1]
  nonempty := ⟨_, mem_specks.mpr ⟨Classical.ofNonempty,rfl⟩⟩
  mod := by
    intro x hx
    obtain ⟨i,rfl⟩ := mem_specks.mp hx
    trop [hp.2 i]

@[legal] theorem legal_printGrain : Legal (@printGrain G) := by unfold printGrain; legal

omit [HIdx S] [Nonempty S] in
/-- The Boolean swatch of the superlevel set where `t ≤ f i`. -/
@[internal] def patch (f : Paint S) (t : ℝˢ) : Swatch S :=
  ★(fun i => decide (t ≤ f i))

omit [HIdx S] [Nonempty S] in
lemma patch_eq (f : Paint S) (t : ℝˢ) (i : S) :
    patch f t i = std true ↔ t ≤ f i := by standardize; simp

open HX HX.Obj
variable {X : C.Obj}
namespace Board

/-- `Y` is striped by `f` if each cut of `Y` at `t` is the range of the board mask of the superlevel
set `t ≤ f`. -/
def Striped (b : Board S X) (f : Paint S) (Y : X.Flag) :=
  ∀ t, Y.cut t = (b.mask (patch f t)).range

/-- The subobject at grain index `i`: everything at the lowest weight, otherwise the range of the
mask of `f` at that weight. -/
def ink (b : Board S X) (f : Paint S) (s : Grain G) (i : s.index) : X.Sub :=
  if s.weight i = s.lo then ⊤ else (b.mask (patch f (s.weight i))).range

@[legal] theorem legal_ink : Legal (@ink G _ C) := by unfold ink; legal

/-- The flag spanned by the superlevel subobjects of `f`, weighted by the grain weights of `s`. -/
def printFlag (b : Board S X) (f : Paint S) (s : Grain G) : X.Flag :=
  Flag.span s.weight (b.ink f s) Grain.weight_mod (by
    obtain ⟨i,hi⟩ := Grain.exists_weight_eq s.lo_mem
    apply top_unique
    calc ⊤ = _ := (ite_eq_left hi : b.ink f s i = ⊤).symm
         _ ≤ _ := Sub.le_join (b.ink f s) i)

@[legal] theorem legal_printFlag : Legal (@printFlag G _ C) := by unfold printFlag; legal

open Classical in
/-- The striped flag of `f` on board `b`, equal to `0` when `f` is not printable. -/
def stripe (b : Board S X) (f : Paint S) : X.Flag :=
  if h : Printable G f then b.printFlag f (printGrain f h) else 0

@[legal] theorem legal_stripe : Legal (@stripe G _ C) := by unfold stripe; legal

section
omit [Nonempty S]
variable {b : Board S X} {ok} (hb : b.Covers ok) {f g : Paint S}
  {Y Z : X.Flag}

theorem Striped.eq (h : b.Striped f Y) (k : b.Striped f Z) : Y = Z :=
  Obj.Flag.ext fun t => (h t).trans (k t).symm

namespace Covers
include hb

lemma patch_top {t} (h : ∀ i, t ≤ f i) : (b.mask (patch f t)).range = ⊤ := by
  have e : patch f t = iconst _ (std true) := by standardize with h; ext; simp [h]
  rw [e, hb.mask_true]
  ext; simp [Hom.mem_range]

lemma patch_bot {t} (h : ∀ i, f i < t) : (b.mask (patch f t)).range = ⊥ := by
  have e : patch f t = iconst _ (std false) := by standardize with h; ext; simp [h]
  rw [e, hb.mask_false]
  ext; simp [Hom.mem_range, eq_comm]

lemma patch_le {t u} (h : ∀ i, t ≤ f i → u ≤ g i) :
    (b.mask (patch f t)).range ≤ (b.mask (patch g u)).range :=
  hb.range_mask_le (by simpa only [patch_eq])

lemma print_striped {s : Grain G} (hs : ∀ i, f i ∈ s) :
    b.Striped f (b.printFlag f s) := by
  have hi (i : s.index) :
      b.ink f s i = (b.mask (patch f (s.weight i))).range := by
    unfold ink; split
    · next h => exact (hb.patch_top (fun j => h ▸ Grain.lo_le (hs j))).symm
    · rfl
  intro t
  apply eq_of_forall_ge_iff
  intro P
  rw [printFlag, Flag.cut_span_le]
  simp_rw [hi]
  constructor
  · intro h
    rcases le_or_gt t s.hi with l|r
    · obtain ⟨i,hi⟩ := Grain.exists_weight_eq (Grain.ceil_mem l)
      refine le_trans (hb.patch_le ?_) (h i (hi ▸ Grain.le_ceil l))
      rw [hi]
      exact fun j => Grain.ceil_le (hs j)
    · rw [hb.patch_bot (fun j => (Grain.le_hi (hs j)).trans_lt r)]
      exact bot_le
  · exact fun h i hi => le_trans (hb.patch_le (fun _ k => hi.trans k)) h

lemma stripe_const {a : ℝˢ} {ma : G.Mod a} :
    b.Striped (iconst S a) (X.const a ma) := by
  intro t
  rw [Flag.cut_const]; split <;> rename_i h
  · exact (hb.patch_top (by standardize with h; exact fun _ => h)).symm
  · exact (hb.patch_bot (by standardize with h; exact fun _ => lt_of_not_ge h)).symm

end Covers

namespace Striped

variable (h : b.Striped f Y)
include hb h

lemma mono (k : b.Striped g Z) (hl : ∀ i, f i ≤ g i) : Y ≤ Z := by
  intro t; rw [h t, k t]; exact hb.patch_le (fun i l => l.trans (hl i))

lemma within {l r} (hl : ∀ i, l ≤ f i) (hr : ∀ i, f i ≤ r) : Y.Within l r where
  low k := (h _).trans (hb.patch_top fun i => k.trans (hl i))
  high k := (h _).trans (hb.patch_bot fun i => lt_of_le_of_lt (hr i) k)

lemma box {r} (hr : ∀ i, |f i| ≤ r) : Y.box r :=
  h.within hb (fun i => (abs_le.mp (hr i)).1) (fun i => (abs_le.mp (hr i)).2)

lemma on {s : Grain G} (hs : ∀ i, f i ∈ s) : Y.On s where
  le k := by rw [h _, h _]; exact hb.patch_le (fun i => k _ (hs i))
  full k := (h _).trans (hb.patch_top fun i => k _ (hs i))
  empty k := (h _).trans (hb.patch_bot fun i => k _ (hs i))

lemma image {P} (k : b.Striped g Z) (okP : ok P) (fit : Fits P f g) (t) :
    (b.seat P).image (Y.cut t) ≤ Z.cut t := by
  rw [h t, k t]
  apply hb.image_mask_le okP
  standardize with fit; intro i j h; simp only [fit i j h]

end Striped
end

variable {b : Board S X} {ok} {f : Paint S}

lemma Covers.stripe (hb : b.Covers ok) (hp : Printable G f) : b.Striped f (b.stripe f) := by
  rw [Board.stripe, dite_eq_left hp]
  exact hb.print_striped fun i => mem_specks.mpr ⟨i,rfl⟩

omit [Nonempty S] in
lemma striped_focus {A : NSA.Obj} [HIdx A] (x : HP S A) (f : Paint A) (Y : X.Flag) :
    (b.focus x).Striped f Y ↔ b.Striped (icomp f (hpGet x)) Y := by
  unfold Striped; simp_rw [focus_mask]
  apply forall_congr'; intro t
  rw [show icomp (patch f t) (hpGet x) = patch (icomp f (hpGet x)) t by standardize; rfl]

end Board
end OAI.NumberTheory.RankCircuits.Pas
