/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Virtual.Evaluation

/-!
# Fences and paths; steep support notation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

open scoped Classical in
/-- One fence, guarding the halfspace ⟪u,k⟫ < b. -/
@[ext] structure Fence (F : Frame S) where
  /-- The nonzero normal vector `u` of the halfspace guarded by the fence. -/
  u : F.M
  /-- The real bound `b` of the halfspace guarded by the fence. -/
  b : ℝ
  ne : u ≠ 0

variable {F : Frame S}

namespace Fence

open scoped Classical in
/-- The fence with direction and offset negated. -/
def flip (f : Fence F) : Fence F := ⟨-f.u, -f.b, neg_ne_zero.mpr f.ne⟩

open scoped Classical in
@[simp] lemma flip_flip (f : Fence F) : f.flip.flip = f := by simp [flip]

open scoped Classical in
/-- The half-space determined by the fence's direction and offset. -/
def side (f : Fence F) := half f.u f.b

open scoped Classical in
lemma zero_mem (f : Fence F) : 0 ∈ f.side ↔ 0 < f.b := by simp [side]

end Fence

open scoped Classical in
/-- Horizontal fences. -/
def east (F : Frame S) (r : ℝ) : Fence F := ⟨F.H, r, F.H_ne_zero⟩
open scoped Classical in
/-- The reverse of the fence `east F r`. -/
abbrev west (F : Frame S) (r : ℝ) := (east F r).flip

open scoped Classical in
lemma east_side (r) (k : F.M) : k ∈ (east F r).side ↔ k.fst < r := by
  simp only [east,Fence.side,mem_half, Frame.inner_H]
open scoped Classical in
lemma west_side (r) (k : F.M) : k ∈ (west F r).side ↔ r < k.fst := by
  simp only [west,east,Fence.side,Fence.flip,mem_half,inner_neg_left, Frame.inner_H, neg_lt_neg_iff]

open scoped Classical in
/-- Finite sets of fences. -/
abbrev Gates (F : Frame S) := Finset (Fence F)

open scoped Classical in
/-- Region allowed. -/
def region (s : Gates F) : Set F.M := {k | ∀ f ∈ s, k ∈ f.side}

open scoped Classical in
@[simp] lemma region_empty : region (∅ : Gates F) = univ := by simp [region]

open scoped Classical in
@[simp] lemma region_insert (s : Gates F) (f) :
    region (insert f s) = region s ∩ f.side := by ext; simp [region,and_comm]

open scoped Classical in
@[simp] lemma region_singleton (f : Fence F) : region {f} = f.side := by simp [region]

open scoped Classical in
/-- Some fence in `s` has negative offset. -/
def Away (s : Gates F) := ∃ f ∈ s, f.b < 0

open scoped Classical in
lemma Away.insert {s : Gates F} (h : Away s) (f) : Away (insert f s) :=
  let ⟨g,hg,h⟩ := h
  ⟨g, Finset.mem_insert_of_mem hg,h⟩

open scoped Classical in
/-- A regular cutting path for a cell. -/
inductive Path : Set F.M → Gates F → Prop
| start : Path univ ∅
| cut {U s} (h : Path U s) (f : Fence F) (ok : IsCut U f.u f.b) :
    Path (U ∩ f.side) (insert f s)

namespace Path

variable {U : Set F.M} {s : Gates F}

open scoped Classical in
lemma cell (h : Path U s) : IsCell U := by
  cases h with
  | start => exact .univ
  | cut _ _ ok => exact ok.left

open scoped Classical in
lemma eq (h : Path U s) : region s = U := by induction h <;> simp [*]

open scoped Classical in
lemma dichotomy (h : Path U s) : 0 ∈ U ∨ Away s := by
  induction h with
  | start => exact .inl trivial
  | cut _ f ok ih =>
    rcases ih with h|h
    · rcases (ok.allowed h).lt_or_gt with hb|hb
      · exact .inr ⟨f,by simp,hb⟩
      · exact .inl ⟨h,f.zero_mem.mpr hb⟩
    · exact .inr (h.insert _)

open scoped Classical in
lemma single (f : Fence F) (hb : f.b ≠ 0) : Path f.side {f} := by
  simpa using start.cut f ⟨.univ, f.ne, fun _ => hb⟩

open scoped Classical in
lemma append (h : Path U s) (f : Fence F) (hf : U ⊆ f.side) :
    Path U (insert f s) := by
  simpa only [inter_eq_left.mpr hf] using h.cut f
    ⟨h.cell, f.ne, fun h0 => (f.zero_mem.mp (hf h0)).ne'⟩

end Path

open scoped Classical in
lemma fence_disjoint (f : Fence F) : Disjoint f.side f.flip.side := by
  rw [disjoint_left]
  simp only [Fence.side,Fence.flip,mem_half,inner_neg_left,neg_lt_neg_iff]
  exact fun _ h g => h.not_gt g

open scoped Classical in
lemma path {U : Set F.M} (h : IsCell U) : ∃ s, Path U s := by
  induction h with
  | univ => exact ⟨_,.start⟩
  | empty =>
    let f := east F 1
    have g := Path.single f one_ne_zero
    have p := g.cut f.flip ⟨g.cell, f.flip.ne, fun _ => neg_ne_zero.mpr one_ne_zero⟩
    rw [(fence_disjoint f).inter_eq] at p
    exact ⟨_,p⟩
  | cut h u b hu hb ih =>
    obtain ⟨s,p⟩ := ih
    exact ⟨_,p.cut ⟨u,b,hu⟩ ⟨h,hu,hb⟩⟩

open scoped Classical in
lemma core_xy (F : Frame S) (x : ℝ) :
    x • F.H = Scene.xy x 0 := by simp [Frame.H, Scene.up, Scene.xy, ← WithLp.toLp_smul]

open scoped Classical in
lemma site_core (F : Frame S) (x : ℝ) : F.site (x • F.H) = S.core x := by
  rw [core_xy]; exact F.apt.site_xy_zero _

open scoped Classical in
/-- The rod along the point `x • F.H` with level `a`. -/
def axis (F : Frame S) (x a : ℝ) : Line F.M := rod (x • F.H) a

open scoped Classical in
lemma plot_rod (F : Frame S) (v a) : plot F (rod v a) = rod (F.site v) a := rfl
open scoped Classical in
lemma plot_axis (F : Frame S) (x a) : plot F (axis F x a) = rod (S.core x) a := by
  rw [axis,plot_rod,site_core]

namespace Fence

open scoped Classical in
/-- The point `n • f.u + x • F.H`. -/
def loc (f : Fence F) (x : ℝ) (n : ℕ) := (n:ℝ) • f.u + x • F.H

open scoped Classical in
/-- The line whose `n`-th pair has site `f.loc x n` and score `a - n * f.b`. -/
def line (f : Fence F) (x a : ℝ) : Line F.M :=
  fun n => ⟨f.loc x n, a-n*f.b⟩

open scoped Classical in
lemma line_profile (f : Fence F) (x a n k) :
    (f.line x a n).profile k = a+x*k.fst+n*(⟪f.u,k⟫ - f.b) := by
  simp only [line,Pair.profile,loc,inner_add_left, real_inner_smul_left, Frame.inner_H]
  ring

open scoped Classical in
lemma loc_site (f : Fence F) (x n) :
    F.site (f.loc x n) = Scene.shift x ((n:ℝ) • F.site f.u) :=
  (F.apt.site_shift ..).trans (by rw [F.apt.site_smul (Nat.cast_nonneg _)])

end Fence

open scoped Classical in
lemma east_loc (F : Frame S) (r x n) :
    (east F r).loc x n = ((n:ℝ)+x) • F.H := (add_smul ..).symm
open scoped Classical in
lemma west_loc (F : Frame S) (r x n) :
    (west F r).loc x n = (-(n:ℝ)+x) • F.H := by
  simp [Fence.loc,west,Fence.flip,east,add_smul]

namespace World

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
    {z w : Sig S L α} {x : ℝ} {s : Gates F} {f : Fence F}

open scoped Classical in
/-- For some level `a`, `W` taps `z` on the plot of the line of fence `f` at `x`. -/
def Steep (W : World S v α) (z : Sig S L α) (x : ℝ) (f : Fence F) :=
  ∃ a, W.Tap z (plot F (f.line x a))

open scoped Classical in
/-- `z` is steep at `x` along every fence in `s`. -/
def Keeps (W : World S v α) (z : Sig S L α) (x : ℝ) (s : Gates F) :=
  ∀ f ∈ s, W.Steep z x f

open scoped Classical in
/-- Weaker: anchors can be arbitrary. -/
def Guard (W : World S v α) (z : Sig S L α) (s : Gates F) :=
  ∀ f ∈ s, ∃ x, W.Steep z x f

open scoped Classical in
lemma Keeps.guard (h : W.Keeps z x s) : W.Guard z s :=
  fun _ hf => ⟨x,h _ hf⟩

open scoped Classical in
lemma keeps_empty (W : World S v α) (z x) : W.Keeps z x (∅ : Gates F) := by simp [Keeps]

open scoped Classical in
lemma keeps_insert : W.Keeps z x (insert f s) ↔ W.Steep z x f ∧ W.Keeps z x s := by simp [Keeps]

open scoped Classical in
lemma keeps_singleton : W.Keeps z x {f} ↔ W.Steep z x f := by simp [Keeps]

open scoped Classical in
lemma Keeps.insert (h : W.Keeps z x s) (hf : W.Steep z x f) : W.Keeps z x (insert f s) :=
  keeps_insert.mpr ⟨hf,h⟩

open scoped Classical in
lemma Guard.insert (h : W.Guard z s) (hf : W.Steep z x f) : W.Guard z (insert f s) := by
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · exact ⟨x,hf⟩
  · exact h g hg

open scoped Classical in
lemma Keeps.capture (h : W.Keeps z x s) :
    ∃ T : Lines F, W.Tapped F z T ∧ ∀ ⦃w⦄, W.Tapped F w T → W.Keeps w x s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Tapped], fun _ _ => keeps_empty _ _ _⟩
  | @insert f s _ ih =>
    obtain ⟨⟨a,ha⟩,g⟩ := keeps_insert.mp h
    obtain ⟨T,hT,q⟩ := ih g
    exact ⟨_,hT.insert ha,fun _ hw =>
      (q (fun _ hp => hw _ (Finset.mem_insert_of_mem hp))).insert ⟨a,hw _ (by simp)⟩⟩

open scoped Classical in
lemma Tap.steep_lower {a b} (h : W.Tap z (plot F (f.line x a))) (g : b ≤ a) :
    W.Tap z (plot F (f.line x b)) :=
  h.weaken (Eventually.of_forall fun _ => ⟨rfl, sub_le_sub g le_rfl⟩)

open scoped Classical in
lemma Steep.sub (h : W.Steep z x f) (g : W.Steep w x f) :
    W.Steep (z-w) x f :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := g
  ⟨min a b,(ha.steep_lower (min_le_left ..)).sub (hb.steep_lower (min_le_right ..))⟩

open scoped Classical in
lemma Steep.neg (h : W.Steep z x f) : W.Steep (-z) x f :=
  let ⟨a,ha⟩ := h
  ⟨a,ha.neg⟩

open scoped Classical in
lemma Steep.add (h : W.Steep z x f) (g : W.Steep w x f) : W.Steep (z+w) x f := by
  simpa using h.sub g.neg

open scoped Classical in
lemma Keeps.add (h : W.Keeps z x s) (g : W.Keeps w x s) : W.Keeps (z+w) x s :=
  fun _ hf => (h _ hf).add (g _ hf)

open scoped Classical in
lemma Keeps.sub (h : W.Keeps z x s) (g : W.Keeps w x s) : W.Keeps (z-w) x s :=
  fun _ hf => (h _ hf).sub (g _ hf)

open scoped Classical in
lemma keeps_zero (W : World S v α) (x) (s : Gates F) : W.Keeps 0 x s :=
  fun _ _ => ⟨0,W.tap_zero _⟩

open scoped Classical in
/-- Moving the fence. -/
abbrev fence (f : Fence F) (b : ℝ) : Fence F := ⟨f.u,b,f.ne⟩

open scoped Classical in
lemma steep_scalar (W : World S v α) (x) (r : L) {f : Fence F} (hb : 0 ≤ f.b) :
    W.Steep (algebraMap L _ r) x f := by
  obtain ⟨a,ha⟩ := exp_bound ‖r‖
  exact ⟨a,W.tap_scalar r (Eventually.of_forall fun n => ha.trans (Real.exp_le_exp.mpr (by
    change -a ≤ -(a-n*f.b)
    cash)))⟩

open scoped Classical in
lemma steep_mul {a b} (h : W.Steep z x (fence f a)) (g : W.Steep w x (fence f b))
    (le : a + b ≤ f.b) : W.Steep (z*w) x f := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  refine ⟨c+d, (Tap.mul (x := fun n => F.site (f.loc x n))
    (a := fun n => c-n*a) (b := fun n => d-n*b) hc hd).weaken ?_⟩
  exact Eventually.of_forall fun n => ⟨rfl,by change c+d-n*f.b ≤ c-n*a+(d-n*b); cash⟩

open scoped Classical in
lemma Steep.smul (h : W.Steep z x f) (r : L) : W.Steep (r • z) x f := by
  rw [Algebra.smul_def]
  exact steep_mul (a := 0) (b := f.b) (W.steep_scalar x r le_rfl) h (by simp)

open scoped Classical in
lemma Keeps.smul (h : W.Keeps z x s) (r : L) : W.Keeps (r • z) x s :=
  fun _ hf => (h _ hf).smul r

open scoped Classical in
/-- Some line at this steep location; no control of score. -/
def Contact (W : World S v α) (z : Sig S L α) (x : ℝ) (f : Fence F) :=
  ∃ a : ℕ → ℝ, W.Tap z (plot F (fun n => ⟨f.loc x n,a n⟩))

open scoped Classical in
lemma Steep.contact (h : W.Steep z x f) : W.Contact z x f :=
  let ⟨a,ha⟩ := h
  ⟨fun n => a-n*f.b,ha⟩

open scoped Classical in
lemma Contact.sub (h : W.Contact z x f) (g : W.Contact w x f) : W.Contact (z-w) x f :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := g
  ⟨fun n => min (a n) (b n),
    Tap.sub (ha.weaken (Eventually.of_forall fun _ => ⟨rfl,min_le_left ..⟩))
      (hb.weaken (Eventually.of_forall fun _ => ⟨rfl,min_le_right ..⟩))⟩

variable {r : ℝ}

open scoped Classical in
lemma Steep.right (h : W.Steep z x (east F r)) (hx : W.Eval x z)
    {y} (hy : x < y) : W.Eval y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h
  have hb' : W.Tap z (fun n => ⟨S.core (n+x), b-n*r⟩) :=
    hb.weaken (Eventually.of_forall fun n =>
      ⟨by change _ = F.site ((east F r).loc x n); rw [east_loc,site_core], le_rfl⟩)
  refine ⟨min a b - (y-x)*r-1, ha.bridge hb' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (y-x))] with n hn
  let t := (y-x)/n
  have ht : 0 < t := by cash
  have hg : t < 1 := by cash
  have he : t*n = y-x := by cash
  exact ⟨t,⟨ht,hg⟩, by cash -zeta, by cash -zeta⟩

open scoped Classical in
lemma Steep.left (h : W.Steep z x (west F r)) (hx : W.Eval x z)
    {y} (hy : y < x) : W.Eval y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h
  have hb' : W.Tap z (fun n => ⟨S.core (-(n:ℝ)+x), b-n*(-r)⟩) :=
    hb.weaken (Eventually.of_forall fun n =>
      ⟨by change _ = F.site ((west F r).loc x n); rw [west_loc,site_core], le_rfl⟩)
  refine ⟨min a b - (x-y)*(-r)-1, ha.bridge hb' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (x-y))] with n hn
  let t := (x-y)/n
  have ht : 0 < t := by cash
  have hg : t < 1 := by cash
  have he : t*n = x-y := by cash
  exact ⟨t,⟨ht,hg⟩, by cash -zeta, by cash -zeta⟩

end World
end OAI.NumberTheory.RankCircuits.Virtual
