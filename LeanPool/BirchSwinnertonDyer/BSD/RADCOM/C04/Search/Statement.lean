/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Indices
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Gauss
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Seek.Params
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical

/-! # Statement of the search theorem -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

variable {g n : ℕ}

/-- A natural-number scale on each axis. -/
abbrev Scale (g : ℕ) := Axis g → ℕ
/-- The labels on axis `i`. -/
abbrev Lab (n : ℕ) (i : Axis g) := Fin (cnt g n i)
/-- A label on every axis. -/
abbrev Labs (g n : ℕ) := (i : Axis g) → Lab n i

/-- Typically an Ioc interval. -/
structure Seg where
  /-- The lower endpoint of the segment. -/
  lo : ℝ
  /-- The upper endpoint of the segment. -/
  hi : ℝ

/-- The half-open interval `(lo, hi]` of a segment. -/
def Seg.set (s : Seg) : Set ℝ := Set.Ioc s.lo s.hi
/-- The length `hi - lo`. -/
def Seg.width (s : Seg) : ℝ := s.hi - s.lo

/-- The segment is well ordered and contained in `outer`. -/
def Seg.Inside (s outer : Seg) : Prop :=
  outer.lo ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ outer.hi

/-- The segment `[-1/n, 1/n]`. -/
def xspan (n : ℕ) : Seg := ⟨-(1 / n), 1 / n⟩

/-- The upper bound of an axis coordinate: `1/n` on axis zero and `1` otherwise. -/
def bound (n : ℕ) (i : Axis g) : ℝ := if i = 0 then 1 / n else 1

/-- The segment from `0` to `bound n i`. -/
def uspan (n : ℕ) (i : Axis g) : Seg := ⟨0, bound n i⟩

/-- A point of the coordinate domain: a transverse coordinate and one coordinate per axis, within
their spans. -/
structure Coord (g n : ℕ) where
  /-- The transverse coordinate. -/
  x : ℝ
  /-- The coordinate on each axis. -/
  u : Axis g → ℝ
  xmem : x ∈ (xspan n).set
  umem (i) : u i ∈ (uspan n i).set

/-- A transverse segment and a segment on every axis. -/
structure Rect (g : ℕ) where
  /-- The transverse side. -/
  x : Seg
  /-- The side on each axis. -/
  u : Axis g → Seg

/-- The set of coordinates inside the rectangle. -/
def Rect.event (b : Rect g) : Set (Coord g n) :=
  {r | r.x ∈ b.x.set ∧ ∀ i, r.u i ∈ (b.u i).set}

/-- The product of the side widths. -/
def Rect.vol (b : Rect g) : ℝ := b.x.width * ∏ i, (b.u i).width

/-- All sides lie inside their allowed spans. -/
def Rect.Ok (n : ℕ) (b : Rect g) : Prop :=
  b.x.Inside (xspan n) ∧ ∀ i, (b.u i).Inside (uspan n i)

/-- Pre-scale slot and prefix data.

For each list containing one actual label on each axis, all the prefix
cuts are read in common coordinates. Axis zero label identifies the slot.
`west` = rectangular prefix on axis zero; `front` = single-coordinate
prefix on a positive axis; `rear` = reserve prefix there.
-/
structure Atlas (g n : ℕ) (L : Type 1) where
  /-- The relation stating that a lattice element represents a coordinate set under labels. -/
  Has : Labs g n → Set (Coord g n) → L → Prop
  /-- The lattice element for a zeroth-axis label, segment and real parameter. -/
  west : Lab n (0 : Axis g) → Seg → ℝ → L
  /-- The front lattice element for a label on axis `i` and real parameter. -/
  front : Lab n (0 : Axis g) → (i : Axis g) → Lab n i → ℝ → L
  /-- The reserve prefix element on a positive axis. -/
  rear : Lab n (0 : Axis g) → Axis g → ℝ → L

variable {L R : Type 1} [RankLat L] [RankLat R]

/-- Laws of an atlas: compatibility with intersections, unions and inclusions, volumes of gaps and
west cuts. -/
structure Atlas.Ok (A : Atlas g n L) : Prop where
  bot (l) : A.Has l ∅ ⊥
  inf {l e f U V} : A.Has l e U → A.Has l f V → A.Has l (e ∩ f) (U ⊓ V)
  sup {l e f U V} : A.Has l e U → A.Has l f V → A.Has l (e ∪ f) (U ⊔ V)
  mono {l e f U V} : A.Has l e U → A.Has l f V → e ⊆ f → U ≤ V
  rect {l e f U V} : A.Has l e U → A.Has l f V →
    ∀ b : Rect g, b.Ok n → e \ f = b.event → gap U V = b.vol
  west (l) {s : Seg} (hs : s.Inside (xspan n)) {h} (hh : h ∈ Set.Icc (0 : ℝ) (1 / n)) :
    A.Has l {r | r.x ∈ s.set ∧ r.u 0 ≤ h} (A.west (l 0) s h)
  front (l) {i} (hi : i ≠ 0) {h} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    A.Has l {r | r.u i ≤ h} (A.front (l 0) i (l i) h)
  rear (l) {i} (hi : i ≠ 0) {h} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    A.Has l {r | h < r.u i} (A.rear (l 0) i h)
  west_free (s : Lab n (0 : Axis g) → Seg) (h : Lab n (0 : Axis g) → ℝ)
      (hs : ∀ a, (s a).Inside (xspan n)) (hh : ∀ a, h a ∈ Set.Icc (0 : ℝ) (1 / n))
      (small : ∑ a, (s a).width * h a ≤ 1) :
    len (⨆ a, A.west a (s a) (h a)) = ∑ a, len (A.west a (s a) (h a))
  front_free (z) {i : Axis g} (hi : i ≠ 0) (h : Lab n i → ℝ)
      (hh : ∀ a, h a ∈ Set.Icc (0 : ℝ) 1) (full : ∑ a, h a = 1) :
    len (⨆ a, A.front z i a (h a)) = ∑ a, len (A.front z i a (h a))

/-- Thickness of small simplex, normalized age units. Also normalized
offset width at axis zero. -/
def widthOne (n : ℕ) (i : Axis g) (u : ℕ) : ℝ :=
  if i = 0 then scaleOne n u / N n ^ 2 else vOne n i u

/-- The width `widthOne n i (j i)` on axis `i`. -/
def width (n : ℕ) (j : Scale g) (i : Axis g) : ℝ := widthOne n i (j i)

/-- The segment of axis-zero width at offset `off g n b t`. -/
def band (n : ℕ) (j : Scale g) (b t : ℕ) : Seg :=
  let w := width n j 0
  let x := centerBase n 0 w + off g n b t * w
  ⟨x, x + w⟩

/-- Event for a positive level. -/
def simplex (j : Scale g) (b t : ℕ) (s : ℝ) : Set (Coord g n) :=
  {r | r.x ∈ (band n j b t).set ∧ s ≤ 1 - ∑ i, r.u i / width n j i}

/-- A target flag for every choice of labels, bin and offset. -/
abbrev Target (g n : ℕ) (L : Type 1) [RankLat L] :=
  Labs g n → Fin n → Fin (grids g n) → F L

/-- The high threshold `sd n j * tz g n z`. -/
def high (n : ℕ) (j : Scale g) (z : ℝ) : ℝ := sd n j * tz g n z

/-- Targets at one stage: all corresponding high levels are contained in P,
and for fixed labels the mass of the join in any bin is `price`.
-/
structure Input (j : Scale g) (A : Atlas g n L) (G : F L → F R) (z price : ℝ)
    (P : R) (f : Target g n L) : Prop where
  atlas : A.Ok
  gauss : IsGauss G
  cap (l b t) : InCap 0 1 (f l b t)
  level (l) (b : Fin n) (t : Fin (grids g n)) {s : ℝ} (hs : 0 < s) :
    A.Has l (simplex j b t s) (cut (f l b t) s)
  avg (l b t) : len (f l b t) = mass n j
  norm (l b t) : size (f l b t) = sd n j
  high_le (l b t) : cut (G (f l b t)) (high n j z) ≤ P
  bin (l b) : len (⨆ t, cut (G (f l b t)) (high n j z)) = price
  compat (l b) : ∃ s, ConeFlat s ∧ ∀ t, f l b t ∈ s
  lower : Real.exp (-(T g n ^ 2) / 2) / T g n ^ 2 ≤ price

/-- The quantity `n * price * ∏ i, K n j i`. -/
def weight (n : ℕ) (j : Scale g) (price : ℝ) : ℝ :=
  n * price * ∏ i, K n j i

/-- The sum of the gaps between `P` and cuts of the rescaled `G f₁` over `[a, t]` and of `G f₂` over
`[t, b]`. -/
def integrated (G : F L → F R) (scale : ℝ) (P : R)
    (f₁ f₂ : F L) (a t b : ℝ) : ℝ :=
  (∫ s in a..t, gap P (cut (dil scale⁻¹ (G f₁)) s)) +
  ∫ s in t..b, gap P (cut (dil scale⁻¹ (G f₂)) s)

/-- Scales together with a natural number. -/
abbrev Index (g : ℕ) := Scale g × ℕ
/-- The search filter given by the ultrafilter `findUF (g + 1)`. -/
abbrev searches (g : ℕ) : Filter (Index g) := (findUF (g + 1)).toFilter

/-- Integrated gap estimate for common restriction.

This is a proposition to be proved, not an extra hypothesis. Note the
dependencies: atlas, L, and two tests do not depend on choice of scales.
Endpoints (including test threshold t), g and z are fixed.
-/
def Statement : Prop :=
  ∀ {g : ℕ} {L R : ℕ → Type 1} [∀ n, RankLat (L n)] [∀ n, RankLat (R n)]
    (A : ∀ n, Atlas g n (L n)) (G : ∀ n, F (L n) → F (R n))
    (z : ℝ) (price : Index g → ℝ) (P : ∀ i : Index g, R i.2)
    (_setup : ∀ᶠ i in searches g,
      ∃ f, Input i.1 (A i.2) (G i.2) z (price i) (P i) f)
    (f₁ f₂ : ∀ n, F (L n))
    {a t b : ℝ} (_ha : a ≤ t) (_hb : t ≤ b)
    (_h₁ : ∀ᶠ i in searches g, InCap a b (f₁ i.2))
    (_h₂ : ∀ᶠ i in searches g, InCap a b (f₂ i.2))
    (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ i in searches g,
      weight i.2 i.1 (price i) * (b - len (f₁ i.2 ⊔ f₂ i.2) - ε) ≤
        integrated (G i.2) (lam i.2 i.1) (P i) (f₁ i.2) (f₂ i.2) a t b

end OAI.NumberTheory.BSD.RADCOM.Find.Search
