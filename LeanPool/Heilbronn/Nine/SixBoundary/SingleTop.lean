/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Basic
public import LeanPool.Heilbronn.Nine.SixBoundary.SingleCommon.Basic
public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Words
public import LeanPool.Heilbronn.Nine.SixBoundary.SingleTop.Trees
public import LeanPool.Heilbronn.Nine.SixBoundary.Hull
public import LeanPool.Heilbronn.Nine.Hulls.QuadrilateralHull
public import LeanPool.Heilbronn.Nine.Corners.OneCornerCompletion
public import LeanPool.Heilbronn.Nine.TypeII.TypeII.EndpointTriangle
public import LeanPool.Heilbronn.Common.Plane

/-! # One opposite-cap point and two anchor-interior points in N

The six-boundary case with one free point in the opposite cap `T` and two strictly inside the
anchor hexagon (strict bound, no equality case).

**Setting.** The N anchors `A=(0,a), H=(0,h), B=(b,0), C=(c,0), D=(1,d), F=(f,1)`
(`NAnchors`); one free point `X` in the opposite cap `T = DF(1,1)` (`InCapT`, square-side
positions allowed; the corner is virtual) and two free points `P, Q` strictly inside the anchor
hexagon `ABCDFH` (`InHexagon`). The configuration is `nConfig a h b c d f X P Q`. Transposition
preserves the placement, so the proof imposes `f ≤ d`; the results that use it carry the
hypothesis `f ≤ d`. Contradiction hypothesis: every actual doubled area is at least `s = 8/73`,
written `4/73 ≤ minTriangleArea (nConfig a h b c d f X P Q)`; `ρ = 49/60 < (4+2√3)s`.
Notation: `L = h-a`, `M = c-b`, `W = [HCDF] = 1-(h-d)(c-f)`, `δ = (1-d)(1-f)`; the full hull is
the heptagon `(V₀,…,V₆) = (A,B,C,D,X,F,H)` (`heptagon`); "below HC" is `[HCR] < 0`.

**Results.**
* `singleTop_lt`: `minTriangleArea < 4/73 < A₀` throughout the family.
* `fam_anchor_bounds`: `aM, bL ≥ s`, `h ≥ s/M + s/b`, `hc ≥ sc²/(bM) ≥ 4s`, `a, b > 1/8`,
  `h, c ≥ 4s`, `L, M ≥ s`.
* `sarea_DXF_eq`, `Conf.cap`: the two forms of `[DXF]`; `x_X-f, y_X-d ≥ s`, `δ ≥ s`, `d < 7/8`,
  `f < 67/100`.
* `projection_identities`, `Conf.boxP`: the projection identities; `s ≤ r_x, r_y ≤ 1-s` for `R ∈
{P,Q}`.
* `ears_lt_and_capacity`: the six ears have doubled area `< 13/16`, none contains both `P, Q`.
* `Conf.one_below`: at most one of `P, Q` is below `HC`.
* `W_bounds`: `W ≥ 4s` (mixed class), `W ≥ 8s` (upper class).
* `Conf.mixedP`: bounds for the lower point of the mixed class.
* `heptagon_hull`: the heptagon is strictly convex with `P, Q` inside.
* `exists_hexagonWord`: 57 heptagon words, 52 with `r₃ ≥ 2` (19 lower, 33 upper); `P, Q` have words
in
  this list.
* `SixBoundarySingle.diagonal_separation`: the diagonal separation rule in `HCDF`.
* `Conf.quadPair`, `SixBoundarySingle.QuadPair.pair_cover`: the two upper-pair exclusions behind
  the 884 base pairs (no common diagonal sector; the isolated vertex of a one-diagonal
  separation).
* `no_hexagonWord_pair`: the 616 fixed cubic certificates: with `f ≤ d` no pair of words is
  possible.

**Proof organization.** The geometric results are proved for the structure `Conf`
(`Heilbronn.Nine.SixBoundary.SingleTop.Basic`), with the points indexed as in the certificate
model (`cfg`: `A, B, C, D, X, F, H, P, Q`); the geometry shared with the single-side cover (the
anchor hexagon, the quadrilateral `HCDF` with two interior points) is in
`Heilbronn.Nine.SixBoundary.SingleCommon.Basic`. The finite part of the words is
`Heilbronn.Nine.SixBoundary.SingleTop.Words`. The certificates form the cover of
`Heilbronn.Nine.SixBoundary.SingleTop.Model`, whose 884 base pairs and 893 cells are checked by the
kernel in `Heilbronn.Nine.SixBoundary.SingleTop.Trees*` (97,730 terms; a certificate reused on a
cell where its cost has a larger threshold is rewritten there with `q_ref = q_tgt + δ`, so the
expansion is unchanged); here `Cell.false` proves the soundness of the cover
(`Cover.checkTree_sound`), and `no_hexagonWord_pair` assembles it.

The results are stated under the contradiction hypothesis `4/73 ≤ minTriangleArea` and, where
used, the normalization `f ≤ d`. The hypothesis of
`OneCornerCompletion.minTriangleArea_lt_of_centralPair` and
`OneCornerCompletion.isolates_of_mixed_pair` (minimum at least `(7/64)·area(HCDF)`) follows from
`4/73 > 7/128 ≥ 7W/128` (`Conf.quadPair`). The hull-triangle signs are derived from
the coordinates in `Conf.hull` (the anchor triangles directly, the triangles with `X` through the
cap combination `cap_nonneg`).
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Nine.SixBoundarySingleTop

open Heilbronn.Nine.SixBoundary Heilbronn.Nine.SixBoundarySingle Cover Cert Cert.Expr

/-- The full hull: the heptagon `(V₀, …, V₆) = (A, B, C, D, X, F, H)`. -/
def heptagon (a h b c d f : ℝ) (X : Point) : Fin 7 → Point :=
  ![ptA a, ptB b, ptC c, ptD d, X, ptF f, ptH h]

/-- The single-top placement: N anchors, `X` in the opposite cap `DF(1,1)`, `P, Q` strictly
inside the anchor hexagon. -/
def SingleTopFamily (a h b c d f : ℝ) (X P Q : Point) : Prop :=
  NAnchors a h b c d f ∧ InCapT d f X ∧ InHexagon a h b c d f P ∧ InHexagon a h b c d f Q

/-- The 52 radial words of an interior point of the heptagon that lies inside the anchor
hexagon: the heptagon words (`radialWords 7`, 57 of them) with the extra edge test `DF`,
`r₃ ≥ 2`. -/
def hexagonWords : Finset (Fin 7 → Fin 7) :=
  (radialWords 7).filter fun r => 2 ≤ (r 3 : ℕ)

variable {a h b c d f : ℝ} {X P Q : Point}

theorem Conf.ofFam (hfam : SingleTopFamily a h b c d f X P Q)
    (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X P Q)) : Conf a h b c d f X P Q :=
  ⟨hfam.1, hfam.2.1, hfam.2.2.1, hfam.2.2.2, hmin⟩

theorem heptagon_eq (i : Fin 7) : heptagon a h b c d f X i = cfg a h b c d f X P Q i := by
  fin_cases i <;> rfl

/-! ### Affine bounds and area costs -/

/-- The anchor bounds of `fam_anchor_bounds`. -/
theorem Conf.anchor (H : Conf a h b c d f X P Q) :
    8 / 73 ≤ a * (c - b) ∧ 8 / 73 ≤ b * (h - a) ∧ 8 / 73 / (c - b) + 8 / 73 / b ≤ h ∧
      8 / 73 * c ^ 2 / (b * (c - b)) ≤ h * c ∧ 4 * (8 / 73) ≤ 8 / 73 * c ^ 2 / (b * (c - b)) ∧
      1 / 8 < b ∧ 1 / 8 < a ∧ 4 * (8 / 73) ≤ h ∧ 4 * (8 / 73) ≤ c ∧ 8 / 73 ≤ h - a ∧
      8 / 73 ≤ c - b := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  have e1 : 8 / 73 ≤ a * (c - b) := by
    have := H.ge 0 1 2 (hpos := (hex_ABC H.hN).le)
    simp only [cfg, sarea, ptA, ptB, ptC] at this; linarith
  have e2 : 8 / 73 ≤ b * (h - a) := by
    have := H.ge 0 1 6 (hpos := (hex_ABH H.hN).le)
    simp only [cfg, sarea, ptA, ptB, ptH] at this; linarith
  have hM : 0 < c - b := by linarith
  have e3 : 8 / 73 / (c - b) + 8 / 73 / b ≤ h := by
    have h1 : 8 / 73 / (c - b) ≤ a := by rw [div_le_iff₀ hM]; linarith
    have h2 : 8 / 73 / b ≤ h - a := by rw [div_le_iff₀ hb]; linarith
    linarith
  have e4 : 8 / 73 * c ^ 2 / (b * (c - b)) ≤ h * c := by
    have e : 8 / 73 * c ^ 2 / (b * (c - b)) = c * (8 / 73 / (c - b) + 8 / 73 / b) := by
      field_simp; ring
    rw [e]; nlinarith
  have e5 : 4 * (8 / 73) ≤ 8 / 73 * c ^ 2 / (b * (c - b)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (b - (c - b))]
  have hb8 : 1 / 8 < b := by
    have h1 : 8 / 73 ≤ a * (1 - b) := by nlinarith
    have key : 8 / 73 < b * (1 - b) := by
      nlinarith [mul_pos (mul_pos hb (show 0 < 1 - b by linarith)) (show 0 < 1 - h by linarith),
        mul_le_mul_of_nonneg_left h1 hb.le,
        mul_le_mul_of_nonneg_left e2 (show 0 ≤ 1 - b by linarith)]
    nlinarith [sq_nonneg (1 / 8 - b)]
  have ha8 : 1 / 8 < a := by
    have h1 : 8 / 73 ≤ b * (1 - a) := by nlinarith
    have key : 8 / 73 < a * (1 - a) := by
      nlinarith [mul_pos (mul_pos ha (show 0 < 1 - a by linarith)) (show 0 < 1 - c by linarith),
        mul_le_mul_of_nonneg_left h1 ha.le,
        mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 - a by linarith)]
    nlinarith [sq_nonneg (1 / 8 - a)]
  refine ⟨e1, e2, e3, e4, e5, hb8, ha8, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ h by linarith) (show 0 ≤ 1 - c by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ 1 - h by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ h - a by linarith) (show 0 ≤ 1 - b by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ c - b by linarith) (show 0 ≤ 1 - a by linarith)]

/-- The anchor bounds, with `s = 8/73`, `L = h-a`, `M = c-b`: `aM ≥ s`, `bL ≥ s`,
`h ≥ s/M + s/b`, `hc ≥ sc²/(bM) ≥ 4s`; `b, a > 1/8`; `h, c ≥ 4s`; `L, M ≥ s`. -/
theorem fam_anchor_bounds {a h b c d f : ℝ} {X P Q : Point}
    (hfam : SingleTopFamily a h b c d f X P Q)
    (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X P Q)) :
    let s : ℝ := 8 / 73
    s ≤ a * (c - b) ∧ s ≤ b * (h - a) ∧ s / (c - b) + s / b ≤ h ∧
      s * c ^ 2 / (b * (c - b)) ≤ h * c ∧ 4 * s ≤ s * c ^ 2 / (b * (c - b)) ∧
      1 / 8 < b ∧ 1 / 8 < a ∧ 4 * s ≤ h ∧ 4 * s ≤ c ∧ s ≤ h - a ∧ s ≤ c - b :=
  (Conf.ofFam hfam hmin).anchor

/-- The two forms of the cap determinant:
`[DXF] = (1-d)(x_X-f) - (1-f)(1-y_X) = (1-f)(y_X-d) - (1-d)(1-x_X)`. -/
theorem sarea_DXF_eq (d f : ℝ) (X : Point) :
    sarea (ptD d) X (ptF f) = (1 - d) * (X.1 - f) - (1 - f) * (1 - X.2) ∧
      sarea (ptD d) X (ptF f) = (1 - f) * (X.2 - d) - (1 - d) * (1 - X.1) := by
  constructor <;> simp only [sarea] <;> ring

/-- The cap bounds. -/
theorem Conf.cap (H : Conf a h b c d f X P Q) (hfd : f ≤ d) :
    8 / 73 ≤ X.1 - f ∧ 8 / 73 ≤ X.2 - d ∧ 8 / 73 ≤ (1 - d) * (1 - f) ∧ d < 7 / 8 ∧
      f < 67 / 100 := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  obtain ⟨⟨x0, x1, y0, y1⟩, hT⟩ := H.hX
  have hb8 := H.anchor.2.2.2.2.2.1
  have hDXF : 8 / 73 ≤ sarea (ptD d) X (ptF f) := by
    have := H.ge 3 4 5 (hpos := by
      change 0 ≤ sarea (ptD d) X (ptF f)
      rw [sarea_swap₂₃]; linarith)
    simpa only [cfg] using this
  obtain ⟨e1, e2⟩ := sarea_DXF_eq d f X
  have k1 : 8 / 73 ≤ (1 - d) * (X.1 - f) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - f by linarith) (show 0 ≤ 1 - X.2 by linarith)]
  have k2 : 8 / 73 ≤ (1 - f) * (X.2 - d) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - d by linarith) (show 0 ≤ 1 - X.1 by linarith)]
  have hδ : 8 / 73 ≤ (1 - d) * (1 - f) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - d by linarith) (show 0 ≤ 1 - X.1 by linarith)]
  refine ⟨?_, ?_, hδ, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 - f ≤ 7 / 8 by linarith)
      (show 0 ≤ 1 - d by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 - d ≤ 1 - f by linarith)
      (show 0 ≤ 1 - f by linarith)]

/-- The exact projection identities, for every point `R`:
`(1-f)[CDR] + (1-c)[DFR] = [CDF](1-r_x)` and `(1-h)[DFR] + (1-d)[FHR] = [DFH](1-r_y)`. -/
theorem projection_identities (h c d f : ℝ) (R : Point) :
    (1 - f) * sarea (ptC c) (ptD d) R + (1 - c) * sarea (ptD d) (ptF f) R =
        sarea (ptC c) (ptD d) (ptF f) * (1 - R.1) ∧
      (1 - h) * sarea (ptD d) (ptF f) R + (1 - d) * sarea (ptF f) (ptH h) R =
        sarea (ptD d) (ptF f) (ptH h) * (1 - R.2) := by
  constructor <;> simp only [sarea] <;> ring

/-- The interior box of `P`. -/
theorem Conf.boxP (H : Conf a h b c d f X P Q) :
    8 / 73 ≤ P.1 ∧ P.1 ≤ 1 - 8 / 73 ∧ 8 / 73 ≤ P.2 ∧ P.2 ≤ 1 - 8 / 73 := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := H.hP
  have hHA : 8 / 73 ≤ sarea (ptH h) (ptA a) P := H.ge 6 0 7 (hpos := p6.le)
  have hBC : 8 / 73 ≤ sarea (ptB b) (ptC c) P := H.ge 1 2 7 (hpos := p2.le)
  have hCD : 8 / 73 ≤ sarea (ptC c) (ptD d) P := H.ge 2 3 7 (hpos := p3.le)
  have hDF : 8 / 73 ≤ sarea (ptD d) (ptF f) P := H.ge 3 5 7 (hpos := p4.le)
  have hFH : 8 / 73 ≤ sarea (ptF f) (ptH h) P := H.ge 5 6 7 (hpos := p5.le)
  obtain ⟨e1, e2⟩ := projection_identities h c d f P
  have hCDF := hex_CDF H.hN
  have hDFH := hex_DFH H.hN
  have b1 : sarea (ptC c) (ptD d) (ptF f) ≤ (1 - f) + (1 - c) := by
    simp only [sarea]; nlinarith [mul_nonneg (show 0 ≤ 1 - d by linarith) (show 0 ≤ c - f by
        linarith)]
  have b2 : sarea (ptD d) (ptF f) (ptH h) ≤ (1 - h) + (1 - d) := by
    simp only [sarea]; nlinarith [mul_nonneg (show 0 ≤ 1 - f by linarith) (show 0 ≤ h - d by
        linarith)]
  simp only [sarea] at hHA hBC
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ 1 - (h - a) by linarith) (show 0 ≤ P.1 by nlinarith)]
  · nlinarith [mul_le_mul_of_nonneg_left hCD (show 0 ≤ 1 - f by linarith),
      mul_le_mul_of_nonneg_left hDF (show 0 ≤ 1 - c by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 1 - (c - b) by linarith) (show 0 ≤ P.2 by nlinarith)]
  · nlinarith [mul_le_mul_of_nonneg_left hDF (show 0 ≤ 1 - h by linarith),
      mul_le_mul_of_nonneg_left hFH (show 0 ≤ 1 - d by linarith)]

theorem Conf.boxQ (H : Conf a h b c d f X P Q) :
    8 / 73 ≤ Q.1 ∧ Q.1 ≤ 1 - 8 / 73 ∧ 8 / 73 ≤ Q.2 ∧ Q.2 ≤ 1 - 8 / 73 :=
  H.swap.boxP

theorem Conf.sqP (H : Conf a h b c d f X P Q) : P ∈ unitSquare := by
  obtain ⟨a1, a2, a3, a4⟩ := H.boxP
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Conf.sqQ (H : Conf a h b c d f X P Q) : Q ∈ unitSquare := H.swap.sqP

/-- The six anchor ears have doubled area below `13/16`, and none contains both `P` and `Q`. -/
theorem Conf.ears (H : Conf a h b c d f X P Q) :
    (sarea (ptA a) (ptB b) (ptH h) < 13 / 16 ∧ sarea (ptA a) (ptB b) (ptC c) < 13 / 16 ∧
      sarea (ptB b) (ptC c) (ptD d) < 13 / 16 ∧ sarea (ptC c) (ptD d) (ptF f) < 13 / 16 ∧
      sarea (ptD d) (ptF f) (ptH h) < 13 / 16 ∧ sarea (ptF f) (ptH h) (ptA a) < 13 / 16) ∧
    ¬ (InTriangle P (ptA a) (ptB b) (ptH h) ∧ InTriangle Q (ptA a) (ptB b) (ptH h)) ∧
    ¬ (InTriangle P (ptA a) (ptB b) (ptC c) ∧ InTriangle Q (ptA a) (ptB b) (ptC c)) ∧
    ¬ (InTriangle P (ptB b) (ptC c) (ptD d) ∧ InTriangle Q (ptB b) (ptC c) (ptD d)) ∧
    ¬ (InTriangle P (ptC c) (ptD d) (ptF f) ∧ InTriangle Q (ptC c) (ptD d) (ptF f)) ∧
    ¬ (InTriangle P (ptD d) (ptF f) (ptH h) ∧ InTriangle Q (ptD d) (ptF f) (ptH h)) ∧
    ¬ (InTriangle P (ptF f) (ptH h) (ptA a) ∧ InTriangle Q (ptF f) (ptH h) (ptA a)) := by
  have k := SixBoundaryHull.ears_sarea_lt_atMostOne H.hN H.hX.1 H.sqP H.sqQ (by linarith [H.hmin])
  obtain ⟨e, ⟨-, -, m1⟩, ⟨-, -, m2⟩, ⟨-, -, m3⟩, ⟨-, -, m4⟩, ⟨-, -, m5⟩, ⟨-, -, m6⟩⟩ := k
  exact ⟨e, m1, m2, m3, m4, m5, m6⟩

/-- The six anchor ears `ABH, ABC, BCD, CDF, DFH, FHA` have doubled area `< 13/16`
(`SixBoundaryHull.ears_sarea_lt_atMostOne` at the weaker threshold `7/64`), and none of them
contains both `P`
and `Q` (the two-interior-point triangle theorem). -/
theorem ears_lt_and_capacity {a h b c d f : ℝ} {X P Q : Point}
    (hfam : SingleTopFamily a h b c d f X P Q)
    (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X P Q)) :
    (sarea (ptA a) (ptB b) (ptH h) < 13 / 16 ∧ sarea (ptA a) (ptB b) (ptC c) < 13 / 16 ∧
      sarea (ptB b) (ptC c) (ptD d) < 13 / 16 ∧ sarea (ptC c) (ptD d) (ptF f) < 13 / 16 ∧
      sarea (ptD d) (ptF f) (ptH h) < 13 / 16 ∧ sarea (ptF f) (ptH h) (ptA a) < 13 / 16) ∧
    ¬ (InTriangle P (ptA a) (ptB b) (ptH h) ∧ InTriangle Q (ptA a) (ptB b) (ptH h)) ∧
    ¬ (InTriangle P (ptA a) (ptB b) (ptC c) ∧ InTriangle Q (ptA a) (ptB b) (ptC c)) ∧
    ¬ (InTriangle P (ptB b) (ptC c) (ptD d) ∧ InTriangle Q (ptB b) (ptC c) (ptD d)) ∧
    ¬ (InTriangle P (ptC c) (ptD d) (ptF f) ∧ InTriangle Q (ptC c) (ptD d) (ptF f)) ∧
    ¬ (InTriangle P (ptD d) (ptF f) (ptH h) ∧ InTriangle Q (ptD d) (ptF f) (ptH h)) ∧
    ¬ (InTriangle P (ptF f) (ptH h) (ptA a) ∧ InTriangle Q (ptF f) (ptH h) (ptA a)) :=
  (Conf.ofFam hfam hmin).ears

/-- At most one interior point below `HC`. -/
theorem Conf.one_below (H : Conf a h b c d f X P Q) :
    ¬ (sarea (ptH h) (ptC c) P < 0 ∧ sarea (ptH h) (ptC c) Q < 0) := by
  rintro ⟨hPl, hQl⟩
  have bP := H.boxP
  have bQ := H.boxQ
  have hT : ∀ R : Point, sarea (ptH h) (ptC c) R < 0 → 0 ≤ R.1 → 0 ≤ R.2 →
      QuadrilateralHull.InT0 h c R := fun R hR h1 h2 =>
    ⟨h1, h2, by simp only [sarea] at hR; nlinarith⟩
  have k := QuadrilateralHull.nConfig_two_in_T0_exclusion H.hN H.hX.1 H.sqP H.sqQ
    (Or.inr (Or.inr ⟨hT P hPl (by linarith) (by linarith), hT Q hQl (by linarith) (by linarith)⟩))
  linarith [k.1, k.2.1, H.hmin]

/-- The fan subdivision of `HCDF` from an upper point. -/
theorem Conf.fanP (H : Conf a h b c d f X P Q) (hu : 0 < sarea (ptH h) (ptC c) P) :
    4 * (8 / 73) ≤ 1 - (h - d) * (c - f) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := H.hP
  have s1 : 8 / 73 ≤ sarea (ptH h) (ptC c) P := H.ge 6 2 7 (hpos := hu.le)
  have s2 : 8 / 73 ≤ sarea (ptC c) (ptD d) P := H.ge 2 3 7 (hpos := p3.le)
  have s3 : 8 / 73 ≤ sarea (ptD d) (ptF f) P := H.ge 3 5 7 (hpos := p4.le)
  have s4 : 8 / 73 ≤ sarea (ptF f) (ptH h) P := H.ge 5 6 7 (hpos := p5.le)
  have e : sarea (ptH h) (ptC c) P + sarea (ptC c) (ptD d) P + sarea (ptD d) (ptF f) P +
      sarea (ptF f) (ptH h) P = 1 - (h - d) * (c - f) := by simp only [sarea]; ring
  linarith

/-- The upper class: `W ≥ 8s` by `QuadrilateralHull.minTriangleArea_six_le_quadArea_div_eight`. -/
theorem Conf.W_upper (H : Conf a h b c d f X P Q) (hPu : 0 < sarea (ptH h) (ptC c) P)
    (hQu : 0 < sarea (ptH h) (ptC c) Q) : 8 * (8 / 73) ≤ 1 - (h - d) * (c - f) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := H.hP
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := H.hQ
  have hq : QuadrilateralHull.ConvexQuad (ptH h) (ptC c) (ptD d) (ptF f) := by
    refine ⟨?_, hex_CDF H.hN, hex_DFH H.hN, ?_⟩
    · rw [← sarea_cycle]; exact hex_CDH H.hN
    · rw [sarea_cycle]; exact hex_CFH H.hN
  have k := (QuadrilateralHull.minTriangleArea_six_le_quadArea_div_eight hq ⟨hPu.le, p3.le, p4.le,
      p5.le⟩
    ⟨hQu.le, q3.le, q4.le, q5.le⟩).1
  have hm := H.sub (by norm_num) ![6, 2, 3, 5, 7, 8] (by intro x; fin_cases x <;> decide)
    (by decide)
  have e : (fun x => cfg a h b c d f X P Q (![6, 2, 3, 5, 7, 8] x)) =
      ![ptH h, ptC c, ptD d, ptF f, P, Q] := by funext x; fin_cases x <;> rfl
  rw [e] at hm
  have hA : QuadrilateralHull.quadArea (ptH h) (ptC c) (ptD d) (ptF f) =
      (1 - (h - d) * (c - f)) / 2 := by
    simp only [QuadrilateralHull.quadArea, sarea]; ring
  rw [hA] at k
  linarith

/-- With `s = 8/73` and `W = 1-(h-d)(c-f)`: in the mixed class (one of `P, Q` below `HC`, the
other above) `W ≥ 4s` (fan subdivision); in the upper class (both above `HC`) `W ≥ 8s` (by the
six-point quadrilateral theorem `QuadrilateralHull.minTriangleArea_six_le_quadArea_div_eight`). -/
theorem W_bounds {a h b c d f : ℝ} {X P Q : Point}
    (hfam : SingleTopFamily a h b c d f X P Q)
    (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X P Q)) :
    (((sarea (ptH h) (ptC c) P < 0 ∧ 0 < sarea (ptH h) (ptC c) Q) ∨
        (0 < sarea (ptH h) (ptC c) P ∧ sarea (ptH h) (ptC c) Q < 0)) →
        4 * (8 / 73) ≤ 1 - (h - d) * (c - f)) ∧
      ((0 < sarea (ptH h) (ptC c) P ∧ 0 < sarea (ptH h) (ptC c) Q) →
        8 * (8 / 73) ≤ 1 - (h - d) * (c - f)) := by
  have H := Conf.ofFam hfam hmin
  refine ⟨?_, fun ⟨h1, h2⟩ => H.W_upper h1 h2⟩
  rintro (⟨-, hu⟩ | ⟨hu, -⟩)
  · exact H.swap.fanP hu
  · exact H.fanP hu

/-- `7/11 < s/(3 - 2√2)`. -/
theorem seven_eleven_lt : (7 / 11 : ℝ) < 8 / 73 / (3 - 2 * Real.sqrt 2) := by
  have h2 : (14139 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2' : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- The endpoint bound `hc ≥ s/(3 - 2√2)` for a lower point `P`. -/
theorem Conf.hc_endpoint (H : Conf a h b c d f X P Q) (hlow : sarea (ptH h) (ptC c) P < 0) :
    8 / 73 / (3 - 2 * Real.sqrt 2) ≤ h * c := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  have bP := H.boxP
  have hO : 0 < sarea ((0 : ℝ), (0 : ℝ)) (ptC c) (ptH h) := by
    simp only [sarea]; nlinarith [mul_pos (show 0 < h by linarith) (show 0 < c by linarith)]
  have hset : ({ptH h, ptC c, ((0 : ℝ), (0 : ℝ))} : Set Point) =
      {((0 : ℝ), (0 : ℝ)), ptC c, ptH h} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have mA : ptA a ∈ convexHull ℝ ({ptH h, ptC c, ((0 : ℝ), (0 : ℝ))} : Set Point) := by
    rw [hset]
    refine mem_convexHull_of_sarea hO ?_ ?_ ?_ <;> simp only [sarea] <;>
      nlinarith [mul_pos (show 0 < c by linarith) (show 0 < h - a by linarith),
        mul_pos (show 0 < c by linarith) ha]
  have mB : ptB b ∈ convexHull ℝ ({ptH h, ptC c, ((0 : ℝ), (0 : ℝ))} : Set Point) := by
    rw [hset]
    refine mem_convexHull_of_sarea hO ?_ ?_ ?_ <;> simp only [sarea] <;>
      nlinarith [mul_pos (show 0 < h by linarith) (show 0 < c - b by linarith),
        mul_pos (show 0 < h by linarith) hb]
  have mP : P ∈ convexHull ℝ ({ptH h, ptC c, ((0 : ℝ), (0 : ℝ))} : Set Point) := by
    rw [hset]
    simp only [sarea] at hlow
    refine mem_convexHull_of_sarea hO ?_ ?_ ?_ <;> simp only [sarea] <;>
      nlinarith [mul_pos (show 0 < h by linarith) (show 0 < P.1 by linarith),
        mul_pos (show 0 < c by linarith) (show 0 < P.2 by linarith)]
  have k := TypeII.endpointTriangleTheorem (ptH h) (ptC c) ((0 : ℝ), (0 : ℝ)) (ptA a) (ptB b) P
    mA mB mP
  have hm := H.sub (by norm_num) ![6, 2, 0, 1, 7] (by intro x; fin_cases x <;> decide)
    (by decide)
  have e : (fun x => cfg a h b c d f X P Q (![6, 2, 0, 1, 7] x)) =
      ![ptH h, ptC c, ptA a, ptB b, P] := by funext x; fin_cases x <;> rfl
  rw [e] at hm
  have hT : triangleArea (ptH h) (ptC c) ((0 : ℝ), (0 : ℝ)) = h * c / 2 := by
    rw [triangleArea_eq]
    have : sarea (ptH h) (ptC c) ((0 : ℝ), (0 : ℝ)) = -(h * c) := by simp only [sarea]; ring
    rw [this, abs_neg, abs_of_pos (by nlinarith)]
  rw [hT] at k
  have hk : TypeII.kEnd = 3 - 2 * Real.sqrt 2 := rfl
  have kpos : 0 < 3 - 2 * Real.sqrt 2 := by
    have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  rw [hk] at k
  rw [div_le_iff₀ kpos]
  nlinarith

/-- The mixed class: the lower point `P`. -/
theorem Conf.mixedP (H : Conf a h b c d f X P Q) (hlow : sarea (ptH h) (ptC c) P < 0) :
    8 / 73 / (3 - 2 * Real.sqrt 2) ≤ h * c ∧ 7 / 11 < 8 / 73 / (3 - 2 * Real.sqrt 2) ∧
      7 / 11 ≤ h ∧ 7 / 11 ≤ c ∧ 2 * (8 / 73) ≤ c - P.1 ∧ 2 * (8 / 73) ≤ h - P.2 ∧
      P.1 + P.2 ≤ 1 - 8 / 73 := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := H.hP
  obtain ⟨b1, -, b3, -⟩ := H.boxP
  have hhc := H.hc_endpoint hlow
  have h711 := seven_eleven_lt
  have hhc' : 7 / 11 ≤ h * c := by linarith
  have hCHP : 8 / 73 ≤ sarea (ptC c) (ptH h) P := H.ge 2 6 7 (hpos := by
    change 0 ≤ sarea (ptC c) (ptH h) P
    rw [sarea_swap₁₂]; linarith)
  have hHA : 8 / 73 ≤ sarea (ptH h) (ptA a) P := H.ge 6 0 7 (hpos := p6.le)
  have hBC : 8 / 73 ≤ sarea (ptB b) (ptC c) P := H.ge 1 2 7 (hpos := p2.le)
  have eC : sarea (ptC c) (ptH h) P = h * c - h * P.1 - c * P.2 := by simp only [sarea]; ring
  have eA : sarea (ptH h) (ptA a) P = (h - a) * P.1 := by simp only [sarea]; ring
  have eB : sarea (ptB b) (ptC c) P = (c - b) * P.2 := by simp only [sarea]; ring
  rw [eC] at hCHP; rw [eA] at hHA; rw [eB] at hBC
  have hx : 8 / 73 ≤ h * P.1 := by linarith [mul_nonneg ha.le (show 0 ≤ P.1 by linarith)]
  have hy : 8 / 73 ≤ c * P.2 := by linarith [mul_nonneg hb.le (show 0 ≤ P.2 by linarith)]
  have g1 : 2 * (8 / 73) ≤ h * (c - P.1) := by linarith
  have g2 : 2 * (8 / 73) ≤ c * (h - P.2) := by linarith
  have g1' : 0 ≤ c - P.1 := by
    by_contra hn; push Not at hn; linarith [mul_pos (show 0 < h by linarith) (neg_pos.2 (sub_neg.2
        hn))]
  have g2' : 0 ≤ h - P.2 := by
    by_contra hn; push Not at hn; linarith [mul_pos (show 0 < c by linarith) (neg_pos.2 (sub_neg.2
        hn))]
  have hc1 : h * c ≤ 1 := by linarith [mul_nonneg (show 0 ≤ 1 - h by linarith) (show 0 ≤ c by
      linarith)]
  have g3 : 8 / 73 ≤ h * c * (1 - P.1 - P.2) := by
    linarith [mul_nonneg (mul_nonneg (show 0 ≤ h by linarith) (show 0 ≤ P.1 by linarith))
        (show 0 ≤ 1 - c by linarith),
      mul_nonneg (mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ P.2 by linarith))
        (show 0 ≤ 1 - h by linarith)]
  have hu : 0 < 1 - P.1 - P.2 := by
    by_contra hn; push Not at hn
    linarith [mul_nonneg (mul_pos (show 0 < h by linarith) (show 0 < c by linarith)).le
      (show 0 ≤ -(1 - P.1 - P.2) by linarith)]
  refine ⟨hhc, h711, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (show 0 ≤ h by linarith) (show 0 ≤ 1 - c by linarith)]
  · linarith [mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ 1 - h by linarith)]
  · linarith [mul_nonneg (show 0 ≤ 1 - h by linarith) g1']
  · linarith [mul_nonneg (show 0 ≤ 1 - c by linarith) g2']
  · linarith [mul_nonneg (show 0 ≤ 1 - h * c by linarith) hu.le]

/-! ### The complete radial-word and pair cover -/

/-- **The hull signs**: the 35 triangles of the heptagon are positively oriented (the twenty
anchor triangles directly; the fifteen with `X` from the cap combination). -/
theorem Conf.hull (H : Conf a h b c d f X P Q) :
    ∀ t ∈ hullTriples, 0 < sarea (cfg a h b c d f X P Q t.1) (cfg a h b c d f X P Q t.2.1)
      (cfg a h b c d f X P Q t.2.2) := by
  have hN := H.hN
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  have hd1 : d < 1 := by linarith
  have hf1 : f < 1 := by linarith
  have hX := H.hX
  have cyc2 : ∀ {p q r : Point}, 0 < sarea p q r → 0 ≤ sarea q r p := fun h => by
    rw [sarea_cycle]; exact h.le
  have cyc1 : ∀ {p q r : Point}, 0 < sarea p q r → 0 ≤ sarea r p q := fun h => by
    rw [← sarea_cycle]; exact h.le
  -- the triangles with `X`, as `[U W X] ≥ 0`
  have n014 := cap_nonneg hd1 hf1 hX (hex_ABD hN).le (hex_ABF hN).le (K_AB hN)
  have n024 := cap_nonneg hd1 hf1 hX (hex_ACD hN).le (hex_ACF hN).le (K_AC hN)
  have n034 := cap_nonneg hd1 hf1 hX (zero_sarea₂₃ _ _) (hex_ADF hN).le (K_AD hN)
  have n124 := cap_nonneg hd1 hf1 hX (hex_BCD hN).le (hex_BCF hN).le (K_BC hN)
  have n134 := cap_nonneg hd1 hf1 hX (zero_sarea₂₃ _ _) (hex_BDF hN).le (K_BD hN)
  have n234 := cap_nonneg hd1 hf1 hX (zero_sarea₂₃ _ _) (hex_CDF hN).le (K_CD hN)
  have n045 := cap_nonneg hd1 hf1 hX (cyc1 (hex_ADF hN)) (zero_sarea₁₃ _ _) (K_FA hN)
  have n046 := cap_nonneg hd1 hf1 hX (cyc1 (hex_ADH hN)) (cyc1 (hex_AFH hN)) (K_HA hN)
  have n145 := cap_nonneg hd1 hf1 hX (cyc1 (hex_BDF hN)) (zero_sarea₁₃ _ _) (K_FB hN)
  have n146 := cap_nonneg hd1 hf1 hX (cyc1 (hex_BDH hN)) (cyc1 (hex_BFH hN)) (K_HB hN)
  have n245 := cap_nonneg hd1 hf1 hX (cyc1 (hex_CDF hN)) (zero_sarea₁₃ _ _) (K_FC hN)
  have n246 := cap_nonneg hd1 hf1 hX (cyc1 (hex_CDH hN)) (cyc1 (hex_CFH hN)) (K_HC hN)
  have n346 := cap_nonneg hd1 hf1 hX (zero_sarea₂₃ _ _) (cyc1 (hex_DFH hN)) (K_HD hN)
  have n456 := cap_nonneg hd1 hf1 hX (cyc2 (hex_DFH hN)) (zero_sarea₁₃ _ _) (K_FH hN)
  have n345 : 0 ≤ sarea (ptD d) X (ptF f) := by rw [sarea_swap₂₃]; linarith [hX.2]
  simp only [hullTriples, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨hex_ABC hN, hex_ABD hN, H.pos 0 1 4 (hpos := n014), hex_ABF hN, hex_ABH hN,
    hex_ACD hN, H.pos 0 2 4 (hpos := n024), hex_ACF hN, hex_ACH hN,
    H.pos 0 3 4 (hpos := n034), hex_ADF hN, hex_ADH hN,
    H.pos 0 4 5 (hpos := by rw [sarea_cycle]; exact n045),
    H.pos 0 4 6 (hpos := by rw [sarea_cycle]; exact n046), hex_AFH hN,
    hex_BCD hN, H.pos 1 2 4 (hpos := n124), hex_BCF hN, hex_BCH hN,
    H.pos 1 3 4 (hpos := n134), hex_BDF hN, hex_BDH hN,
    H.pos 1 4 5 (hpos := by rw [sarea_cycle]; exact n145),
    H.pos 1 4 6 (hpos := by rw [sarea_cycle]; exact n146), hex_BFH hN,
    H.pos 2 3 4 (hpos := n234), hex_CDF hN, hex_CDH hN,
    H.pos 2 4 5 (hpos := by rw [sarea_cycle]; exact n245),
    H.pos 2 4 6 (hpos := by rw [sarea_cycle]; exact n246), hex_CFH hN,
    H.pos 3 4 5 (hpos := n345), H.pos 3 4 6 (hpos := by rw [sarea_cycle]; exact n346),
    hex_DFH hN, H.pos 4 5 6 (hpos := by rw [← sarea_cycle]; exact n456)⟩

theorem Conf.convex (H : Conf a h b c d f X P Q) : IsConvexPolygon (heptagon a h b c d f X) := by
  intro i j k hij hjk
  rw [heptagon_eq (P := P) (Q := Q), heptagon_eq (P := P) (Q := Q),
    heptagon_eq (P := P) (Q := Q)]
  exact H.hull _ (mem_hullTriples i j k hij hjk k.isLt)

/-- The two edges `DX`, `XF` of the heptagon keep `P` on their inner side. -/
theorem Conf.edgesP (H : Conf a h b c d f X P Q) :
    0 < sarea (ptD d) X P ∧ 0 < sarea X (ptF f) P := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  obtain ⟨⟨x0, x1, y0, y1⟩, hT⟩ := H.hX
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := H.hP
  have bP := H.boxP
  constructor
  · have e : (f - 1) * sarea (ptD d) X P =
        (X.1 - 1) * sarea (ptD d) (ptF f) P - (P.1 - 1) * sarea (ptD d) (ptF f) X := by
      simp only [sarea]; ring
    refine H.pos 3 4 7 (hpos := ?_)
    change 0 ≤ sarea (ptD d) X P
    nlinarith [mul_nonneg (show 0 ≤ 1 - X.1 by linarith) p4.le,
      mul_nonneg (show 0 ≤ 1 - P.1 by linarith) (show 0 ≤ -sarea (ptD d) (ptF f) X by linarith)]
  · have e : (d - 1) * sarea (ptF f) X P =
        (X.2 - 1) * sarea (ptF f) (ptD d) P - (P.2 - 1) * sarea (ptF f) (ptD d) X := by
      simp only [sarea]; ring
    have e1 : sarea (ptF f) (ptD d) P = -sarea (ptD d) (ptF f) P := by
      simp only [sarea]; ring
    have e2 : sarea (ptF f) (ptD d) X = -sarea (ptD d) (ptF f) X := by
      simp only [sarea]; ring
    have e3 : sarea X (ptF f) P = -sarea (ptF f) X P := by simp only [sarea]; ring
    refine H.pos 4 5 7 (hpos := ?_)
    change 0 ≤ sarea X (ptF f) P
    rw [e1, e2] at e
    nlinarith [mul_nonneg (show 0 ≤ 1 - X.2 by linarith) p4.le,
      mul_nonneg (show 0 ≤ 1 - P.2 by linarith) (show 0 ≤ -sarea (ptD d) (ptF f) X by linarith)]

theorem Conf.polyP (H : Conf a h b c d f X P Q) : InPolygon (heptagon a h b c d f X) P := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := H.hP
  obtain ⟨e1, e2⟩ := H.edgesP
  intro i
  fin_cases i
  exacts [p1, p2, p3, e1, e2, p5, p6]

/-- The full hull is the strictly convex heptagon `(A, B, C, D, X, F, H)` (`heptagon`), with `P`
and `Q` strictly inside. -/
theorem heptagon_hull {a h b c d f : ℝ} {X P Q : Point}
    (hfam : SingleTopFamily a h b c d f X P Q)
    (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X P Q)) :
    IsConvexPolygon (heptagon a h b c d f X) ∧ InPolygon (heptagon a h b c d f X) P ∧
      InPolygon (heptagon a h b c d f X) Q :=
  ⟨(Conf.ofFam hfam hmin).convex, (Conf.ofFam hfam hmin).polyP,
    (Conf.ofFam hfam hmin).swap.polyP⟩

/-- The word of `P`. -/
theorem Conf.wordP (H : Conf a h b c d f X P Q) :
    ∃ r ∈ hexagonWords, HasRadialWord (heptagon a h b c d f X) P (fun i => (r i : ℕ)) ∧
      (0 < sarea (ptH h) (ptC c) P ↔ 3 ≤ (r 6 : ℕ)) := by
  have hgen : ∀ i j : Fin 7, i ≠ j → sarea (heptagon a h b c d f X i)
      (heptagon a h b c d f X j) P ≠ 0 := by
    intro i j hij
    rw [heptagon_eq (P := P) (Q := Q), heptagon_eq (P := P) (Q := Q)]
    exact H.ne i j 7 (by have := i.isLt; omega) (by have := j.isLt; omega) (by norm_num)
      (fun e => hij (Fin.ext e)) (by have := j.isLt; omega) (by have := i.isLt; omega)
  obtain ⟨r, hr, hrw⟩ := exists_radialWord _ P (by norm_num) H.convex H.polyP hgen
  have hlt : ∀ i, r i < 7 := fun i => by have := (hrw.1 i).2; omega
  refine ⟨fun i => ⟨r i, hlt i⟩, ?_, ?_, ?_⟩
  · simp only [hexagonWords, radialWords, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hrw, ?_⟩
    have := (hr 3 2 (by norm_num) (by norm_num)).1
    exact this H.hP.2.2.2.1
  · exact hr
  · exact hr 6 3 (by norm_num) (by norm_num)

/-- There are 57 heptagon words satisfying the complement relation; the hexagon test `r₃ ≥ 2`
leaves 52, of which 19 have `r₆ < 3` (below `HC`) and 33 have `r₆ ≥ 3` (above `HC`). Each of
`P, Q` has a radial word in this list, and `[HCR] > 0` exactly when `r₆ ≥ 3`. -/
theorem exists_hexagonWord :
    (radialWords 7).card = 57 ∧ hexagonWords.card = 52 ∧
      (hexagonWords.filter fun r => (r 6 : ℕ) < 3).card = 19 ∧
      (hexagonWords.filter fun r => 3 ≤ (r 6 : ℕ)).card = 33 ∧
    ∀ {a h b c d f : ℝ} {X P Q : Point}, SingleTopFamily a h b c d f X P Q →
      4 / 73 ≤ minTriangleArea (nConfig a h b c d f X P Q) →
      ∀ R ∈ ({P, Q} : Set Point), ∃ r ∈ hexagonWords,
        HasRadialWord (heptagon a h b c d f X) R (fun i => (r i : ℕ)) ∧
          (0 < sarea (ptH h) (ptC c) R ↔ 3 ≤ (r 6 : ℕ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [radialWords_eq]; exact card_radialWords
  · rw [hexagonWords, radialWords_eq]; exact Words.card_hexagon
  · rw [hexagonWords, radialWords_eq]; exact Words.card_lower
  · rw [hexagonWords, radialWords_eq]; exact Words.card_upper
  · intro a h b c d f X P Q hfam hmin R hR
    rcases hR with rfl | hR
    · exact (Conf.ofFam hfam hmin).wordP
    · rw [Set.mem_singleton_iff] at hR; subst hR
      exact (Conf.ofFam hfam hmin).swap.wordP

/-! ### The upper-pair exclusions from `OneCornerCompletion` -/

/-- The six points of a labelling of `HCDF` with `P, Q` have least area at least `4/73`. -/
theorem Conf.quad_min (H : Conf a h b c d f X P Q) (i0 i1 i2 i3 : ℕ)
    (hlt : ∀ x, ![i0, i1, i2, i3, 7, 8] x < 9) (hinj : Function.Injective ![i0, i1, i2, i3, 7, 8]) :
    4 / 73 ≤ minTriangleArea (OneCornerCompletion.quadConfig (cfg a h b c d f X P Q i0)
      (cfg a h b c d f X P Q i1) (cfg a h b c d f X P Q i2) (cfg a h b c d f X P Q i3) P Q) := by
  have hm := H.sub (by norm_num) ![i0, i1, i2, i3, 7, 8] hlt hinj
  have e : (fun x => cfg a h b c d f X P Q (![i0, i1, i2, i3, 7, 8] x)) =
      OneCornerCompletion.quadConfig (cfg a h b c d f X P Q i0) (cfg a h b c d f X P Q i1)
        (cfg a h b c d f X P Q i2) (cfg a h b c d f X P Q i3) P Q := by
    funext x; fin_cases x <;> rfl
  rwa [e] at hm

theorem lt_6235 : ∀ x, ![(6 : ℕ), 2, 3, 5, 7, 8] x < 9 := by intro x; fin_cases x <;> decide
theorem lt_2356 : ∀ x, ![(2 : ℕ), 3, 5, 6, 7, 8] x < 9 := by intro x; fin_cases x <;> decide
theorem lt_3562 : ∀ x, ![(3 : ℕ), 5, 6, 2, 7, 8] x < 9 := by intro x; fin_cases x <;> decide
theorem lt_5623 : ∀ x, ![(5 : ℕ), 6, 2, 3, 7, 8] x < 9 := by intro x; fin_cases x <;> decide
theorem inj_6235 : Function.Injective ![(6 : ℕ), 2, 3, 5, 7, 8] := by decide
theorem inj_2356 : Function.Injective ![(2 : ℕ), 3, 5, 6, 7, 8] := by decide
theorem inj_3562 : Function.Injective ![(3 : ℕ), 5, 6, 2, 7, 8] := by decide
theorem inj_5623 : Function.Injective ![(5 : ℕ), 6, 2, 3, 7, 8] := by decide

/-- The anchor quadrilateral `HCDF` with `P, Q` (`SixBoundarySingle.QuadPair`): its four
six-point labellings have least area at least `4/73 > 7/128`. -/
theorem Conf.quadPair (H : Conf a h b c d f X P Q) : QuadPair a h b c d f P Q :=
  ⟨H.hN, H.hP, H.hQ,
    (by norm_num : (7 : ℝ) / 128 ≤ 4 / 73).trans (H.quad_min 6 2 3 5 lt_6235 inj_6235),
    (by norm_num : (7 : ℝ) / 128 ≤ 4 / 73).trans (H.quad_min 2 3 5 6 lt_2356 inj_2356),
    (by norm_num : (7 : ℝ) / 128 ≤ 4 / 73).trans (H.quad_min 3 5 6 2 lt_3562 inj_3562),
    (by norm_num : (7 : ℝ) / 128 ≤ 4 / 73).trans (H.quad_min 5 6 2 3 lt_5623 inj_5623),
    H.ne 6 3 7, H.ne 6 3 8, H.ne 2 5 7, H.ne 2 5 8⟩

/-! ### The certificates -/

theorem ptEval_zeta (i : ℕ) :
    ptEval (zeta a h b c d f X P Q) Model.pt i = cfg a h b c d f X P Q i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [ptEval, Model.pt, cfg, zeta]

theorem Conf.zeta_mem (H : Conf a h b c d f X P Q) (v : ℕ) :
    0 ≤ zeta a h b c d f X P Q v ∧ zeta a h b c d f X P Q v ≤ 1 := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  obtain ⟨⟨x0, x1, y0, y1⟩, -⟩ := H.hX
  have bP := H.boxP
  have bQ := H.boxQ
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;> simp only [zeta] <;>
    constructor <;> linarith [bP.1, bP.2.1, bP.2.2.1, bP.2.2.2, bQ.1, bQ.2.1, bQ.2.2.1, bQ.2.2.2]

/-- The point `Pt m` has the word `w` of the model: `[VᵢVⱼR] > 0` exactly when `wsign w i j`. -/
def WordAt (Pt : ℕ → Point) (m w : ℕ) : Prop :=
  ∀ i j : ℕ, i < 7 → j < 7 → i ≠ j → (0 < sarea (Pt i) (Pt j) (Pt m) ↔ Model.wsign w i j = true)

theorem wordAt_of_radial {m w : ℕ} {R : Point} (hm : cfg a h b c d f X P Q m = R)
    (hr : HasRadialWord (heptagon a h b c d f X) R (fun i => Model.wordAt w i)) :
    WordAt (cfg a h b c d f X P Q) m w := by
  intro i j hi hj hij
  have h1 : 1 ≤ (j + 7 - i) % 7 := by omega
  have h2 : (j + 7 - i) % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have e : cyc (⟨i, hi⟩ : Fin 7) ((j + 7 - i) % 7) = ⟨j, hj⟩ :=
    Fin.ext (by change (i + (j + 7 - i) % 7) % 7 = j; omega)
  have := hr ⟨i, hi⟩ ((j + 7 - i) % 7) h1 h2
  rw [e, heptagon_eq (P := P) (Q := Q), heptagon_eq (P := P) (Q := Q)] at this
  rw [hm]
  refine this.trans ?_
  simp only [Model.wsign, Nat.ble_eq]

theorem WordAt.orient (H : Conf a h b c d f X P Q) {m w : ℕ} (hm : m = 7 ∨ m = 8)
    (W : WordAt (cfg a h b c d f X P Q) m w) {i j : ℕ} (hi : i < 7) (hj : j < 7) (hij : i ≠ j) :
    OrientHolds (Model.wsign w i j)
      (sarea (cfg a h b c d f X P Q i) (cfg a h b c d f X P Q j) (cfg a h b c d f X P Q m)) := by
  have hne := H.ne i j m (by omega) (by omega) (by omega) hij (by omega) (by omega)
  cases hw : Model.wsign w i j
  · have : ¬ 0 < sarea (cfg a h b c d f X P Q i) (cfg a h b c d f X P Q j)
        (cfg a h b c d f X P Q m) := fun h => by rw [W i j hi hj hij, hw] at h; exact absurd h (by
            simp)
    simp only [OrientHolds, Bool.false_eq_true, ite_false]
    exact lt_of_le_of_ne (not_lt.1 this) hne
  · simp only [OrientHolds, ite_true]
    exact (W i j hi hj hij).2 hw

/-! #### The strengthened triangle costs -/

/-- `ρ = 49/60 < 2(4 + 2√3)(4/73)`: an actual triangle with two further points inside. -/
theorem Conf.two_inside (H : Conf a h b c d f X P Q) {i j l j₁ j₂ : ℕ} (hi : i < 9) (hj : j < 9)
    (hl : l < 9) (hj₁ : j₁ < 9) (hj₂ : j₂ < 9) (hd : [i, j, l, j₁, j₂].Nodup)
    (h₁ : InsideTriangle (cfg a h b c d f X P Q j₁) (cfg a h b c d f X P Q i)
      (cfg a h b c d f X P Q j) (cfg a h b c d f X P Q l))
    (h₂ : InsideTriangle (cfg a h b c d f X P Q j₂) (cfg a h b c d f X P Q i)
      (cfg a h b c d f X P Q j) (cfg a h b c d f X P Q l)) :
    49 / 60 ≤ |sarea (cfg a h b c d f X P Q i) (cfg a h b c d f X P Q j)
      (cfg a h b c d f X P Q l)| := by
  have hm := H.sub (by norm_num) ![i, j, l, j₁, j₂] (by intro x; fin_cases x <;> simpa)
    (by
      intro x y hxy
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> omega)
  have e1 : (fun x => cfg a h b c d f X P Q (![i, j, l, j₁, j₂] x)) =
      ![cfg a h b c d f X P Q i, cfg a h b c d f X P Q j, cfg a h b c d f X P Q l,
        cfg a h b c d f X P Q j₁, cfg a h b c d f X P Q j₂] := by
    funext x; fin_cases x <;> rfl
  rw [e1] at hm
  have := twoInteriorPointLemma _ _ _ _ _ h₁ h₂ (4 / 73) (by norm_num) hm
  rw [triangleArea_eq] at this
  have h3 : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-- The premises of the strengthened costs (`Cover.CostHyp`, thresholds `Package.bnd`): every
actual triangle has doubled area at least `s = 8/73`, one inside point gives `3s` (subdivision),
two give `ρ = 49/60` (`Conf.two_inside`). -/
theorem Conf.costHyp (H : Conf a h b c d f X P Q) :
    CostHyp 9 [7, 8] Package.bnd (cfg a h b c d f X P Q) := by
  refine CostHyp.of_inside (by decide) (by decide) (fun i j l hi hj hl hij hjl hil => ?_) ?_
    (ρ := 49 / 60) (fun n => ?_)
    (fun i j l j₁ j₂ hi hj hl hj₁ hj₂ hd h₁ h₂ => H.two_inside hi hj hl hj₁ hj₂ hd h₁ h₂)
  · have := H.area i j l hi hj hl hij hjl hil
    rw [Package.bnd_zero]; push_cast; linarith
  · rw [Package.bnd_one, Package.bnd_zero]; norm_num
  · rw [Package.bnd_add_two]; norm_num

/-! #### Cells -/

/-- A cell of the cover: a configuration of the setting under `f ≤ d` whose interior points have
the words `p ≤ q` of a base pair, with its initial signs. -/
structure Cell (a h b c d f : ℝ) (X P Q : Point) (p q : ℕ) : Prop where
  conf : Conf a h b c d f X P Q
  hfd : f ≤ d
  key : (p, q) ∈ Model.cases
  wp : WordAt (cfg a h b c d f X P Q) 7 p
  wq : WordAt (cfg a h b c d f X P Q) 8 q
  base : AllHold (FHolds 9 (cfg a h b c d f X P Q)) (Model.baseSigns p q)

variable {p q : ℕ}

theorem mem_cases_iff :
    (p, q) ∈ Model.cases ↔ p < 52 ∧ q < 52 ∧ p ≤ q ∧ Model.filterOK p q = true := by
  simp only [Model.cases, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij, hf⟩, rfl, rfl⟩; exact ⟨hi, hj, hij, hf⟩
  · rintro ⟨hi, hj, hij, hf⟩; exact ⟨p, hi, q, ⟨hj, hij, hf⟩, rfl, rfl⟩

/-- The upper test of a word (`[HCR] > 0` exactly when `upper w`). -/
theorem WordAt.upper {Pt : ℕ → Point} {m w : ℕ} (W : WordAt Pt m w) :
    0 < sarea (Pt 6) (Pt 2) (Pt m) ↔ Model.upper w = true :=
  W 6 2 (by norm_num) (by norm_num) (by norm_num)

theorem Cell.upperP (C : Cell a h b c d f X P Q p q) :
    0 < sarea (ptH h) (ptC c) P ↔ Model.upper p = true := C.wp.upper

theorem Cell.upperQ (C : Cell a h b c d f X P Q p q) :
    0 < sarea (ptH h) (ptC c) Q ↔ Model.upper q = true := C.wq.upper

theorem Cell.lowP (C : Cell a h b c d f X P Q p q) (hu : Model.upper p = false) :
    sarea (ptH h) (ptC c) P < 0 := by
  have hne := C.conf.ne 6 2 7
  have : ¬ 0 < sarea (ptH h) (ptC c) P := fun h => by rw [C.upperP, hu] at h; exact absurd h (by
      simp)
  exact lt_of_le_of_ne (not_lt.1 this) hne

theorem Cell.lowQ (C : Cell a h b c d f X P Q p q) (hu : Model.upper q = false) :
    sarea (ptH h) (ptC c) Q < 0 := by
  have hne := C.conf.ne 6 2 8
  have : ¬ 0 < sarea (ptH h) (ptC c) Q := fun h => by rw [C.upperQ, hu] at h; exact absurd h (by
      simp)
  exact lt_of_le_of_ne (not_lt.1 this) hne

/-- Some word of a base pair is upper (the first filter). -/
theorem Cell.some_upper (C : Cell a h b c d f X P Q p q) :
    Model.upper p = true ∨ Model.upper q = true := by
  have := (mem_cases_iff.1 C.key).2.2.2
  simp only [Model.filterOK, Bool.and_eq_true, Bool.or_eq_true] at this
  exact this.1.1.1

/-! #### The atoms are nonnegative -/

theorem mixed_upper (hm : Model.mixed p q = true) (hu : Model.upper p = true) :
    Model.upper q = false := by
  revert hm; unfold Model.mixed; rw [hu]; cases Model.upper q <;> decide

theorem mixed_upper' (hm : Model.mixed p q = true) (hu : Model.upper q = true) :
    Model.upper p = false := by
  revert hm; unfold Model.mixed; rw [hu]; cases Model.upper p <;> decide

theorem not_mixed (hm : Model.mixed p q = false) :
    Model.upper p = true ∧ Model.upper q = true := by
  revert hm; unfold Model.mixed; cases Model.upper p <;> cases Model.upper q <;> decide

theorem Cell.common_nonneg (C : Cell a h b c d f X P Q p q) :
    ∀ e ∈ Model.commonFactors, 0 ≤ e.eval (zeta a h b c d f X P Q) := by
  have H := C.conf
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  obtain ⟨⟨x0, x1, y0, y1⟩, -⟩ := H.hX
  obtain ⟨-, -, -, -, a5, b8, a8, h4, c4, hL, hM⟩ := H.anchor
  obtain ⟨k1, k2, -, k4, k5⟩ := H.cap C.hfd
  obtain ⟨p1, p2, p3, p4⟩ := H.boxP
  obtain ⟨q1, q2, q3, q4⟩ := H.boxQ
  have := C.hfd
  simp only [Model.commonFactors, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, eval_minus, eval_v, eval_k, eval_one, zeta, Model.sQ]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem Cell.mixed_nonneg (C : Cell a h b c d f X P Q p q) :
    ∀ e ∈ (if Model.mixed p q then (if Model.upper p then Model.mixedFactors 10 11
      else Model.mixedFactors 8 9) else []), 0 ≤ e.eval (zeta a h b c d f X P Q) := by
  have H := C.conf
  cases hm : Model.mixed p q
  · simp
  · cases hu : Model.upper p
    · obtain ⟨-, -, m1, m2, m3, m4, m5⟩ := H.mixedP (C.lowP hu)
      simp only [ite_true, Bool.false_eq_true, ite_false, Model.mixedFactors,
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
        eval_minus, eval_v, eval_k, zeta]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · have hq : Model.upper q = false := mixed_upper hm hu
      obtain ⟨-, -, m1, m2, m3, m4, m5⟩ := H.swap.mixedP (C.lowQ hq)
      simp only [ite_true, Model.mixedFactors,
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
        eval_minus, eval_v, eval_k, zeta]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem Cell.extra_nonneg (C : Cell a h b c d f X P Q p q) :
    ∀ e ∈ Model.extra p q, 0 ≤ e.eval (zeta a h b c d f X P Q) := by
  have H := C.conf
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := H.hN
  obtain ⟨-, -, -, a4, a5, -⟩ := H.anchor
  obtain ⟨-, -, hδ, -⟩ := H.cap C.hfd
  obtain ⟨⟨e1, e2, e3, e4, e5, e6⟩, -⟩ := H.ears
  simp only [sarea] at e1 e2 e3 e4 e5 e6
  have hW : (Model.mixed p q = true → 4 * (8 / 73) ≤ 1 - (h - d) * (c - f) ∧ 7 / 11 ≤ h * c) ∧
      (Model.mixed p q = false → 8 * (8 / 73) ≤ 1 - (h - d) * (c - f)) := by
    constructor
    · intro hm
      rcases C.some_upper with hu | hu
      · have hq : Model.upper q = false := mixed_upper hm hu
        exact ⟨H.fanP (C.upperP.2 hu), by
          obtain ⟨k1, k2, -⟩ := H.swap.mixedP (C.lowQ hq); linarith⟩
      · have hp : Model.upper p = false := mixed_upper' hm hu
        exact ⟨H.swap.fanP (C.upperQ.2 hu), by
          obtain ⟨k1, k2, -⟩ := H.mixedP (C.lowP hp); linarith⟩
    · intro hm
      have hm := not_mixed hm
      exact H.W_upper (C.upperP.2 hm.1) (C.upperQ.2 hm.2)
  simp only [Model.extra, Model.ears, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, eval_minus, eval_times, eval_v, eval_k, eval_one, eval_esarea, Model.pt, eval_zero,
    zeta, Model.sQ]
  simp only [sarea]
  cases hm : Model.mixed p q
  · have := hW.2 hm
    simp only [Bool.false_eq_true, ite_false]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · obtain ⟨w1, w2⟩ := hW.1 hm
    simp only [ite_true]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem Cell.atoms_nonneg (C : Cell a h b c d f X P Q p q) (fs : List SignOrCut)
    (hfs : AllHold (FactHolds (FHolds 9 (cfg a h b c d f X P Q)) (zeta a h b c d f X P Q)) fs) :
    ∀ e ∈ Model.atoms p q fs, 0 ≤ e.eval (zeta a h b c d f X P Q) := by
  intro e he
  simp only [Model.atoms, Model.factors, List.mem_append] at he
  rcases he with (((he | he) | he) | he) | he
  · exact C.common_nonneg e he
  · exact C.mixed_nonneg e he
  · exact allHold_cut hfs e he
  · exact C.conf.costHyp.tableCosts_nonneg (fun i _ => ptEval_zeta i)
      (C.base.append (allHold_sgn hfs)) e he
  · exact C.extra_nonneg e he

theorem Cell.branch (C : Cell a h b c d f X P Q p q) (fs : List SignOrCut) (s : Model.Split) :
    ∃ br ∈ (Model.spec p q).branches fs s,
      AllHold (FactHolds (FHolds 9 (cfg a h b c d f X P Q)) (zeta a h b c d f X P Q)) br := by
  cases s with
  | tri i j l =>
    simp only [Model.spec, Model.branches]
    split_ifs with hv
    · obtain ⟨hij, hjl, hl9⟩ := hv
      obtain ⟨br, hbr, hall⟩ := fholds_signBranches (P := cfg a h b c d f X P Q) hij hjl hl9
        (C.conf.ne i j l (by omega) (by omega) hl9 (by omega) (by omega) (by omega))
      exact ⟨br.map Sum.inl, List.mem_map.2 ⟨br, hbr, rfl⟩, allHold_inl hall⟩
    · exact ⟨[], by simp, by simp [AllHold]⟩
  | cut i r =>
    simp only [Model.spec, Model.branches]
    obtain ⟨br, hbr, hall⟩ := cutBranches_exhaustive (zeta a h b c d f X P Q) (v i) r
    exact ⟨br.map Sum.inr, List.mem_map.2 ⟨br, hbr, rfl⟩, allHold_inr hall⟩

/-- **The certificates**: every cell is impossible. The kernel has checked the cell tree of every
base pair (`Trees.allCases_ok`); the atoms are nonnegative and the splits exhaustive at every
cell, so `Cover.checkTree_sound` applies. -/
theorem Cell.false (C : Cell a h b c d f X P Q p q) : False := by
  have hk : (p, q) ∈ Trees.allCases.map Prod.fst := Trees.allCases_keys ▸ C.key
  obtain ⟨x, hx, hxk⟩ := List.mem_map.1 hk
  have hT : checkTree (Model.spec p q) [] x.2 = true := by
    have := Trees.allCases_ok x hx
    rw [hxk] at this; exact this
  have hcl : ∀ (fs : List SignOrCut) (tag : ℕ),
      AllHold (FactHolds (FHolds 9 (cfg a h b c d f X P Q)) (zeta a h b c d f X P Q)) fs →
      (Model.spec p q).closedOK fs tag = true → False := by
    intro fs tag _ h; exact absurd h (by simp [Model.spec])
  exact checkTree_sound (σ := Model.spec p q)
    (Holds := FactHolds (FHolds 9 (cfg a h b c d f X P Q)) (zeta a h b c d f X P Q))
    C.conf.zeta_mem (fun fs hfs => C.atoms_nonneg fs hfs) (fun fs s _ => C.branch fs s) hcl
    (fs := []) (fun _ h => absurd h List.not_mem_nil) hT

/-! #### The initial signs of a base pair -/

/-- `Model.forced` as a function of the four diagonal signs. -/
def forcedB (pHD qHD pCF qCF : Bool) (v : ℕ) : Option Bool :=
  if pHD == qHD && pCF == qCF then none
  else if pHD != qHD && pCF != qCF then
    if v = 6 then some (!pHD) else if v = 3 then some pHD else if v = 2 then some (!pCF)
    else if v = 5 then some pCF else none
  else if pHD == qHD then
    let iso := if pHD then 5 else 2
    let side := if iso = 5 then pCF else !pCF
    if v = iso then some side else if v = 6 ∨ v = 2 ∨ v = 3 ∨ v = 5 then some (!side) else none
  else
    let iso := if pCF then 6 else 3
    let side := if iso = 6 then !pHD else pHD
    if v = iso then some side else if v = 6 ∨ v = 2 ∨ v = 3 ∨ v = 5 then some (!side) else none

theorem forced_eq (p q v : ℕ) : Model.forced p q v = forcedB (Model.wsign p 6 3)
    (Model.wsign q 6 3) (Model.wsign p 2 5) (Model.wsign q 2 5) v := rfl

theorem forcedB_none {b1 b2 b3 b4 : Bool} {v : ℕ} (h6 : v ≠ 6) (h2 : v ≠ 2) (h3 : v ≠ 3)
    (h5 : v ≠ 5) : forcedB b1 b2 b3 b4 v = none := by
  unfold forcedB
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [h6, h2, h3, h5]

/-- The forced signs are the true pair-line signs.
The finite check splits on the four ray signs. -/
theorem forced_bool : ∀ bP6 bQ6 bP2 bQ2 s6 s2 s3 s5 : Bool,
    ForcedRel bP6 bQ6 bP2 bQ2 s6 s2 s3 s5 →
    (forcedB bP6 bQ6 bP2 bQ2 6 = none ∨ forcedB bP6 bQ6 bP2 bQ2 6 = some s6) ∧
    (forcedB bP6 bQ6 bP2 bQ2 2 = none ∨ forcedB bP6 bQ6 bP2 bQ2 2 = some s2) ∧
    (forcedB bP6 bQ6 bP2 bQ2 3 = none ∨ forcedB bP6 bQ6 bP2 bQ2 3 = some s3) ∧
    (forcedB bP6 bQ6 bP2 bQ2 5 = none ∨ forcedB bP6 bQ6 bP2 bQ2 5 = some s5) := by
  intro bP6 bQ6 bP2 bQ2
  cases bP6 <;> cases bQ6 <;> cases bP2 <;> cases bQ2 <;> simp [ForcedRel, forcedB]

theorem wsign_eq {Pt : ℕ → Point} {m w : ℕ} (W : WordAt Pt m w) {i j : ℕ} (hi : i < 7)
    (hj : j < 7) (hij : i ≠ j) : Model.wsign w i j = decide (0 < sarea (Pt i) (Pt j) (Pt m)) :=
  Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff]; exact (W i j hi hj hij).symm)

/-- The forced signs are true. -/
theorem Conf.forced_sound (H : Conf a h b c d f X P Q) (hPu : 0 < sarea (ptH h) (ptC c) P)
    (hQu : 0 < sarea (ptH h) (ptC c) Q) (WP : WordAt (cfg a h b c d f X P Q) 7 p)
    (WQ : WordAt (cfg a h b c d f X P Q) 8 q) {v : ℕ} {sg : Bool}
    (hf : Model.forced p q v = some sg) :
    sg = decide (0 < sarea (cfg a h b c d f X P Q v) P Q) := by
  rw [forced_eq, wsign_eq WP (i := 6) (j := 3) (by norm_num) (by norm_num) (by norm_num),
    wsign_eq WQ (i := 6) (j := 3) (by norm_num) (by norm_num) (by norm_num),
    wsign_eq WP (i := 2) (j := 5) (by norm_num) (by norm_num) (by norm_num),
    wsign_eq WQ (i := 2) (j := 5) (by norm_num) (by norm_num) (by norm_num)] at hf
  have k := forced_bool _ _ _ _ _ _ _ _ (H.quadPair.forced_rel hPu hQu)
  have fin : ∀ {o : Option Bool} {s : Bool}, (o = none ∨ o = some s) → o = some sg → sg = s := by
    rintro o s (rfl | rfl) hf
    · cases hf
    · cases hf; rfl
  by_cases h6 : v = 6
  · subst h6; exact fin k.1 hf
  by_cases h2 : v = 2
  · subst h2; exact fin k.2.1 hf
  by_cases h3 : v = 3
  · subst h3; exact fin k.2.2.1 hf
  by_cases h5 : v = 5
  · subst h5; exact fin k.2.2.2 hf
  rw [forcedB_none h6 h2 h3 h5] at hf
  exact absurd hf (by simp)

/-- The pair-line sign from the word entries (`sarea_sign_of_radialWord`). -/
theorem Conf.radial_pair (H : Conf a h b c d f X P Q) {p q : ℕ}
    (RP : HasRadialWord (heptagon a h b c d f X) P fun i => Model.wordAt p i)
    (RQ : HasRadialWord (heptagon a h b c d f X) Q fun i => Model.wordAt q i) {v : ℕ}
    (hv : v < 7) :
    (Model.wordAt p v < Model.wordAt q v → 0 < sarea (cfg a h b c d f X P Q v) P Q) ∧
      (Model.wordAt q v < Model.wordAt p v → sarea (cfg a h b c d f X P Q v) P Q < 0) := by
  have k := sarea_sign_of_radialWord _ P Q (by norm_num) H.convex H.polyP H.swap.polyP _ _ RP RQ
    ⟨v, hv⟩
  rw [heptagon_eq (P := P) (Q := Q)] at k
  exact k

theorem Conf.pair_sound (H : Conf a h b c d f X P Q) (WP : WordAt (cfg a h b c d f X P Q) 7 p)
    (WQ : WordAt (cfg a h b c d f X P Q) 8 q)
    (RP : HasRadialWord (heptagon a h b c d f X) P fun i => Model.wordAt p i)
    (RQ : HasRadialWord (heptagon a h b c d f X) Q fun i => Model.wordAt q i) {v : ℕ}
    (hv : v < 7) {sg : Bool} (hs : Model.pairSign p q v = some sg) :
    OrientHolds sg (sarea (cfg a h b c d f X P Q v) P Q) := by
  unfold Model.pairSign at hs
  split_ifs at hs with h1 h2 h3
  · cases hs
    exact (H.radial_pair RP RQ hv).1 h1
  · cases hs
    exact (H.radial_pair RP RQ hv).2 h2
  · simp only [Bool.and_eq_true] at h3
    rw [H.forced_sound (WP.upper.2 h3.1) (WQ.upper.2 h3.2) WP WQ hs]
    exact orient_of_ne (H.ne v 7 8 (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num)
      (by omega))

/-- **The initial signs**: every signed triangle of `baseSigns p q` holds. -/
theorem Conf.base_sound (H : Conf a h b c d f X P Q) (WP : WordAt (cfg a h b c d f X P Q) 7 p)
    (WQ : WordAt (cfg a h b c d f X P Q) 8 q)
    (RP : HasRadialWord (heptagon a h b c d f X) P fun i => Model.wordAt p i)
    (RQ : HasRadialWord (heptagon a h b c d f X) Q fun i => Model.wordAt q i) :
    AllHold (FHolds 9 (cfg a h b c d f X P Q)) (Model.baseSigns p q) := by
  intro g hg
  simp only [Model.baseSigns, List.mem_filterMap, Option.map_eq_some_iff] at hg
  obtain ⟨t, ht, sg, hsg, rfl⟩ := hg
  obtain ⟨t1, t2, t3⟩ := mem_lexTriples ht
  refine ⟨t1, t2, t3, ?_⟩
  change OrientHolds sg (sarea (cfg a h b c d f X P Q t.1) (cfg a h b c d f X P Q t.2.1)
    (cfg a h b c d f X P Q t.2.2))
  unfold Model.baseSign at hsg
  split_ifs at hsg with a1 a2 a3
  · cases hsg
    change 0 < _
    exact H.hull t (mem_hullTriples _ _ _ t1 t2 a1)
  · cases hsg
    have h7 : t.2.2 = 7 := a3
    have := WP.orient H (Or.inl rfl) (i := t.1) (j := t.2.1) (by omega) a2 (by omega)
    rw [h7]; exact this
  · cases hsg
    have h8 : t.2.2 = 8 := by omega
    have := WQ.orient H (Or.inr rfl) (i := t.1) (j := t.2.1) (by omega) a2 (by omega)
    rw [h8]; exact this
  · have e1 : t.2.1 = 7 := by omega
    have e2 : t.2.2 = 8 := by omega
    rw [e1, e2]
    exact H.pair_sound WP WQ RP RQ (by omega) hsg

/-! #### The word filters -/

theorem WordAt.inTri {Pt : ℕ → Point} {m w : ℕ} (W : WordAt Pt m w) {i j l : ℕ} (hi : i < 7)
    (hj : j < 7) (hl : l < 7) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (h : Model.inside w (i, j, l) = true) : InTriangle (Pt m) (Pt i) (Pt j) (Pt l) := by
  simp only [Model.inside, Bool.and_eq_true] at h
  exact ⟨(W i j hi hj hij).2 h.1.1, (W j l hj hl hjl).2 h.1.2, (W l i hl hi (Ne.symm hil)).2 h.2⟩

/-- The words of `P, Q` pass the filters `Model.filterOK`. -/
theorem Conf.filterOK (H : Conf a h b c d f X P Q) (WP : WordAt (cfg a h b c d f X P Q) 7 p)
    (WQ : WordAt (cfg a h b c d f X P Q) 8 q)
    (RP : HasRadialWord (heptagon a h b c d f X) P fun i => Model.wordAt p i)
    (RQ : HasRadialWord (heptagon a h b c d f X) Q fun i => Model.wordAt q i) :
    Model.filterOK p q = true := by
  have low : ∀ {m w : ℕ}, m = 7 ∨ m = 8 → WordAt (cfg a h b c d f X P Q) m w →
      Model.upper w = false → sarea (ptH h) (ptC c) (cfg a h b c d f X P Q m) < 0 := by
    intro m w hm W hu
    have hne := H.ne 6 2 m (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
      (by omega)
    have : ¬ 0 < sarea (ptH h) (ptC c) (cfg a h b c d f X P Q m) := fun hpos => by
      have := W.upper.1 hpos; rw [hu] at this; exact absurd this (by simp)
    exact lt_of_le_of_ne (not_lt.1 this) hne
  have h1 : (Model.upper p || Model.upper q) = true := by
    cases hu : Model.upper p <;> cases hv : Model.upper q <;> simp only [Bool.or_self,
      Bool.or_true, Bool.true_or]
    exact absurd ⟨low (Or.inl rfl) WP hu, low (Or.inr rfl) WQ hv⟩ H.one_below
  have h2 : (Model.ears.any fun t => Model.inside p t && Model.inside q t) = false := by
    rw [List.any_eq_false]
    intro t ht hin
    simp only [Bool.and_eq_true] at hin
    obtain ⟨hpt, hqt⟩ := hin
    obtain ⟨-, m1, m2, m3, m4, m5, m6⟩ := H.ears
    simp only [Model.ears, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact m1 ⟨(WP.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hpt :), (WQ.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hqt :)⟩
    · exact m2 ⟨(WP.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hpt :), (WQ.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hqt :)⟩
    · exact m3 ⟨(WP.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hpt :), (WQ.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hqt :)⟩
    · exact m4 ⟨(WP.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hpt :), (WQ.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hqt :)⟩
    · exact m5 ⟨(WP.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hpt :), (WQ.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hqt :)⟩
    · obtain ⟨x1, x2, x3⟩ := WP.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hpt
      obtain ⟨y1, y2, y3⟩ := WQ.inTri (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hqt
      exact m6 ⟨⟨x2, x3, x1⟩, ⟨y2, y3, y1⟩⟩
  have h3 : (Model.upper p && Model.upper q && Model.sameSector p q) = false := by
    cases hu : Model.upper p <;> cases hv : Model.upper q <;>
      simp only [Bool.false_and, Bool.and_false, Bool.true_and]
    cases hs : Model.sameSector p q
    · rfl
    · exfalso
      simp only [Model.sameSector, Bool.and_eq_true, beq_iff_eq] at hs
      rw [wsign_eq WP (i := 6) (j := 3) (by norm_num) (by norm_num) (by norm_num),
        wsign_eq WQ (i := 6) (j := 3) (by norm_num) (by norm_num) (by norm_num),
        wsign_eq WP (i := 2) (j := 5) (by norm_num) (by norm_num) (by norm_num),
        wsign_eq WQ (i := 2) (j := 5) (by norm_num) (by norm_num) (by norm_num)] at hs
      exact H.quadPair.sector_excl (WP.upper.2 hu) (WQ.upper.2 hv) hs.1 hs.2
  have h4 : (Model.upper p && Model.upper q && Model.conflict p q) = false := by
    cases hu : Model.upper p <;> cases hv : Model.upper q <;>
      simp only [Bool.false_and, Bool.and_false, Bool.true_and]
    unfold Model.conflict
    rw [List.any_eq_false]
    intro v hv7 hc
    simp only [List.mem_range] at hv7
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨hne, hm⟩ := hc
    rcases hf : Model.forced p q v with _ | sg
    · rw [hf] at hm; exact absurd hm (by simp)
    · rw [hf] at hm
      have e1 := H.forced_sound (WP.upper.2 hu) (WQ.upper.2 hv) WP WQ hf
      simp only [bne_iff_ne, ne_eq] at hm
      rcases lt_or_gt_of_ne hne with hl | hl
      · have := (H.radial_pair RP RQ hv7).1 hl
        rw [decide_eq_true hl, e1, decide_eq_true this] at hm
        exact hm rfl
      · have := (H.radial_pair RP RQ hv7).2 hl
        rw [decide_eq_false (not_lt.2 hl.le), e1, decide_eq_false (not_lt.2 this.le)] at hm
        exact hm rfl
  simp only [Model.filterOK, h1, h2, h3, h4, Bool.not_false, Bool.and_self]

/-- A configuration with words `p ≤ q` of `P, Q` is a cell of the cover, hence impossible. -/
theorem Conf.main (H : Conf a h b c d f X P Q) (hfd : f ≤ d) (hp : p < 52) (hq : q < 52)
    (hpq : p ≤ q) (RP : HasRadialWord (heptagon a h b c d f X) P fun i => Model.wordAt p i)
    (RQ : HasRadialWord (heptagon a h b c d f X) Q fun i => Model.wordAt q i) : False := by
  have WP : WordAt (cfg a h b c d f X P Q) 7 p := wordAt_of_radial rfl RP
  have WQ : WordAt (cfg a h b c d f X P Q) 8 q := wordAt_of_radial rfl RQ
  exact (Cell.mk H hfd (mem_cases_iff.2 ⟨hp, hq, hpq, H.filterOK WP WQ RP RQ⟩) WP WQ
    (H.base_sound WP WQ RP RQ)).false

/-- With the normalization `f ≤ d` and every actual doubled area at least `s = 8/73`, no pair of
radial words of `P, Q` from the 52-word list is possible. The 893 terminal cells (884 base pairs,
refined by the actual-area sign splits) are each covered by one of 616 fixed rational cubics
(89,897 positive terms, scale 4096) in the affine factors, the signed-area costs
`ε[V_iV_jV_k] - T` (`T = s, 3s, ρ` by containment count) and the costs `hc - 7/11 | 4s`,
`W - 4s | 8s`, `δ - s`, `13/16 - [ear]`; each is nonnegative on its cell and has cube bound
below `-3/4` (greatest `-5526045633638821/5608815984640000`). -/
theorem no_hexagonWord_pair {a h b c d f : ℝ} {X P Q : Point}
    (hfam : SingleTopFamily a h b c d f X P Q) (hfd : f ≤ d)
    (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X P Q)) :
    ∀ p ∈ hexagonWords, ∀ q ∈ hexagonWords,
      HasRadialWord (heptagon a h b c d f X) P (fun i => (p i : ℕ)) →
      HasRadialWord (heptagon a h b c d f X) Q (fun i => (q i : ℕ)) → False := by
  intro p hp q hq hP hQ
  have H := Conf.ofFam hfam hmin
  obtain ⟨wp, hwp, ep⟩ := Words.exists_index (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
  obtain ⟨wq, hwq, eqq⟩ := Words.exists_index (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2
  have RP : HasRadialWord (heptagon a h b c d f X) P fun i => Model.wordAt wp i := by
    have : (fun i : Fin 7 => Model.wordAt wp i) = fun i => (p i : ℕ) := funext ep
    rw [this]; exact hP
  have RQ : HasRadialWord (heptagon a h b c d f X) Q fun i => Model.wordAt wq i := by
    have : (fun i : Fin 7 => Model.wordAt wq i) = fun i => (q i : ℕ) := funext eqq
    rw [this]; exact hQ
  rcases le_total wp wq with hle | hle
  · exact H.main hfd hwp hwq hle RP RQ
  · exact H.swap.main hfd hwq hwp hle RQ RP

theorem false_of_f_le_d {a h b c d f : ℝ} {X P Q : Point} (hfam : SingleTopFamily a h b c d f X P Q)
    (hfd : f ≤ d) (hmin : 4 / 73 ≤ minTriangleArea (nConfig a h b c d f X P Q)) : False := by
  have H := Conf.ofFam hfam hmin
  obtain ⟨rP, hrP, RP, -⟩ := H.wordP
  obtain ⟨rQ, hrQ, RQ, -⟩ := H.swap.wordP
  exact no_hexagonWord_pair hfam hfd hmin rP hrP rQ hrQ RP RQ

/-- Every configuration with N anchors, one free point in the opposite cap `DF(1,1)` and two
free points strictly inside the anchor hexagon (both lower/upper placements, all pair-line signs,
square-side contacts of `X` allowed) has minimum ordinary triangle area strictly below
`4/73 < A₀`. -/
theorem singleTop_lt {a h b c d f : ℝ} {X P Q : Point} (hfam : SingleTopFamily a h b c d f X P Q) :
    minTriangleArea (nConfig a h b c d f X P Q) < 4 / 73 ∧ (4 / 73 : ℝ) < A₀ := by
  refine ⟨?_, by have := A₀_bounds.2.1; linarith⟩
  by_contra hcon
  push Not at hcon
  rcases le_total f d with hfd | hdf
  · exact false_of_f_le_d hfam hfd hcon
  · obtain ⟨t1, -, t3, -, -, -, -, t8, -, -, -, -, -⟩ := transpose_invariant a h b c d f X P Q
    have tP := (transpose_invariant a h b c d f P P P).2.2.2.2.2.2.2.2.2.1
    have tQ := (transpose_invariant a h b c d f Q Q Q).2.2.2.2.2.2.2.2.2.1
    exact false_of_f_le_d (a := b) (h := c) (b := a) (c := h) (d := f) (f := d)
      ⟨t1.1 hfam.1, t8.1 hfam.2.1, tP.1 hfam.2.2.1, tQ.1 hfam.2.2.2⟩ hdf (by rw [t3]; exact hcon)

end Heilbronn.Nine.SixBoundarySingleTop
