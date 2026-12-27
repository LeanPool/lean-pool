/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.TwentySevenLines.Basic
public import LeanPool.TwentySevenLines.SkewTriples
public import LeanPool.TwentySevenLines.Sixes
public import LeanPool.TwentySevenLines.TrihedralPairs
public import LeanPool.TwentySevenLines.DoubleSixes
public import LeanPool.TwentySevenLines.Hexagons
public import LeanPool.TwentySevenLines.TrihedralTriples
public import LeanPool.TwentySevenLines.Automorphisms
public import LeanPool.TwentySevenLines.RelativePositions
public import LeanPool.TwentySevenLines.Squares
public import LeanPool.TwentySevenLines.SmallHexagons
public import LeanPool.TwentySevenLines.TripleStabilizer
public import LeanPool.TwentySevenLines.TripleOrbits
public import LeanPool.TwentySevenLines.OppositePairs
public import LeanPool.TwentySevenLines.Ladders

/-!
# The combinatorics of the twenty-seven lines on a smooth cubic surface

Source: url:https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/d025646effc82d22572974f5fa06d0d0b8cca97a/Grothendieck/Combinatorics/Folder74Counts.lean
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.TwentySevenLines.card_skewPairs`,
  `LeanPool.TwentySevenLines.card_tritangentPlanes`, `LeanPool.TwentySevenLines.card_skewTriples`,
  `LeanPool.TwentySevenLines.card_sixes`, `LeanPool.TwentySevenLines.card_doubleSixes`,
  `LeanPool.TwentySevenLines.card_trihedralPairs`,
  `LeanPool.TwentySevenLines.component_iso_hexagon`, `LeanPool.TwentySevenLines.card_hexagons`,
  `LeanPool.TwentySevenLines.hexagon_trihedralPair_correspondence`,
  `LeanPool.TwentySevenLines.card_trihedralTriples`, `LeanPool.TwentySevenLines.card_automorphisms`,
  `LeanPool.TwentySevenLines.card_trihedralPairs_by_position`,
  `LeanPool.TwentySevenLines.card_tripleStabilizer`,
  `LeanPool.TwentySevenLines.diagonalAction_injective_range`,
  `LeanPool.TwentySevenLines.card_tripleInvariant`, `LeanPool.TwentySevenLines.card_oppositePairs`,
  `LeanPool.TwentySevenLines.coverings_cartesian`, `LeanPool.TwentySevenLines.not_exists_prism`,
  `LeanPool.TwentySevenLines.exists_cube`
Tags: cubic-surfaces, twenty-seven-lines, schlafli-graph, double-sixes, finite-geometry
MSC: 14J26, 14N10, 05C25
-/

/-!
## Overview

A smooth cubic surface is the blow-up of the projective plane at six points in general position,
and its twenty-seven lines are the six exceptional curves `aᵢ`, the strict transforms `bᵢ` of the
six conics through five of the points, and the strict transforms `cᵢⱼ` of the fifteen lines
through two of them. Their intersection graph, the complement of the Schläfli graph, is read off
the intersection numbers: the `aᵢ` are pairwise skew, and so are the `bᵢ`; `aᵢ` meets `bⱼ` if and
only if `i ≠ j`; `aᵢ` and `bᵢ` meet `cⱼₖ` if and only if `i ∈ {j, k}`; and `cᵢⱼ` meets `cₖₗ` if
and only if `{i, j}` and `{k, l}` are disjoint. The project takes this graph on `Fin 27` as its
model and counts its classical configurations.

* `LeanPool.TwentySevenLines.Basic`: the model, the degree `10`, the `216` skew pairs, and the
  transitivity of the automorphisms on ordered skew pairs, with the orbits of the stabiliser;
* `LeanPool.TwentySevenLines.SkewTriples`: the `45` tritangent planes and the `720` skew triples, on
  which the automorphisms are transitive;
* `LeanPool.TwentySevenLines.Sixes`: the `72` sixes of pairwise skew lines;
* `LeanPool.TwentySevenLines.TrihedralPairs`: the `120` Steiner trihedral pairs;
* `LeanPool.TwentySevenLines.DoubleSixes`: skew-matched sets in a graph and the `36`
  double-sixes;
* `LeanPool.TwentySevenLines.Hexagons`: the graph of skew triples is a disjoint union of `120`
  hexagons, with opposite and skew-matched triples at distance three and two;
* `LeanPool.TwentySevenLines.TrihedralTriples`: the bijection between hexagons and trihedral
  pairs, and the `40` partitions of the lines into three trihedral pairs;
* `LeanPool.TwentySevenLines.Automorphisms`: the automorphism group has order `51840`, and the
  orders of the stabilisers of a six, of a skew triple and of a trihedral pair;
* `LeanPool.TwentySevenLines.RelativePositions`: the relative positions of two trihedral pairs
  (`1 + 2 + 27 + 54 + 36 = 120`), the three diagonals of a trihedral pair, and the trihedral pairs
  meeting a given one in a star or in a tritangent plane;
* `LeanPool.TwentySevenLines.Squares`: the squares and anti-squares contained in a trihedral pair;
* `LeanPool.TwentySevenLines.SmallHexagons`: a skew triple recovered from its hexagon of lines,
  and the hexagons formed of two skew triples;
* `LeanPool.TwentySevenLines.TripleStabilizer`: the stabiliser of a partition of the lines into
  three trihedral pairs has order `1296` and acts on the nine diagonals as the wreath product
  `𝔖₃ ≀ 𝔖₃`;
* `LeanPool.TwentySevenLines.TripleOrbits`: its four orbits, of sizes `18`, `162`, `216` and
  `324`, on the skew triples, and how skew-joined and skew-matched triples are distributed among
  them;
* `LeanPool.TwentySevenLines.OppositePairs`: the `360` pairs of opposite skew triples, and the
  cartesian square of coverings formed with the triangles of skew-matched triples over the
  hexagons;
* `LeanPool.TwentySevenLines.Ladders`: no band of three squares, hence no induced pentagonal or
  hexagonal prism, but an induced cube.

Every finite statement is checked by the kernel (`decide +kernel`) on one representative and moved
by automorphisms given by explicit tables; the counts that would need an enumeration of large
subsets of `Fin 27` come by double counting. The identification of the automorphism group with the
Weyl group `W(E₆)` is not formalised, only its order.

The results were developed while formalising A. Grothendieck's notes of folder 74 of the
Montpellier archive in the GrothendieckArchivesProofs project; this project keeps only the general
combinatorics, under standard names.

References: L. Schläfli, *An attempt to determine the twenty-seven lines upon a surface of the
third order, and to divide such surfaces into species in reference to the reality of the lines
upon the surface*, Quart. J. Pure Appl. Math. 2 (1858); I. V. Dolgachev, *Classical algebraic
geometry: a modern view*, Cambridge University Press (2012), chapter 9; R. Hartshorne, *Algebraic
geometry*, Graduate Texts in Mathematics 52, Springer (1977), V.4.
-/
