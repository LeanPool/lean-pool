/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevCornerOrder
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevRoofPieces
public import LeanPool.Hilbert16.Topology.GraphStrip
public import LeanPool.Hilbert16.Topology.AffineGraphArc
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-!
# Smooth factor edges in cyclic order for the Chebyshev strip

Source: §2.1, Lemma `lem:geom` (3)–(4), lines 186–193.
DAG node: `G01E_ChebyshevSmoothEdges`.
This construction contains no orientation or nonzero-tangent obligation. Those follow
from the horizontal direction and the positive vertical normals in separate proved lemmas.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set ChebyshevData
open scoped ContDiff

private theorem reverse_marked_indices_injective {n : ℕ} :
    Function.Injective (fun i : Fin n ↦
      (⟨if i.val = 0 then 0 else n - i.val, by
        split_ifs <;> omega⟩ : Fin n)) := by
  intro i j hij
  have h := congrArg Fin.val hij
  dsimp only at h
  apply Fin.ext
  split_ifs at h <;> omega

private theorem horizontal_segment_image (width y : ℝ) (hb : 0 < width) :
    (fun t : ℝ ↦ (-width + 2 * width * t, y)) '' Ioo 0 1 =
      {p | p.1 ∈ Ioo (-width) width ∧ p.2 = y} := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
  · rintro ⟨hp, heq⟩
    refine ⟨(p.1 + width) / (2 * width),
      ⟨div_pos (by linarith [hp.1]) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith [hp.2])⟩, ?_⟩
    apply Prod.ext
    · field_simp
      ring
    · exact heq.symm

private theorem graph_image_congr {f g : ℝ → ℝ} {a b : ℝ} (h : EqOn f g (Icc a b)) :
    {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 = f p.1} =
      {p | p.1 ∈ Ioo a b ∧ p.2 = g p.1} := by
  ext p
  constructor
  · rintro ⟨hp, heq⟩
    exact ⟨hp, heq.trans (h (Ioo_subset_Icc_self hp))⟩
  · rintro ⟨hp, heq⟩
    exact ⟨hp, heq.trans (h (Ioo_subset_Icc_self hp)).symm⟩

private theorem reversed_index_next {n i : ℕ} (hin : i < n) :
    n - 1 - i = if (i + 1) % n = 0 then 0 else n - (i + 1) % n := by
  by_cases hh : i + 1 = n
  · rw [hh, Nat.mod_self]
    simp only [ite_true]
    omega
  · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
    omega

private theorem bottom_edge_factors_negative (s : ℕ) (hs : 2 ≤ s) (c : AlgebraicCorners s)
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (-c.halfWidth) c.halfWidth) (hy : p.2 = bottomLevel)
    (k : Fin 3) (hk : k ≠ 2) : ![A s, B s, C] k p < 0 := by
  have hq : q s p.1 < 1 - H s bottomLevel := by
    change p.1 ∈ {x | q s x < 1 - H s bottomLevel}
    rw [c.sublevel]
    exact hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _⟩ :=
    heightControl s hs
  fin_cases k
  · change q s p.1 + p.2 ^ 2 - 1 < 0
    rw [hy]; linarith
  · change q s p.1 + H s p.2 - 1 < 0
    rw [hy]; linarith
  · exact (hk rfl).elim

/-- The bottom segment followed by smooth factor graphs in decreasing abscissa order.
Source: §2.1, Lemma `lem:geom` (3)–(4), lines 186–193.

Proof to be formalized:
1. Put b=c.halfWidth and w(x)=1-q(x). The closed sublevel classification gives
H(c₀)≤w(x)≤1<H(1) on [-b,b]. Height control supplies the continuous inverse h of H
on this range. Let g(x)=sqrt(w(x)); the two candidate roofs are g(x) and h(w(x)).
They are at least c₀, strictly above it for -b<x<b, and their minimum is c₀ at
both tips. Strict monotonicity of H on [c₀,∞) and positivity of y identify the
vertical section of the original domain with (c₀,min(g(x),h(w(x)))). Comparing
with hdom forces r(x) to be this minimum: otherwise a midpoint between the two
positive upper endpoints belongs to only one section. At the tips use hl and hu.

2. The two roofs agree precisely at the upper intersections: equality gives
A=B=0, hence c.upper_iff identifies an upper vertex. Conversely, the upper levels
are positive and in [c₀,1], so the square-root and inverse identities recover
both roofs at every upper intersection. Use exists_orderedCornerAbscissas to sort the 4s²
  distinct upper abscissas
and adjoin -b and b in strictly increasing order. All upper abscissas lie
in (-1,1) and b>1. Define vertex zero as (-b,c₀), vertex one as
(b,c₀), and the remaining vertices by the decreasing list of upper abscissas.
Distinct abscissas give injectivity. The intersection iff statements give the
exact asserted range. The final successor is vertex zero.

3. On each consecutive open abscissa interval, the continuous difference of the
two roofs never vanishes. Connectedness and the intermediate value theorem fix
its strict sign. Choose the smaller branch, with active index 0 or 1; continuity
extends agreement with r to the closed interval. The square-root branch is smooth
on a neighborhood of that interval since w≥H(c₀)>c₀²>0. For the other branch,
H'>0 on [c₀,1]. Continuity of H' gives a slightly larger open interval about this
compact interval on which H'>0, hence H is strictly increasing. The local smooth
inverses supplied by heightControl, shrunk into this larger interval, agree on
overlaps by injectivity of H. They define a smooth inverse on a neighborhood of
the compact w-image. Extend it arbitrarily outside that neighborhood, which is
unused. Compose each selected branch with the affine decreasing abscissa map
from its starting vertex to its successor. Its first derivative is the strictly
negative difference of the endpoint abscissas, including at parameter 0 and 1;
its nonzero slope also proves injectivity. This does not differentiate the
minimum roof across its corners.

4. Define edge zero by (-b+2bt,c₀), with active index 2. It is smooth and
injective since b>0. On its interior the strict sublevel formula yields B<0,
and A=B+c₀²-H(c₀)<0. C=0 on the whole edge. Each roof edge has its active factor
zero on the closed interval, the other roof factor negative on the open interval,
and C<0 there. Apply graphStripTopology to get frontier membership for all edges.
Its marked-graph partition, reindexed from increasing abscissas to the above
cyclic order, gives exactly the disjoint open edge images and their union.
Affine parameter maps are bijective onto each corresponding abscissa interval,
so no unmarked roof extremum is removed or treated as an extra vertex.

The count is 4s²+1 roof intervals plus one bottom edge. The minimum s=2 gives
18 edges; the excluded A=C intersections are outside the strip and never listed.
Only the individual smooth branches extend through endpoints. -/
theorem exists_smoothEdgeCycle (s : ℕ) (hs : 2 ≤ s) (c : AlgebraicCorners s)
    (r : ℝ → ℝ) (hr : ContinuousOn r (Icc (-c.halfWidth) c.halfWidth))
    (hl : r (-c.halfWidth) = bottomLevel) (hu : r c.halfWidth = bottomLevel)
    (hpos : ∀ x ∈ Ioo (-c.halfWidth) c.halfWidth, bottomLevel < r x)
    (hdom : domain s = {p | p.1 ∈ Ioo (-c.halfWidth) c.halfWidth ∧
      bottomLevel < p.2 ∧ p.2 < r p.1}) :
    let n := 4 * s ^ 2 + 2
    let F : Fin 3 → (ℝ × ℝ) → ℝ := fun i ↦ ![A s, B s, C] i
    let succ : Fin n → Fin n := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    ∃ (v : Fin n → ℝ × ℝ) (e : Fin n → ℝ → ℝ × ℝ) (a : Fin n → Fin 3),
      Function.Injective v ∧
      range v = {p | (A s p = 0 ∧ B s p = 0) ∨ (B s p = 0 ∧ C p = 0)} ∧
      (∀ i, e i 0 = v i) ∧ (∀ i, e i 1 = v (succ i)) ∧
      (∀ i, InjOn (e i) (Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (e i) t) ∧
      (∀ i, MapsTo (e i) (Icc 0 1) (boundary s)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F (a i) (e i t) = 0) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k, k ≠ a i → F k (e i t) < 0) ∧
      boundary s \ range v = ⋃ i, e i '' Ioo 0 1 ∧
      (∀ i j, i ≠ j → Disjoint (e i '' Ioo 0 1) (e j '' Ioo 0 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        e ⟨0, by omega⟩ t = (-c.halfWidth + 2 * c.halfWidth * t, bottomLevel)) ∧
      a ⟨0, by omega⟩ = 2 ∧
      (∀ i, i ≠ ⟨0, by omega⟩ → a i ≠ 2) ∧
      (∀ i, i ≠ ⟨0, by omega⟩ → ∀ t ∈ Icc (0 : ℝ) 1,
        (deriv (e i) t).1 < 0) := by
  classical
  dsimp only
  let n := 4 * s ^ 2 + 2
  let m := 4 * s ^ 2 + 1
  let F : Fin 3 → (ℝ × ℝ) → ℝ := fun i ↦ ![A s, B s, C] i
  let next : Fin n → Fin n := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ (by dsimp [n]; omega)⟩
  obtain ⟨x, hx, hxl, hxu, hxrange⟩ := exists_orderedCornerAbscissas s c
  change x (0 : Fin n) = -c.halfWidth at hxl
  obtain ⟨hvertices, g, a, ha, hg, hgs, hgF, hgneg⟩ :=
    exists_smoothRoofPieces s hs c r hr hl hu hpos hdom x hx hxl hxu hxrange
  have hb : 0 < c.halfWidth := lt_trans zero_lt_one c.halfWidth_gt_one
  obtain ⟨_, _, _, _, _, _, _, _, hfront, _, _, _, _, _, _, hmarked⟩ :=
    graphStripTopology (-c.halfWidth) c.halfWidth bottomLevel r (by linarith) hr hl hu hpos
  have hfront' : boundary s =
      {p | p.1 ∈ Icc (-c.halfWidth) c.halfWidth ∧ (p.2 = bottomLevel ∨ p.2 = r p.1)} := by
    simpa only [boundary, hdom] using hfront
  obtain ⟨hpartition, _, _, hbottomdisj, hroofdisj, _⟩ :=
    hmarked m (by dsimp [m]; omega) x hx hxl hxu
  dsimp only at hpartition
  rw [← hdom] at hpartition
  change boundary s \ range (fun j ↦ (x j, r (x j))) =
    {p | p.1 ∈ Ioo (-c.halfWidth) c.halfWidth ∧ p.2 = bottomLevel} ∪
      ⋃ j : Fin m, {p | p.1 ∈ Ioo (x j.castSucc) (x j.succ) ∧ p.2 = r p.1} at hpartition
  -- Reverse the marked list, keeping the left tip at vertex zero.
  let z : Fin n → Fin n := fun i ↦
    ⟨if i.val = 0 then 0 else n - i.val, by split_ifs <;> dsimp [n] at * <;> omega⟩
  have hz0 : z 0 = 0 := by ext; simp [z]
  have hzinj : Function.Injective z := reverse_marked_indices_injective
  have hzsurj := Finite.surjective_of_injective hzinj
  let j : ∀ i : Fin n, i ≠ 0 → Fin m := fun i hi ↦
    ⟨m - i.val, by have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); dsimp [m, n] at *; omega⟩
  have hjtop (i : Fin n) (hi : i ≠ 0) : (j i hi).succ = z i := by
    have hiv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    apply Fin.ext
    dsimp [j, z]
    rw [ite_eq_right hiv]
    dsimp [m, n] at *
    omega
  have hjbot (i : Fin n) (hi : i ≠ 0) : (j i hi).castSucc = z (next i) := by
    apply Fin.ext
    exact reversed_index_next i.isLt
  have hjsurj (k : Fin m) : ∃ i : Fin n, ∃ hi : i ≠ 0, j i hi = k := by
    let i : Fin n := ⟨m - k.val, by dsimp [m, n] at *; omega⟩
    have hi : i ≠ 0 := by intro h; have hh := congrArg Fin.val h; dsimp [i] at hh; omega
    refine ⟨i, hi, ?_⟩
    apply Fin.ext
    dsimp [j, i]
    omega
  have hjinj (i l : Fin n) (hi : i ≠ 0) (hl : l ≠ 0) (h : j i hi = j l hl) : i = l := by
    apply hzinj
    rw [← hjtop i hi, ← hjtop l hl, h]
  let v : Fin n → ℝ × ℝ := fun i ↦ (x (z i), r (x (z i)))
  let E : Fin m → ℝ → ℝ × ℝ := fun k t ↦
    (x k.succ + (x k.castSucc - x k.succ) * t,
      g k (x k.succ + (x k.castSucc - x k.succ) * t))
  have hE (k : Fin m) := affineGraphArc (x k.castSucc) (x k.succ)
    (hx (Fin.castSucc_lt_succ (i := k))) (g k) (hgs k)
  let e : Fin n → ℝ → ℝ × ℝ := fun i ↦
    if hi : i = 0 then fun t ↦ (-c.halfWidth + 2 * c.halfWidth * t, bottomLevel)
    else E (j i hi)
  let active : Fin n → Fin 3 := fun i ↦ if hi : i = 0 then 2 else a (j i hi)
  have he0 (t : ℝ) : e 0 t = (-c.halfWidth + 2 * c.halfWidth * t, bottomLevel) := by
    simp [e]
  have he (i : Fin n) (hi : i ≠ 0) : e i = E (j i hi) := by simp [e, hi]
  have hvrange : range v = range (fun k ↦ (x k, r (x k))) :=
    hzsurj.range_comp (fun k ↦ (x k, r (x k)))
  have hEimage (k : Fin m) : E k '' Ioo 0 1 =
      {p | p.1 ∈ Ioo (x k.castSucc) (x k.succ) ∧ p.2 = r p.1} := by
    rw [(hE k).2.2.2.2.2.2]
    exact graph_image_congr (hg k)
  have hbotimage : e 0 '' Ioo 0 1 =
      {p | p.1 ∈ Ioo (-c.halfWidth) c.halfWidth ∧ p.2 = bottomLevel} := by
    rw [show e 0 = _ from funext he0]
    exact horizontal_segment_image c.halfWidth bottomLevel hb
  have hxmem (k : Fin n) : x k ∈ Icc (-c.halfWidth) c.halfWidth := by
    rw [← hxl, ← hxu]
    exact ⟨hx.monotone (Fin.zero_le k), hx.monotone (Fin.le_last k)⟩
  have hinterval (k : Fin m) : Icc (x k.castSucc) (x k.succ) ⊆
      Icc (-c.halfWidth) c.halfWidth :=
    Icc_subset_Icc (hxmem k.castSucc).1 (hxmem k.succ).2
  refine ⟨v, e, active, ?_, hvrange.trans hvertices, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, (fun t ht ↦ he0 t), ?_, ?_, ?_⟩
  · intro i k h
    exact hzinj (hx.injective (congrArg Prod.fst h))
  · intro i
    by_cases hi : i = 0
    · subst i
      change e 0 0 = (x (z 0), r (x (z 0)))
      rw [he0, hz0, hxl, hl]
      simp
    · rw [he i hi]
      refine (hE (j i hi)).1.trans ?_
      rw [hg _ _ (right_mem_Icc.mpr (hx (Fin.castSucc_lt_succ)).le), hjtop i hi]
  · intro i
    by_cases hi : i = 0
    · subst i
      have hznext : z (next 0) = ⟨4 * s ^ 2 + 1, by omega⟩ :=
        Fin.ext (reversed_index_next (Fin.isLt (0 : Fin n))).symm
      change e 0 1 = (x (z (next 0)), r (x (z (next 0))))
      rw [he0, hznext, hxu, hu]
      congr 1
      ring
    · rw [he i hi]
      refine (hE (j i hi)).2.1.trans ?_
      rw [hg _ _ (left_mem_Icc.mpr (hx (Fin.castSucc_lt_succ)).le), hjbot i hi]
  · intro i
    by_cases hi : i = 0
    · subst i
      intro t ht u hu h
      have hh := congrArg Prod.fst h
      simp only [he0] at hh
      nlinarith
    · rw [he i hi]; exact (hE (j i hi)).2.2.1
  · intro i t ht
    by_cases hi : i = 0
    · subst i; simp only [e, dite_eq_left rfl]; fun_prop
    · rw [he i hi]; exact (hE (j i hi)).2.2.2.1 t ht
  · intro i t ht
    rw [hfront']
    by_cases hi : i = 0
    · subst i
      rw [he0]
      exact ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, Or.inl rfl⟩
    · rw [he i hi]
      have hp := (hE (j i hi)).2.2.2.2.1 t ht
      exact ⟨hinterval _ hp, Or.inr (hg _ _ hp)⟩
  · intro i t ht
    by_cases hi : i = 0
    · subst i; simp [active, he0, C]
    · simp only [active, dite_eq_right hi, he i hi]
      exact hgF _ _ ((hE (j i hi)).2.2.2.2.1 t ht)
  · intro i t ht k hk
    by_cases hi : i = 0
    · subst i
      have hloc := (show e 0 t ∈ e 0 '' Ioo 0 1 from ⟨t, ht, rfl⟩)
      rw [hbotimage] at hloc
      exact bottom_edge_factors_negative s hs c hloc.1 hloc.2 k (by simpa [active] using hk)
    · have hp : E (j i hi) t ∈ E (j i hi) '' Ioo 0 1 := ⟨t, ht, rfl⟩
      rw [(hE (j i hi)).2.2.2.2.2.2] at hp
      simp only [active, dite_eq_right hi] at hk
      rw [he i hi]
      exact hgneg _ _ hp.1 k hk
  · rw [hvrange, hpartition]
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hp | ⟨k, hp⟩)
      · exact ⟨0, hbotimage.symm ▸ hp⟩
      · obtain ⟨i, hi, rfl⟩ := hjsurj k
        exact ⟨i, by rwa [he i hi, hEimage]⟩
    · rintro ⟨i, hp⟩
      by_cases hi : i = 0
      · subst i; exact Or.inl (hbotimage ▸ hp)
      · exact Or.inr ⟨j i hi, by rwa [he i hi, hEimage] at hp⟩
  · intro i l hil
    by_cases hi : i = 0
    · subst i
      have hl : l ≠ 0 := Ne.symm hil
      rw [hbotimage, he l hl, hEimage]
      exact hbottomdisj.mono_right (by intro p hp; exact mem_iUnion.mpr ⟨j l hl, hp⟩)
    · by_cases hl : l = 0
      · subst l
        rw [he i hi, hEimage, hbotimage]
        exact (hbottomdisj.mono_right (by intro p hp; exact mem_iUnion.mpr ⟨j i hi, hp⟩)).symm
      · rw [he i hi, he l hl, hEimage, hEimage]
        exact hroofdisj (fun h ↦ hil (hjinj i l hi hl h))
  · simp [active]
  · intro i hi
    change i ≠ (0 : Fin n) at hi
    simpa only [active, dite_eq_right hi] using ha (j i hi)
  · intro i hi t ht
    rw [he i hi, (hE (j i hi)).2.2.2.2.2.1 t ht]
    exact sub_neg.mpr (hx (Fin.castSucc_lt_succ))

end Hilbert16.ChebyshevGeometry
