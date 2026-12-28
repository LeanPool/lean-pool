/-
Copyright (c) 2026 DICTO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DICTO
-/

/- Modified for Lean Pool. -/

module

public import LeanPool.DehnInvariant.EdgeSum
public import LeanPool.DehnInvariant.Similarity

/-!
The edge sum for solids that are not convex (DICTO, 23 Dec 2026; paper #113, "Edge sums for
solids that are not
convex"): the Dehn invariant read from a polyhedron as a set, for every finite union of
convex polytopes whose interiors are nonempty and pairwise disjoint.

Why `dehnSet` is not used for these solids. `dehnSet` (study 2) reads the cone at `x` as the
directions `v`
with `x + t • v ∈ P` for SOME `t > 0`, and the edge line as the span of the pairs `±v` of
that cone (`linSpace`).
For a convex set both are right. For a set that is not convex both can fail: a direction may
leave the solid and
re-enter it far away; and where two pieces meet along an edge with two coplanar faces on
opposite sides (two
wedges `[0, α]`, `[π − β, π]`, `α + β < π`, round a line) the pairs `±v` span a plane, so
the edge would be read with
class 0 instead of `α + β`. The reading here changes exactly these two steps and nothing else:
* `ltcone P x`: the directions `v` with `x + t • v ∈ P` for EVERY `t` in some interval `(0,
ε]` (the cone of the
  solid near `x`);
* `invSpace T`: the directions `d` along which the cone is unchanged by translation (`v + s
• d ∈ T` for all
  `v ∈ T`, `s ∈ ℝ`): the edge line where the solid near `x` is one or several wedges round a
line;
* `thetaLoc`, `edgeAngleLoc`, `dehnLocal`: as `theta`, `edgeAngle`, `dehnSet`, with these
two in place. The angle
  is the same sector area `wedgeAngle` of study 2.

Proved here (no `sorry`):
* `dehnLocal_eq_dehnSet`: for a convex polytope `dehnLocal` is `dehnSet`.
* `dehnLocal_iUnion` (**the invariant of a polyhedron read from the set**): if `P = ⋃ k, p
k` for finitely many
  convex polytopes `p k` with pairwise disjoint interiors, then `dehnLocal P = Σ k, dehnSet
(p k)`.
* `dehnLocal_iUnion_eq_edge_sum`: hence, for pieces with interior points, `dehnLocal P` is
the sum over the pieces
  of their edge sums Σ length ⊗ dihedral angle (study 10's `dehnSet_eq_edge_sum`): the edges
inside the solid and
  on its faces cancel.
* `dehnLocal_eq_of_scissors`: scissors congruence (any convex pieces, any isometries) keeps
`dehnLocal`.
* Controls: `dehnLocal_ne_exterior_edge_sum` (with the exterior angle π − dihedral in place
of the dihedral angle
  the edge sum is wrong, already for the regular tetrahedron) and
`dehnLocal_iUnion_ne_of_overlap` (without
  disjoint interiors the sum is wrong: the tetrahedron taken twice).
* A solid that is not convex: two regular tetrahedra apart (`tetraPair_not_convex`);
`dehnLocal_tetraPair`: its
  invariant read from the set is twice the tetrahedron's, not zero.

Method. At a point `x` of the union the cone near `x` is the union of the cones `tcone (p k)
x` of the pieces
through `x` (`ltcone_iUnion`: the pieces not through `x` are closed and miss a ball round
`x`). Outside a finite set
of points (`Z`: where the pieces' lineality spaces have no common line; each class of sign
patterns meets it in at
most one point) there is a direction `d ≠ 0` along which every piece's cone is a prism.
Round the line `K = ℝ d`:
each piece's class is its sector area mod ℚπ (if its lineality space is bigger than `K`, the
area is 0, π or 2π by
study 2's `wedgeAngle_mem_ratPi_of_line`); the union's class is the union's sector area (if
its translation space
is bigger than `K`, the area is 0, π or 2π by `wedgeAngle_mem_ratPi_of_trans`, the same
proof with translation in
place of addition); and the sector areas add, since two cones of pieces with disjoint
interiors meet in a plane
through `K` (study 2's `exists_plane_of_interior_empty`, `Measure.addHaar_submodule`). The
angle functions are
constant on the finitely many measurable classes of sign patterns of all the pieces'
constraints, so the length
sums add (`tsum1_sum`, by induction from study 2's `tsum1_add`).

Credits: Dehn (1901); Jessen (1968) for the form Σ length ⊗ angle; that a function additive
under cuts is
additive over dissections and finite unions is classical valuation theory (Hadwiger,
Groemer), used here through
studies 2 and 10. Mathlib: `measure_iUnion₀`, `Measure.addHaar_submodule`,
`Submodule.eq_of_le_of_finrank_eq`,
`finrank_span_singleton`, `IsConcreteLE.exists_of_lt`, `Convex.add_smul_mem`,
`nullSingletonClass_hausdorff`.
-/
@[expose] public section

open scoped RealInnerProductSpace Real Topology
open Set MeasureTheory Measure Module TensorProduct Filter

namespace DehnCanon.Library

section LocalReading

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The cone of the set `P` near the point `x` of `P`: the directions `v` with `x + t • v ∈ P`
for every `t` in
some interval `(0, ε]` (empty when `x ∉ P`). -/
def ltcone (P : Set E) (x : E) : Set E :=
  {v | x ∈ P ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ ε → x + t • v ∈ P}

/-- The directions `d` along which the set of directions `T` is unchanged by translation:
`v + s • d ∈ T` for every `v ∈ T` and every real `s`. -/
def invSpace (T : Set E) : Submodule ℝ E where
  carrier := {d | ∀ v ∈ T, ∀ s : ℝ, v + s • d ∈ T}
  add_mem' := fun {d e} hd he ↦ by
    change ∀ v ∈ T, ∀ s : ℝ, v + s • (d + e) ∈ T
    intro v hv s
    have h1 : v + s • d ∈ T := hd v hv s
    have h2 : v + s • d + s • e ∈ T := he _ h1 s
    rw [smul_add, ← add_assoc]; exact h2
  zero_mem' := by
    change ∀ v ∈ T, ∀ s : ℝ, v + s • (0 : E) ∈ T
    intro v hv s; rw [smul_zero, add_zero]; exact hv
  smul_mem' := fun r {d} hd ↦ by
    change ∀ v ∈ T, ∀ s : ℝ, v + s • (r • d) ∈ T
    intro v hv s
    have h1 : v + (s * r) • d ∈ T := hd v hv (s * r)
    rw [smul_smul]; exact h1

/-- The angle class of a set of directions read by its translation directions: its angle
around `invSpace T`
when that is a line, else 0. -/
noncomputable def thetaLoc (T : Set E) : Angle :=
  if finrank ℝ (invSpace T) = 1 then Submodule.Quotient.mk (wedgeAngle T (invSpace T)) else 0

/-- The dihedral angle class of the set `P` at the point `x`, read from the cone of `P` near `x`
(0 unless the cone of the solid near `x` is unchanged by translation along exactly one line:
one wedge, or
several wedges, round that line). -/
noncomputable def edgeAngleLoc (P : Set E) (x : E) : Angle := thetaLoc (ltcone P x)

/-- **The Dehn invariant of a set, read near each point**, in ℝ ⊗[ℚ] (ℝ/ℚπ): Σ over angle
classes θ of
length{points with class θ} ⊗ θ. For a convex polytope it is `dehnSet`
(`dehnLocal_eq_dehnSet`). -/
noncomputable def dehnLocal (P : Set E) : DehnSpace :=
  tsum1 μH[1] (edgeAngleLoc P)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma mem_invSpace {T : Set E} {d : E} : d ∈ invSpace T ↔ ∀ v ∈ T, ∀ s : ℝ, v + s • d ∈ T := Iff.rfl

lemma wedgeAngle_empty (K : Submodule ℝ E) : wedgeAngle (∅ : Set E) K = 0 := by
  have h : wedgeSet (∅ : Set E) K = ∅ := by
    ext w; simp [wedgeSet]
  rw [wedgeAngle_formula, h]
  simp

lemma thetaLoc_empty : thetaLoc (∅ : Set E) = 0 := by
  unfold thetaLoc; rw [wedgeAngle_empty]; split_ifs <;> simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma ltcone_of_notMem {P : Set E} {x : E} (hx : x ∉ P) : ltcone P x = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro v hv; exact hx hv.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma tcone_of_notMem {P : Set E} {x : E} (hx : x ∉ P) : tcone P x = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro v hv; exact hx hv.1

lemma edgeAngleLoc_of_notMem {P : Set E} {x : E} (hx : x ∉ P) : edgeAngleLoc P x = 0 := by
  unfold edgeAngleLoc; rw [ltcone_of_notMem hx, thetaLoc_empty]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a convex set the cone near a point is the cone of study 2. -/
lemma ltcone_eq_tcone {P : Set E} (hP : Convex ℝ P) (x : E) : ltcone P x = tcone P x := by
  ext v; constructor
  · rintro ⟨hx, ε, hε, h⟩; exact ⟨hx, ε, hε, h ε hε le_rfl⟩
  · rintro ⟨hx, t, ht, hxt⟩
    refine ⟨hx, t, ht, fun s hs hst ↦ ?_⟩
    have h1 : x + (s / t) • (t • v) ∈ P :=
      hP.add_smul_mem hx hxt ⟨div_nonneg hs.le ht.le, (div_le_one ht).2 hst⟩
    rwa [smul_smul, div_mul_cancel₀ s ht.ne'] at h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The translation directions of a polyhedral cone are its lineality space. -/
lemma invSpace_cone {ι : Type} (a : ι → E) (A : Set ι) : invSpace (cone a A) = linCone a A := by
  have h0 : (0 : E) ∈ cone a A := fun j _ ↦ by simp
  ext d; rw [mem_invSpace, mem_linCone]; constructor
  · intro hd i hi
    have h1 : ⟪a i, 0 + (1 : ℝ) • d⟫ ≤ 0 := hd 0 h0 1 i hi
    have h2 : ⟪a i, 0 + (-1 : ℝ) • d⟫ ≤ 0 := hd 0 h0 (-1) i hi
    rw [zero_add, one_smul] at h1
    rw [zero_add, neg_one_smul, inner_neg_right] at h2
    linarith
  · intro hd v hv s i hi
    have h1 : ⟪a i, d⟫ = 0 := hd i hi
    have h2 : ⟪a i, v⟫ ≤ 0 := hv i hi
    rw [inner_add_right, inner_smul_right, h1, mul_zero, add_zero]; exact h2

lemma thetaLoc_cone {ι : Type} (a : ι → E) (A : Set ι) :
    thetaLoc (cone a A) = theta (cone a A) := by
  unfold thetaLoc theta; rw [invSpace_cone, linSpace_cone]

/-- At every point of a convex polytope the two readings agree. -/
theorem edgeAngleLoc_eq_edgeAngle {P : Set E} (hP : IsPoly P) (x : E) :
    edgeAngleLoc P x = edgeAngle P x := by
  obtain ⟨-, ι, _, a, b, rfl⟩ := hP
  by_cases hx : x ∈ sol a b
  · unfold edgeAngleLoc edgeAngle
    rw [ltcone_eq_tcone (convex_sol a b), tcone_sol a b hx, thetaLoc_cone]
  · rw [edgeAngleLoc_of_notMem hx, edgeAngle_of_notMem hx]

/-- **For a convex polytope the invariant read near each point is `dehnSet`.** -/
theorem dehnLocal_eq_dehnSet {P : Set E} (hP : IsPoly P) : dehnLocal P = dehnSet P := by
  unfold dehnLocal dehnSet
  exact congrArg (tsum1 μH[1]) (funext (edgeAngleLoc_eq_edgeAngle hP))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The cone of a finite union near a point** is the union of the cones of the closed convex
pieces through
the point. -/
lemma ltcone_iUnion {κ : Type} [Finite κ] {p : κ → Set E} (hc : ∀ k, IsClosed (p k))
    (hv : ∀ k, Convex ℝ (p k)) {x : E} (hx : x ∈ ⋃ k, p k) :
    ltcone (⋃ k, p k) x = ⋃ k, tcone (p k) x := by
  ext v; constructor
  · rintro ⟨-, ε, hε, h⟩
    let S : Set E := ⋃ k ∈ {k | x ∉ p k}, p k
    have hS : IsClosed S := (Set.toFinite _).isClosed_biUnion fun k _ ↦ hc k
    have hxS : x ∉ S := fun h ↦ by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 h
      exact hk hxk
    have hcont : Continuous fun t : ℝ ↦ x + t • v := by fun_prop
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Sᶜ :=
      (hcont.tendsto 0).eventually_mem (by
        simp only [zero_smul, add_zero]
        exact hS.isOpen_compl.mem_nhds hxS)
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Sᶜ ∧ t < ε := h1.and (Iio_mem_nhds hε)
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, (x + t • v ∈ Sᶜ ∧ t < ε) ∧ t ∈ Ioi (0 : ℝ) :=
      Filter.Eventually.and (nhdsWithin_le_nhds h3) self_mem_nhdsWithin
    obtain ⟨t, ⟨htS, htε⟩, htpos⟩ := h4.exists
    have htpos' : (0 : ℝ) < t := htpos
    obtain ⟨k, hk⟩ := mem_iUnion.1 (h t htpos' htε.le)
    have hxk : x ∈ p k := by
      by_contra hno
      exact htS (mem_iUnion₂.2 ⟨k, hno, hk⟩)
    exact mem_iUnion.2 ⟨k, hxk, t, htpos', hk⟩
  · intro hv'
    obtain ⟨k, hxk, t, ht, hxt⟩ := mem_iUnion.1 hv'
    refine ⟨hx, t, ht, fun s hs hst ↦ mem_iUnion.2 ⟨k, ?_⟩⟩
    have h1 : x + (s / t) • (t • v) ∈ p k :=
      (hv k).add_smul_mem hxk hxt ⟨div_nonneg hs.le ht.le, (div_le_one ht).2 hst⟩
    rwa [smul_smul, div_mul_cancel₀ s ht.ne'] at h1

/-- **A cone round a line has angle 0, π or 2π once it is unchanged by a translation across
the line.** The proof
of study 2's `wedgeAngle_mem_ratPi_of_line`, with translation by `w0` in place of adding
`±w0`: the set need not
be convex. -/
lemma wedgeAngle_mem_ratPi_of_trans [Fact (finrank ℝ E = 3)] {T : Set E} {K : Submodule ℝ E}
    (hK : finrank ℝ K = 1) (hsmul : ∀ v ∈ T, ∀ s : ℝ, 0 < s → s • v ∈ T)
    {w0 : E} (hw0 : w0 ≠ 0) (hw0K : w0 ∈ Kᗮ) (htr : ∀ v ∈ T, ∀ t : ℝ, v + t • w0 ∈ T) :
    wedgeAngle T K ∈ ratPi := by
  classical
  rw [mem_ratPi_iff]
  simp only [wedgeAngle_formula]
  have hE : finrank ℝ E = 3 := Fact.out
  have hV : finrank ℝ Kᗮ = 1 + 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal K
    omega
  have : Fact (finrank ℝ Kᗮ = 1 + 1) := ⟨hV⟩
  set W0 : Kᗮ := ⟨w0, hw0K⟩ with hW0def
  have hW0 : W0 ≠ 0 := fun h ↦ hw0 (congrArg Subtype.val h)
  have hf1 : finrank ℝ (ℝ ∙ W0)ᗮ = 1 := Submodule.finrank_orthogonal_span_singleton hW0
  obtain ⟨n, hnmem, hn0⟩ : ∃ n ∈ (ℝ ∙ W0)ᗮ, n ≠ 0 := by
    apply (Submodule.ne_bot_iff _).1
    intro h
    rw [h] at hf1
    simp at hf1
  have hnW : ⟪W0, n⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hnmem
  have hf2 : finrank ℝ (ℝ ∙ n)ᗮ = 1 := Submodule.finrank_orthogonal_span_singleton hn0
  have hW0n : W0 ∈ (ℝ ∙ n)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [real_inner_comm]; exact hnW)
  have hline : ∀ v : Kᗮ, ⟪n, v⟫ = 0 → ∃ t : ℝ, t • W0 = v := by
    intro v hv
    have hv' : v ∈ (ℝ ∙ n)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv
    have hne : (⟨W0, hW0n⟩ : (ℝ ∙ n)ᗮ) ≠ 0 := fun h ↦ hW0 (congrArg Subtype.val h)
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hf2 ⟨v, hv'⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  have claimA : ∀ v0 : Kᗮ, (v0 : E) ∈ T → ∀ v : Kᗮ, 0 < ⟪n, v⟫ / ⟪n, v0⟫ → (v : E) ∈ T := by
    intro v0 hv0 v hpos
    have hne : ⟪n, v0⟫ ≠ 0 := by
      intro h; rw [h, div_zero] at hpos; exact lt_irrefl _ hpos
    obtain ⟨t, ht⟩ := hline (v - (⟪n, v⟫ / ⟪n, v0⟫) • v0) (by
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hne, sub_self])
    have h1 : v = (⟪n, v⟫ / ⟪n, v0⟫) • v0 + t • W0 := by rw [ht]; abel
    have hv : (v : E) = (⟪n, v⟫ / ⟪n, v0⟫) • (v0 : E) + t • w0 := by
      calc (v : E) = (((⟪n, v⟫ / ⟪n, v0⟫) • v0 + t • W0 : Kᗮ) : E) := congrArg Subtype.val h1
        _ = (⟪n, v⟫ / ⟪n, v0⟫) • (v0 : E) + t • w0 := rfl
    rw [hv]
    exact htr _ (hsmul _ hv0 _ hpos) t
  set S := wedgeSet T K with hS
  set B : Set Kᗮ := Metric.ball (0 : Kᗮ) 1 with hB
  let Hp : Set Kᗮ := {v | 0 < ⟪n, v⟫}
  let Hn : Set Kᗮ := {v | ⟪n, v⟫ < 0}
  have hHp : MeasurableSet Hp := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hHn : MeasurableSet Hn := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  let N : Submodule ℝ Kᗮ := (ℝ ∙ n)ᗮ
  have hN : volume (N : Set Kᗮ) = 0 := by
    apply Measure.addHaar_submodule
    intro h
    have h1 : n ∈ N := by rw [h]; trivial
    have h2 : ⟪n, n⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1
    exact hn0 (inner_self_eq_zero.1 h2)
  have hsplit : ∀ X : Set Kᗮ, volume X = volume (X ∩ Hp) + volume (X ∩ Hn) := by
    intro X
    have h1 := measure_inter_add_sdiff (μ := volume) X hHp
    have h2 := measure_inter_add_sdiff (μ := volume) (X \ Hp) hHn
    have h3 : volume ((X \ Hp) \ Hn) = 0 := by
      apply measure_mono_null _ hN
      intro v hv
      have a1 : ¬ 0 < ⟪n, v⟫ := hv.1.2
      have a2 : ¬ ⟪n, v⟫ < 0 := hv.2
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (le_antisymm (not_lt.1 a1) (not_lt.1 a2))
    have h4 : (X \ Hp) ∩ Hn = X ∩ Hn := by
      ext v; constructor
      · rintro ⟨⟨hx, -⟩, hn⟩; exact ⟨hx, hn⟩
      · rintro ⟨hx, hn⟩
        exact ⟨⟨hx, fun hp ↦ lt_asymm (show 0 < ⟪n, v⟫ from hp) hn⟩, hn⟩
    rw [← h1, ← h2, h3, add_zero, h4]
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hsym : volume (B ∩ Hn) = volume (B ∩ Hp) := by
    have hmp := (LinearIsometryEquiv.neg ℝ (E := Kᗮ)).measurePreserving
    have h1 := hmp.measure_preimage (hBm.inter hHp).nullMeasurableSet
    rw [← h1]
    congr 1
    ext v
    have hb : (-v ∈ B) ↔ v ∈ B := by
      rw [hB, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, norm_neg]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨hb.2 h2, ?_⟩
      change 0 < ⟪n, -v⟫
      rw [inner_neg_right]; have h3' : ⟪n, v⟫ < 0 := h3; linarith
    · rintro ⟨h2, h3⟩
      have h3' : 0 < ⟪n, -v⟫ := h3
      rw [inner_neg_right] at h3'
      exact ⟨hb.1 h2, show ⟪n, v⟫ < 0 by linarith⟩
  have hSB : S ⊆ B := wedgeSet_subset_ball T K
  have dp : S ∩ Hp = B ∩ Hp ∨ S ∩ Hp = ∅ := by
    by_cases h : ∃ v0 : Kᗮ, (v0 : E) ∈ T ∧ 0 < ⟪n, v0⟫
    · obtain ⟨v0, hv0, hpos⟩ := h
      left
      ext v; constructor
      · rintro ⟨hs, hp⟩; exact ⟨hSB hs, hp⟩
      · rintro ⟨hb, hp⟩
        refine ⟨⟨claimA v0 hv0 v (div_pos hp hpos), ?_⟩, hp⟩
        rw [hB, Metric.mem_ball, dist_zero_right] at hb; exact hb
    · right
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hs, hp⟩
      exact h ⟨v, hs.1, hp⟩
  have dn : S ∩ Hn = B ∩ Hn ∨ S ∩ Hn = ∅ := by
    by_cases h : ∃ v0 : Kᗮ, (v0 : E) ∈ T ∧ ⟪n, v0⟫ < 0
    · obtain ⟨v0, hv0, hneg⟩ := h
      left
      ext v; constructor
      · rintro ⟨hs, hp⟩; exact ⟨hSB hs, hp⟩
      · rintro ⟨hb, hp⟩
        refine ⟨⟨claimA v0 hv0 v (div_pos_of_neg_of_neg hp hneg), ?_⟩, hp⟩
        rw [hB, Metric.mem_ball, dist_zero_right] at hb; exact hb
    · right
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hs, hp⟩
      exact h ⟨v, hs.1, hp⟩
  have hBpos : 0 < volume B := Metric.measure_ball_pos volume _ one_pos
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBsplit := hsplit B
  rw [hsym] at hBsplit
  have hSsplit := hsplit S
  have hfin : volume (B ∩ Hp) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hBfin.lt_top).ne
  have hfinn : volume (B ∩ Hn) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hBfin.lt_top).ne
  have hm : (volume B).toReal = (volume (B ∩ Hp)).toReal + (volume (B ∩ Hp)).toReal := by
    rw [← ENNReal.toReal_add hfin hfin, ← hBsplit]
  have hmpos : 0 < (volume B).toReal := ENNReal.toReal_pos hBpos.ne' hBfin
  have hSr : (volume S).toReal = (volume (S ∩ Hp)).toReal + (volume (S ∩ Hn)).toReal := by
    rw [← ENNReal.toReal_add, ← hSsplit]
    · exact ((measure_mono (inter_subset_left.trans hSB)).trans_lt hBfin.lt_top).ne
    · exact ((measure_mono (inter_subset_left.trans hSB)).trans_lt hBfin.lt_top).ne
  have hx : (volume (S ∩ Hp)).toReal = (volume (B ∩ Hp)).toReal ∨ (volume (S ∩ Hp)).toReal = 0 := by
    rcases dp with e | e
    · left; rw [e]
    · right; rw [e]; simp
  have hy : (volume (S ∩ Hn)).toReal = (volume (B ∩ Hp)).toReal ∨ (volume (S ∩ Hn)).toReal = 0 := by
    rcases dn with e | e
    · left; rw [e, hsym]
    · right; rw [e]; simp
  rw [hSr, hm]
  rw [hm] at hmpos
  generalize (volume (B ∩ Hp)).toReal = h at *
  have hh : 0 < h := by linarith
  rcases hx with ex | ex <;> rcases hy with ey | ey <;> rw [ex, ey]
  · refine ⟨2, ?_⟩
    rw [div_self (by positivity)]; push_cast; ring
  · refine ⟨1, ?_⟩
    have : (h + 0) / (h + h) = 1 / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
    rw [this]; push_cast; ring
  · refine ⟨1, ?_⟩
    have : (0 + h) / (h + h) = 1 / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
    rw [this]; push_cast; ring
  · refine ⟨0, ?_⟩
    simp

/-- **The angle classes of cones that share a line add.** Finitely many closed convex cones `T
k` (each empty or
with its apex `0`), any two meeting with empty interior, all unchanged by translation along
`d ≠ 0`: the class of
their union, read by its translation directions, is the sum of their classes. -/
theorem thetaLoc_iUnion [Fact (finrank ℝ E = 3)] {κ : Type} [Fintype κ] (T : κ → Set E)
    (hcl : ∀ k, IsClosed (T k)) (h0 : ∀ k, T k = ∅ ∨ (0 : E) ∈ T k)
    (hadd : ∀ k, ∀ v ∈ T k, ∀ w ∈ T k, v + w ∈ T k)
    (hsmul : ∀ k, ∀ v ∈ T k, ∀ s : ℝ, 0 < s → s • v ∈ T k)
    (hdisj : Pairwise fun i j ↦ interior (T i ∩ T j) = ∅)
    {d : E} (hd : d ≠ 0) (hinv : ∀ k, d ∈ invSpace (T k)) :
    thetaLoc (⋃ k, T k) = ∑ k, theta (T k) := by
  classical
  have hK : finrank ℝ (ℝ ∙ d) = 1 := finrank_span_singleton hd
  have hdd : ⟪d, d⟫ ≠ 0 := fun h ↦ hd (inner_self_eq_zero.1 h)
  -- a direction of `M ⊋ ℝ d` perpendicular to `d`
  have proj : ∀ M : Submodule ℝ E, d ∈ M → finrank ℝ M ≠ 1 →
      ∃ w0 ∈ M, w0 ≠ 0 ∧ w0 ∈ (ℝ ∙ d)ᗮ := by
    intro M hdM hM
    have hKM : (ℝ ∙ d) ≤ M := (Submodule.span_singleton_le_iff_mem d M).2 hdM
    have hne : (ℝ ∙ d) ≠ M := fun h ↦ hM (by rw [← h]; exact hK)
    obtain ⟨w, hwM, hwK⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hKM hne)
    refine ⟨w - (⟪d, w⟫ / ⟪d, d⟫) • d, M.sub_mem hwM (M.smul_mem _ hdM), ?_, ?_⟩
    · intro h
      apply hwK
      have : w = (⟪d, w⟫ / ⟪d, d⟫) • d := sub_eq_zero.1 h
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d)
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        div_mul_cancel₀ _ hdd, sub_self]
  have hline : ∀ M : Submodule ℝ E, d ∈ M → finrank ℝ M = 1 → (ℝ ∙ d) = M := fun M hdM h1 ↦
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem d M).2 hdM) (by rw [hK, h1])
  -- each piece: its class is its sector area round `ℝ d`
  have hpiece : ∀ k, theta (T k) = Submodule.Quotient.mk (wedgeAngle (T k) (ℝ ∙ d)) := by
    intro k
    rcases h0 k with he | h0k
    · rw [he, theta_empty, wedgeAngle_empty, Submodule.Quotient.mk_zero]
    · have hlin : linSpace (T k) = invSpace (T k) := by
        apply linSpace_eq_of
        intro v; constructor
        · rintro ⟨h1, h2⟩
          rw [mem_invSpace]; intro u hu s
          rcases lt_trichotomy s 0 with hs | hs | hs
          · have e : s • v = (-s) • (-v) := by rw [smul_neg, neg_smul, neg_neg]
            rw [e]; exact hadd k u hu _ (hsmul k _ h2 _ (by linarith))
          · rw [hs, zero_smul, add_zero]; exact hu
          · exact hadd k u hu _ (hsmul k _ h1 _ hs)
        · intro hv
          rw [mem_invSpace] at hv
          have e1 := hv 0 h0k 1
          have e2 := hv 0 h0k (-1)
          rw [zero_add, one_smul] at e1
          rw [zero_add, neg_one_smul] at e2
          exact ⟨e1, e2⟩
      have hdM : d ∈ invSpace (T k) := hinv k
      unfold theta
      rw [hlin]
      by_cases h1 : finrank ℝ (invSpace (T k)) = 1
      · rw [ite_eq_left h1, hline _ hdM h1]
      · rw [ite_eq_right h1]
        obtain ⟨w0, hw0M, hw0, hw0K⟩ := proj _ hdM h1
        have hT1 : w0 ∈ T k := by
          have := (mem_invSpace.1 hw0M) 0 h0k 1; rwa [zero_add, one_smul] at this
        have hT2 : -w0 ∈ T k := by
          have := (mem_invSpace.1 hw0M) 0 h0k (-1); rwa [zero_add, neg_one_smul] at this
        symm; rw [Submodule.Quotient.mk_eq_zero]
        exact wedgeAngle_mem_ratPi_of_line hK (hadd k) (hsmul k) hw0 hw0K hT1 hT2
  -- the union: its class is its sector area round `ℝ d`
  have hdU : d ∈ invSpace (⋃ k, T k) := by
    rw [mem_invSpace]; intro v hv s
    obtain ⟨k, hk⟩ := mem_iUnion.1 hv
    exact mem_iUnion.2 ⟨k, (mem_invSpace.1 (hinv k)) v hk s⟩
  have hunion : thetaLoc (⋃ k, T k) = Submodule.Quotient.mk (wedgeAngle (⋃ k, T k) (ℝ ∙ d)) := by
    unfold thetaLoc
    by_cases h1 : finrank ℝ (invSpace (⋃ k, T k)) = 1
    · rw [ite_eq_left h1, hline _ hdU h1]
    · rw [ite_eq_right h1]
      obtain ⟨w0, hw0M, hw0, hw0K⟩ := proj _ hdU h1
      symm; rw [Submodule.Quotient.mk_eq_zero]
      refine wedgeAngle_mem_ratPi_of_trans hK ?_ hw0 hw0K (mem_invSpace.1 hw0M)
      intro v hv s hs
      obtain ⟨k, hk⟩ := mem_iUnion.1 hv
      exact mem_iUnion.2 ⟨k, hsmul k v hk s hs⟩
  -- the sector areas add
  have hconv : ∀ k, Convex ℝ (T k) := by
    intro k
    rw [convex_iff_forall_pos]
    intro v hv w hw α β hα hβ _
    exact hadd k _ (hsmul k v hv α hα) _ (hsmul k w hw β hβ)
  have hmeas : ∀ k, MeasurableSet (wedgeSet (T k) (ℝ ∙ d)) := by
    intro k
    have e : wedgeSet (T k) (ℝ ∙ d) =
        ((↑) : (ℝ ∙ d)ᗮ → E) ⁻¹' (T k) ∩ Metric.ball (0 : (ℝ ∙ d)ᗮ) 1 := by
      ext w; simp [wedgeSet, Metric.mem_ball, dist_zero_right]
    rw [e]
    exact ((hcl k).preimage continuous_subtype_val).measurableSet.inter
      Metric.isOpen_ball.measurableSet
  have hae : Pairwise fun i j ↦ volume (wedgeSet (T i) (ℝ ∙ d) ∩ wedgeSet (T j) (ℝ ∙ d)) = 0 := by
    intro i j hij
    rcases (T i ∩ T j).eq_empty_or_nonempty with he | hne
    · have e : wedgeSet (T i) (ℝ ∙ d) ∩ wedgeSet (T j) (ℝ ∙ d) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro w ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
        exact (Set.eq_empty_iff_forall_notMem.1 he) _ ⟨h1, h2⟩
      rw [e, measure_empty]
    · obtain ⟨y, hyi, hyj⟩ := hne
      have h0i : (0 : E) ∈ T i := by
        rcases h0 i with h | h
        · rw [h] at hyi; exact absurd hyi (Set.notMem_empty y)
        · exact h
      have h0j : (0 : E) ∈ T j := by
        rcases h0 j with h | h
        · rw [h] at hyj; exact absurd hyj (Set.notMem_empty y)
        · exact h
      obtain ⟨n, e, hn0, hplane⟩ := exists_plane_of_interior_empty ((hconv i).inter (hconv j))
        ⟨y, hyi, hyj⟩ (hdisj hij)
      have he0 : e = 0 := by
        have := hplane 0 ⟨h0i, h0j⟩; rw [inner_zero_right] at this; exact this.symm
      have hnd : ⟪n, d⟫ = 0 := by
        have hdi : (0 : E) + (1 : ℝ) • d ∈ T i := (mem_invSpace.1 (hinv i)) 0 h0i 1
        have hdj : (0 : E) + (1 : ℝ) • d ∈ T j := (mem_invSpace.1 (hinv j)) 0 h0j 1
        rw [zero_add, one_smul] at hdi hdj
        rw [hplane d ⟨hdi, hdj⟩, he0]
      have hnK : n ∈ (ℝ ∙ d)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]; exact hnd
      let N : Submodule ℝ (ℝ ∙ d)ᗮ := (ℝ ∙ (⟨n, hnK⟩ : (ℝ ∙ d)ᗮ))ᗮ
      have hN : N ≠ ⊤ := by
        intro h
        have h1 : (⟨n, hnK⟩ : (ℝ ∙ d)ᗮ) ∈ N := by rw [h]; trivial
        have h2 : ⟪(⟨n, hnK⟩ : (ℝ ∙ d)ᗮ), (⟨n, hnK⟩ : (ℝ ∙ d)ᗮ)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1
        have h3 : (⟨n, hnK⟩ : (ℝ ∙ d)ᗮ) = 0 := inner_self_eq_zero.1 h2
        exact hn0 (congrArg Subtype.val h3)
      refine measure_mono_null ?_ (Measure.addHaar_submodule volume N hN)
      rintro w ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
      have h3 : ⟪n, (w : E)⟫ = 0 := by rw [hplane _ ⟨h1, h2⟩, he0]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 h3
  have hsum : wedgeAngle (⋃ k, T k) (ℝ ∙ d) = ∑ k, wedgeAngle (T k) (ℝ ∙ d) := by
    simp only [wedgeAngle_formula]
    have hW : wedgeSet (⋃ k, T k) (ℝ ∙ d) = ⋃ k, wedgeSet (T k) (ℝ ∙ d) := by
      ext w; simp only [wedgeSet, mem_ofPred_eq, mem_iUnion]; constructor
      · rintro ⟨⟨k, hk⟩, hw⟩; exact ⟨k, hk, hw⟩
      · rintro ⟨k, hk, hw⟩; exact ⟨⟨k, hk⟩, hw⟩
    have hU : volume (⋃ k, wedgeSet (T k) (ℝ ∙ d)) = ∑ k, volume (wedgeSet (T k) (ℝ ∙ d)) := by
      rw [measure_iUnion₀ (fun i j hij ↦ hae hij) (fun k ↦ (hmeas k).nullMeasurableSet),
        tsum_fintype]
    rw [hW, hU, ENNReal.toReal_sum (fun k _ ↦ wedge_vol_ne_top (T k) (ℝ ∙ d)), Finset.sum_div,
      Finset.mul_sum]
  rw [hunion, hsum]
  have hmap := map_sum (ratPi.mkQ) (fun k ↦ wedgeAngle (T k) (ℝ ∙ d)) Finset.univ
  simp only [Submodule.mkQ_apply] at hmap
  rw [hmap]
  exact Finset.sum_congr rfl fun k _ ↦ (hpiece k).symm

end LocalReading

/-- Additivity of `tsum1` over a finite sum of functions constant on the classes of one finite
measurable
classifier, each nonzero only on a set of finite measure (induction from study 2's
`tsum1_add`). -/
theorem tsum1_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) {σ : Type*} [Finite σ] (c : X → σ)
    (hc : ∀ k, MeasurableSet (c ⁻¹' {k})) {κ : Type*} (s : Finset κ) (f : κ → X → Angle)
    (hf : ∀ k, ∀ x y, c x = c y → f k x = f k y) (hff : ∀ k, μ {x | f k x ≠ 0} ≠ ⊤)
    (h : X → Angle) (hZ : μ {x | h x ≠ ∑ k ∈ s, f k x} = 0) :
    tsum1 μ h = ∑ k ∈ s, tsum1 μ (f k) := by
  classical
  induction s using Finset.induction_on generalizing h with
  | empty =>
    have hz : μ {x | (0 : X → Angle) x ≠ 0} ≠ ⊤ := by simp
    have h0 : tsum1 μ (0 : X → Angle) = 0 := by
      have h1 := tsum1_add μ c hc 0 0 0 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hz hz (by simp)
      have h2 : tsum1 μ (0 : X → Angle) + tsum1 μ 0 = tsum1 μ 0 + 0 := by
        rw [add_zero]
        exact h1.symm
      exact add_left_cancel h2
    have h1 := tsum1_add μ c hc 0 0 h (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hz hz (by simpa using hZ)
    rw [h1, h0, add_zero, Finset.sum_empty]
  | @insert j s hj ih =>
    have hS := ih (fun x ↦ ∑ k ∈ s, f k x) (by simp)
    have hfS : ∀ x y, c x = c y → (fun x ↦ ∑ k ∈ s, f k x) x = (fun x ↦ ∑ k ∈ s, f k x) y :=
      fun x y hxy ↦ Finset.sum_congr rfl fun k _ ↦ hf k x y hxy
    have hsub : {x | (fun x ↦ ∑ k ∈ s, f k x) x ≠ 0} ⊆ ⋃ k ∈ s, {x | f k x ≠ 0} := by
      intro x hx
      by_contra hno
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and, not_not] at hno
      exact hx (Finset.sum_eq_zero hno)
    have hffS : μ {x | (fun x ↦ ∑ k ∈ s, f k x) x ≠ 0} ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun k _ ↦ hff k)
        ((measure_mono hsub).trans (measure_biUnion_finset_le s _))
    have e : ∀ x, ∑ k ∈ insert j s, f k x = (∑ k ∈ s, f k x) + f j x := fun x ↦ by
      rw [Finset.sum_insert hj, add_comm]
    simp only [e] at hZ
    have h1 := tsum1_add μ c hc (fun x ↦ ∑ k ∈ s, f k x) (f j) h hfS (hf j) hffS (hff j) hZ
    rw [h1, hS, Finset.sum_insert hj, add_comm]

section Unions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma isClosed_cone {ι : Type} (a : ι → E) (A : Set ι) : IsClosed (cone a A) := by
  have e : cone a A = ⋂ i ∈ A, {v : E | ⟪a i, v⟫ ≤ 0} := by ext v; simp [cone]
  rw [e]; exact isClosed_biInter fun i _ ↦ isClosed_le (by fun_prop) continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cone of a polytope at a point: closed, empty or with apex `0`, closed under addition
and positive
scaling. -/
lemma tcone_sol_props {ι : Type} [Finite ι] (a : ι → E) (b : ι → ℝ) (x : E) :
    IsClosed (tcone (sol a b) x) ∧ (tcone (sol a b) x = ∅ ∨ (0 : E) ∈ tcone (sol a b) x) ∧
    (∀ v ∈ tcone (sol a b) x, ∀ w ∈ tcone (sol a b) x, v + w ∈ tcone (sol a b) x) ∧
    (∀ v ∈ tcone (sol a b) x, ∀ s : ℝ, 0 < s → s • v ∈ tcone (sol a b) x) := by
  by_cases hx : x ∈ sol a b
  · rw [tcone_sol a b hx]
    exact ⟨isClosed_cone _ _, Or.inr (fun i _ ↦ by simp), cone_add a _, cone_smul a _⟩
  · rw [tcone_of_notMem hx]
    exact ⟨isClosed_empty, Or.inl rfl, fun v hv ↦ absurd hv (Set.notMem_empty v),
      fun v hv ↦ absurd hv (Set.notMem_empty v)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A direction inside the cone of a polytope at `x` leads into the interior of the polytope. -/
lemma eventually_interior_sol {ι : Type} [Finite ι] (a : ι → E) (b : ι → ℝ) {x v : E}
    (hx : x ∈ sol a b) (hv : v ∈ interior (cone a (act a b x))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior (sol a b) := by
  have hO : IsOpen {y : E | ∀ i, a i = 0 ∨ ⟪a i, y⟫ < b i} := by
    have e : {y : E | ∀ i, a i = 0 ∨ ⟪a i, y⟫ < b i} = ⋂ i, {y : E | a i = 0 ∨ ⟪a i, y⟫ < b i} := by
      ext y; simp
    rw [e]; apply isOpen_iInter_of_finite; intro i
    by_cases hi : a i = 0
    · simp [hi]
    · simp only [hi, false_or]; exact isOpen_lt (by fun_prop) continuous_const
  have hOs : {y : E | ∀ i, a i = 0 ∨ ⟪a i, y⟫ < b i} ⊆ sol a b := by
    intro y hy i
    rcases hy i with h | h
    · have h1 : ⟪a i, x⟫ ≤ b i := hx i
      change ⟪a i, y⟫ ≤ b i
      rw [h, inner_zero_left] at h1 ⊢; exact h1
    · exact h.le
  have hsub := interior_maximal hOs hO
  have hstrict : ∀ i ∈ act a b x, a i ≠ 0 → ⟪a i, v⟫ < 0 := by
    intro i hi hai
    have hc : Continuous fun s : ℝ ↦ v + s • a i := by fun_prop
    have hmem : ∀ᶠ s : ℝ in 𝓝 0, v + s • a i ∈ interior (cone a (act a b x)) :=
      (hc.tendsto 0).eventually_mem (by
        simp only [zero_smul, add_zero]
        exact isOpen_interior.mem_nhds hv)
    have h4 : ∀ᶠ s : ℝ in 𝓝[>] 0, v + s • a i ∈ interior (cone a (act a b x)) ∧ s ∈ Ioi (0 : ℝ) :=
      Filter.Eventually.and (nhdsWithin_le_nhds hmem) self_mem_nhdsWithin
    obtain ⟨s, hs, hspos⟩ := h4.exists
    have hspos' : (0 : ℝ) < s := hspos
    have h1 : ⟪a i, v + s • a i⟫ ≤ 0 := interior_subset hs i hi
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h2 : 0 < ‖a i‖ ^ 2 := pow_pos (norm_pos_iff.2 hai) 2
    have h3 : 0 < s * ‖a i‖ ^ 2 := mul_pos hspos' h2
    linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, a i = 0 ∨ ⟪a i, x + t • v⟫ < b i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hai : a i = 0
    · exact Filter.Eventually.of_forall fun t ↦ Or.inl hai
    · by_cases hi : ⟪a i, x⟫ = b i
      · have hneg := hstrict i hi hai
        filter_upwards [self_mem_nhdsWithin] with t ht
        right
        have ht' : (0 : ℝ) < t := ht
        rw [inner_add_right, inner_smul_right, hi]
        have := mul_neg_of_pos_of_neg ht' hneg
        linarith
      · have hlt : ⟪a i, x⟫ < b i := lt_of_le_of_ne (hx i) hi
        have hcont : Continuous fun t : ℝ ↦ ⟪a i, x + t • v⟫ := by fun_prop
        have hm : {t : ℝ | ⟪a i, x + t • v⟫ < b i} ∈ 𝓝 (0 : ℝ) :=
          (isOpen_lt hcont continuous_const).mem_nhds (by
            change ⟪a i, x + (0 : ℝ) • v⟫ < b i
            rw [zero_smul, add_zero]; exact hlt)
        filter_upwards [nhdsWithin_le_nhds hm] with t ht
        exact Or.inr ht
  exact hev.mono fun t ht ↦ hsub ht

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Two polytopes with disjoint interiors have, at every point, cones that meet with empty
interior. -/
lemma interior_tcone_inter {ι ι' : Type} [Finite ι] [Finite ι'] (a : ι → E) (b : ι → ℝ)
    (a' : ι' → E) (b' : ι' → ℝ)
    (hdisj : Disjoint (interior (sol a b)) (interior (sol a' b'))) (x : E) :
    interior (tcone (sol a b) x ∩ tcone (sol a' b') x) = ∅ := by
  by_cases hx : x ∈ sol a b
  · by_cases hx' : x ∈ sol a' b'
    · rw [tcone_sol a b hx, tcone_sol a' b' hx', interior_inter, Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hv, hv'⟩
      obtain ⟨t, ht, ht'⟩ := ((eventually_interior_sol a b hx hv).and
        (eventually_interior_sol a' b' hx' hv')).exists
      exact Set.disjoint_left.1 hdisj ht ht'
    · rw [tcone_of_notMem hx', inter_empty, interior_empty]
  · rw [tcone_of_notMem hx, empty_inter, interior_empty]

/-- **The invariant of a polyhedron read from the set** (half-space form of the pieces). -/
theorem dehnLocal_iUnion_sol [Fact (finrank ℝ E = 3)] {κ : Type} [Fintype κ] {ι : κ → Type}
    [∀ k, Finite (ι k)] (a : ∀ k, ι k → E) (b : ∀ k, ι k → ℝ)
    (hb : ∀ k, Bornology.IsBounded (sol (a k) (b k)))
    (hdisj : Pairwise fun i j ↦
      Disjoint (interior (sol (a i) (b i))) (interior (sol (a j) (b j)))) :
    dehnLocal (⋃ k, sol (a k) (b k)) = ∑ k, dehnSet (sol (a k) (b k)) := by
  classical
  let _ (k : κ) : Fintype (ι k) := Fintype.ofFinite _
  -- the classifier: the sign pattern of the point against every constraint of every piece
  let cl : E → ((k : κ) → ι k → SignType) := fun x k i ↦ SignType.sign (⟪a k i, x⟫ - b k i)
  have hclm : ∀ σ, MeasurableSet (cl ⁻¹' {σ}) := by
    intro σ
    have e : cl ⁻¹' {σ} = ⋂ k, ⋂ i, {x : E | SignType.sign (⟪a k i, x⟫ - b k i) = σ k i} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, cl, funext_iff]
    rw [e]; exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun i ↦ meas_sign _ _ _
  have hfacts : ∀ x y, cl x = cl y → ∀ k,
      (x ∈ sol (a k) (b k) ↔ y ∈ sol (a k) (b k)) ∧ act (a k) (b k) x = act (a k) (b k) y := by
    intro x y hxy k
    have h : cls (a k) (b k) 0 0 x = cls (a k) (b k) 0 0 y := by
      refine Prod.ext ?_ ?_
      · funext i; exact congrFun (congrFun hxy k) i
      · simp [cls]
    obtain ⟨h1, h2, -⟩ := cls_facts (a k) (b k) 0 0 h
    exact ⟨h1, h2⟩
  have htc : ∀ x y, cl x = cl y → ∀ k, tcone (sol (a k) (b k)) x = tcone (sol (a k) (b k)) y := by
    intro x y hxy k
    obtain ⟨h1, h2⟩ := hfacts x y hxy k
    by_cases hx : x ∈ sol (a k) (b k)
    · rw [tcone_sol _ _ hx, tcone_sol _ _ (h1.1 hx), h2]
    · rw [tcone_of_notMem hx, tcone_of_notMem (fun h ↦ hx (h1.2 h))]
  have hUmem : ∀ x y, cl x = cl y → (x ∈ ⋃ k, sol (a k) (b k) ↔ y ∈ ⋃ k, sol (a k) (b k)) := by
    intro x y hxy
    simp only [mem_iUnion]
    exact exists_congr fun k ↦ (hfacts x y hxy k).1
  have hcl : ∀ k, IsClosed (sol (a k) (b k)) := fun k ↦ isClosed_sol _ _
  have hcv : ∀ k, Convex ℝ (sol (a k) (b k)) := fun k ↦ convex_sol _ _
  have hLconst : ∀ x y, cl x = cl y →
      edgeAngleLoc (⋃ k, sol (a k) (b k)) x = edgeAngleLoc (⋃ k, sol (a k) (b k)) y := by
    intro x y hxy
    by_cases hx : x ∈ ⋃ k, sol (a k) (b k)
    · have hy := (hUmem x y hxy).1 hx
      unfold edgeAngleLoc
      rw [ltcone_iUnion hcl hcv hx, ltcone_iUnion hcl hcv hy]
      simp_rw [htc x y hxy]
    · rw [edgeAngleLoc_of_notMem hx, edgeAngleLoc_of_notMem (fun h ↦ hx ((hUmem x y hxy).2 h))]
  have hfconst : ∀ k, ∀ x y, cl x = cl y →
      edgeAngle (sol (a k) (b k)) x = edgeAngle (sol (a k) (b k)) y := by
    intro k x y hxy
    obtain ⟨h1, h2⟩ := hfacts x y hxy k
    exact edgeAngle_sol_congr _ _ h1 h2
  have hffin : ∀ k, μH[1] {x | edgeAngle (sol (a k) (b k)) x ≠ 0} ≠ ⊤ :=
    fun k ↦ support_finite _ _ (hb k)
  -- the points where the pieces have no common line: finitely many
  let Z : Set E := {x | x ∈ (⋃ k, sol (a k) (b k)) ∧
    ∀ d : E, (∀ k, d ∈ invSpace (tcone (sol (a k) (b k)) x)) → d = 0}
  have hZ : μH[1] Z = 0 := by
    have hsub : Z ⊆ ⋃ σ, (Z ∩ cl ⁻¹' {σ}) := fun x hx ↦ mem_iUnion.2 ⟨cl x, hx, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null_iff.2 fun σ ↦ ?_)
    have hss : (Z ∩ cl ⁻¹' {σ}).Subsingleton := by
      rintro x ⟨⟨-, hxZ⟩, hxσ⟩ y ⟨-, hyσ⟩
      have hxy : cl x = cl y := by
        rw [mem_preimage, mem_singleton_iff] at hxσ hyσ; rw [hxσ, hyσ]
      have hd : ∀ k, (y - x) ∈ invSpace (tcone (sol (a k) (b k)) x) := by
        intro k
        by_cases hxk : x ∈ sol (a k) (b k)
        · rw [tcone_sol _ _ hxk, invSpace_cone, mem_linCone]
          intro i hi
          have hi' : i ∈ act (a k) (b k) y := by rw [← (hfacts x y hxy k).2]; exact hi
          have e1 : ⟪a k i, x⟫ = b k i := hi
          have e2 : ⟪a k i, y⟫ = b k i := hi'
          rw [inner_sub_right, e1, e2, sub_self]
        · rw [tcone_of_notMem hxk]
          exact mem_invSpace.2 fun v hv _ ↦ absurd hv (Set.notMem_empty v)
      exact (sub_eq_zero.1 (hxZ (y - x) hd)).symm
    rcases hss.eq_empty_or_singleton with he | ⟨x, he⟩
    · rw [he, measure_empty]
    · rw [he]
      have := nullSingletonClass_hausdorff E (d := 1) one_pos
      exact measure_singleton x
  -- off `Z`, the class of the union is the sum of the classes of the pieces
  have hpt : ∀ x, x ∉ Z →
      edgeAngleLoc (⋃ k, sol (a k) (b k)) x = ∑ k, edgeAngle (sol (a k) (b k)) x := by
    intro x hxZ
    by_cases hxU : x ∈ ⋃ k, sol (a k) (b k)
    · have hex : ∃ d : E, (∀ k, d ∈ invSpace (tcone (sol (a k) (b k)) x)) ∧ d ≠ 0 := by
        by_contra hno
        exact hxZ ⟨hxU, fun d hd ↦ by_contra fun hd0 ↦ hno ⟨d, hd, hd0⟩⟩
      obtain ⟨d, hd, hd0⟩ := hex
      unfold edgeAngleLoc
      rw [ltcone_iUnion hcl hcv hxU]
      exact thetaLoc_iUnion (fun k ↦ tcone (sol (a k) (b k)) x)
        (fun k ↦ (tcone_sol_props (a k) (b k) x).1) (fun k ↦ (tcone_sol_props (a k) (b k) x).2.1)
        (fun k ↦ (tcone_sol_props (a k) (b k) x).2.2.1)
        (fun k ↦ (tcone_sol_props (a k) (b k) x).2.2.2)
        (fun i j hij ↦ interior_tcone_inter (a i) (b i) (a j) (b j) (hdisj hij) x) hd0 hd
    · rw [edgeAngleLoc_of_notMem hxU]
      symm; apply Finset.sum_eq_zero; intro k _
      exact edgeAngle_of_notMem fun h ↦ hxU (mem_iUnion.2 ⟨k, h⟩)
  change tsum1 μH[1] (edgeAngleLoc (⋃ k, sol (a k) (b k))) =
    ∑ k, tsum1 μH[1] (edgeAngle (sol (a k) (b k)))
  refine tsum1_sum μH[1] cl hclm Finset.univ (fun k ↦ edgeAngle (sol (a k) (b k)))
    hfconst hffin _ ?_
  refine measure_mono_null (fun x hx ↦ ?_) hZ
  by_contra hxZ
  exact hx (hpt x hxZ)

variable [Fact (finrank ℝ E = 3)]

/-- **The Dehn invariant of a polyhedron, read from the set.** If the set `⋃ k, p k` is the
union of finitely
many convex polytopes `p k` with pairwise disjoint interiors (it need not be convex), then
its invariant read near
each point, `dehnLocal`, is the sum of the invariants of the pieces. In particular the sum
over the pieces does
not depend on the dissection: it is a function of the set. -/
theorem dehnLocal_iUnion {κ : Type} [Fintype κ] {p : κ → Set E} (hp : ∀ k, IsPoly (p k))
    (hdisj : Pairwise fun i j ↦ Disjoint (interior (p i)) (interior (p j))) :
    dehnLocal (⋃ k, p k) = ∑ k, dehnSet (p k) := by
  have hp2 : ∀ k, ∃ (ι : Type) (_ : Fintype ι) (a : ι → E) (b : ι → ℝ), p k = sol a b :=
    fun k ↦ (hp k).2
  choose ι hι a b hab using hp2
  have hb : ∀ k, Bornology.IsBounded (sol (a k) (b k)) := fun k ↦ by rw [← hab k]; exact (hp k).1
  have hp' : p = fun k ↦ sol (a k) (b k) := funext hab
  subst hp'
  exact dehnLocal_iUnion_sol a b hb hdisj

/-- **The edge sum for solids that are not convex.** For a finite union of convex polytopes
with interior points
and pairwise disjoint interiors, the invariant read from the set is the sum over the pieces
of the classical edge
sums Σ (length of the edge) ⊗ (interior dihedral angle mod ℚπ), the edges and angles read
from each piece as a set
(`dehnSet_eq_edge_sum`). The edges inside the solid or on its faces cancel: there the solid
near the point is all
of space or a half-space, and `dehnLocal` reads class 0. -/
theorem dehnLocal_iUnion_eq_edge_sum {κ : Type} [Fintype κ] {p : κ → Set E} (hp : ∀ k, IsPoly (p k))
    (hint : ∀ k, (interior (p k)).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (interior (p i)) (interior (p j))) :
    dehnLocal (⋃ k, p k) = ∑ k, ∑ᶠ F ∈ edges (p k),
      (μH[1] F).toReal ⊗ₜ[ℚ] (Submodule.Quotient.mk (dihedral (p k) F) : Angle) := by
  rw [dehnLocal_iUnion hp hdisj]
  exact Finset.sum_congr rfl fun k _ ↦ dehnSet_eq_edge_sum (hp k) (hint k)

/-- **Scissors congruence keeps the invariant of a polyhedron read from the set**: cut a
polyhedron into convex
polytopes with disjoint interiors, move each by an isometry (reflections allowed) so that
the moved pieces again
have disjoint interiors; the two polyhedra have the same `dehnLocal`. -/
theorem dehnLocal_eq_of_scissors {κ : Type} [Finite κ] {p : κ → Set E} {g : κ → E ≃ᵃⁱ[ℝ] E}
    (hp : ∀ k, IsPoly (p k)) (hdp : Pairwise fun i j ↦ Disjoint (interior (p i)) (interior (p j)))
    (hdg : Pairwise fun i j ↦ Disjoint (interior (g i '' p i)) (interior (g j '' p j))) :
    dehnLocal (⋃ k, p k) = dehnLocal (⋃ k, g k '' p k) := by
  let _ := Fintype.ofFinite κ
  rw [dehnLocal_iUnion hp hdp, dehnLocal_iUnion (fun k ↦ (hp k).image (g k)) hdg]
  exact Finset.sum_congr rfl fun k _ ↦ (dehnSet_image (g k) (p k)).symm

end Unions

/-! ### Controls: changed statements that fail -/

lemma tetra_interior_nonempty : (interior tetraSet).Nonempty := by
  refine ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
  have hO : IsOpen {y : R3 | ∀ i, ⟪tetN i, y⟫ < 1} := by
    have e : {y : R3 | ∀ i, ⟪tetN i, y⟫ < 1} = ⋂ i, {y : R3 | ⟪tetN i, y⟫ < 1} := by ext; simp
    rw [e]; exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : R3) ∈ {y : R3 | ∀ i, ⟪tetN i, y⟫ < 1} := by intro i; simp
  refine Filter.mem_of_superset (hO.mem_nhds h0) ?_
  intro y hy i
  exact (hy i).le

/-- **Control: the wrong angle.** With the exterior angle `π − dihedral` in place of the
interior dihedral angle,
the edge sum of `dehnLocal_iUnion_eq_edge_sum` is false, already for one piece, the regular
tetrahedron. -/
theorem dehnLocal_ne_exterior_edge_sum :
    dehnLocal (⋃ _k : Unit, tetraSet) ≠ ∑ _k : Unit, ∑ᶠ F ∈ edges tetraSet,
      (μH[1] F).toReal ⊗ₜ[ℚ] (Submodule.Quotient.mk (π - dihedral tetraSet F) : Angle) := by
  intro h
  have hL : dehnLocal (⋃ _k : Unit, tetraSet) = dehnSet tetraSet := by
    rw [iUnion_const, dehnLocal_eq_dehnSet isPoly_tetra]
  have hpi : (Submodule.Quotient.mk π : Angle) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span rfl
  have e : ∀ F : Set R3,
      (μH[1] F).toReal ⊗ₜ[ℚ] (Submodule.Quotient.mk (π - dihedral tetraSet F) : Angle) =
        -((μH[1] F).toReal ⊗ₜ[ℚ] (Submodule.Quotient.mk (dihedral tetraSet F) : Angle)) := by
    intro F; rw [Submodule.Quotient.mk_sub, hpi, zero_sub, TensorProduct.tmul_neg]
  have hR : (∑ _k : Unit, ∑ᶠ F ∈ edges tetraSet,
      (μH[1] F).toReal ⊗ₜ[ℚ] (Submodule.Quotient.mk (π - dihedral tetraSet F) : Angle)) =
      -dehnSet tetraSet := by
    simp only [Finset.univ_unique, Finset.sum_singleton, e, finsum_neg_distrib]
    rw [dehnSet_eq_edge_sum isPoly_tetra tetra_interior_nonempty]
  rw [hL, hR] at h
  apply dehnSet_tetra_ne_zero
  have h3 := congrArg (· + dehnSet tetraSet) h
  simp only [neg_add_cancel] at h3
  rw [← two_smul ℚ] at h3
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- **Control: pieces that overlap.** Without disjoint interiors the sum over the pieces is
not the invariant of
the union: the regular tetrahedron taken twice. -/
theorem dehnLocal_iUnion_ne_of_overlap :
    dehnLocal (⋃ _k : Bool, tetraSet) ≠ ∑ _k : Bool, dehnSet tetraSet := by
  rw [iUnion_const, dehnLocal_eq_dehnSet isPoly_tetra]
  intro h
  apply dehnSet_tetra_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul] at h
  have h2 := congrArg (· - dehnSet tetraSet) h
  simp only [sub_self, add_sub_cancel_right] at h2
  exact h2.symm

/-! ### A solid that is not convex -/

/-- The regular tetrahedron moved by `(4, 0, 0)`. -/
noncomputable def tetraFar : Set R3 :=
  (AffineIsometryEquiv.constVAdd ℝ R3 (!₂[4, 0, 0] : R3)) '' tetraSet

lemma tetra_coord0 {x : R3} (hx : x ∈ tetraSet) : -1 ≤ x 0 ∧ x 0 ≤ 1 := by
  have h0 : ⟪(!₂[1, 1, 1] : R3), x⟫ ≤ 1 := hx 0
  have h1 : ⟪(!₂[-1, -1, 1] : R3), x⟫ ≤ 1 := hx 1
  have h2 : ⟪(!₂[-1, 1, -1] : R3), x⟫ ≤ 1 := hx 2
  have h3 : ⟪(!₂[1, -1, -1] : R3), x⟫ ≤ 1 := hx 3
  rw [inner3] at h0 h1 h2 h3
  constructor <;> linarith

lemma mem_tetraFar {y : R3} (hy : y ∈ tetraFar) : 3 ≤ y 0 := by
  obtain ⟨z, hz, rfl⟩ := hy
  have h := (tetra_coord0 hz).1
  have e : (AffineIsometryEquiv.constVAdd ℝ R3 (!₂[4, 0, 0] : R3) z) 0 = 4 + z 0 := by
    change ((!₂[4, 0, 0] : R3) + z) 0 = 4 + z 0
    simp
  rw [e]; linarith

lemma corner_mem_tetra : (!₂[-1, -1, -1] : R3) ∈ tetraSet := by
  intro i
  fin_cases i <;> norm_num [tetN, inner3]

/-- Two regular tetrahedra apart: a solid that is not convex. -/
theorem tetraPair_not_convex : ¬ Convex ℝ (tetraSet ∪ tetraFar) := by
  intro hc
  have hp : (!₂[-1, -1, -1] : R3) ∈ tetraSet ∪ tetraFar := Or.inl corner_mem_tetra
  have hq : (!₂[3, -1, -1] : R3) ∈ tetraSet ∪ tetraFar := by
    right
    refine ⟨!₂[-1, -1, -1], corner_mem_tetra, ?_⟩
    change (!₂[4, 0, 0] : R3) + !₂[-1, -1, -1] = !₂[3, -1, -1]
    ext i; fin_cases i <;> norm_num
  have hm := hc hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (!₂[-1, -1, -1] : R3) +
      (1 / 2 : ℝ) • (!₂[3, -1, -1] : R3) = !₂[1, -1, -1] := by
    ext i; fin_cases i <;> norm_num
  rw [e] at hm
  rcases hm with h | h
  · have h3 : ⟪(!₂[1, -1, -1] : R3), (!₂[1, -1, -1] : R3)⟫ ≤ 1 := h 3
    rw [inner3] at h3; norm_num at h3
  · have := mem_tetraFar h; norm_num at this

/-- **The theorem applied to a solid that is not convex**: two regular tetrahedra apart have
invariant twice the
tetrahedron's, read from the set; it is not zero. -/
theorem dehnLocal_tetraPair :
    dehnLocal (tetraSet ∪ tetraFar) = (2 : ℚ) • dehnSet tetraSet ∧
      dehnLocal (tetraSet ∪ tetraFar) ≠ 0 := by
  let p : Bool → Set R3 := fun k ↦ if k then tetraFar else tetraSet
  have hp : ∀ k, IsPoly (p k) := by
    intro k; cases k
    · exact isPoly_tetra
    · exact isPoly_tetra.image _
  have hdisj : Pairwise fun i j ↦ Disjoint (interior (p i)) (interior (p j)) := by
    have hd : Disjoint tetraSet tetraFar := by
      rw [Set.disjoint_left]; intro y hy hy'
      have := (tetra_coord0 hy).2; have := mem_tetraFar hy'; linarith
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hd.mono interior_subset interior_subset
    · exact hd.symm.mono interior_subset interior_subset
    · exact absurd rfl hij
  have hU : (⋃ k, p k) = tetraSet ∪ tetraFar := by
    ext y; simp only [mem_iUnion, mem_union, p]; constructor
    · rintro ⟨k, hk⟩; cases k
      · exact Or.inl hk
      · exact Or.inr hk
    · rintro (h | h)
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
  have h1 : dehnLocal (tetraSet ∪ tetraFar) = (2 : ℚ) • dehnSet tetraSet := by
    rw [← hU, dehnLocal_iUnion hp hdisj, Fintype.sum_bool]
    simp only [p, ite_true, Bool.false_eq_true, ite_false]
    rw [tetraFar, dehnSet_image, two_smul]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact smul_ne_zero two_ne_zero dehnSet_tetra_ne_zero

end DehnCanon.Library
