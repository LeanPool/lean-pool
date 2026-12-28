/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/DihedralVariation.lean`.
Modified for Lean Pool: module paths and the namespace `FlexibleDihedralAngles`. -/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, Evgenii Volokitin, "A
   flexible polyhedron without self-intersections in Euclidean 3-space, all of whose dihedral
   angles change during a flex", arXiv:2406.14147 (v2), https://arxiv.org/abs/2406.14147v2, DOI:
   https://doi.org/10.1134/S003744662406003X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import LeanPool.FlexibleDihedralAngles.Flex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Dihedral-Angle Variation Along the Special Flex $\mathscr{P}(t)$

Non-constancy of all $72$ dihedral angles of the embedded flexible polyhedron $\mathscr{P}$ along
the $K$-invariant one-parameter flex $\mathscr{P}(t)$ on $[0, \beta)$ for every
$0 < \beta \le \mathrm{flexRadius}$, combining Bricard sub-octahedron dihedral propagation for the
$56$ Bricard-orbit edges with first-order initial-velocity linear systems, $L$-symmetry, and
certified integer interval arithmetic for the remaining two $8$-edge orbits, proved under standard
Lean axioms.

## Main definitions and results

* `edgeDihedralAngle_polyPFlex_image_rotKIdx`, `edgeDihedralAngle_polyPFlex_image_rotKIdx_iter`:
  invariance of edge dihedral angles along $\mathscr{P}(t)$ under the $90^{\circ}$ rotation
  permutation `rotKIdx` and its iterates.
* `bricardUpperMap`, `bricardLowerMap`, `lemma5_edge_A2_T1`,
  `bricardEdges_dihedralAngle_not_const`: embeddings of the upper and lower Bricard octahedra
  $\mathscr{B}$ and $\overline{\mathscr{B}}$ into $\mathscr{P}$, non-constancy of the dihedral angle
  at $A_2 T_1$, and non-constancy across all $56$ edges of `bricardEdges`.
* `velSystem_A2_zero`, `velSystem_A2b_zero`, `inner_vel_A2_A2b_ne_zero`,
  `inner_vel_B1b_B1_eq_neg`, `lemma6_edges_C2_T2_and_C2_T3`, `lemma6Edges_dihedralAngle_not_const`:
  initial-velocity linear systems and non-vanishing pairing for $A_2$ and $\overline{A}_2$,
  $L$-symmetry transfer to $\overline{B}_1$ and $B_1$, and non-constancy of the dihedral angles at
  $C_2 T_2$, $C_2 T_3$, and all $8$ edges of `lemma6Edges`.
* `inner_vel_B1_A2Copy3_ne_zero`, `lemma7_edges_T1_T3_and_T2_T4`,
  `lemma7Edges_dihedralAngle_not_const`: non-vanishing initial-velocity pairing for $B_1$ and
  $A'''_2$, and non-constancy of the dihedral angles at $T_1 T_3$, $T_2 T_4$, and all $8$ edges of
  `lemma7Edges`.
* `polyP_all_dihedralAngles_change`: every one of the $72$ edges of $\mathscr{P}$ has a nonconstant
  dihedral angle on $[0, \beta)$ for all $0 < \beta \le \mathrm{flexRadius}$.

## Source correspondence

- `alex_volok_eng.tex` (`arXiv:2406.14147v2`): Section 7, Lemmas 5, 6, and 7,
  Equations (6)--(10) (`\label{eq6}`--`\label{eq10}`), and Table 3.

## Formalization Notes

None.
-/

public section

open Set Filter
open scoped InnerProductSpace Topology

namespace FlexibleDihedralAngles

/-! ### 1. Edge-Dihedral Characterization on $\mathscr{P}$ and Rotational Symmetry -/

section SymmetryTransfer

private lemma mem_polyPComplex_card_three_iff {σ : Finset (Fin 26)} :
    (σ ∈ polyPComplex ∧ σ.card = 3) ↔ σ ∈ polyPTriangles := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    polyPComplex_toPreAbstractSimplicialComplex]
  exact mem_precomplexOfTriangles_card_three_iff (fun _ ht ↦ card_eq_three_of_mem_polyPTriangles ht)

private lemma mem_polyPComplex_of_mem_polyPTriangles {t : Finset (Fin 26)}
    (ht : t ∈ polyPTriangles) : t ∈ polyPComplex :=
  (mem_polyPComplex_card_three_iff.mpr ht).1

private lemma edges_mem_polyPComplex_of_mem_polyPTriangles {a b c : Fin 26}
    (ht : ({a, b, c} : Finset (Fin 26)) ∈ polyPTriangles) :
    ({a, b} : Finset (Fin 26)) ∈ polyPComplex ∧ ({a, c} : Finset (Fin 26)) ∈ polyPComplex ∧
      ({b, c} : Finset (Fin 26)) ∈ polyPComplex := by
  have hmem := mem_polyPComplex_of_mem_polyPTriangles ht
  have sub (x y : Fin 26) (hs : ({x, y} : Finset (Fin 26)) ⊆ {a, b, c}) :
      ({x, y} : Finset (Fin 26)) ∈ polyPComplex :=
    (polyPComplex.isRelLowerSet_faces hmem).2 hs ⟨x, Finset.mem_insert_self x {y}⟩
  exact ⟨sub a b (fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto),
    sub a c (fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto),
    sub b c (fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩

private lemma edgeDihedralAngle_polyPComplex_of_two_faces
    (q : Fin 26 → EuclideanSpace ℝ (Fin 3)) {a b c d : Fin 26}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∉ ({a, b} : Finset (Fin 26))) (hd : d ∉ ({a, b} : Finset (Fin 26)))
    (htc : ({a, b, c} : Finset (Fin 26)) ∈ polyPTriangles)
    (htd : ({a, b, d} : Finset (Fin 26)) ∈ polyPTriangles) :
    edgeDihedralAngle polyPComplex q {a, b} = dihedralAngle (q a) (q b) (q c) (q d) := by
  have hab_sub_c : ({a, b} : Finset (Fin 26)) ⊆ {a, b, c} := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hab_sub_d : ({a, b} : Finset (Fin 26)) ⊆ {a, b, d} := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hab_edge : ({a, b} : Finset (Fin 26)) ∈ polyPEdges := by
    rw [polyPEdges_def, mem_edgesOfTriangles_iff]
    exact ⟨Finset.card_pair hab, {a, b, c}, htc, hab_sub_c⟩
  have hspec := polyPOppVertices_spec hab_edge
  have htc_ne_htd : ({a, b, c} : Finset (Fin 26)) ≠ {a, b, d} := fun heq ↦ by
    have hcm : c ∈ ({a, b, d} : Finset (Fin 26)) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp))
    rcases Finset.mem_insert.mp hcm with rfl | hcm'
    · exact hc (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.mp hcm' with rfl | hcm''
      · exact hc (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact hcd (Finset.mem_singleton.mp hcm'')
  have hc_or := hspec.2.2.2.2.2 {a, b, c} htc hab_sub_c
  have hd_or := hspec.2.2.2.2.2 {a, b, d} htd hab_sub_d
  refine edgeDihedralAngle_eq polyPComplex q hab hcd hc hd
    (mem_polyPComplex_of_mem_polyPTriangles htc)
    (mem_polyPComplex_of_mem_polyPTriangles htd) fun t ht hcard hsub ↦ ?_
  have ht_or := hspec.2.2.2.2.2 t (mem_polyPComplex_card_three_iff.mp ⟨ht, hcard⟩) hsub
  rcases hc_or with hc1 | hc2 <;> rcases hd_or with hd1 | hd2
  · exact absurd (hc1.trans hd1.symm) htc_ne_htd
  · exact ht_or.imp (fun h ↦ h.trans hc1.symm) (fun h ↦ h.trans hd2.symm)
  · exact ht_or.symm.imp (fun h ↦ h.trans hc2.symm) (fun h ↦ h.trans hd1.symm)
  · exact absurd (hc2.trans hd2.symm) htc_ne_htd

private lemma card_four_ne {V : Type*} [DecidableEq V] {a b c d : V}
    (hcard : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ c ≠ d ∧ c ∉ ({a, b} : Finset V) ∧ d ∉ ({a, b} : Finset V) := by
  have hnot (x : V) (s : Finset V) (hs : s.card ≤ 3) (h4 : (insert x s).card = 4) : x ∉ s :=
    fun hm ↦ by rw [Finset.insert_eq_of_mem hm] at h4; omega
  have h1 := hnot a {b, c, d} Finset.card_le_three hcard
  have h2 := hnot b {a, c, d} Finset.card_le_three (by rwa [Finset.insert_comm b a {c, d}])
  have h3 := hnot c {a, b, d} Finset.card_le_three (by
    rw [show insert c ({a, b, d} : Finset V) = {a, b, c, d} from by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact hcard)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2 h3 ⊢
  tauto

/-- Along the $K$-invariant flex $\mathscr{P}(t)$, rotating any edge $e$ of $\mathscr{P}$ by
`rotKIdx` preserves its dihedral angle. -/
theorem edgeDihedralAngle_polyPFlex_image_rotKIdx (t : ℝ) {e : Finset (Fin 26)}
    (he : e ∈ polyPEdges) :
    edgeDihedralAngle polyPComplex (polyPFlex t) (e.image rotKIdx) =
      edgeDihedralAngle polyPComplex (polyPFlex t) e := by
  obtain ⟨a, b, c, d, habcd, rfl⟩ := exists_mem_polyPEdgeData_of_mem_polyPEdges he
  obtain ⟨-, -, hcard, -, htc, htd, -⟩ := polyPEdgeData_spec habcd
  obtain ⟨hab, hcd, hc, hd⟩ := card_four_ne hcard
  have himg_ab : ({a, b} : Finset (Fin 26)).image rotKIdx = {rotKIdx a, rotKIdx b} := by
    simp [Finset.image_insert]
  have himg_abc : ({rotKIdx a, rotKIdx b, rotKIdx c} : Finset (Fin 26)) ∈ polyPTriangles := by
    simpa [Finset.image_insert] using mem_polyPTriangles_image_rotKIdx htc
  have himg_abd : ({rotKIdx a, rotKIdx b, rotKIdx d} : Finset (Fin 26)) ∈ polyPTriangles := by
    simpa [Finset.image_insert] using mem_polyPTriangles_image_rotKIdx htd
  have hc' : rotKIdx c ∉ ({rotKIdx a, rotKIdx b} : Finset (Fin 26)) := by
    simpa [Finset.mem_insert, Finset.mem_singleton, rotKIdx.injective.eq_iff] using hc
  have hd' : rotKIdx d ∉ ({rotKIdx a, rotKIdx b} : Finset (Fin 26)) := by
    simpa [Finset.mem_insert, Finset.mem_singleton, rotKIdx.injective.eq_iff] using hd
  rw [himg_ab,
    edgeDihedralAngle_polyPComplex_of_two_faces (polyPFlex t) (rotKIdx.injective.ne hab)
      (rotKIdx.injective.ne hcd) hc' hd' himg_abc himg_abd,
    edgeDihedralAngle_polyPComplex_of_two_faces (polyPFlex t) hab hcd hc hd htc htd,
    ← rotK_polyPFlex, ← rotK_polyPFlex, ← rotK_polyPFlex, ← rotK_polyPFlex]
  exact dihedralAngle_map_isometry rotK.toIsometryEquiv _ _ _ _

private lemma mem_polyPEdges_image_rotKIdx_iter (k : ℕ) {e : Finset (Fin 26)}
    (he : e ∈ polyPEdges) : e.image (rotKIdx^[k]) ∈ polyPEdges := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [Function.iterate_succ', ← Finset.image_image]
    exact mem_polyPEdges_image_rotKIdx ih

/-- Along the $K$-invariant flex $\mathscr{P}(t)$, iterating the $90^{\circ}$ rotation permutation
`rotKIdx` $k$ times on any edge $e$ of $\mathscr{P}$ preserves its dihedral angle. -/
theorem edgeDihedralAngle_polyPFlex_image_rotKIdx_iter (k : ℕ) (t : ℝ) {e : Finset (Fin 26)}
    (he : e ∈ polyPEdges) :
    edgeDihedralAngle polyPComplex (polyPFlex t) (e.image (rotKIdx^[k])) =
      edgeDihedralAngle polyPComplex (polyPFlex t) e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', ← Finset.image_image,
      edgeDihedralAngle_polyPFlex_image_rotKIdx t (mem_polyPEdges_image_rotKIdx_iter k he), ih]

private lemma not_const_image_rotKIdx_iter {β : ℝ} (k : ℕ) {e : Finset (Fin 26)}
    (he : e ∈ polyPEdges)
    (hnc : ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β, edgeDihedralAngle polyPComplex (polyPFlex t) e = θ) :
    ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
      edgeDihedralAngle polyPComplex (polyPFlex t) (e.image (rotKIdx^[k])) = θ := by
  rintro ⟨θ, hθ⟩
  refine hnc ⟨θ, fun t ht ↦ ?_⟩
  rw [← edgeDihedralAngle_polyPFlex_image_rotKIdx_iter k t he]
  exact hθ t ht

end SymmetryTransfer

/-! ### 2. Bricard Sub-Octahedra $\mathscr{B}(t)$ and $\overline{\mathscr{B}}(t)$ and All $56$
Bricard-Orbit Edges -/

section BricardEdges

/-- Vertex embedding of the upper Bricard octahedron $\mathscr{B}$ with ordered vertices
$(T_3, A_2, B_1, T_2, T_1, C_2)$ into the $26$ vertices of $\mathscr{P}$. -/
def bricardUpperMap : Fin 6 → Fin 26 := ![2, 5, 6, 1, 0, 4]

/-- Explicit tuple formula for `bricardUpperMap`. -/
theorem bricardUpperMap_def : bricardUpperMap = ![2, 5, 6, 1, 0, 4] := by rfl

/-- Vertex embedding of the lower Bricard octahedron $\overline{\mathscr{B}} = L(\mathscr{B})$ with
ordered vertices $(T_2, \overline{B}_1, \overline{A}_2, T_3, T_4, C_2)$ into the $26$ vertices of
$\mathscr{P}$. -/
def bricardLowerMap : Fin 6 → Fin 26 := fun i ↦ rotLIdx (bricardUpperMap i)

/-- Pointwise definition of `bricardLowerMap` via `rotLIdx` and `bricardUpperMap`. -/
theorem bricardLowerMap_def (i : Fin 6) : bricardLowerMap i = rotLIdx (bricardUpperMap i) := by rfl

private lemma bricardUpperMap_injective : Function.Injective bricardUpperMap := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [bricardUpperMap]

private lemma bricardLowerMap_injective : Function.Injective bricardLowerMap :=
  rotLIdx.injective.comp bricardUpperMap_injective

private lemma exists_Ioo_ne_of_hasDerivAt_ne_zero {f : ℝ → ℝ} {c : ℝ}
    (hf : HasDerivAt f c 0) (hc : c ≠ 0) :
    ∃ r > 0, ∀ t ∈ Set.Ioo 0 r, f t ≠ f 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 ({0} : Set ℝ)ᶜ, t⁻¹ • (f (0 + t) - f 0) ≠ 0 :=
    hslope.eventually_ne hc
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨r, hr_pos, fun t ht heq ↦ ?_⟩
  have hmem : t ∈ Metric.ball (0 : ℝ) r ∩ ({0} : Set ℝ)ᶜ :=
    ⟨by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht.1]; exact ht.2,
      Set.mem_compl_singleton_iff.mpr ht.1.ne'⟩
  have hne : t⁻¹ • (f (0 + t) - f 0) ≠ 0 := hr hmem
  rw [zero_add, heq, sub_self, smul_zero] at hne
  exact hne rfl

private lemma exists_Ioo_dist_ptC2Curve_ne {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 ≠ 0) :
    ∃ r > 0, ∀ t ∈ Set.Ioo 0 r, dist (ptC2Curve t) q ≠ dist ptC2 q := by
  have hd : HasDerivAt (fun t ↦ ‖ptC2Curve t - q‖ ^ 2)
      (2 * ⟪ptC2Curve 0 - q, (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - 0⟫_ℝ) 0 :=
    (hasDerivAt_ptC2Curve_zero.sub (hasDerivAt_const 0 q)).norm_sq
  have hval : 2 * ⟪ptC2Curve 0 - q, (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - 0⟫_ℝ =
      -(2 * q 2) := by
    rw [ptC2Curve_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_three]
    simp [ptC2_coords.2.2]
  rw [hval] at hd
  obtain ⟨r, hr_pos, hr_ne⟩ :=
    exists_Ioo_ne_of_hasDerivAt_ne_zero hd (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hq))
  refine ⟨r, hr_pos, fun t ht hdist ↦ hr_ne t ht ?_⟩
  simp only [← dist_eq_norm, ptC2Curve_zero, hdist]

private def ivNonzeroBool (iv : ℤ × ℤ) : Bool := decide (0 < iv.1) || decide (iv.2 < 0)

private lemma sixVol_ne_zero_of_ivNonzeroBool {V : Type*} {lo hi : V → Fin 3 → ℤ}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hbox : ∀ v i, (lo v i : ℝ) ≤ 1000 * p v i ∧ 1000 * p v i ≤ (hi v i : ℝ))
    {a b c d : V} (hs : ivNonzeroBool (sixVolBox lo hi a b c d) = true) :
    sixVol (p a) (p b) (p c) (p d) ≠ 0 := by
  intro h0
  obtain ⟨hlo, hhi⟩ := sixVol_mem_box hbox a b c d
  rw [h0, mul_zero] at hlo hhi
  simp only [ivNonzeroBool, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hp | hn
  · linarith [show (0 : ℝ) < ((sixVolBox lo hi a b c d).1 : ℝ) from Int.cast_pos.mpr hp]
  · linarith [show ((sixVolBox lo hi a b c d).2 : ℝ) < 0 from Int.cast_lt_zero.mpr hn]

private lemma octEdgeData_bricardUpper_ok :
    (octEdgeData.all fun p ↦
      ivNonzeroBool (sixVolBox polyPBoxLo polyPBoxHi
        (bricardUpperMap p.1) (bricardUpperMap p.2.1)
        (bricardUpperMap p.2.2.1) (bricardUpperMap p.2.2.2))) = true := by
  decide

private lemma bricardUpper_sixVol_ne_zero {a b c d : Fin 6} (h : (a, b, c, d) ∈ octEdgeData) :
    sixVol (polyPPos (bricardUpperMap a)) (polyPPos (bricardUpperMap b))
      (polyPPos (bricardUpperMap c)) (polyPPos (bricardUpperMap d)) ≠ 0 :=
  sixVol_ne_zero_of_ivNonzeroBool polyPPos_mem_box
    (List.all_eq_true.mp octEdgeData_bricardUpper_ok (a, b, c, d) h)

private lemma bricardLower_sixVol_ne_zero {a b c d : Fin 6} (h : (a, b, c, d) ∈ octEdgeData) :
    sixVol (polyPPos (bricardLowerMap a)) (polyPPos (bricardLowerMap b))
      (polyPPos (bricardLowerMap c)) (polyPPos (bricardLowerMap d)) ≠ 0 := by
  simp only [bricardLowerMap, ← rotL_polyPPos, sixVol_rotL]
  exact bricardUpper_sixVol_ne_zero h

private lemma affineIndependent_triple_perm {V : Type*} [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 3)} {a b c x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (heq : ({x, y, z} : Finset V) = {a, b, c})
    (haff : AffineIndependent ℝ ![p a, p b, p c]) :
    AffineIndependent ℝ ![p x, p y, p z] := by
  let t₁ : Fin 3 → V := ![x, y, z]
  let t₂ : Fin 3 → V := ![a, b, c]
  let idx : V → Fin 3 := fun v ↦ if v = a then 0 else if v = b then 1 else 2
  have ht₁_mem : ∀ i : Fin 3, t₁ i ∈ ({a, b, c} : Finset V) := fun i ↦ by
    rw [← heq]; fin_cases i <;> simp [t₁]
  have ht₂_idx : ∀ i : Fin 3, t₂ (idx (t₁ i)) = t₁ i := fun i ↦ by
    have hm := ht₁_mem i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    dsimp only [idx, t₂]
    split_ifs <;> rcases hm with h | h | h <;> simp_all
  have ht₁_inj : Function.Injective t₁ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [t₁]
  let emb : Fin 3 ↪ Fin 3 :=
    ⟨fun i ↦ idx (t₁ i), fun i j hij ↦
      ht₁_inj ((ht₂_idx i).symm.trans ((congrArg t₂ hij).trans (ht₂_idx j)))⟩
  have hvec : ∀ j : Fin 3, ![p a, p b, p c] j = p (t₂ j) := fun j ↦ by fin_cases j <;> rfl
  have hcomp : (![p a, p b, p c] ∘ emb) = ![p x, p y, p z] := by
    ext i k
    change (![p a, p b, p c] (idx (t₁ i))) k = (![p x, p y, p z] i) k
    rw [hvec (idx (t₁ i)), ht₂_idx i]
    fin_cases i <;> rfl
  rw [← hcomp]
  exact haff.comp_embedding emb

private lemma oct_faces_and_dihed_of_sixVol {p₀ : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    (hvol : ∀ {a b c d : Fin 6}, (a, b, c, d) ∈ octEdgeData →
      sixVol (p₀ a) (p₀ b) (p₀ c) (p₀ d) ≠ 0) :
    (∀ x y z : Fin 6, ({x, y, z} : Finset (Fin 6)) ∈ octTriangles →
      x ≠ y → x ≠ z → y ≠ z → AffineIndependent ℝ ![p₀ x, p₀ y, p₀ z]) ∧
    (∀ e ∈ octEdges,
      edgeDihedralAngle octComplex p₀ e ≠ 0 ∧ edgeDihedralAngle octComplex p₀ e ≠ Real.pi) := by
  have hedge_aff : ∀ {a b c d : Fin 6}, (a, b, c, d) ∈ octEdgeData →
      AffineIndependent ℝ ![p₀ a, p₀ b, p₀ c] ∧ AffineIndependent ℝ ![p₀ a, p₀ b, p₀ d] ∧
        AffineIndependent ℝ ![p₀ a, p₀ b, p₀ c, p₀ d] := fun {a b c d} habcd ↦ by
    have hnz := hvol habcd
    have hnz' : sixVol (p₀ a) (p₀ b) (p₀ d) (p₀ c) ≠ 0 := by
      rw [sixVol_swap23]; exact neg_ne_zero.mpr hnz
    exact ⟨affineIndependent_three_of_sixVol_ne_zero hnz,
      affineIndependent_three_of_sixVol_ne_zero hnz',
      (sixVol_ne_zero_iff_affineIndependent _ _ _ _).mp hnz⟩
  constructor
  · intro x y z hxyz hxy hxz hyz
    have hxy_sub : ({x, y} : Finset (Fin 6)) ⊆ {x, y, z} := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    have hxy_edge : ({x, y} : Finset (Fin 6)) ∈ octEdges := by
      rw [octEdges_def, mem_edgesOfTriangles_iff]
      exact ⟨Finset.card_pair hxy, {x, y, z}, hxyz, hxy_sub⟩
    obtain ⟨a, b, c, d, habcd, heq_ab⟩ := exists_mem_octEdgeData_of_mem_octEdges hxy_edge
    obtain ⟨-, -, -, -, -, -, huniq⟩ := octEdgeData_spec habcd
    obtain ⟨hc3, hd3, -⟩ := hedge_aff habcd
    rcases huniq {x, y, z} hxyz (heq_ab ▸ hxy_sub) with htc | htd
    · exact affineIndependent_triple_perm hxy hxz hyz htc hc3
    · exact affineIndependent_triple_perm hxy hxz hyz htd hd3
  · intro e he
    obtain ⟨a, b, c, d, habcd, rfl⟩ := exists_mem_octEdgeData_of_mem_octEdges he
    obtain ⟨-, -, hcard, -, htc, htd, huniq⟩ := octEdgeData_spec habcd
    obtain ⟨hab, hcd, hc, hd⟩ := card_four_ne hcard
    obtain ⟨hc3, hd3, h4⟩ := hedge_aff habcd
    have hmem_oct : ∀ τ ∈ octTriangles, τ ∈ octComplex := fun τ hτ ↦
      mem_complexOfTriangles_iff.mpr ⟨Finset.card_pos.mp (by
        rw [card_eq_three_of_mem_octTriangles hτ]; omega), τ, hτ, Finset.Subset.rfl⟩
    have hang := edgeDihedralAngle_eq octComplex p₀ hab hcd hc hd (hmem_oct _ htc) (hmem_oct _ htd)
      fun t ht hcard3 hsub ↦ huniq t
        ((mem_complexOfTriangles_card_three_iff
          (fun _ h ↦ card_eq_three_of_mem_octTriangles h)).mp ⟨ht, hcard3⟩) hsub
    rw [hang]
    exact (dihedralAngle_ne_zero_and_ne_pi_iff_affineIndependent hc3 hd3).mpr h4

private lemma bricardUpper_non03_in_polyPEdgeData {a b c d : Fin 6}
    (habcd : (a, b, c, d) ∈ octEdgeData) (h03 : (a, b) ≠ (0, 3)) :
    ∃ q ∈ polyPEdgeData, ({bricardUpperMap a, bricardUpperMap b} : Finset (Fin 26)) =
      {q.1, q.2.1} := by
  have hbool : (octEdgeData.all fun p ↦
      (p.1 == 0 && p.2.1 == 3) ||
      polyPEdgeData.any fun q ↦
        (bricardUpperMap p.1 == q.1 && bricardUpperMap p.2.1 == q.2.1) ||
        (bricardUpperMap p.2.1 == q.1 && bricardUpperMap p.1 == q.2.1)) = true := by
    decide
  have hp := List.all_eq_true.mp hbool (a, b, c, d) habcd
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact absurd rfl h03
  · exact ⟨q, hq, by rw [h1, h2]⟩
  · exact ⟨q, hq, by rw [h1, h2, Finset.pair_comm]⟩

private lemma dist_bricardUpper_eq {t : ℝ} (ht : |t| < flexRadius) {u v : Fin 6}
    (huv : ({u, v} : Finset (Fin 6)) ∈ octComplex) :
    dist (polyPFlex t (bricardUpperMap u)) (polyPFlex t (bricardUpperMap v)) =
      dist (polyPPos (bricardUpperMap u)) (polyPPos (bricardUpperMap v)) := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  · have hedge : ({u, v} : Finset (Fin 6)) ∈ octEdges := by
      rw [octEdges_def]
      exact mem_complexOfTriangles_card_two_iff.mp ⟨huv, Finset.card_pair hne⟩
    obtain ⟨a, b, c, d, habcd, heq⟩ := exists_mem_octEdgeData_of_mem_octEdges hedge
    suffices hd : dist (polyPFlex t (bricardUpperMap a)) (polyPFlex t (bricardUpperMap b)) =
        dist (polyPPos (bricardUpperMap a)) (polyPPos (bricardUpperMap b)) by
      have hu : u ∈ ({a, b} : Finset (Fin 6)) := by rw [← heq]; simp
      have hv : v ∈ ({a, b} : Finset (Fin 6)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact hd
      · rw [dist_comm (polyPFlex t _), dist_comm (polyPPos _)]; exact hd
      · exact absurd rfl hne
    by_cases h03 : (a, b) = (0, 3)
    · rcases Prod.mk.inj h03 with ⟨rfl, rfl⟩
      simp [bricardUpperMap]
    · obtain ⟨⟨q₁, q₂, q₃, q₄⟩, hq, hpair⟩ := bricardUpper_non03_in_polyPEdgeData habcd h03
      obtain ⟨-, -, -, -, htc, -, -⟩ := polyPEdgeData_spec hq
      have hmem : ({bricardUpperMap a, bricardUpperMap b} : Finset (Fin 26)) ∈ polyPComplex := by
        rw [hpair]
        exact (edges_mem_polyPComplex_of_mem_polyPTriangles htc).1
      exact dist_polyPFlex_eq_of_mem ht hmem

private lemma dist_bricardLower_eq {t : ℝ} (ht : |t| < flexRadius) {u v : Fin 6}
    (huv : ({u, v} : Finset (Fin 6)) ∈ octComplex) :
    dist (polyPFlex t (bricardLowerMap u)) (polyPFlex t (bricardLowerMap v)) =
      dist (polyPPos (bricardLowerMap u)) (polyPPos (bricardLowerMap v)) := by
  have hL : ∀ s : ℝ, ∀ w : Fin 6,
      polyPFlex s (bricardLowerMap w) = rotL (polyPFlex (-s) (bricardUpperMap w)) := fun s w ↦ by
    simp [bricardLowerMap, rotL_polyPFlex]
  rw [hL t u, hL t v, ← polyPFlex_zero_apply, ← polyPFlex_zero_apply, hL 0 u, hL 0 v,
    rotL.dist_map, rotL.dist_map, neg_zero, polyPFlex_zero_apply, polyPFlex_zero_apply]
  exact dist_bricardUpper_eq (by rwa [abs_neg]) huv

private lemma bricard_suboctahedron_not_const {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ flexRadius)
    {f : Fin 6 → Fin 26} (hfinj : Function.Injective f)
    (hvol : ∀ {a b c d : Fin 6}, (a, b, c, d) ∈ octEdgeData →
      sixVol (polyPPos (f a)) (polyPPos (f b)) (polyPPos (f c)) (polyPPos (f d)) ≠ 0)
    (hdist : ∀ {t : ℝ}, |t| < flexRadius → ∀ {u v : Fin 6},
      ({u, v} : Finset (Fin 6)) ∈ octComplex →
      dist (polyPFlex t (f u)) (polyPFlex t (f v)) =
        dist (polyPPos (f u)) (polyPPos (f v)))
    (hdiag : ∃ r₀ > 0, ∀ t ∈ Set.Ioo 0 r₀,
      dist (polyPFlex t (f 5)) (polyPFlex t (f 4)) ≠
        dist (polyPPos (f 5)) (polyPPos (f 4)))
    {a b c d : Fin 6} (habcd : (a, b, c, d) ∈ octEdgeData)
    (htc_P : ({f a, f b, f c} : Finset (Fin 26)) ∈ polyPTriangles)
    (htd_P : ({f a, f b, f d} : Finset (Fin 26)) ∈ polyPTriangles) :
    ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
      edgeDihedralAngle polyPComplex (polyPFlex t) {f a, f b} = θ := by
  obtain ⟨r₀, hr₀_pos, hr₀_ne⟩ := hdiag
  let r := min β r₀
  have hr_pos : 0 < r := lt_min hβ_pos hr₀_pos
  have hr_le_β : r ≤ β := min_le_left β r₀
  have hr_le_flex : r ≤ flexRadius := hr_le_β.trans hβ_le
  have hcont_P := (isSpatialFlex_polyPFlex.mono_right hr_pos hr_le_flex).2.2.1
  have hflex : IsParameterizedFlex octComplex (polyPPos ∘ f) 0 r
      (fun t u ↦ polyPFlex t (f u)) := by
    refine ⟨hr_pos, ?_, fun u ↦ hcont_P (f u), fun t ht u v huv ↦ ?_, fun t ht hcongr ↦ ?_⟩
    · ext u i; simp [polyPFlex_zero_apply]
    · exact hdist (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_le hr_le_flex) huv
    · have hd54 := (areCongruentRealizations_iff_forall_dist_eq.mp hcongr) 5 4
      exact hr₀_ne t ⟨ht.1, ht.2.trans_le (min_le_right β r₀)⟩ hd54
  obtain ⟨hfaces, hdihed⟩ := oct_faces_and_dihed_of_sixVol hvol
  obtain ⟨-, -, hcard, hab_oct, htc_oct, htd_oct, huniq_oct⟩ := octEdgeData_spec habcd
  obtain ⟨hab, hcd, hc, hd⟩ := card_four_ne hcard
  have hmem_oct : ∀ τ ∈ octTriangles, τ ∈ octComplex := fun τ hτ ↦
    mem_complexOfTriangles_iff.mpr ⟨Finset.card_pos.mp (by
      rw [card_eq_three_of_mem_octTriangles hτ]; omega), τ, hτ, Finset.Subset.rfl⟩
  have hnc_oct := lemma1_bricard_all_dihedral_angles_change hflex hfaces hdihed {a, b} hab_oct
  rintro ⟨θ, hθ⟩
  refine hnc_oct ⟨θ, fun t ht ↦ ?_⟩
  have hang_oct : edgeDihedralAngle octComplex (fun u ↦ polyPFlex t (f u)) {a, b} =
      dihedralAngle (polyPFlex t (f a)) (polyPFlex t (f b))
        (polyPFlex t (f c)) (polyPFlex t (f d)) :=
    edgeDihedralAngle_eq octComplex (fun u ↦ polyPFlex t (f u)) hab hcd hc hd
      (hmem_oct _ htc_oct) (hmem_oct _ htd_oct) fun τ hτ hcard3 hsub ↦
      huniq_oct τ ((mem_complexOfTriangles_card_three_iff
        (fun _ h ↦ card_eq_three_of_mem_octTriangles h)).mp ⟨hτ, hcard3⟩) hsub
  have hc' : f c ∉ ({f a, f b} : Finset (Fin 26)) := by
    simpa [Finset.mem_insert, Finset.mem_singleton, hfinj.eq_iff] using hc
  have hd' : f d ∉ ({f a, f b} : Finset (Fin 26)) := by
    simpa [Finset.mem_insert, Finset.mem_singleton, hfinj.eq_iff] using hd
  have hang_P := edgeDihedralAngle_polyPComplex_of_two_faces (polyPFlex t)
    (hfinj.ne hab) (hfinj.ne hcd) hc' hd' htc_P htd_P
  rw [hang_oct, ← hang_P]
  exact hθ t (Set.Ico_subset_Ico_right hr_le_β ht)

private lemma bricardUpper_surviving_faces {e₀ : Finset (Fin 26)} (he₀ : e₀ ∈ bricardBaseEdges) :
    ∃ a b c d : Fin 6, (a, b, c, d) ∈ octEdgeData ∧
      e₀ = {bricardUpperMap a, bricardUpperMap b} ∧
      ({bricardUpperMap a, bricardUpperMap b, bricardUpperMap c} :
        Finset (Fin 26)) ∈ polyPTriangles ∧
      ({bricardUpperMap a, bricardUpperMap b, bricardUpperMap d} :
        Finset (Fin 26)) ∈ polyPTriangles := by
  have htri (u v c d : Fin 26) (h : (u, v, c, d) ∈ polyPEdgeData) :
      ({u, v, c} : Finset (Fin 26)) ∈ polyPTriangles ∧
        ({u, v, d} : Finset (Fin 26)) ∈ polyPTriangles :=
    ⟨(polyPEdgeData_spec h).2.2.2.2.1, (polyPEdgeData_spec h).2.2.2.2.2.1⟩
  have hperm (x y z u v w : Fin 26) (heq : ({x, y, z} : Finset (Fin 26)) = {u, v, w})
      (hm : ({u, v, w} : Finset (Fin 26)) ∈ polyPTriangles) :
      ({x, y, z} : Finset (Fin 26)) ∈ polyPTriangles := by rwa [heq]
  rw [bricardBaseEdges_def] at he₀
  simp only [Finset.mem_insert, Finset.mem_singleton] at he₀
  rcases he₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t1, t2⟩ := htri 0 5 1 6 (by decide)
    exact ⟨1, 4, 2, 3, by decide, by simp [bricardUpperMap, Finset.pair_comm],
      hperm _ _ _ 0 5 6 (by decide) t2, hperm _ _ _ 0 5 1 (by decide) t1⟩
  · obtain ⟨t1, t2⟩ := htri 0 6 2 5 (by decide)
    exact ⟨2, 4, 0, 1, by decide, by simp [bricardUpperMap, Finset.pair_comm],
      hperm _ _ _ 0 6 2 (by decide) t1, hperm _ _ _ 0 6 5 (by decide) t2⟩
  · obtain ⟨t1, t2⟩ := htri 1 5 0 4 (by decide)
    exact ⟨1, 3, 4, 5, by decide, by simp [bricardUpperMap, Finset.pair_comm],
      hperm _ _ _ 1 5 0 (by decide) t1, hperm _ _ _ 1 5 4 (by decide) t2⟩
  · obtain ⟨t1, t2⟩ := htri 2 6 0 4 (by decide)
    exact ⟨0, 2, 4, 5, by decide, by simp [bricardUpperMap], t1, t2⟩
  · obtain ⟨t1, t2⟩ := htri 4 5 1 6 (by decide)
    exact ⟨1, 5, 2, 3, by decide, by simp [bricardUpperMap, Finset.pair_comm],
      hperm _ _ _ 4 5 6 (by decide) t2, hperm _ _ _ 4 5 1 (by decide) t1⟩
  · obtain ⟨t1, t2⟩ := htri 4 6 2 5 (by decide)
    exact ⟨2, 5, 0, 1, by decide, by simp [bricardUpperMap, Finset.pair_comm],
      hperm _ _ _ 4 6 2 (by decide) t1, hperm _ _ _ 4 6 5 (by decide) t2⟩
  · obtain ⟨t1, t2⟩ := htri 5 6 0 4 (by decide)
    exact ⟨1, 2, 4, 5, by decide, by simp [bricardUpperMap], t1, t2⟩

private lemma bricardBaseEdges_and_rotL_not_const {β : ℝ} (hβ_pos : 0 < β)
    (hβ_le : β ≤ flexRadius) {e₀ : Finset (Fin 26)} (he₀ : e₀ ∈ bricardBaseEdges) :
    e₀ ∈ polyPEdges ∧
      (¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
        edgeDihedralAngle polyPComplex (polyPFlex t) e₀ = θ) ∧
      (¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
        edgeDihedralAngle polyPComplex (polyPFlex t) (e₀.image rotLIdx) = θ) := by
  have hdiag_up : ∃ r₀ > 0, ∀ t ∈ Set.Ioo 0 r₀,
      dist (polyPFlex t (bricardUpperMap 5)) (polyPFlex t (bricardUpperMap 4)) ≠
        dist (polyPPos (bricardUpperMap 5)) (polyPPos (bricardUpperMap 4)) := by
    have hz : ptT1 2 ≠ 0 := by rw [ptT1_coords.2.2]; positivity
    simpa [bricardUpperMap] using exists_Ioo_dist_ptC2Curve_ne hz
  have hdiag_lo : ∃ r₀ > 0, ∀ t ∈ Set.Ioo 0 r₀,
      dist (polyPFlex t (bricardLowerMap 5)) (polyPFlex t (bricardLowerMap 4)) ≠
        dist (polyPPos (bricardLowerMap 5)) (polyPPos (bricardLowerMap 4)) := by
    have hz : ptT4 2 ≠ 0 := by
      rw [ptT4_coords.2.2]; exact neg_ne_zero.mpr (by positivity)
    have h4 : bricardLowerMap 4 = 3 := by decide
    have h5 : bricardLowerMap 5 = 4 := by decide
    simpa [h4, h5] using exists_Ioo_dist_ptC2Curve_ne hz
  obtain ⟨a, b, c, d, habcd, rfl, htc, htd⟩ := bricardUpper_surviving_faces he₀
  obtain ⟨-, -, hcard, -⟩ := octEdgeData_spec habcd
  obtain ⟨hab, -⟩ := card_four_ne hcard
  have he₀_mem : ({bricardUpperMap a, bricardUpperMap b} : Finset (Fin 26)) ∈ polyPEdges := by
    rw [polyPEdges_def, mem_edgesOfTriangles_iff]
    exact ⟨Finset.card_pair (bricardUpperMap_injective.ne hab), _, htc,
      fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
  have hup := bricard_suboctahedron_not_const hβ_pos hβ_le bricardUpperMap_injective
    bricardUpper_sixVol_ne_zero dist_bricardUpper_eq hdiag_up habcd htc htd
  have htc_lo : ({bricardLowerMap a, bricardLowerMap b, bricardLowerMap c} :
      Finset (Fin 26)) ∈ polyPTriangles := by
    simpa [bricardLowerMap, Finset.image_insert] using mem_polyPTriangles_image_rotLIdx htc
  have htd_lo : ({bricardLowerMap a, bricardLowerMap b, bricardLowerMap d} :
      Finset (Fin 26)) ∈ polyPTriangles := by
    simpa [bricardLowerMap, Finset.image_insert] using mem_polyPTriangles_image_rotLIdx htd
  have hlo := bricard_suboctahedron_not_const hβ_pos hβ_le bricardLowerMap_injective
    bricardLower_sixVol_ne_zero dist_bricardLower_eq hdiag_lo habcd htc_lo htd_lo
  have himg_lo : ({bricardUpperMap a, bricardUpperMap b} : Finset (Fin 26)).image rotLIdx =
      {bricardLowerMap a, bricardLowerMap b} := by
    simp [bricardLowerMap, Finset.image_insert]
  rw [himg_lo]
  exact ⟨he₀_mem, hup, hlo⟩

private lemma rotLIdx_comp_rotKIdx_iter (k : Fin 4) :
    ∃ m : Fin 4, ∀ x : Fin 26, rotLIdx ((rotKIdx^[k.1]) x) = (rotKIdx^[m.1]) (rotLIdx x) := by
  fin_cases k
  · exact ⟨0, fun x ↦ by revert x; decide⟩
  · exact ⟨3, fun x ↦ by revert x; decide⟩
  · exact ⟨2, fun x ↦ by revert x; decide⟩
  · exact ⟨1, fun x ↦ by revert x; decide⟩

/-- For every $0 < \beta \le \mathrm{flexRadius}$, every one of the $56$ Bricard-orbit edges $e$ in
`bricardEdges` of $\mathscr{P}$ has a nonconstant dihedral angle on $[0, \beta)$ along
$\mathscr{P}(t)$. -/
theorem bricardEdges_dihedralAngle_not_const {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ flexRadius)
    {e : Finset (Fin 26)} (he : e ∈ bricardEdges) :
    ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β, edgeDihedralAngle polyPComplex (polyPFlex t) e = θ := by
  have he' : e ∈ bricardBaseEdges.biUnion (fun e₀ ↦
      (Finset.univ : Finset (Fin 4)).biUnion fun k ↦
        {e₀.image (rotKIdx^[k.1]), (e₀.image (rotKIdx^[k.1])).image rotLIdx}) := he
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at he'
  obtain ⟨e₀, he₀, k, rfl | rfl⟩ := he'
  · obtain ⟨he₀_edge, hnc, -⟩ := bricardBaseEdges_and_rotL_not_const hβ_pos hβ_le he₀
    exact not_const_image_rotKIdx_iter k.1 he₀_edge hnc
  · obtain ⟨he₀_edge, -, hnc_lo⟩ := bricardBaseEdges_and_rotL_not_const hβ_pos hβ_le he₀
    obtain ⟨m, hm⟩ := rotLIdx_comp_rotKIdx_iter k
    have himg : (e₀.image (rotKIdx^[k.1])).image rotLIdx =
        (e₀.image rotLIdx).image (rotKIdx^[m.1]) := by
      rw [Finset.image_image, Finset.image_image]
      congr 1; funext x; exact hm x
    rw [himg]
    exact not_const_image_rotKIdx_iter m.1 (mem_polyPEdges_image_rotLIdx he₀_edge) hnc_lo

/-- On any interval $[0, \beta)$ with $0 < \beta \le \mathrm{flexRadius}$, the dihedral angle of
$\mathscr{P}(t)$ at the edge $A_2(t) T_1$ (`{0, 5}`) is not constant. -/
theorem lemma5_edge_A2_T1 {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ flexRadius) :
    ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
      edgeDihedralAngle polyPComplex (polyPFlex t) {0, 5} = θ := by
  have hmem : ({0, 5} : Finset (Fin 26)) ∈ bricardBaseEdges := by
    rw [bricardBaseEdges_def]; simp
  exact (bricardBaseEdges_and_rotL_not_const hβ_pos hβ_le hmem).2.1

end BricardEdges

/-! ### 3. Initial-Velocity Linear Systems and Interval Certification -/

section VelocityIntervalCert

private def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma cramer3_orthog {u₁ u₂ u₃ v : EuclideanSpace ℝ (Fin 3)}
    (h2 : ⟪u₂, v⟫_ℝ = 0) (h3 : ⟪u₃, v⟫_ℝ = 0) :
    ⟪u₁, cross3 u₂ u₃⟫_ℝ • v = ⟪u₁, v⟫_ℝ • cross3 u₂ u₃ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three] at h2 h3
  simp only [RCLike.inner_apply, conj_trivial] at h2 h3
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · linear_combination (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) * h3 + (-u₁ 1 * u₃ 2 + u₁ 2 * u₃ 1) * h2
  · linear_combination (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2) * h3 + (-u₁ 2 * u₃ 0 + u₁ 0 * u₃ 2) * h2
  · linear_combination (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * h3 + (-u₁ 0 * u₃ 1 + u₁ 1 * u₃ 0) * h2

private noncomputable def velDet (p c b₁ b₂ : Fin 26) : ℝ :=
  ⟪polyPPos p - polyPPos c,
    cross3 (polyPPos p - polyPPos b₁) (polyPPos p - polyPPos b₂)⟫_ℝ

private noncomputable def velScaled (p c b₁ b₂ : Fin 26) : EuclideanSpace ℝ (Fin 3) :=
  (polyPPos p 2 - polyPPos c 2) •
    cross3 (polyPPos p - polyPPos b₁) (polyPPos p - polyPPos b₂)

private lemma cramer3_polyPFlex_zero {p c b₁ b₂ : Fin 26} {vp : EuclideanSpace ℝ (Fin 3)}
    (hvp : HasDerivAt (fun t ↦ polyPFlex t p) vp 0)
    (hvc : HasDerivAt (fun t ↦ polyPFlex t c) !₂[0, 0, 1] 0)
    (hb₁_fix : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 ∨ b₁ = 3 ∨ b₁ = 9 ∨ b₁ = 15)
    (hb₂_fix : b₂ = 0 ∨ b₂ = 1 ∨ b₂ = 2 ∨ b₂ = 3 ∨ b₂ = 9 ∨ b₂ = 15)
    (hpc : ({p, c} : Finset (Fin 26)) ∈ polyPComplex)
    (hpb₁ : ({p, b₁} : Finset (Fin 26)) ∈ polyPComplex)
    (hpb₂ : ({p, b₂} : Finset (Fin 26)) ∈ polyPComplex) :
    velDet p c b₁ b₂ • vp = velScaled p c b₁ b₂ := by
  have eq_c := inner_sub_deriv_eq_zero_of_dist_const hvp hvc (eventually_dist_polyPFlex_eq hpc)
  have eq_b₁ := inner_sub_deriv_eq_zero_of_dist_const hvp
    (hasDerivAt_polyPFlex_fixed_zero hb₁_fix) (eventually_dist_polyPFlex_eq hpb₁)
  have eq_b₂ := inner_sub_deriv_eq_zero_of_dist_const hvp
    (hasDerivAt_polyPFlex_fixed_zero hb₂_fix) (eventually_dist_polyPFlex_eq hpb₂)
  rw [polyPFlex_zero_apply, polyPFlex_zero_apply, sub_zero] at eq_b₁ eq_b₂
  rw [polyPFlex_zero_apply, polyPFlex_zero_apply, inner_sub_right] at eq_c
  have hunit : ⟪polyPPos p - polyPPos c, (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      polyPPos p 2 - polyPPos c 2 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
  have hpc_val : ⟪polyPPos p - polyPPos c, vp⟫_ℝ = polyPPos p 2 - polyPPos c 2 := by linarith
  have hcram := cramer3_orthog (u₁ := polyPPos p - polyPPos c) eq_b₁ eq_b₂
  rwa [hpc_val] at hcram

private def ivSub' (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.2, a.2 - b.1)
private def ivAdd' (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
private def ivMul' (a b : ℤ × ℤ) : ℤ × ℤ :=
  let p₁ := a.1 * b.1; let p₂ := a.1 * b.2; let p₃ := a.2 * b.1; let p₄ := a.2 * b.2
  (min (min p₁ p₂) (min p₃ p₄), max (max p₁ p₂) (max p₃ p₄))

private lemma ivSub'_mem {a b : ℤ × ℤ} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((ivSub' a b).1 : ℝ) ≤ x - y ∧ x - y ≤ ((ivSub' a b).2 : ℝ) := by
  simp only [ivSub', Int.cast_sub]; exact ⟨by linarith, by linarith⟩

private lemma ivAdd'_mem {a b : ℤ × ℤ} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((ivAdd' a b).1 : ℝ) ≤ x + y ∧ x + y ≤ ((ivAdd' a b).2 : ℝ) := by
  simp only [ivAdd', Int.cast_add]; exact ⟨by linarith, by linarith⟩

private lemma mul_endpts {u v t c : ℝ} (hut : u ≤ t) (htv : t ≤ v) :
    min (u * c) (v * c) ≤ t * c ∧ t * c ≤ max (u * c) (v * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hut hc),
      (mul_le_mul_of_nonneg_right htv hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right htv hc),
      (mul_le_mul_of_nonpos_right hut hc).trans (le_max_left _ _)⟩

private lemma ivMul'_mem {a b : ℤ × ℤ} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((ivMul' a b).1 : ℝ) ≤ x * y ∧ x * y ≤ ((ivMul' a b).2 : ℝ) := by
  simp only [ivMul', Int.cast_min, Int.cast_max, Int.cast_mul]
  obtain ⟨hx1, hx2⟩ := mul_endpts hx.1 hx.2 (c := y)
  obtain ⟨hy1l, hy1r⟩ := mul_endpts hy.1 hy.2 (c := (a.1 : ℝ))
  obtain ⟨hy2l, hy2r⟩ := mul_endpts hy.1 hy.2 (c := (a.2 : ℝ))
  rw [mul_comm y (a.1 : ℝ)] at hy1l hy1r
  rw [mul_comm y (a.2 : ℝ)] at hy2l hy2r
  refine ⟨(min_le_min (by simpa [mul_comm] using hy1l) (by simpa [mul_comm] using hy2l)).trans hx1,
    hx2.trans (max_le_max (by simpa [mul_comm] using hy1r) (by simpa [mul_comm] using hy2r))⟩

private def ivDiff (u v : Fin 26) (i : Fin 3) : ℤ × ℤ :=
  ivSub' (polyPBoxLo u i, polyPBoxHi u i) (polyPBoxLo v i, polyPBoxHi v i)

private def ivCross (u v : Fin 3 → ℤ × ℤ) (i : Fin 3) : ℤ × ℤ :=
  match i.1 with
  | 0 => ivSub' (ivMul' (u 1) (v 2)) (ivMul' (u 2) (v 1))
  | 1 => ivSub' (ivMul' (u 2) (v 0)) (ivMul' (u 0) (v 2))
  | _ => ivSub' (ivMul' (u 0) (v 1)) (ivMul' (u 1) (v 0))

private def ivDot (u v : Fin 3 → ℤ × ℤ) : ℤ × ℤ :=
  ivAdd' (ivAdd' (ivMul' (u 0) (v 0)) (ivMul' (u 1) (v 1))) (ivMul' (u 2) (v 2))

private def velPairingBox (p₃ c₃ b₃₁ b₃₂ p₄ c₄ b₄₁ b₄₂ : Fin 26) : ℤ × ℤ :=
  let cr₃ := ivCross (ivDiff p₃ b₃₁) (ivDiff p₃ b₃₂)
  let cr₄ := ivCross (ivDiff p₄ b₄₁) (ivDiff p₄ b₄₂)
  let d₃ := ivDot (ivDiff p₃ c₃) cr₃
  let d₄ := ivDot (ivDiff p₄ c₄) cr₄
  let w₃ := fun i ↦ ivMul' (ivDiff p₃ c₃ 2) (cr₃ i)
  let w₄ := fun i ↦ ivMul' (ivDiff p₄ c₄ 2) (cr₄ i)
  let diffW := fun i ↦ ivSub' (ivMul' d₄ (w₃ i)) (ivMul' d₃ (w₄ i))
  ivDot (ivDiff p₃ p₄) diffW

private def velPairingNegBool (p₃ c₃ b₃₁ b₃₂ p₄ c₄ b₄₁ b₄₂ : Fin 26) : Bool :=
  decide ((velPairingBox p₃ c₃ b₃₁ b₃₂ p₄ c₄ b₄₁ b₄₂).2 < 0)

private lemma ivDiff_mem (u v : Fin 26) :
    ∀ i : Fin 3, ((ivDiff u v i).1 : ℝ) ≤ 1000 * (polyPPos u - polyPPos v) i ∧
      1000 * (polyPPos u - polyPPos v) i ≤ ((ivDiff u v i).2 : ℝ) := fun i ↦ by
  simpa only [ivDiff, PiLp.sub_apply, mul_sub] using
    ivSub'_mem (polyPPos_mem_box u i) (polyPPos_mem_box v i)

private lemma ivCross_mem {U V : Fin 3 → ℤ × ℤ} {u v : EuclideanSpace ℝ (Fin 3)} {S : ℝ}
    (hu : ∀ i, ((U i).1 : ℝ) ≤ S * u i ∧ S * u i ≤ ((U i).2 : ℝ))
    (hv : ∀ i, ((V i).1 : ℝ) ≤ S * v i ∧ S * v i ≤ ((V i).2 : ℝ)) (i : Fin 3) :
    ((ivCross U V i).1 : ℝ) ≤ S ^ 2 * cross3 u v i ∧
      S ^ 2 * cross3 u v i ≤ ((ivCross U V i).2 : ℝ) := by
  fin_cases i
  · have h := ivSub'_mem (ivMul'_mem (hu 1) (hv 2)) (ivMul'_mem (hu 2) (hv 1))
    simpa only [ivCross, Fin.zero_eta, cross3, Matrix.cons_val_zero,
      show S * u 1 * (S * v 2) - S * u 2 * (S * v 1) = S ^ 2 * (u 1 * v 2 - u 2 * v 1) by ring]
      using h
  · have h := ivSub'_mem (ivMul'_mem (hu 2) (hv 0)) (ivMul'_mem (hu 0) (hv 2))
    simpa only [ivCross, Fin.mk_one, cross3, Matrix.cons_val_one, Matrix.cons_val_zero,
      show S * u 2 * (S * v 0) - S * u 0 * (S * v 2) = S ^ 2 * (u 2 * v 0 - u 0 * v 2) by ring]
      using h
  · have h := ivSub'_mem (ivMul'_mem (hu 0) (hv 1)) (ivMul'_mem (hu 1) (hv 0))
    simpa only [ivCross, Fin.reduceFinMk, cross3, Matrix.cons_val,
      show S * u 0 * (S * v 1) - S * u 1 * (S * v 0) = S ^ 2 * (u 0 * v 1 - u 1 * v 0) by ring]
      using h

private lemma ivDot_mem {U V : Fin 3 → ℤ × ℤ} {u v : EuclideanSpace ℝ (Fin 3)} {S₁ S₂ : ℝ}
    (hu : ∀ i, ((U i).1 : ℝ) ≤ S₁ * u i ∧ S₁ * u i ≤ ((U i).2 : ℝ))
    (hv : ∀ i, ((V i).1 : ℝ) ≤ S₂ * v i ∧ S₂ * v i ≤ ((V i).2 : ℝ)) :
    ((ivDot U V).1 : ℝ) ≤ (S₁ * S₂) * ⟪u, v⟫_ℝ ∧
      (S₁ * S₂) * ⟪u, v⟫_ℝ ≤ ((ivDot U V).2 : ℝ) := by
  have h := ivAdd'_mem (ivAdd'_mem (ivMul'_mem (hu 0) (hv 0)) (ivMul'_mem (hu 1) (hv 1)))
    (ivMul'_mem (hu 2) (hv 2))
  have heq : (S₁ * S₂) * ⟪u, v⟫_ℝ =
      (S₁ * u 0) * (S₂ * v 0) + (S₁ * u 1) * (S₂ * v 1) + (S₁ * u 2) * (S₂ * v 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rwa [heq]

private lemma inner_vel_ne_zero_of_velPairingNegBool {p₃ c₃ b₃₁ b₃₂ p₄ c₄ b₄₁ b₄₂ : Fin 26}
    {v₃ v₄ : EuclideanSpace ℝ (Fin 3)}
    (hv₃ : HasDerivAt (fun t ↦ polyPFlex t p₃) v₃ 0)
    (hv₄ : HasDerivAt (fun t ↦ polyPFlex t p₄) v₄ 0)
    (hvc₃ : HasDerivAt (fun t ↦ polyPFlex t c₃) !₂[0, 0, 1] 0)
    (hvc₄ : HasDerivAt (fun t ↦ polyPFlex t c₄) !₂[0, 0, 1] 0)
    (hb₃₁ : b₃₁ = 0 ∨ b₃₁ = 1 ∨ b₃₁ = 2 ∨ b₃₁ = 3 ∨ b₃₁ = 9 ∨ b₃₁ = 15)
    (hb₃₂ : b₃₂ = 0 ∨ b₃₂ = 1 ∨ b₃₂ = 2 ∨ b₃₂ = 3 ∨ b₃₂ = 9 ∨ b₃₂ = 15)
    (hb₄₁ : b₄₁ = 0 ∨ b₄₁ = 1 ∨ b₄₁ = 2 ∨ b₄₁ = 3 ∨ b₄₁ = 9 ∨ b₄₁ = 15)
    (hb₄₂ : b₄₂ = 0 ∨ b₄₂ = 1 ∨ b₄₂ = 2 ∨ b₄₂ = 3 ∨ b₄₂ = 9 ∨ b₄₂ = 15)
    (hp₃c : ({p₃, c₃} : Finset (Fin 26)) ∈ polyPComplex)
    (hp₃b₁ : ({p₃, b₃₁} : Finset (Fin 26)) ∈ polyPComplex)
    (hp₃b₂ : ({p₃, b₃₂} : Finset (Fin 26)) ∈ polyPComplex)
    (hp₄c : ({p₄, c₄} : Finset (Fin 26)) ∈ polyPComplex)
    (hp₄b₁ : ({p₄, b₄₁} : Finset (Fin 26)) ∈ polyPComplex)
    (hp₄b₂ : ({p₄, b₄₂} : Finset (Fin 26)) ∈ polyPComplex)
    (hneg : velPairingNegBool p₃ c₃ b₃₁ b₃₂ p₄ c₄ b₄₁ b₄₂ = true) :
    ⟪polyPPos p₃ - polyPPos p₄, v₃ - v₄⟫_ℝ ≠ 0 := by
  have hcr₃ := cramer3_polyPFlex_zero hv₃ hvc₃ hb₃₁ hb₃₂ hp₃c hp₃b₁ hp₃b₂
  have hcr₄ := cramer3_polyPFlex_zero hv₄ hvc₄ hb₄₁ hb₄₂ hp₄c hp₄b₁ hp₄b₂
  have hscale : velDet p₃ c₃ b₃₁ b₃₂ * velDet p₄ c₄ b₄₁ b₄₂ *
      ⟪polyPPos p₃ - polyPPos p₄, v₃ - v₄⟫_ℝ =
      ⟪polyPPos p₃ - polyPPos p₄,
        velDet p₄ c₄ b₄₁ b₄₂ • velScaled p₃ c₃ b₃₁ b₃₂ -
          velDet p₃ c₃ b₃₁ b₃₂ • velScaled p₄ c₄ b₄₁ b₄₂⟫_ℝ := by
    rw [← hcr₃, ← hcr₄, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    ring
  have hdw (p c b₁ b₂ : Fin 26) :
      let cr := ivCross (ivDiff p b₁) (ivDiff p b₂)
      let d := ivDot (ivDiff p c) cr
      ((d.1 : ℝ) ≤ 1000 ^ 3 * velDet p c b₁ b₂ ∧ 1000 ^ 3 * velDet p c b₁ b₂ ≤ (d.2 : ℝ)) ∧
      ∀ i : Fin 3, ((ivMul' (ivDiff p c 2) (cr i)).1 : ℝ) ≤ 1000 ^ 3 * velScaled p c b₁ b₂ i ∧
        1000 ^ 3 * velScaled p c b₁ b₂ i ≤ ((ivMul' (ivDiff p c 2) (cr i)).2 : ℝ) := by
    intro cr d
    have hcr := ivCross_mem (ivDiff_mem p b₁) (ivDiff_mem p b₂)
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa only [d, cr, velDet, show (1000 : ℝ) * 1000 ^ 2 = 1000 ^ 3 by ring] using
        ivDot_mem (ivDiff_mem p c) hcr
    · have hz := ivDiff_mem p c 2; rw [PiLp.sub_apply] at hz
      simpa only [cr, velScaled, PiLp.smul_apply, smul_eq_mul,
        show 1000 * (polyPPos p 2 - polyPPos c 2) * (1000 ^ 2 * cross3 _ _ i) =
          1000 ^ 3 * ((polyPPos p 2 - polyPPos c 2) * cross3 _ _ i) by ring] using
        ivMul'_mem hz (hcr i)
  obtain ⟨hd₃_mem, hw₃_mem⟩ := hdw p₃ c₃ b₃₁ b₃₂
  obtain ⟨hd₄_mem, hw₄_mem⟩ := hdw p₄ c₄ b₄₁ b₄₂
  let cr₃ := ivCross (ivDiff p₃ b₃₁) (ivDiff p₃ b₃₂)
  let cr₄ := ivCross (ivDiff p₄ b₄₁) (ivDiff p₄ b₄₂)
  let diffW : Fin 3 → ℤ × ℤ := fun i ↦
    ivSub' (ivMul' (ivDot (ivDiff p₄ c₄) cr₄) (ivMul' (ivDiff p₃ c₃ 2) (cr₃ i)))
      (ivMul' (ivDot (ivDiff p₃ c₃) cr₃) (ivMul' (ivDiff p₄ c₄ 2) (cr₄ i)))
  have hdiff_mem (i : Fin 3) :
      ((diffW i).1 : ℝ) ≤ 1000 ^ 6 *
          (velDet p₄ c₄ b₄₁ b₄₂ • velScaled p₃ c₃ b₃₁ b₃₂ -
            velDet p₃ c₃ b₃₁ b₃₂ • velScaled p₄ c₄ b₄₁ b₄₂) i ∧
      1000 ^ 6 *
          (velDet p₄ c₄ b₄₁ b₄₂ • velScaled p₃ c₃ b₃₁ b₃₂ -
            velDet p₃ c₃ b₃₁ b₃₂ • velScaled p₄ c₄ b₄₁ b₄₂) i ≤
        ((diffW i).2 : ℝ) := by
    simpa only [diffW, cr₃, cr₄, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      show 1000 ^ 3 * velDet p₄ c₄ b₄₁ b₄₂ * (1000 ^ 3 * velScaled p₃ c₃ b₃₁ b₃₂ i) -
          1000 ^ 3 * velDet p₃ c₃ b₃₁ b₃₂ * (1000 ^ 3 * velScaled p₄ c₄ b₄₁ b₄₂ i) =
        1000 ^ 6 * (velDet p₄ c₄ b₄₁ b₄₂ * velScaled p₃ c₃ b₃₁ b₃₂ i -
          velDet p₃ c₃ b₃₁ b₃₂ * velScaled p₄ c₄ b₄₁ b₄₂ i) by ring] using
      ivSub'_mem (ivMul'_mem hd₄_mem (hw₃_mem i)) (ivMul'_mem hd₃_mem (hw₄_mem i))
  have htot := (ivDot_mem (ivDiff_mem p₃ p₄) hdiff_mem).2
  simp only [velPairingNegBool, decide_eq_true_eq] at hneg
  have hnegR : ((velPairingBox p₃ c₃ b₃₁ b₃₂ p₄ c₄ b₄₁ b₄₂).2 : ℝ) < 0 :=
    Int.cast_lt_zero.mpr hneg
  intro h0
  have hzero : ((1000 : ℝ) * 1000 ^ 6) *
      ⟪polyPPos p₃ - polyPPos p₄,
        velDet p₄ c₄ b₄₁ b₄₂ • velScaled p₃ c₃ b₃₁ b₃₂ -
          velDet p₃ c₃ b₃₁ b₃₂ • velScaled p₄ c₄ b₄₁ b₄₂⟫_ℝ = 0 := by
    rw [← hscale, h0]; ring
  change _ ≤ ((velPairingBox p₃ c₃ b₃₁ b₃₂ p₄ c₄ b₄₁ b₄₂).2 : ℝ) at htot
  linarith

private lemma velSystem3_polyPFlex_zero {p c b₁ b₂ : Fin 26}
    (hvc : HasDerivAt (fun t ↦ polyPFlex t c) !₂[0, 0, 1] 0)
    (hb₁_fix : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 ∨ b₁ = 3 ∨ b₁ = 9 ∨ b₁ = 15)
    (hb₂_fix : b₂ = 0 ∨ b₂ = 1 ∨ b₂ = 2 ∨ b₂ = 3 ∨ b₂ = 9 ∨ b₂ = 15)
    (hcp : ({c, p} : Finset (Fin 26)) ∈ polyPComplex)
    (hb₁p : ({b₁, p} : Finset (Fin 26)) ∈ polyPComplex)
    (hb₂p : ({b₂, p} : Finset (Fin 26)) ∈ polyPComplex) :
    ⟪polyPPos c - polyPPos p,
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - deriv (fun t ↦ polyPFlex t p) 0⟫_ℝ = 0 ∧
    ⟪polyPPos b₁ - polyPPos p, 0 - deriv (fun t ↦ polyPFlex t p) 0⟫_ℝ = 0 ∧
    ⟪polyPPos b₂ - polyPPos p, 0 - deriv (fun t ↦ polyPFlex t p) 0⟫_ℝ = 0 := by
  have hvp := (differentiableAt_polyPFlex_zero p).hasDerivAt
  have h1 := inner_sub_deriv_eq_zero_of_dist_const hvc hvp (eventually_dist_polyPFlex_eq hcp)
  have h2 := inner_sub_deriv_eq_zero_of_dist_const (hasDerivAt_polyPFlex_fixed_zero hb₁_fix) hvp
    (eventually_dist_polyPFlex_eq hb₁p)
  have h3 := inner_sub_deriv_eq_zero_of_dist_const (hasDerivAt_polyPFlex_fixed_zero hb₂_fix) hvp
    (eventually_dist_polyPFlex_eq hb₂p)
  rw [polyPFlex_zero_apply, polyPFlex_zero_apply] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end VelocityIntervalCert

/-! ### 4. Remaining Non-Bricard Orbits and Variation of All $72$ Dihedral Angles -/

section RemainingEdgesAndSynthesis

private lemma edge_dihedralAngle_not_const_of_vel {β : ℝ} (hβ_pos : 0 < β)
    (hβ_le : β ≤ flexRadius) {a b c d : Fin 26} (hed : (a, b, c, d) ∈ polyPEdgeData)
    {vc vd : EuclideanSpace ℝ (Fin 3)}
    (hvc : HasDerivAt (fun t ↦ polyPFlex t c) vc 0)
    (hvd : HasDerivAt (fun t ↦ polyPFlex t d) vd 0)
    (hvel : ⟪polyPPos c - polyPPos d, vc - vd⟫_ℝ ≠ 0) :
    ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
      edgeDihedralAngle polyPComplex (polyPFlex t) {a, b} = θ := by
  obtain ⟨-, -, hcard, -, htc, htd, -⟩ := polyPEdgeData_spec hed
  obtain ⟨hab, hcd, hc, hd⟩ := card_four_ne hcard
  have hnz := sixVol_adj_faces_polyP_ne_zero hed
  have haff_c : AffineIndependent ℝ ![polyPFlex 0 a, polyPFlex 0 b, polyPFlex 0 c] := by
    simpa only [polyPFlex_zero_apply] using affineIndependent_three_of_sixVol_ne_zero hnz
  have haff_d : AffineIndependent ℝ ![polyPFlex 0 a, polyPFlex 0 b, polyPFlex 0 d] := by
    have hnz' : sixVol (polyPPos a) (polyPPos b) (polyPPos d) (polyPPos c) ≠ 0 := by
      rw [sixVol_swap23]; exact neg_ne_zero.mpr hnz
    simpa only [polyPFlex_zero_apply] using affineIndependent_three_of_sixVol_ne_zero hnz'
  obtain ⟨hab_m, hac_m, hbc_m⟩ := edges_mem_polyPComplex_of_mem_polyPTriangles htc
  obtain ⟨-, had_m, hbd_m⟩ := edges_mem_polyPComplex_of_mem_polyPTriangles htd
  have hdist_mem : ∀ {u v : Fin 26}, ({u, v} : Finset (Fin 26)) ∈ polyPComplex →
      ∀ t ∈ Set.Ico 0 β, dist (polyPFlex t u) (polyPFlex t v) =
        dist (polyPFlex 0 u) (polyPFlex 0 v) := fun huv t ht ↦ by
    rw [polyPFlex_zero_apply, polyPFlex_zero_apply]
    exact dist_polyPFlex_eq_of_mem (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_le hβ_le) huv
  have hvel0 : ⟪polyPFlex 0 c - polyPFlex 0 d, vc - vd⟫_ℝ ≠ 0 := by
    simpa only [polyPFlex_zero_apply] using hvel
  have hnc := not_const_dihedralAngle_of_inner_vel_ne_zero hβ_pos (hdist_mem hab_m)
    (hdist_mem hac_m) (hdist_mem hbc_m) (hdist_mem had_m) (hdist_mem hbd_m)
    haff_c haff_d hvc hvd hvel0
  rintro ⟨θ, hθ⟩
  refine hnc ⟨θ, fun t ht ↦ ?_⟩
  rw [← edgeDihedralAngle_polyPComplex_of_two_faces (polyPFlex t) hab hcd hc hd htc htd]
  exact hθ t ht

private lemma inner_rotLIdx_vel_eq_neg {c d : Fin 26} {vc vd : EuclideanSpace ℝ (Fin 3)} :
    ⟪polyPPos (rotLIdx c) - polyPPos (rotLIdx d), (-rotL vc) - (-rotL vd)⟫_ℝ =
      -⟪polyPPos c - polyPPos d, vc - vd⟫_ℝ := by
  rw [← rotL_polyPPos c, ← rotL_polyPPos d, ← map_sub,
    show (-rotL vc) - (-rotL vd) = -rotL (vc - vd) by rw [map_sub]; abel,
    inner_neg_right, rotL.inner_map_map]

private lemma pair_mem_polyPComplex_of_any {u v : Fin 26}
    (hb : (polyPEdgeData.any fun q ↦
      (q.1 == u && q.2.1 == v) || (q.1 == v && q.2.1 == u)) = true) :
    ({u, v} : Finset (Fin 26)) ∈ polyPComplex := by
  obtain ⟨q, hq, hm⟩ := List.any_eq_true.mp hb
  have he := (edges_mem_polyPComplex_of_mem_polyPTriangles (polyPEdgeData_spec hq).2.2.2.2.1).1
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact he
  · rwa [Finset.pair_comm]

/-- At $t = 0$, the velocity vector of $A_2(t)$ (`5`) along $\mathscr{P}(t)$ satisfies the
first-order edge-length orthogonality equations against $C_2$ (`4`, velocity $(0, 0, 1)$),
$T_2$ (`1`, velocity $0$), and $T_1$ (`0`, velocity $0$). -/
theorem velSystem_A2_zero :
    ⟪polyPPos 4 - polyPPos 5,
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - deriv (fun t ↦ polyPFlex t 5) 0⟫_ℝ = 0 ∧
    ⟪polyPPos 1 - polyPPos 5, 0 - deriv (fun t ↦ polyPFlex t 5) 0⟫_ℝ = 0 ∧
    ⟪polyPPos 0 - polyPPos 5, 0 - deriv (fun t ↦ polyPFlex t 5) 0⟫_ℝ = 0 := by
  exact velSystem3_polyPFlex_zero hasDerivAt_polyPFlex_C2_zero (Or.inr (Or.inl rfl)) (Or.inl rfl)
    (pair_mem_polyPComplex_of_any (by decide)) (pair_mem_polyPComplex_of_any (by decide))
    (pair_mem_polyPComplex_of_any (by decide))

/-- At $t = 0$, the velocity vector of $\overline{A}_2(t)$ (`7`) along $\mathscr{P}(t)$ satisfies
the first-order edge-length orthogonality equations against $C_2$ (`4`, velocity $(0, 0, 1)$),
$T_2$ (`1`, velocity $0$), and $T_4$ (`3`, velocity $0$). -/
theorem velSystem_A2b_zero :
    ⟪polyPPos 4 - polyPPos 7,
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - deriv (fun t ↦ polyPFlex t 7) 0⟫_ℝ = 0 ∧
    ⟪polyPPos 1 - polyPPos 7, 0 - deriv (fun t ↦ polyPFlex t 7) 0⟫_ℝ = 0 ∧
    ⟪polyPPos 3 - polyPPos 7, 0 - deriv (fun t ↦ polyPFlex t 7) 0⟫_ℝ = 0 := by
  exact velSystem3_polyPFlex_zero hasDerivAt_polyPFlex_C2_zero (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (pair_mem_polyPComplex_of_any (by decide)) (pair_mem_polyPComplex_of_any (by decide))
    (pair_mem_polyPComplex_of_any (by decide))

private lemma lemma6_vel_cert : velPairingNegBool 5 4 1 0 7 4 1 3 = true := by decide

/-- At $t = 0$, the scalar product of $A_2 - \overline{A}_2$ with the relative initial velocity of
$A_2(t)$ (`5`) and $\overline{A}_2(t)$ (`7`) along $\mathscr{P}(t)$ is nonzero. -/
theorem inner_vel_A2_A2b_ne_zero :
    ⟪polyPPos 5 - polyPPos 7,
      deriv (fun t ↦ polyPFlex t 5) 0 - deriv (fun t ↦ polyPFlex t 7) 0⟫_ℝ ≠ 0 := by
  exact inner_vel_ne_zero_of_velPairingNegBool
    (differentiableAt_polyPFlex_zero 5).hasDerivAt (differentiableAt_polyPFlex_zero 7).hasDerivAt
    hasDerivAt_polyPFlex_C2_zero hasDerivAt_polyPFlex_C2_zero
    (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (pair_mem_polyPComplex_of_any (by decide)) (pair_mem_polyPComplex_of_any (by decide))
    (pair_mem_polyPComplex_of_any (by decide)) (pair_mem_polyPComplex_of_any (by decide))
    (pair_mem_polyPComplex_of_any (by decide)) (pair_mem_polyPComplex_of_any (by decide))
    lemma6_vel_cert

/-- By $L$-symmetry of $\mathscr{P}(t)$, the initial velocity pairing across $\overline{B}_1$ (`8`)
and $B_1$ (`6`) equals the negative of the initial velocity pairing across $A_2$ (`5`) and
$\overline{A}_2$ (`7`). -/
theorem inner_vel_B1b_B1_eq_neg :
    ⟪polyPPos 8 - polyPPos 6,
      deriv (fun t ↦ polyPFlex t 8) 0 - deriv (fun t ↦ polyPFlex t 6) 0⟫_ℝ =
    -⟪polyPPos 5 - polyPPos 7,
      deriv (fun t ↦ polyPFlex t 5) 0 - deriv (fun t ↦ polyPFlex t 7) 0⟫_ℝ := by
  have hw8 : HasDerivAt (fun t ↦ polyPFlex t 8) (-rotL (deriv (fun t ↦ polyPFlex t 5) 0)) 0 := by
    simpa [show rotLIdx 5 = 8 by decide] using
      hasDerivAt_polyPFlex_rotLIdx_zero (differentiableAt_polyPFlex_zero 5).hasDerivAt
  have hw6 : HasDerivAt (fun t ↦ polyPFlex t 6) (-rotL (deriv (fun t ↦ polyPFlex t 7) 0)) 0 := by
    simpa [show rotLIdx 7 = 6 by decide] using
      hasDerivAt_polyPFlex_rotLIdx_zero (differentiableAt_polyPFlex_zero 7).hasDerivAt
  have heq := inner_rotLIdx_vel_eq_neg (c := 5) (d := 7)
    (vc := deriv (fun t ↦ polyPFlex t 5) 0) (vd := deriv (fun t ↦ polyPFlex t 7) 0)
  rw [show rotLIdx 5 = 8 by decide, show rotLIdx 7 = 6 by decide] at heq
  rwa [hw8.deriv, hw6.deriv]

/-- On any interval $[0, \beta)$ with $0 < \beta \le \mathrm{flexRadius}$, the dihedral angles of
$\mathscr{P}(t)$ at the edges $C_2(t) T_2$ (`{1, 4}`) and $C_2(t) T_3$ (`{2, 4}`) are not
constant. -/
theorem lemma6_edges_C2_T2_and_C2_T3 {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ flexRadius) :
    (¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
      edgeDihedralAngle polyPComplex (polyPFlex t) {1, 4} = θ) ∧
    (¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
      edgeDihedralAngle polyPComplex (polyPFlex t) {2, 4} = θ) := by
  have hed14 : ((1 : Fin 26), 4, 5, 7) ∈ polyPEdgeData := by decide
  have hed24 : ((2 : Fin 26), 4, 6, 8) ∈ polyPEdgeData := by decide
  have hc14 := edge_dihedralAngle_not_const_of_vel hβ_pos hβ_le hed14
    (differentiableAt_polyPFlex_zero 5).hasDerivAt (differentiableAt_polyPFlex_zero 7).hasDerivAt
    inner_vel_A2_A2b_ne_zero
  have hvel_6_8 : ⟪polyPPos 6 - polyPPos 8,
      deriv (fun t ↦ polyPFlex t 6) 0 - deriv (fun t ↦ polyPFlex t 8) 0⟫_ℝ ≠ 0 := by
    rw [← neg_sub (polyPPos 8) (polyPPos 6),
      ← neg_sub (deriv (fun t ↦ polyPFlex t 8) 0) (deriv (fun t ↦ polyPFlex t 6) 0),
      inner_neg_left, inner_neg_right, neg_neg, inner_vel_B1b_B1_eq_neg]
    exact neg_ne_zero.mpr inner_vel_A2_A2b_ne_zero
  have hc24 := edge_dihedralAngle_not_const_of_vel hβ_pos hβ_le hed24
    (differentiableAt_polyPFlex_zero 6).hasDerivAt (differentiableAt_polyPFlex_zero 8).hasDerivAt
    hvel_6_8
  exact ⟨hc14, hc24⟩

/-- For every $0 < \beta \le \mathrm{flexRadius}$, all $8$ edges $e$ in `lemma6Edges` (the
$K$-orbit of $C_2 T_2$ and $C_2 T_3$) have nonconstant dihedral angles on $[0, \beta)$ along
$\mathscr{P}(t)$. -/
theorem lemma6Edges_dihedralAngle_not_const {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ flexRadius)
    {e : Finset (Fin 26)} (he : e ∈ lemma6Edges) :
    ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β, edgeDihedralAngle polyPComplex (polyPFlex t) e = θ := by
  have he' : e ∈ lemma6BaseEdges.biUnion (fun e₀ ↦
      (Finset.univ : Finset (Fin 4)).image fun k ↦ e₀.image (rotKIdx^[k.1])) := he
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, lemma6BaseEdges_def,
    Finset.mem_insert, Finset.mem_singleton] at he'
  obtain ⟨hc14, hc24⟩ := lemma6_edges_C2_T2_and_C2_T3 hβ_pos hβ_le
  have he14 : ({1, 4} : Finset (Fin 26)) ∈ polyPEdges :=
    (polyPEdgeData_spec (show ((1 : Fin 26), 4, 5, 7) ∈ polyPEdgeData by decide)).2.2.2.1
  have he24 : ({2, 4} : Finset (Fin 26)) ∈ polyPEdges :=
    (polyPEdgeData_spec (show ((2 : Fin 26), 4, 6, 8) ∈ polyPEdgeData by decide)).2.2.2.1
  obtain ⟨e₀, rfl | rfl, k, rfl⟩ := he'
  · exact not_const_image_rotKIdx_iter k.1 he14 hc14
  · exact not_const_image_rotKIdx_iter k.1 he24 hc24

private lemma rotK_unit_z : rotK !₂[0, 0, 1] = !₂[0, 0, 1] := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_polyPFlex_21_zero :
    HasDerivAt (fun t ↦ polyPFlex t 21) !₂[0, 0, 1] 0 := by
  have h10 : HasDerivAt (fun t ↦ polyPFlex t 10) !₂[0, 0, 1] 0 := by
    simpa [show rotKIdx 4 = 10 by decide, rotK_unit_z] using
      hasDerivAt_polyPFlex_rotKIdx_zero hasDerivAt_polyPFlex_C2_zero
  have h16 : HasDerivAt (fun t ↦ polyPFlex t 16) !₂[0, 0, 1] 0 := by
    simpa [show rotKIdx 10 = 16 by decide, rotK_unit_z] using
      hasDerivAt_polyPFlex_rotKIdx_zero h10
  simpa [show rotKIdx 16 = 21 by decide, rotK_unit_z] using
    hasDerivAt_polyPFlex_rotKIdx_zero h16

private lemma lemma7_vel_cert : velPairingNegBool 6 4 0 2 22 21 0 2 = true := by decide

/-- At $t = 0$, the scalar product of $B_1 - A'''_2$ with the relative initial velocity of
$B_1(t)$ (`6`) and $A'''_2(t)$ (`22`) along $\mathscr{P}(t)$ is nonzero. -/
theorem inner_vel_B1_A2Copy3_ne_zero :
    ⟪polyPPos 6 - polyPPos 22,
      deriv (fun t ↦ polyPFlex t 6) 0 - deriv (fun t ↦ polyPFlex t 22) 0⟫_ℝ ≠ 0 := by
  exact inner_vel_ne_zero_of_velPairingNegBool
    (differentiableAt_polyPFlex_zero 6).hasDerivAt (differentiableAt_polyPFlex_zero 22).hasDerivAt
    hasDerivAt_polyPFlex_C2_zero hasDerivAt_polyPFlex_21_zero
    (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
    (pair_mem_polyPComplex_of_any (by decide)) (pair_mem_polyPComplex_of_any (by decide))
    (pair_mem_polyPComplex_of_any (by decide)) (pair_mem_polyPComplex_of_any (by decide))
    (pair_mem_polyPComplex_of_any (by decide)) (pair_mem_polyPComplex_of_any (by decide))
    lemma7_vel_cert

/-- On any interval $[0, \beta)$ with $0 < \beta \le \mathrm{flexRadius}$, the dihedral angles of
$\mathscr{P}(t)$ at the edges $T_1 T_3$ (`{0, 2}`) and $T_2 T_4$ (`{1, 3}`) are not constant. -/
theorem lemma7_edges_T1_T3_and_T2_T4 {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ flexRadius) :
    (¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
      edgeDihedralAngle polyPComplex (polyPFlex t) {0, 2} = θ) ∧
    (¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
      edgeDihedralAngle polyPComplex (polyPFlex t) {1, 3} = θ) := by
  have hed02 : ((0 : Fin 26), 2, 6, 22) ∈ polyPEdgeData := by decide
  have hed13 : ((1 : Fin 26), 3, 7, 14) ∈ polyPEdgeData := by decide
  have hv6 := (differentiableAt_polyPFlex_zero 6).hasDerivAt
  have hv22 := (differentiableAt_polyPFlex_zero 22).hasDerivAt
  have hc02 := edge_dihedralAngle_not_const_of_vel hβ_pos hβ_le hed02 hv6 hv22
    inner_vel_B1_A2Copy3_ne_zero
  have hw7 : HasDerivAt (fun t ↦ polyPFlex t 7) (-rotL (deriv (fun t ↦ polyPFlex t 6) 0)) 0 := by
    simpa [show rotLIdx 6 = 7 by decide] using hasDerivAt_polyPFlex_rotLIdx_zero hv6
  have hw14 : HasDerivAt (fun t ↦ polyPFlex t 14)
      (-rotL (deriv (fun t ↦ polyPFlex t 22) 0)) 0 := by
    simpa [show rotLIdx 22 = 14 by decide] using hasDerivAt_polyPFlex_rotLIdx_zero hv22
  have hvel_7_14 : ⟪polyPPos 7 - polyPPos 14,
      (-rotL (deriv (fun t ↦ polyPFlex t 6) 0)) -
        (-rotL (deriv (fun t ↦ polyPFlex t 22) 0))⟫_ℝ ≠ 0 := by
    have heq := inner_rotLIdx_vel_eq_neg (c := 6) (d := 22)
      (vc := deriv (fun t ↦ polyPFlex t 6) 0) (vd := deriv (fun t ↦ polyPFlex t 22) 0)
    rw [show rotLIdx 6 = 7 by decide, show rotLIdx 22 = 14 by decide] at heq
    rw [heq]
    exact neg_ne_zero.mpr inner_vel_B1_A2Copy3_ne_zero
  have hc13 := edge_dihedralAngle_not_const_of_vel hβ_pos hβ_le hed13 hw7 hw14 hvel_7_14
  exact ⟨hc02, hc13⟩

/-- For every $0 < \beta \le \mathrm{flexRadius}$, all $8$ edges $e$ in `lemma7Edges` (the
$K$-orbit of $T_1 T_3$ and $T_2 T_4$) have nonconstant dihedral angles on $[0, \beta)$ along
$\mathscr{P}(t)$. -/
theorem lemma7Edges_dihedralAngle_not_const {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ flexRadius)
    {e : Finset (Fin 26)} (he : e ∈ lemma7Edges) :
    ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β, edgeDihedralAngle polyPComplex (polyPFlex t) e = θ := by
  have he' : e ∈ lemma7BaseEdges.biUnion (fun e₀ ↦
      (Finset.univ : Finset (Fin 4)).image fun k ↦ e₀.image (rotKIdx^[k.1])) := he
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, lemma7BaseEdges_def,
    Finset.mem_insert, Finset.mem_singleton] at he'
  obtain ⟨hc02, hc13⟩ := lemma7_edges_T1_T3_and_T2_T4 hβ_pos hβ_le
  have he02 : ({0, 2} : Finset (Fin 26)) ∈ polyPEdges :=
    (polyPEdgeData_spec (show ((0 : Fin 26), 2, 6, 22) ∈ polyPEdgeData by decide)).2.2.2.1
  have he13 : ({1, 3} : Finset (Fin 26)) ∈ polyPEdges :=
    (polyPEdgeData_spec (show ((1 : Fin 26), 3, 7, 14) ∈ polyPEdgeData by decide)).2.2.2.1
  obtain ⟨e₀, rfl | rfl, k, rfl⟩ := he'
  · exact not_const_image_rotKIdx_iter k.1 he02 hc02
  · exact not_const_image_rotKIdx_iter k.1 he13 hc13

/-- Along the special flex $\mathscr{P}(t)$, every one of the $72$ edges $e$ in `polyPEdges` of
$\mathscr{P}$ has a nonconstant dihedral angle on $[0, \beta)$ for all
$0 < \beta \le \mathrm{flexRadius}$. -/
theorem polyP_all_dihedralAngles_change {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ flexRadius)
    {e : Finset (Fin 26)} (he : e ∈ polyPEdges) :
    ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β, edgeDihedralAngle polyPComplex (polyPFlex t) e = θ := by
  rcases mem_polyPEdges_trichotomy he with hb | h6 | h7
  · exact bricardEdges_dihedralAngle_not_const hβ_pos hβ_le hb
  · exact lemma6Edges_dihedralAngle_not_const hβ_pos hβ_le h6
  · exact lemma7Edges_dihedralAngle_not_const hβ_pos hβ_le h7

end RemainingEdgesAndSynthesis

end FlexibleDihedralAngles
