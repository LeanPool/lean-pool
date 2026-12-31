/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcCntC
public import LeanPool.MandelbrotLocalConnectivity.ArcCntB

/-!
# Counting disjoint arcs, part D: from circles with a forbidden point to two marked points

`count_inn`: the count of `SCov.ArcFor` with `T n = 3 n + 3`, for surfaces with an interior in the
sense of `Inn`. The arcs are pushed into the collars of `C`, `C'` and joined there to one
point of each collar by disjoint segments that avoid the radius of the forbidden point; then
everything is pushed off the other boundary components, and `count_pts` applies.
-/

@[expose] public section

open Set Filter Topology Function
open scoped unitInterval

noncomputable section
namespace MLC.ArcCnt
open MLC.SCov MLC.RectF

/-- the fundamental group of the interior has as many generators -/
lemma Inn.gen {Y : Type} [TopologicalSpace Y] {Yo : Set Y} (h : Inn Y Yo) {n : ℕ}
    (hG : Gen n Y) : Gen n Yo := by
  classical
  obtain ⟨_, y, s, hs, hs'⟩ := hG
  have := h.pc
  obtain ⟨x⟩ : Nonempty Yo := inferInstance
  let e : FundamentalGroup Y y ≃* FundamentalGroup Yo x :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (x : Y)).trans
      (MulEquiv.ofBijective _ (h.bij x)).symm
  refine ⟨this, x, s.image e, Finset.card_image_le.trans hs, ?_⟩
  have h1 := congrArg (Subgroup.map e.toMonoidHom) hs'
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.2 e.surjective] at h1
  rw [Finset.coe_image]; exact h1

/-! ## 1. The segments -/

section
variable {Y : Type} [TopologicalSpace Y]

/-- the heights of the segments -/
def ht (u : I) : Ico (0 : ℝ) 1 := ⟨1 / 8 + u / 8, by linarith [u.property.1],
    by linarith [u.property.2]⟩

/-- the segment from the point `(1/2, 1/8)` of the collar to `(s, 1/4)` -/
def seg (C : Col Y) (s : ℝ) : Path (C.E (1 / 2, ht 0)) (C.E (s, ht 1))
    where
  toFun u := C.E ((1 - u) / 2 + u * s, ht u)
  continuous_toFun :=
    C.cont.comp
      ((by fun_prop : Continuous fun u : I => (1 - (u : ℝ)) / 2 + u * s).prodMk
        (by unfold ht; fun_prop))
  source' := by simp
  target' := by simp

lemma seg_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (u : I) :
    (1 - (u : ℝ)) / 2 + u * s ∈ Ioo (0 : ℝ) 1 :=
  by
  have h1 := u.property.1; have h2 := u.property.2
  constructor
  · rcases h1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos h hs.1]
  · rcases h1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos h (sub_pos.2 hs.2)]

lemma seg_strip (C : Col Y) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (u : I) :
    seg C s u ∈ strip C :=
  ⟨_, ⟨seg_mem hs u, trivial⟩, rfl⟩

lemma seg_eq (C : Col Y) {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    {u u' : I} (h : seg C s u = seg C s' u') : u = u' ∧ (s = s' ∨ u = 0) :=
  by
  obtain ⟨h1, h2⟩ := strip_inj C (seg_mem hs u) (seg_mem hs' u') h
  have h3 : (1 : ℝ) / 8 + u / 8 = 1 / 8 + u' / 8 := congrArg Subtype.val h2
  obtain rfl : u = u' := Subtype.ext (by linarith)
  refine ⟨rfl, ?_⟩
  have h4 : (u : ℝ) * (s - s') = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h4 with h | h
  · exact .inr (Subtype.ext h)
  · exact .inl (sub_eq_zero.1 h)

lemma seg_push (C : Col Y) {s : ℝ} {u : I} {y z : Y}
    (hz : ∀ s r, z = C.E (s, r) → 1 / 4 ≤ (r : ℝ) ∧ ((r : ℝ) = 1 / 4 → y ∈ range C.c))
    (h : z = seg C s u) : u = 1 ∧ y ∈ range C.c :=
  by
  obtain ⟨h1, h2⟩ := hz _ _ h
  have h3 : (ht u : ℝ) = 1 / 8 + u / 8 := rfl
  have h4 : (u : ℝ) = 1 := by linarith [u.property.2]
  exact ⟨Subtype.ext h4, h2 (by rw [h3, h4]; norm_num)⟩

end

/-! ## 2. The count -/

/-- the count, for circles with disjoint collars -/
theorem count_inn0 (hA : ArcBound) (hP : PunctRank) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] {Yo : Set Y} (h : Inn Y Yo) {n : ℕ} (hG : Gen n Y) (C C' : Col Y)
    (hd : Disjoint (range C.E) (range C'.E)) (N : ℕ) (a : Fin N → I → Y)
    (ha : ∀ i, Continuous (a i) ∧ Injective (a i) ∧ a i 0 ∈ C.o ∧ a i 1 ∈ C'.o ∧ ∀ y ∈ Ioo (0 : I)
        1, a i y ∉ range C.c ∧ a i y ∉ range C'.c)
    (hne : ∀ i j, i ≠ j → Disjoint (range (a i)) (range (a j)) ∧ ¬ Hom univ C.o C'.o (a i) (a j))
        : N ≤ 3 * n + 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨Ψ, p1, p2, p3, p3', p4, p5, p5'⟩ := exists_push2 C C' hd
  choose s hs hs0 using fun i => (ha i).2.2.1
  choose s' hs' hs0' using fun i => (ha i).2.2.2.1
  have hz : pI 1 z0 = ht 1 := Subtype.ext (by norm_num [pI, pf, z0, ht])
  have hcE : ∀ D : Col Y, range D.c ⊆ range D.E := by rintro D _ ⟨s, rfl⟩; exact ⟨_, rfl⟩
  have hcc : ∀ y, y ∈ range C.c → y ∉ range C'.c := fun y h1 h2 => disjoint_left.1 hd (hcE _ h1)
      (hcE _ h2)
  have hoc : ∀ D : Col Y, D.o ⊆ range D.c := fun D => image_subset_range _ _
  let m : ∀ i, Path (C.E (s i, ht 1)) (C'.E (s' i, ht 1)) := fun i =>
    ⟨⟨fun u => Ψ (1, a i u), p1.comp (continuous_const.prodMk (ha
      i).1)⟩, by change Ψ (1, a i 0) = _; rw [← hs0 i, Col.c, p3, hz],
      by change Ψ (1, a i 1) = _; rw [← hs0' i, Col.c, p3', hz]⟩
  have hm : ∀ i u, m i u = Ψ (1, a i u) := fun i u => rfl
  let c : ∀ i, Path (C.E (1 / 2, ht 0)) (C'.E (1 / 2, ht 0)) := fun i => ((seg C (s i)).trans (m
      i)).trans (seg C' (s' i)).symm
  -- the values of the three pieces
  have ij : ∀ i j u v, a i u = a j v → i = j ∧ u = v := fun i j u v e => by
    by_cases hij : i = j
    · subst hij; exact ⟨rfl, (ha i).2.1 e⟩
    · exact absurd ⟨v, e.symm⟩ (disjoint_left.1 (hne i j hij).1 ⟨u, rfl⟩)
  have v1 : ∀ i j u v, seg C (s i) u = seg C (s j) v → u = v ∧ (i = j ∨ u = 0) :=
      fun i j u v e => by
    obtain ⟨h1, h2⟩ := seg_eq C (hs i) (hs j) e
    exact ⟨h1, h2.imp_left fun h => (ij i j 0 0 (by rw [← hs0, ← hs0, h])).1⟩
  have v1' : ∀ i j u v, seg C' (s' i) u = seg C' (s' j) v → u = v ∧ (i = j ∨ u = 0) :=
      fun i j u v e => by
    obtain ⟨h1, h2⟩ := seg_eq C' (hs' i) (hs' j) e
    exact ⟨h1, h2.imp_left fun h => (ij i j 1 1 (by rw [← hs0', ← hs0', h])).1⟩
  have v2 : ∀ i j u v, m j v = seg C (s i) u → u = 1 ∧ v = 0 ∧ i = j := fun i j u v e => by
    obtain ⟨rfl, h2⟩ := seg_push C (p5 (a j v)) e
    have h3 : v = 0 := by
      rcases unit_cases v with h | rfl | h
      · exact h
      · exact absurd (hoc _ (ha j).2.2.2.1) (hcc _ h2)
      · exact absurd h2 ((ha j).2.2.2.2 v h).1
    subst h3
    rw [(m j).source, ← (seg C (s j)).target] at e
    exact ⟨rfl, rfl, ((v1 j i 1 1 e).2.resolve_right one_ne_zero).symm⟩
  have v2' : ∀ i j u v, m j v = seg C' (s' i) u → u = 1 ∧ v = 1 ∧ i = j := fun i j u v e => by
    obtain ⟨rfl, h2⟩ := seg_push C' (p5' (a j v)) e
    have h3 : v = 1 := by
      rcases unit_cases v with rfl | h | h
      · exact absurd h2 (hcc _ (hoc _ (ha j).2.2.1))
      · exact h
      · exact absurd h2 ((ha j).2.2.2.2 v h).2
    subst h3
    rw [(m j).target, ← (seg C' (s' j)).target] at e
    exact ⟨rfl, rfl, ((v1' j i 1 1 e).2.resolve_right one_ne_zero).symm⟩
  have v3 : ∀ i j u v, seg C (s i) u ≠ seg C' (s' j) v := fun i j u v e => disjoint_left.1 hd ⟨_,
      rfl⟩ ⟨_, e.symm⟩
  have v4 : ∀ i j u v, m i u = m j v → i = j ∧ u = v := fun i j u v e => ij i j u v (p4 1 e)
  have o1 : ((1 : I) : ℝ) = 1 := rfl
  have o0 : ((0 : I) : ℝ) = 0 := rfl
  -- the joined arcs meet only at their ends
  have key : ∀ i j t t', c i t = c j t' → (i = j ∧ t = t') ∨ (t = 0 ∧ t' = 0) ∨ (t = 1 ∧ t' = 1)
      := fun i j t t' e => by
    have sy : ∀ (i : Fin N) (u : I), (seg C' (s' i)).symm u = seg C' (s' i) (unitInterval.symm u)
        := fun i u => rfl
    have sv : ∀ u : I, (unitInterval.symm u : ℝ) = 1 - u := fun u => rfl
    rcases pieces (seg C (s i)) (m i) (seg C' (s' i)).symm t with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩ | ⟨u,
        h1, h2⟩ <;>
      rcases pieces (seg C (s j)) (m j) (seg C' (s' j)).symm t' with ⟨v, k1, k2⟩ | ⟨v, k1, k2⟩
          | ⟨v, k1, k2⟩ <;>
      have e' := (h1.symm.trans e).trans k1
    · obtain ⟨rfl, h | rfl⟩ := v1 i j u v e'
      · exact .inl ⟨h, Subtype.ext (h2.trans k2.symm)⟩
      · exact .inr (.inl ⟨Subtype.ext (by rw [h2, o0]; norm_num), Subtype.ext (by
          rw [k2, o0]; norm_num)⟩)
    · obtain ⟨rfl, rfl, h⟩ := v2 i j u v e'.symm
      exact .inl ⟨h, Subtype.ext (by rw [h2, k2, o1, o0]; norm_num)⟩
    · exact absurd e' (v3 _ _ _ _)
    · obtain ⟨rfl, rfl, h⟩ := v2 j i v u e'
      exact .inl ⟨h.symm, Subtype.ext (by rw [h2, k2, o1, o0]; norm_num)⟩
    · obtain ⟨h, rfl⟩ := v4 i j u v e'
      exact .inl ⟨h, Subtype.ext (h2.trans k2.symm)⟩
    · rw [sy] at e'
      obtain ⟨h3, rfl, h⟩ := v2' j i _ u e'
      have h4 := congrArg Subtype.val h3
      rw [sv, o1] at h4
      exact .inl ⟨h.symm, Subtype.ext (by rw [h2, k2, o1]; linarith)⟩
    · exact absurd e'.symm (v3 _ _ _ _)
    · rw [sy] at e'
      obtain ⟨h3, rfl, h⟩ := v2' i j _ v e'.symm
      have h4 := congrArg Subtype.val h3
      rw [sv, o1] at h4
      exact .inl ⟨h, Subtype.ext (by rw [h2, k2, o1]; linarith)⟩
    · rw [sy, sy] at e'
      obtain ⟨h3, h⟩ := v1' i j _ _ e'
      have h4 := congrArg Subtype.val h3
      rw [sv, sv] at h4
      rcases h with h | h
      · exact .inl ⟨h, Subtype.ext (by rw [h2, k2]; linarith)⟩
      · have h5 := congrArg Subtype.val h
        rw [sv, o0] at h5
        exact .inr (.inr ⟨Subtype.ext (by rw [h2, o1]; linarith), Subtype.ext (by
            rw [k2, o1]; linarith)⟩)
  -- off the boundary
  obtain ⟨G, g1, g2, -, g4, g5⟩ := h.psh (⋃ i, range (c i)) (isCompact_iUnion fun i =>
      isCompact_range (c i).continuous)
  have hK : ∀ i t, G (1, c i t) ∈ Yo := fun i t => g4 _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  let i₀ : Fin N := ⟨0, hN⟩
  have hp : G (1, C.E (1 / 2, ht 0)) ∈ Yo := by have := hK i₀ 0; rwa [(c i₀).source] at this
  have hp' : G (1, C'.E (1 / 2, ht 0)) ∈ Yo := by have := hK i₀ 1; rwa [(c i₀).target] at this
  let b : ∀ i, Path (⟨_, hp⟩ : Yo) ⟨_, hp'⟩ := fun i => ⟨⟨fun t => ⟨G (1, c i t), hK i t⟩,
      (g1.comp (continuous_const.prodMk (c i).continuous)).subtype_mk _⟩,
    Subtype.ext (congrArg (fun y => G (1, y)) (c i).source), Subtype.ext (congrArg (fun y => G (1,
        y)) (c i).target)⟩
  refine count_pts hA hP h.hyp (h.gen hG) (fun e => ?_) N b (fun i t t' e => ?_) (fun i j hij t t'
      e => ?_) fun i j hij hH => (hne i j hij).2 ?_
  · have := g5 (congrArg Subtype.val e)
    exact disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, this.symm⟩
  · rcases key i i t t' (g5 (congrArg Subtype.val e)) with ⟨-, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, rfl, rfl]
  · exact (key i j t t' (g5 (congrArg Subtype.val e))).resolve_left fun h => hij h.1
  · have h1 : (c i).Homotopic (c j) := iso_cancel g1 g2 (d := (b i).map continuous_subtypeVal)
      (d' := (b j).map continuous_subtypeVal) (fun _ => rfl) (fun _ => rfl)
      (hH.map ⟨Subtype.val, continuous_subtypeVal⟩)
    have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have h3 : ∀ i, Hom univ (strip C) (strip C') (c i) (m i) := fun i => sand _ _ _ (seg_strip C
        (hs i)) fun u => seg_strip C' (hs' i) _
    have h4 : ∀ i, Hom univ (strip C) (strip C') (a i) (m i) := fun i => by
      have := Hom.of_map (S := univ) (B := strip C) (B' := strip C') (H := fun z => Ψ (z.1,
          a i z.2)) (p1.comp (continuous_fst.prodMk ((ha i).1.comp continuous_snd)))
          (fun _ => trivial)
        (fun t => by dsimp only; rw [← hs0 i, Col.c, p3]; exact ⟨_, ⟨hs i, trivial⟩, rfl⟩)
            (fun t => by dsimp only; rw [← hs0' i, Col.c, p3']; exact ⟨_, ⟨hs' i, trivial⟩, rfl⟩)
      simp only [p2] at this; exact this
    have h5 : Hom univ (strip C) (strip C') (c i) (c j) := of_htp h1 ⟨_, ⟨h2, trivial⟩, rfl⟩ ⟨_,
        ⟨h2, trivial⟩, rfl⟩
    exact slide ((h4 i).trans ((h3 i).symm.trans (h5.trans ((h3 j).trans (h4 j).symm))))
        (ha i).2.2.1 (ha i).2.2.2.1 (ha j).2.2.1 (ha j).2.2.2.1

/-- **The count on a surface with an interior.** -/
theorem count_inn (hA : ArcBound) (hP : PunctRank) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] {Yo : Set Y} (h : Inn Y Yo) {n : ℕ}
    (hG : Gen n Y) (C C' : Col Y) (hd : Disjoint (range C.c) (range C'.c)) (N : ℕ)
    (a : Fin N → I → Y)
    (ha :
      ∀ i,
        Continuous (a i) ∧
          Injective (a i) ∧
            a i 0 ∈ C.o ∧
              a i 1 ∈ C'.o ∧ ∀ y ∈ Ioo (0 : I) 1, a i y ∉ range C.c ∧ a i y ∉ range C'.c)
    (hne :
      ∀ i j,
        i ≠ j → Disjoint (range (a i)) (range (a j)) ∧ ¬Hom univ C.o C'.o (a i) (a j)) :
    N ≤ 3 * n + 3 := by
  obtain ⟨D, D', h1, h2, h3⟩ := exists_disj C C' hd
  have e1 : D.o = C.o := by rw [Col.o, Col.o, h1]
  have e2 : D'.o = C'.o := by rw [Col.o, Col.o, h2]
  exact
    count_inn0 hA hP h hG D D' h3 N a (by rw [e1, e2, h1, h2]; exact ha)
      (by rw [e1, e2]; exact hne)

end MLC.ArcCnt
