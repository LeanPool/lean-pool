/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcI
public import LeanPool.MandelbrotLocalConnectivity.GrC
public import LeanPool.MandelbrotLocalConnectivity.GrD

/-! # The star of an arc

`notes-review/AL-blueprint-B.md`, package T11: **`starStrip`** (an aligned arc between two flowers
has exactly one star).

*Existence* (`starPath_of_adj`): at a center `z` that faces both flowers of the arc `e`, the two
arms (`Gr.arm`) have lifts to the two strips. In the strip of `e.e`, the points over `z` from the
lower line have the words `g e^m`, those from the interval of `e` the words `g w f^n`, with `w =
e^m f^n` the word of the arc. So one point is in both sets.
*Uniqueness* (`adj_of_star`): a star path shows that its center faces both flowers; then `coStar`.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.CanonProof
open MLC.CoverFacts (convex_S)

noncomputable section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U : Set ℂ} {C : ZMod p → Set ℂ} {Θ : ℂ → ℂ}
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {s : ZMod p → Pt p q}
variable (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
  (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j))

omit [NeZero q] in
include M hA in
/-- a curve from the lower line of the strip of `j` starts at the flower `j` -/
lemma joins_start {j : ZMod p} {γ g : ℝ → ℂ} (hγ : ContinuousWithinAt γ (Ioi 0) 0)
    (g2 : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ S (h j) ∧ P j (g t) = γ t)
    (g3 : Tendsto (fun t => (g t).im) (𝓝[>] 0) (𝓝 0)) : γ 0 ∈ C j :=
  by
  by_contra hn
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys M hA
  obtain ⟨O, hO, O', hO', hd⟩ :=
    Filter.disjoint_iff.1 ((M.holes.compact j).disjoint_nhdsSet_nhds hn)
  obtain ⟨ε, h1, h2⟩ := (Sy.af (some j)).low O hO
  obtain ⟨t, h3, h4, h5⟩ :=
    ((g3.eventually_lt_const h1).and
        ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and
          (hγ.eventually hO'))).exists
  exact disjoint_left.1 hd ((g2 t h4).2 ▸ h2 _ (g2 t h4).1 h3) h5

include N M in
/-- the arm of a star, in the disk -/
lemma arm_disk {z : ℂ} (hz : z ∈ Z) {j : ZMod p} (hj : Gr.Adj r a θ Z z j) :
    ∃ β : ℝ → ℂ,
      ContinuousOn β (Icc 0 1) ∧
        β 0 ∈ C j ∧
          (∀ t ∈ Ioc (0 : ℝ) 1, β t ∈ U \ ⋃ i, C i) ∧
            (∀ t ∈ Ioc (0 : ℝ) 1, ∀ l, On r θ l (Θ (β t)) → fl l = j) ∧
              Θ (β 1) = z ∧ ∀ t ∈ Ioo (0 : ℝ) 1, Θ (β t) ∉ Gr.Stars r Z :=
  by
  obtain ⟨Λ, l1, l2, l3⟩ := M.exists_inv
  obtain ⟨k, γ, rfl, g1, g2, -, g4, g5⟩ := Gr.arm N hj
  have hc : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i, γ t ∉ K i := fun t ht i hi =>
    by
    rcases ht.2.eq_or_lt with rfl | h
    · exact N.z_off z hz i (g4 ▸ hi)
    · exact (g5 t ⟨ht.1, h⟩).2 (Ga.mem_flw.2 ⟨i, Gr.cell_petal N (g5 t ⟨ht.1, h⟩).1 hi, hi⟩)
  refine
    ⟨fun t => Λ (γ t), l1.comp_continuousOn g1,
      M.mem_of (l2 _).1 (by rw [(l2 _).2]; exact g2), fun t ht => ⟨(l2 _).1, fun h1 => ?_⟩,
      fun t ht l hl => ?_, by rw [(l2 _).2, g4], fun t ht => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    obtain ⟨l, -, hl⟩ := M.petal hi
    rw [(l2 _).2] at hl; exact hc t ht l hl
  · rw [(l2 _).2] at hl
    rcases ht.2.eq_or_lt with rfl | h
    · obtain ⟨u, hu, e⟩ := hl
      exact absurd (e ▸ g4 ▸ N.z_sub hz) (N.ex.esc _ u hu)
    · exact Gr.cell_on N (g5 t ⟨ht.1, h⟩).1 hl
  · rw [(l2 _).2]; exact connectedComponentIn_subset _ _ (g5 t ht).1

omit [NeZero p] [NeZero q] in
/-- a point off the stars is no center and on no ray of a center -/
lemma off_star {w : ℂ} (hw : w ∉ Gr.Stars r Z) :
    ∀ y ∈ Z, w ≠ y ∧ ∀ x u, Ld r x y → 0 < u → w ≠ r x u := fun y hy =>
  ⟨fun h => hw ⟨y, hy, Or.inl h⟩, fun x u hx hu h => hw ⟨y, hy, Or.inr ⟨x, u, hx, hu, h⟩⟩⟩

include N in
/-- the word of a class at its ends -/
lemma word_ends {G : ℝ → ℂ} {σ : Cl p q} (hσ : InC r K a θ G σ) :
    ∃ V : ℝ → FL p q,
      Rdr r θ G (Icc 0 1) V ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), V t = 1) ∧ ∀ᶠ t in 𝓝[<] (1 : ℝ), V t = σ.w :=
  by
  obtain ⟨c1, V, v1, v2, v3⟩ := hσ
  have off : ∀ {k : Pt p q} {w : ℂ}, w ∈ K k → ∀ l, ¬On r θ l w := fun hw l ⟨u, hu, e⟩ =>
    N.ex.esc _ u hu (e ▸ N.sub _ hw)
  have h0 :=
    ((rdr_iff N.ex).1 v1 0 ⟨le_rfl, zero_le_one⟩).mono fun y hy => hy.2 (off c1.start)
  have h1 :=
    ((rdr_iff N.ex).1 v1 1 ⟨zero_le_one, le_rfl⟩).mono fun y hy => hy.2 (off c1.stop)
  rw [nhdsWithin_Icc_eq_nhdsGE one_pos, v2] at h0
  rw [nhdsWithin_Icc_eq_nhdsLE one_pos, v3] at h1
  exact
    ⟨V, v1, h0.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
      h1.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)⟩

include M hA in
omit [NeZero q] in
/-- the petals of the class are at the flowers of the arc -/
lemma joins_flw {e : CanonProof.Arc P h} {γ : ℝ → ℂ} {σ : Cl p q} (hJ : e.Joins γ)
    (hγU : MapsTo γ (Icc 0 1) U) (hσ : InC r K a θ (fun t => Θ (γ t)) σ) :
    fl σ.k = e.e ∧ fl σ.k' = e.f :=
  by
  obtain ⟨g, g1, g2, g3, g4⟩ := hJ
  obtain ⟨Λ, l1, l2, l3⟩ := M.exists_inv
  have hγ : ContinuousOn γ (Icc 0 1) :=
    (l1.comp_continuousOn hσ.1.cont).congr fun t ht => (l3 _ (hγU ht)).symm
  have hγ' : ContinuousOn (fun t => γ (1 - t)) (Icc 0 1) :=
    hγ.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have cw : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) → ContinuousWithinAt f (Ioi 0) 0 :=
    fun hf => (hf 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
        rw [nhdsWithin_Icc_eq_nhdsGE one_pos]
        exact nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine ⟨show fl σ.k = e.e from ?_, show fl σ.k' = e.f from ?_⟩
  · by_contra hne
    exact
      disjoint_left.1 (M.holes.disj _ _ hne)
        (M.mem_of (hγU ⟨le_rfl, zero_le_one⟩) hσ.1.start) (joins_start M hA (cw hγ) g2 g3)
  · by_contra hne
    have h1 :=
      joins_start M hA (j := e.f) (γ := fun t => γ (1 - t)) (g := fun t => e.T (g (1 - t)))
        (cw hγ')
        (fun t ht =>
          ⟨e.L.m (g2 _ (one_sub_mem ht)).1,
            (e.L.c _ (g2 _ (one_sub_mem ht)).1).trans (g2 _ (one_sub_mem ht)).2⟩)
        (g4.comp tends_sub)
    rw [sub_zero] at h1
    exact
      disjoint_left.1 (M.holes.disj _ _ hne)
        (M.mem_of (hγU ⟨zero_le_one, le_rfl⟩) hσ.1.stop) h1

include N M hA in
/-- **Existence.** A center that faces both flowers of an aligned arc is the center of a star path
of this arc. -/
theorem starPath_of_adj {e : CanonProof.Arc P h} {γ : ℝ → ℂ} {σ : Cl p q} (hJ : e.Joins γ)
    (hγU : MapsTo γ (Icc 0 1) U) (hσ : InC r K a θ (fun t => Θ (γ t)) σ) (ho : Okay σ) {z : ℂ}
    (hz : z ∈ Z)
    (hz1 : Gr.Adj r a θ Z z e.e) (hz2 : Gr.Adj r a θ Z z e.f) : ∃ κ, StarPath r Z Θ e z κ := by
  choose s hs using fun j => Ga.fl_surj (p := p) (q := q) j
  have hp := fun j => (hA j).pos
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys M hA
  have hJ' := hJ
  obtain ⟨g, g1, g2, g3, g4⟩ := hJ
  obtain ⟨k1, k2⟩ := joins_flw M hA hJ' hγU hσ
  -- readers
  obtain ⟨W, hW⟩ := strip_rdr M hA N.toNestP e.e
  have hW' : Rdr r θ (fun z => Θ (P e.f z)) (S (h e.f)) fun w => W (e.T' w) := (hW.comp
    e.L.d'.continuousOn e.L.m').congr (fun w hw => by change Θ (P e.f w) = Θ (P e.e (e.T' w)); rw
    [e.L.symm.c w hw]) fun _ _ => rfl
  obtain ⟨V, v1, v2, v3⟩ := word_ends N hσ
  obtain ⟨b, hb⟩ := readerU isPreconnected_Ioo (v1.mono Ioo_subset_Icc_self) ((hW.comp g1 fun t ht
      => (g2 t ht).1).congr (fun t ht => by change Θ (γ t) = Θ (P e.e (g t)); rw [(g2 t ht).2])
      fun _ _ => rfl)
  obtain ⟨m, n, hmn⟩ := ho s hs
  rw [k1, k2] at hmn
  -- the arms
  obtain ⟨β, b1, b2, b3, b4, b5, b6⟩ := arm_disk N M hz hz1
  obtain ⟨β', b1', b2', b3', b4', b5', b6'⟩ := arm_disk N M hz hz2
  obtain ⟨⟨x₀, x1, x2, x3⟩, hland⟩ := land N M hA hs hW b1 b2 b3 b4
  obtain ⟨⟨y₀, y1, y2, y3⟩, hland'⟩ := land N M hA hs hW' b1' b2' b3' b4'
  -- the point from below
  obtain ⟨x, x4, x5, x6, x7⟩ : ∃ x ∈ S (h e.e), P e.e x = β 1 ∧ Lw s W e.e (h e.e)
      x ∧ proj s (W x) = proj s b * FreeGroup.of e.e ^ m := by
    obtain ⟨ε, e1, e2⟩ := lw_low N M hA hs hW
    obtain ⟨t, h1, h2, h3⟩ := ((g3.eventually_lt_const e1).and ((show ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and v2)).exists
    obtain ⟨i, hi⟩ := (e2 _ (g2 t h2).1 h1).rl (hp _) x3
    rw [show W (g t) = b * V t from hb t h2, h3, mul_one] at hi
    obtain ⟨n', hn'⟩ := lw_adj N M hA hs hW x1 x3 (m - i)
    exact ⟨x₀ + n', add_mem x1 n', ((Sy.af (some e.e)).per x1 n').trans x2, x3.of_rl ⟨_, hn'⟩,
        by rw [hn', hi, mul_assoc, ← zpow_add]; congr 2; ring⟩
  -- the point from the interval of `e`
  obtain ⟨y, y4, y5, y6, y7⟩ : ∃ y ∈ S (h e.f), P e.f y = β' 1 ∧ Lw s (fun w => W (e.T' w))
      e.f (h e.f) y ∧ proj s (W (e.T' y)) = proj s b * FreeGroup.of e.e ^ m := by
    obtain ⟨ε, e1, e2⟩ := lw_low N M hA hs hW'
    obtain ⟨t, h1, h2, h3⟩ := ((g4.eventually_lt_const e1).and ((show ∀ᶠ t in 𝓝[<] (1 : ℝ),
        t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos).and v3)).exists
    obtain ⟨i, hi⟩ := (e2 _ (e.L.m (g2 t h2).1) h1).rl (hp _) y3
    beta_reduce at hi
    rw [e.L.l _ (g2 t h2).1, show W (g t) = b * V t from hb t h2, h3, map_mul, hmn] at hi
    obtain ⟨n', hn'⟩ := lw_adj N M hA hs hW' y1 y3 (-n - i)
    refine ⟨y₀ + n', add_mem y1 n', ((Sy.af (some e.f)).per y1 n').trans y2, y3.of_rl ⟨_, hn'⟩, ?_⟩
    rw [hn', hi]; simp only [mul_assoc, ← zpow_add]; rw [show n + i + (-n - i) = 0 by ring,
        zpow_zero, mul_one]
  have hxy : x = e.T' y := strip_inj M hA N.toNestP hs e.e hW x4 (e.L.m' y4) (by rw [x5, b5,
      show P e.e (e.T' y) = P e.f y from e.L.symm.c y y4, y5, b5']) (by rw [x7, y7])
  -- the path
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := hland x x4 x5 x6
  obtain ⟨F', f1', f2', f3', f4', f5'⟩ := hland' y y4 y5 y6
  obtain ⟨G, G1, G2, G3, G4, G5, G6⟩ := glue_halves e f1 f2 f5 f1' f2' f5' (by rw [f3, f3', hxy,
      e.L.r _ y4])
  refine ⟨G, G1, G2, G3, G4, ?_, fun t ht hne => ?_⟩
  · rw [G5 _ ⟨by norm_num, le_rfl⟩, show (2 * (1 / 2) : ℝ) = 1 by norm_num, f3, x5, b5]
  · rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [G5 t ⟨ht.1, h1.le⟩, f4 _ ⟨by linarith [ht.1], by linarith⟩]
      exact off_star (b6 _ ⟨by linarith [ht.1], by linarith⟩)
    · rw [(G6 t ⟨h1.le, ht.2⟩).2, f4' _ ⟨by linarith [ht.2], by linarith⟩]
      exact off_star (b6' _ ⟨by linarith [ht.2], by linarith⟩)

include N in
/-- a center on the boundary of the cells of two flowers has rays -/
lemma ray_of_cells {z : ℂ} (hz : z ∈ Z) {i j : ZMod p} (hij : i ≠ j)
    (h1 : z ∈ closure (Gr.Cell r a Z i)) (h2 : z ∈ closure (Gr.Cell r a Z j)) :
    (An r z).Nonempty := by
  by_contra hn
  have h3 : IsClosed (Gr.Stars r (Z \ {z})) :=
    by rw [Gr.stars_eq]; exact N.z_fin.sdiff.isClosed_biUnion fun y hy => Gr.star_closed N hy.1
  have h4 : z ∉ Gr.Stars r (Z \ { z }) :=
    by
    rintro ⟨y, hy, h | ⟨x, t, -, ht, h⟩⟩
    exacts [hy.2 h.symm, N.ex.esc x t ht (h ▸ N.z_sub hz)]
  obtain ⟨ρ, hρ, h5⟩ := Metric.isOpen_iff.1 h3.isOpen_compl z h4
  have h6 : ball z ρ \ { z } ⊆ (Gr.Stars r Z)ᶜ :=
    by
    rintro w ⟨hw, hwz⟩ ⟨y, hy, hw'⟩
    by_cases hyz : y = z
    · subst hyz
      obtain ⟨x, t, hx, -, -⟩ := hw'.resolve_left hwz
      exact hn ⟨x, hx⟩
    · exact h5 hw ⟨y, ⟨hy, hyz⟩, hw'⟩
  have hzS : z ∈ Gr.Stars r Z := ⟨z, hz, Or.inl rfl⟩
  have h7 : ∀ k, z ∈ closure (Gr.Cell r a Z k) → ball z ρ \ { z } ⊆ Gr.Cell r a Z k :=
    fun k hk => by
    obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 hk ρ hρ
    have h8 : w ∈ ball z ρ \ { z } :=
      ⟨by rwa [mem_ball, dist_comm], fun e =>
        connectedComponentIn_subset _ _ hw ((mem_singleton_iff.1 e).symm ▸ hzS)⟩
    have h9 := (MLC.Surf.isPreconnected_punct z hρ).subset_connectedComponentIn h8 h6
    rwa [← connectedComponentIn_eq hw] at h9
  obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 h1 ρ hρ
  have h8 : w ∈ ball z ρ \ { z } :=
    ⟨by rwa [mem_ball, dist_comm], fun e =>
      connectedComponentIn_subset _ _ hw ((mem_singleton_iff.1 e).symm ▸ hzS)⟩
  have h9 := h7 j h2 h8
  obtain ⟨l, rfl⟩ := Ga.fl_surj (p := p) (q := q) i
  have h11 : a (fl l) ∈ Gr.Cell r a Z j :=
    by
    have e1 := connectedComponentIn_eq hw
    have e2 := connectedComponentIn_eq h9
    change a (fl l) ∈ connectedComponentIn _ _
    rw [e2, ← e1]; exact Gr.flw_cell N _ (cusp_flw N.toNestP _)
  exact hij (Gr.cell_petal N h11 (N.mem l))

include N M hA in
/-- the center of a star path is on the boundary of the cell of the first flower -/
lemma star_closure {e : CanonProof.Arc P h} {z : ℂ} {κ : ℝ → ℂ} (X : StarPath r Z Θ e z κ) :
    z ∈ closure (Gr.Cell r a Z e.e) :=
  by
  obtain ⟨i, hi⟩ : ∃ i : Pt p q, fl i = e.e := Ga.fl_surj _
  obtain ⟨w, hw, h1⟩ := star_cell N M hA X hi
  have h2 : w ∈ Gr.Cell r a Z e.e := Gr.flw_cell N _ (Ga.mem_flw.2 ⟨i, hi, hw⟩)
  have h3 : ContinuousAt (fun t => Θ (P e.e (κ t))) (1 / 2) :=
    ((strip_cont M hA e.e).comp X.cont X.maps).continuousAt
      (Ioo_mem_nhds half_mem.1 half_mem.2)
  rw [← X.mid]
  refine mem_closure_of_tendsto (h3.mono_left (nhdsWithin_le_nhds (s := Iio (1 / 2)))) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have h4 := h1 t ht
  rwa [← connectedComponentIn_eq h2] at h4

include N M hA in
/-- **the center of a star path faces both flowers** -/
theorem adj_of_star {e : CanonProof.Arc P h} {z : ℂ} {κ : ℝ → ℂ} (hz : z ∈ Z)
    (X : StarPath r Z Θ e z κ) (hef : e.e ≠ e.f) :
    Gr.Adj r a θ Z z e.e ∧ Gr.Adj r a θ Z z e.f :=
  by
  have h1 := star_closure N M hA X
  have h2 : z ∈ closure (Gr.Cell r a Z e.f) :=
    star_closure N M hA (X.rev fun j => (hA j).pos)
  have h3 := ray_of_cells N hz hef h1 h2
  have key : ∀ j, z ∈ closure (Gr.Cell r a Z j) → Gr.Adj r a θ Z z j := fun j hj =>
    by
    obtain ⟨i, rfl⟩ := Ga.fl_surj (p := p) (q := q) j
    exact Gr.cell_adj N (N.mem i) hz h3 hj
  exact ⟨key _ h1, key _ h2⟩

include N M hA in
/-- **`StarStrip`**: an aligned arc between two flowers has exactly one star. -/
theorem starStrip {e : CanonProof.Arc P h} {γ : ℝ → ℂ} {σ : Cl p q} (hJ : e.Joins γ)
    (hγU : MapsTo γ (Icc 0 1) U) (hσ : InC r K a θ (fun t => Θ (γ t)) σ) (ho : Okay σ)
    (hef : e.e ≠ e.f) : ∃! z, z ∈ Z ∧ ∃ κ, StarPath r Z Θ e z κ :=
  by
  obtain ⟨h1, h2⟩ := joins_flw M hA hJ hγU hσ
  obtain ⟨z, ⟨z1, z2, z3⟩, z4⟩ := Gr.coStar N ⟨_, hσ⟩ ho (by rwa [h1, h2])
  rw [h1] at z2; rw [h2] at z3
  refine
    ⟨z, ⟨z1, starPath_of_adj N M hA hJ hγU hσ ho z1 z2 z3⟩, fun z' ⟨z5, κ, X⟩ =>
      z4 z' ⟨z5, ?_⟩⟩
  rw [h1, h2]; exact adj_of_star N M hA z5 X hef
end
end MLC.Nc
