/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcH
public import LeanPool.MandelbrotLocalConnectivity.GrB

/-! # Star points in a strip

`notes-review/AL-blueprint-B.md`, package T11, 4.3 and 4.4: `starMid`, `starEqv`, `starNear`. No
homotopies: everything is read off from words.

`Lw s W j η y`: the word of `y` differs by a power of `j` from the words near the lower line of
the strip of `j`.
* `lw_eq`: two such points over one point of the plane differ by an integer; `lw_adj`: every power
  of `j` occurs.
* `land`: a curve that comes from the flower `j` and meets only rays of this flower has, for each
  end point with `Lw`, a lift that comes from the lower line.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.CanonProof
open MLC.CoverFacts (convex_S)

noncomputable section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U : Set ℂ} {C : ZMod p → Set ℂ} {Θ : ℂ → ℂ}
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {s : ZMod p → Pt p q}

/-- the word of `y` differs by a power of `j` from the words near the lower line of `S η` -/
def Lw (s : ZMod p → Pt p q) (W : ℂ → FL p q) (j : ZMod p) (η : ℝ) (y : ℂ) : Prop :=
  ∃ ε > 0, ∀ x ∈ S η, x.im < ε → Rl s W j x y

lemma exists_low {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∃ b ∈ S η, b.im < ε := by
  have h0 := lt_min hε hη; have h2 := min_le_left ε η; have h3 := min_le_right ε η
  refine ⟨((min ε η / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
  · simp only [S, mem_ofPred_eq, im_ofReal_mul, I_im, mul_one]; constructor <;> linarith
  · simp only [im_ofReal_mul, I_im, mul_one]; linarith

omit [NeZero p] [NeZero q] in
lemma Lw.rl {W : ℂ → FL p q} {j : ZMod p} {η : ℝ} (hη : 0 < η) {x y : ℂ} (h : Lw s W j η x)
    (h' : Lw s W j η y) : Rl s W j x y :=
  by
  obtain ⟨ε, e1, e2⟩ := h; obtain ⟨ε', e1', e2'⟩ := h'
  obtain ⟨b, b1, b2⟩ := exists_low hη (lt_min e1 e1')
  exact
    (e2 b b1 (b2.trans_le (min_le_left _ _))).symm.trans
      (e2' b b1 (b2.trans_le (min_le_right _ _)))

omit [NeZero p] [NeZero q] in
lemma Lw.of_rl {W : ℂ → FL p q} {j : ZMod p} {η : ℝ} {x y : ℂ}
    (h : Lw s W j η x) (h' : Rl s W j x y) : Lw s W j η y := by
  obtain ⟨ε, e1, e2⟩ := h; exact ⟨ε, e1, fun b b1 b2 => (e2 b b1 b2).trans h'⟩

omit [NeZero p] [NeZero q] in
/-- powers of different letters -/
lemma fg_pow {i j : ZMod p} (hij : i ≠ j) {m n : ℤ}
    (e : (FreeGroup.of i : FreeGroup (ZMod p)) ^ m = FreeGroup.of j ^ n) : m = 0 := by
  classical
  have h1 :=
    congrArg
      (FreeGroup.lift fun k : ZMod p => if k = i then Multiplicative.ofAdd (1 : ℤ) else 1) e
  rw [map_zpow, map_zpow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, ite_eq_left rfl,
    ite_eq_right hij.symm, one_zpow] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simpa using h2

section
variable (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
  (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) (hs : ∀ j, fl (s j) = j)
include N M hA hs

section
variable {j : ZMod p} {W : ℂ → FL p q} (hW : Rdr r θ (fun z => Θ (P j z)) (S (h j)) W)
include hW

/-- points near the lower line -/
lemma lw_low : ∃ ε > 0, ∀ y ∈ S (h j), y.im < ε → Lw s W j (h j) y := by
  obtain ⟨-, -, ε, e1, e2, -⟩ := shift_word N M hA hs j hW
  exact ⟨ε, e1, fun y hy hy' => ⟨ε, e1, fun x hx hx' => e2 x hx hx' y hy hy'⟩⟩

lemma lw_adj {y : ℂ} (hy : y ∈ S (h j)) (hl : Lw s W j (h j) y) (m : ℤ) :
    ∃ n : ℤ, proj s (W (y + n)) = proj s (W y) * FreeGroup.of j ^ m :=
  by
  obtain ⟨k, hk, ε, e1, -, e3⟩ := shift_word N M hA hs j hW
  obtain ⟨ε', e1', e2'⟩ := hl
  obtain ⟨b, b1, b2⟩ := exists_low (hA j).pos (lt_min e1 e1')
  have h1 := e2' b b1 (b2.trans_le (min_le_right _ _))
  have h2 := e3 b b1 (b2.trans_le (min_le_left _ _))
  have key : ∀ n : ℤ, proj s (W (y + n)) = proj s (W y) * FreeGroup.of j ^ (k * n) :=
    fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have h3 := h2 _ (add_mem hy i) (h1.trans ⟨_, ih⟩)
      rw [show y + ((i + 1 : ℤ) : ℂ) = y + (i : ℤ) + 1 by push_cast; ring, h3, ih,
        mul_assoc, ← zpow_add];
      congr 2; ring
    | pred i ih =>
      have hm := add_mem hy (-(i : ℤ) - 1)
      obtain ⟨g, hg⟩ :=
        readerU (convex_S (h j)).isPreconnected hW
          (((hW.comp (φ := fun z => z + 1) (by fun_prop)
                (fun z hz => by simpa using add_mem hz 1)).congr
            (fun z hz => by change Θ (P j z) = Θ (P j (z + 1)); rw [(hA j).period z hz])
            fun _ _ => rfl))
      have h4 := congrArg (proj s) (hg _ hm)
      have h5 := congrArg (proj s) (hg _ hy)
      rw [show y + ((-(i : ℤ) - 1 : ℤ) : ℂ) + 1 = y + ((-(i : ℤ) : ℤ) : ℂ) by push_cast; ring,
        ih, map_mul] at h4
      rw [h2 y hy h1, map_mul] at h5
      have h6 : proj s g = proj s (W y) * FreeGroup.of j ^ k * (proj s (W y))⁻¹ :=
        eq_mul_inv_of_mul_eq h5.symm
      rw [h6] at h4
      have h7 :
        proj s (W (y + ((-(i : ℤ) - 1 : ℤ) : ℂ))) =
          (proj s (W y) * FreeGroup.of j ^ k * (proj s (W y))⁻¹)⁻¹ *
            (proj s (W y) * FreeGroup.of j ^ (k * -(i : ℤ))) :=
        by rw [h4]; group
      rw [h7, show k * (-(i : ℤ) - 1) = -k + k * -(i : ℤ) by ring, zpow_add]; group
  refine ⟨k * m, ?_⟩
  rw [key]; congr 2; rcases hk with rfl | rfl <;> ring

lemma lw_eq {y y' : ℂ} (hy : y ∈ S (h j)) (hy' : y' ∈ S (h j)) (hl : Lw s W j (h j) y)
    (hl' : Lw s W j (h j) y') (e : Θ (P j y) = Θ (P j y')) : ∃ n : ℤ, y' = y + n :=
  by
  obtain ⟨m, hm⟩ := hl.rl (hA j).pos hl'
  obtain ⟨n, hn⟩ := lw_adj N M hA hs hW hy hl m
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys M hA
  exact
    ⟨n,
      strip_inj M hA N.toNestP hs j hW hy' (add_mem hy n)
        (by rw [← e]; congr 1; exact ((Sy.af (some j)).per hy n).symm) (by rw [hn, hm])⟩

omit M hA hs in
/-- along a curve that meets only rays of the flower `j` -/
lemma lw_path {κ : ℝ → ℂ} {t : Set ℝ} (ht : IsPreconnected t) (h1 : ContinuousOn κ t)
    (h2 : MapsTo κ t (S (h j))) (h3 : ∀ x ∈ t, ∀ l, On r θ l (Θ (P j (κ x))) → fl l = j)
    {x y : ℝ} (hx : x ∈ t) (hy : y ∈ t) (hl : Lw s W j (h j) (κ x)) :
    Lw s W j (h j) (κ y) :=
  by
  obtain ⟨m, hm⟩ := rl_of (s := s) N.ex (hW.comp h1 h2) ht h3 hx hy
  exact hl.of_rl ⟨m, hm⟩

/--
**Landing.** `β` comes from the flower `j` and meets only rays of this flower. There are lifts
from the lower line, and each point with `Lw` over the end point is the end of one.
-/
theorem land {β : ℝ → ℂ} (b1 : ContinuousOn β (Icc 0 1)) (b2 : β 0 ∈ C j)
    (b3 : ∀ t ∈ Ioc (0 : ℝ) 1, β t ∈ U \ ⋃ i, C i)
    (b4 : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ l, On r θ l (Θ (β t)) → fl l = j) :
    (∃ x ∈ S (h j), P j x = β 1 ∧ Lw s W j (h j) x) ∧
      ∀ x ∈ S (h j),
        P j x = β 1 →
          Lw s W j (h j) x →
            ∃ F : ℝ → ℂ,
              ContinuousOn F (Ioc 0 1) ∧
                MapsTo F (Ioc 0 1) (S (h j)) ∧
                  F 1 = x ∧
                    (∀ t ∈ Ioc (0 : ℝ) 1, P j (F t) = β t) ∧
                      Tendsto (fun t => (F t).im) (𝓝[>] 0) (𝓝 0) :=
  by
  have hU : ∀ z ∈ S (h j), P j z ∈ U := fun z hz => (strip_maps hA j hz).1
  have h11 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hp := (hA j).pos
  have hcv : Convex ℝ (Ioc (0 : ℝ) 1) :=
    convex_Ioc 0
      1
        -- lifts through a given point
  have lif :
    ∀ t₀ ∈ Ioc (0 : ℝ) 1,
      ∀ x ∈ S (h j),
        P j x = β t₀ →
          ∃ F : ℝ → ℂ,
            ContinuousOn F (Ioc 0 1) ∧
              MapsTo F (Ioc 0 1) (S (h j)) ∧
                F t₀ = x ∧ ∀ t ∈ Ioc (0 : ℝ) 1, P j (F t) = β t :=
    fun t₀ ht₀ x hx e => by
    have := hcv.contractibleSpace ⟨1, h11⟩
    have := hcv.locallyPathConnectedSpace
    have hc : Continuous fun t : Ioc (0 : ℝ) 1 => Θ (β t) :=
      continuousOn_iff_continuous_domRestrict.1
        (M.cont.comp (b1.mono Ioc_subset_Icc_self) fun t ht => (b3 t ht).1)
    obtain ⟨F, f1, f2, f3⟩ :=
      (strip_cvr M hA j).lift hc
        (fun t hc => by obtain ⟨i, hi⟩ := mem_iUnion.1 hc; exact M.off (b3 t t.property) i hi)
        (a₀ := ⟨t₀, ht₀⟩) (e₀ := ⟨x, hx⟩) (by change Θ (P j x) = _; rw [e])
    refine
      ⟨fun t => if h : t ∈ Ioc (0 : ℝ) 1 then F ⟨t, h⟩ else 0, ?_, fun t ht => ?_, ?_,
        fun t ht => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert continuous_subtypeVal.comp f1 using 1
      funext w; simp [domRestrict]
    · simp only [ht, dite_true]; exact (F _).property
    · simp only [ht₀, dite_true, f2]
    · simp only [ht, dite_true];
      exact
        M.inj (hU _ (F _).property) (b3 t ht).1
          (f3 ⟨t, ht⟩)
            -- near `0` the curve is in the collar
  have col :
    ∀ η > 0,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 ∧ ∃ z ∈ S (h j), z.im < η ∧ P j z = β t :=
    fun η hη => by
    have h0 := lt_min hη (show 0 < h j / 4 by linarith)
    have hO := (hA j).collar.nhd _ h0 ((min_le_right _ _).trans_lt (by linarith))
    have h1 : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) := (b1 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
          rw [nhdsWithin_Icc_eq_nhdsGE one_pos]
          exact nhdsWithin_mono _ Ioi_subset_Ici_self)
    filter_upwards [h1.eventually (hO.mem_nhds (Or.inl b2)), Ioc_mem_nhdsGT one_pos] with t
      h2 h3
    rcases h2 with h2 | ⟨z, hz, e⟩
    · exact absurd (mem_iUnion.2 ⟨j, h2⟩) (b3 t h3).2
    · exact
        ⟨h3, z, ⟨hz.1, hz.2.trans_le ((min_le_right _ _).trans (by linarith))⟩,
          hz.2.trans_le (min_le_left _ _), e⟩
  obtain ⟨ε, e1, e2⟩ := lw_low N M hA hs hW
  refine ⟨?_, fun x hx e hl => ?_⟩
  · obtain ⟨t, ht, z, z1, z2, z3⟩ := (col ε e1).exists
    obtain ⟨F, f1, f2, f3, f4⟩ := lif t ht z z1 z3
    exact
      ⟨F 1, f2 h11, f4 1 h11,
        lw_path N hW isPreconnected_Ioc f1 f2
          (fun x hx => by rw [f4 x hx]; exact b4 x hx) ht h11
          (by rw [f3]; exact e2 z z1 z2)⟩
  · obtain ⟨F, f1, f2, f3, f4⟩ := lif 1 h11 x hx e
    refine ⟨F, f1, f2, f3, f4, ?_⟩
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [col (min η ε) (lt_min hη e1)] with t ⟨ht, z, z1, z2, z3⟩
    have h1 :=
      lw_path N hW isPreconnected_Ioc f1 f2
        (fun x hx => by rw [f4 x hx]; exact b4 x hx) h11 ht (by rw [f3]; exact hl)
    obtain ⟨n, hn⟩ :=
      lw_eq N M hA hs hW z1 (f2 ht) (e2 z z1 (z2.trans_le (min_le_right _ _))) h1
        (by rw [f4 t ht, z3])
    have h2 : (F t).im = z.im := by rw [hn]; simp
    rw [Real.dist_eq, sub_zero, h2, abs_of_pos z1.1]; exact z2.trans_le (min_le_left _ _)
end

/-! ## Star paths -/

omit M hA hs in
/-- a curve from a petal, off the stars, meets only rays of this flower -/
lemma cell_curve {i : Pt p q} {D : Set ℂ} (hD : IsPreconnected D)
    (hS : ∀ w ∈ D, w ∉ Gr.Stars r Z)
    (hm : ∀ O, IsOpen O → Ga.Flw K (fl i) ⊆ O → (D ∩ O).Nonempty) :
    ∃ w ∈ K i, D ⊆ connectedComponentIn (Gr.Stars r Z)ᶜ w :=
  by
  obtain ⟨w, hw⟩ := (N.conn i).nonempty
  refine ⟨w, hw, ?_⟩
  have h1 : Ga.Flw K (fl i) ⊆ connectedComponentIn (Gr.Stars r Z)ᶜ w :=
    (Ga.flw_conn N.toNestP _).subset_connectedComponentIn (Ga.mem_flw.2 ⟨i, rfl, hw⟩)
      fun v hv => by obtain ⟨l, -, hl⟩ := Ga.mem_flw.1 hv; exact Gr.petal_star N hl
  obtain ⟨v, v1, v2⟩ := hm _ (Gr.stars_closed N).isOpen_compl.connectedComponentIn h1
  rw [connectedComponentIn_eq v2]; exact hD.subset_connectedComponentIn v1 hS
end

/--
`κ` is a path in the strip of the arc `e`, from the lower line over the center `z` to the interval
of the arc; it meets the centers and their rays at `z` only
-/
structure StarPath (r : ℝ → ℝ → ℂ) (Z : Set ℂ) (Θ : ℂ → ℂ) (e : CanonProof.Arc P h) (z : ℂ)
    (κ : ℝ → ℂ) : Prop where
  cont : ContinuousOn κ (Ioo 0 1)
  maps : MapsTo κ (Ioo 0 1) (S (h e.e))
  low : Tendsto (fun t => (κ t).im) (𝓝[>] 0) (𝓝 0)
  up : Tendsto (fun t => (e.T (κ t)).im) (𝓝[<] 1) (𝓝 0)
  mid : Θ (P e.e (κ (1 / 2))) = z
  off :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      t ≠ 1 / 2 →
        ∀ y ∈ Z, Θ (P e.e (κ t)) ≠ y ∧ ∀ x u, Ld r x y → 0 < u → Θ (P e.e (κ t)) ≠ r x u

omit [NeZero p] in
lemma one_sub_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - t ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩
lemma half_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
lemma tends_sub : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) :=
  by
  refine
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_const.sub continuous_id).tendsto' 0 1 (sub_zero _)).mono_left
          nhdsWithin_le_nhds,
        ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht using
    mem_Iio.2 (sub_lt_self _ (mem_Ioi.1 ht))
lemma tends_sub' : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
  by
  refine
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_const.sub continuous_id).tendsto' 1 0 (sub_self _)).mono_left
          nhdsWithin_le_nhds,
        ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht using mem_Ioi.2 (sub_pos.2 (mem_Iio.1 ht))

omit [NeZero p] in
lemma StarPath.rev {e : CanonProof.Arc P h} {z : ℂ} {κ : ℝ → ℂ} (X : StarPath r Z Θ e z κ)
    (hp : ∀ j, 0 < h j) : StarPath r Z Θ (e.rev hp) z fun t => e.T (κ (1 - t))
    where
  cont :=
    e.L.d.continuousOn.comp (X.cont.comp (by fun_prop) fun _ ht => one_sub_mem ht)
      fun _ ht => X.maps (one_sub_mem ht)
  maps := fun _ ht => e.L.m (X.maps (one_sub_mem ht))
  low := X.up.comp tends_sub
  up := by
    refine (X.low.comp tends_sub').congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    exact congrArg im (e.L.l _ (X.maps (one_sub_mem ht))).symm
  mid := by
    have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    change Θ (P e.f (e.T (κ (1 - 1 / 2)))) = z
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, e.L.c _ (X.maps h1), X.mid]
  off := fun t ht hne =>
    by
    change
      ∀ y ∈ Z,
        Θ (P e.f (e.T (κ (1 - t)))) ≠ y ∧
          ∀ x u, Ld r x y → 0 < u → Θ (P e.f (e.T (κ (1 - t)))) ≠ r x u
    rw [e.L.c _ (X.maps (one_sub_mem ht))]
    exact X.off _ (one_sub_mem ht) fun h => hne (by linarith)

section
variable (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
  (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) (hs : ∀ j, fl (s j) = j)
include N M hA

/-- the lower half of a star path is in the cell of its flower -/
lemma star_cell {e : CanonProof.Arc P h} {z : ℂ} {κ : ℝ → ℂ} (X : StarPath r Z Θ e z κ)
    {i : Pt p q} (hi : fl i = e.e) :
    ∃ w ∈ K i,
      ∀ t ∈ Ioo (0 : ℝ) (1 / 2), Θ (P e.e (κ t)) ∈ connectedComponentIn (Gr.Stars r Z)ᶜ w :=
  by
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl (by norm_num)
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys M hA
  obtain ⟨w, hw, h1⟩ :=
    cell_curve N (i := i) (D := (fun t => Θ (P e.e (κ t))) '' Ioo 0 (1 / 2))
      (isPreconnected_Ioo.image _
        ((strip_cont M hA e.e).comp (X.cont.mono hsub) fun t ht => X.maps (hsub ht)))
      (by
        rintro _ ⟨t, ht, rfl⟩ ⟨y, hy, h2 | ⟨x, u, hx, hu, h2⟩⟩
        · exact (X.off t (hsub ht) ht.2.ne y hy).1 h2
        · exact (X.off t (hsub ht) ht.2.ne y hy).2 x u hx hu h2)
      (fun O hO hKO =>
        by
        have h2 : IsOpen (U ∩ Θ ⁻¹' O) := M.cont.isOpen_inter_preimage M.holes.open' hO
        obtain ⟨ε, h3, h4⟩ :=
          (Sy.af (some e.e)).low _
            (h2.mem_nhdsSet.2 fun u hu =>
              ⟨M.holes.sub _ hu,
                hKO (by rw [hi]; exact (M.img e.e).subset (mem_image_of_mem Θ hu))⟩)
        obtain ⟨t, h5, h6⟩ :=
          ((X.low.eventually (gt_mem_nhds h3)).and
              (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
        exact ⟨_, ⟨t, h6, rfl⟩, (h4 _ (X.maps (hsub h6)) h5).2⟩)
  exact ⟨w, hw, fun t ht => h1 ⟨t, ht, rfl⟩⟩

lemma star_ray {e : CanonProof.Arc P h} {z : ℂ} {κ : ℝ → ℂ} (hz : z ∈ Z)
    (X : StarPath r Z Θ e z κ) :
    ∀ t ∈ Ioc (0 : ℝ) (1 / 2), ∀ l, On r θ l (Θ (P e.e (κ t))) → fl l = e.e :=
  fun t ht l hl =>
  by
  obtain ⟨i, hi⟩ : ∃ i : Pt p q, fl i = e.e := Ga.fl_surj _
  obtain ⟨w, hw, h1⟩ := star_cell N M hA X hi
  rcases ht.2.eq_or_lt with rfl | h2
  · obtain ⟨u, hu, e'⟩ := hl
    rw [X.mid] at e'; exact absurd (e' ▸ N.z_sub hz) (N.ex.esc _ u hu)
  · rw [← hi]; exact Gr.cell_ray N hw (h1 t ⟨ht.1, h2⟩) hl

include hs
/-- the star point is reached from the lower line -/
lemma star_lw {e : CanonProof.Arc P h} {z : ℂ} {κ : ℝ → ℂ} (hz : z ∈ Z)
    (X : StarPath r Z Θ e z κ) {W : ℂ → FL p q}
    (hW : Rdr r θ (fun z => Θ (P e.e z)) (S (h e.e)) W) : Lw s W e.e (h e.e) (κ (1 / 2)) :=
  by
  have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := fun t ht =>
    ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
  obtain ⟨ε, e1, e2⟩ := lw_low N M hA hs hW
  obtain ⟨t, h5, h6⟩ :=
    ((X.low.eventually (gt_mem_nhds e1)).and
        (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  exact
    lw_path N hW isPreconnected_Ioc (X.cont.mono hsub)
      (fun t ht => X.maps (hsub ht)) (star_ray N M hA hz X) h6 ⟨by norm_num, le_rfl⟩
      (e2 _ (X.maps (hsub h6)) h5)

omit hs in
/-- **`StarMid`**: the star point in the strip does not depend on the path. -/
theorem starMid {e : CanonProof.Arc P h} {z : ℂ} {κ κ' : ℝ → ℂ} (hz : z ∈ Z)
    (X : StarPath r Z Θ e z κ) (X' : StarPath r Z Θ e z κ') (hef : e.e ≠ e.f) :
    κ (1 / 2) = κ' (1 / 2) :=
  by
  choose s hs using fun j => Ga.fl_surj (p := p) (q := q) j
  have hp := fun j => (hA j).pos
  obtain ⟨W, hW⟩ := strip_rdr M hA N.toNestP e.e
  have hW' : Rdr r θ (fun z => Θ (P e.f z)) (S (h e.f)) fun w => W (e.T' w) :=
    (hW.comp e.L.d'.continuousOn e.L.m').congr
      (fun w hw => by change Θ (P e.f w) = Θ (P e.e (e.T' w)); rw [e.L.symm.c w hw])
      fun _ _ => rfl
  have m1 := X.maps half_mem
  have m2 := X'.maps half_mem
  obtain ⟨m, hm⟩ := (star_lw N M hA hs hz X hW).rl (hp _) (star_lw N M hA hs hz X' hW)
  obtain ⟨n, hn⟩ :=
    (star_lw N M hA hs hz (X.rev hp) hW').rl (hp _) (star_lw N M hA hs hz (X'.rev hp) hW')
  change
    proj s (W (e.T' (e.T (κ' (1 - 1 / 2))))) =
      proj s (W (e.T' (e.T (κ (1 - 1 / 2))))) * FreeGroup.of e.f ^ n at hn
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, e.L.l _ m1, e.L.l _ m2, hm] at hn
  have h0 := fg_pow hef (mul_left_cancel hn)
  exact
    strip_inj M hA N.toNestP hs e.e hW m1 m2 (X.mid.trans X'.mid.symm)
      (by rw [hm, h0, zpow_zero, mul_one])

omit hs in
/-- **`StarEqv`**: the center and the two flowers determine the arc. -/
theorem starEqv {e e' : CanonProof.Arc P h} {z : ℂ} {κ κ' : ℝ → ℂ} (hz : z ∈ Z)
    (X : StarPath r Z Θ e z κ) (X' : StarPath r Z Θ e' z κ') (h1 : e.e = e'.e)
    (h2 : e.f = e'.f) : e.Eqv e' :=
  by
  choose s hs using fun j => Ga.fl_surj (p := p) (q := q) j
  have hp := fun j => (hA j).pos
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys M hA
  obtain ⟨i, j, T, T', L, Nt⟩ := e
  obtain ⟨i', j', V, V', L', Nt'⟩ := e'
  obtain rfl : i = i' := h1
  obtain rfl : j = j' := h2
  obtain ⟨W, hW⟩ := strip_rdr M hA N.toNestP i
  obtain ⟨W', hW'⟩ := strip_rdr M hA N.toNestP j
  have m1 : κ (1 / 2) ∈ S (h i) := X.maps half_mem
  have m2 : κ' (1 / 2) ∈ S (h i) := X'.maps half_mem
  obtain ⟨n, hn⟩ :=
    lw_eq N M hA hs hW m1 m2 (star_lw N M hA hs hz X hW) (star_lw N M hA hs hz X' hW)
      (X.mid.trans X'.mid.symm)
  have k1 := star_lw N M hA hs hz (X.rev hp) hW'
  have k2 := star_lw N M hA hs hz (X'.rev hp) hW'
  change Lw s W' j (h j) (T (κ (1 - 1 / 2))) at k1
  change Lw s W' j (h j) (V (κ' (1 - 1 / 2))) at k2
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at k1 k2
  obtain ⟨m, hm⟩ :=
    lw_eq N M hA hs hW' (L.m m1) (L'.m m2) k1 k2
      (by rw [L.c _ m1, L'.c _ m2]; exact X.mid.trans X'.mid.symm)
  refine ⟨rfl, rfl, n, m, ?_⟩
  change ∀ z ∈ S (h i), V (z + n) = T z + m
  exact
    (Sy.af (some j)).uniq (convex_S (h i)).isPreconnected
      (L'.d.continuousOn.comp (by fun_prop) fun z hz => add_mem hz n)
      (L.d.continuousOn.add continuousOn_const) (fun z hz => L'.m (add_mem hz n))
      (fun z hz => by
        change P j (V (z + n)) = P j (T z + m)
        rw [L'.c _ (add_mem hz n),
          show P j (T z + m) = P j (T z) from (Sy.af (some j)).per (L.m hz) m, L.c z hz];
        exact (Sy.af (some i)).per hz n)
      m1 (by rw [← hn, hm])

/-- one half of `StarNear` -/
lemma near_half {j : ZMod p} {W : ℂ → FL p q}
    (hW : Rdr r θ (fun z => Θ (P j z)) (S (h j)) W) {x : ℂ} (hx : x ∈ S (h j))
    (hl : Lw s W j (h j) x) {L O : Set ℂ} (hL : IsPreconnected L) (hLU : L ⊆ U)
    (hC : C j ⊆ L) (hxL : P j x ∈ L) (hd : ∀ i, i ≠ j → Disjoint (C i) L)
    (hr : ∀ w ∈ L, ∀ l, fl l ≠ j → ¬On r θ l (Θ w)) (hO : IsOpen O) (hLO : L ⊆ O) :
    ∃ g : ℝ → ℂ,
      ContinuousOn g (Ioc 0 1) ∧
        MapsTo g (Ioc 0 1) (S (h j)) ∧
          g 1 = x ∧
            (∀ t ∈ Ioc (0 : ℝ) 1, P j (g t) ∈ O) ∧
              Tendsto (fun t => (g t).im) (𝓝[>] 0) (𝓝 0) :=
  by
  let R : Set ℂ := (⋃ i ∈ {i : ZMod p | i ≠ j}, C i)
  let R' : Set ℂ := ⋃ l ∈ {l : Pt p q | fl l ≠ j}, ry r (a (fl l)) (θ l)
  have hR : IsClosed R :=
    (toFinite _).isClosed_biUnion fun i _ => (M.holes.compact i).isClosed
  have hR' : IsClosed R' := (toFinite _).isClosed_biUnion fun l _ => N.closed l
  let V : Set ℂ := (U ∩ Θ ⁻¹' R'ᶜ) ∩ (O ∩ Rᶜ)
  have hV : IsOpen V :=
    (M.cont.isOpen_inter_preimage M.holes.open' hR'.isOpen_compl).inter
      (hO.inter hR.isOpen_compl)
  have hLV : L ⊆ V := fun w hw =>
    ⟨⟨hLU hw, fun h1 =>
        by
        obtain ⟨l, h2, h3 | ⟨t, ht, h3⟩⟩ := mem_iUnion₂.1 h1
        · have h4 : w ∈ C (fl l) :=
            M.mem_of (hLU hw) (i := l) (by rw [show Θ w = a (fl l) from h3]; exact N.mem l)
          exact disjoint_left.1 (hd _ h2) h4 hw
        · exact hr w hw l h2 ⟨t, ht, h3.symm⟩⟩,
      hLO hw, fun h1 => by
      obtain ⟨i, h2, h3⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (hd i h2) h3 hw⟩
  obtain ⟨u, hu⟩ := (M.holes.conn j).nonempty
  have hsub := connectedComponentIn_subset V (P j x)
  have hpc : IsPathConnected (connectedComponentIn V (P j x)) :=
    hV.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 (hLV hxL))
  obtain ⟨γ, hγ⟩ :=
    hpc.joinedIn _ (mem_connectedComponentIn (hLV hxL)) _
      (hL.subset_connectedComponentIn hxL hLV (hC hu))
        -- the first hit of the flower
  let f : ℝ → ℂ := γ.extend
  have hf : Continuous f := γ.continuous_extend
  have hfV : ∀ t, f t ∈ V := fun t =>
    hsub
      (by
        have : f t ∈ range γ := by rw [← γ.extend_range]; exact mem_range_self t
        obtain ⟨t', e⟩ := this; rw [← e]; exact hγ t')
  let A : Set ℝ := Icc 0 1 ∩ f ⁻¹' C j
  have hAc : IsClosed A := isClosed_Icc.inter ((M.holes.compact j).isClosed.preimage hf)
  have hAn : A.Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by change γ.extend 1 ∈ C j; rw [γ.extend_one]; exact hu⟩
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  have hT := hAc.csInf_mem hAn hAb
  set T := sInf A
  have hxC : P j x ∉ C j := fun h1 => (strip_maps hA j hx).2 (mem_iUnion.2 ⟨j, h1⟩)
  have hf0 : f 0 = P j x := γ.extend_zero
  have hT0 : 0 < T := lt_of_le_of_ne hT.1.1 fun e => hxC (by rw [← hf0, e]; exact hT.2)
  have hT1 : ∀ t, 0 ≤ t → t < T → f t ∉ C j := fun t h0 h1 h2 =>
    not_le.2 h1 (csInf_le hAb ⟨⟨h0, h1.le.trans hT.1.2⟩, h2⟩)
  have hR1 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ T * (1 - t) ∧ T * (1 - t) < T := fun t ht =>
    ⟨mul_nonneg hT0.le (by linarith [ht.2]), by nlinarith [ht.1]⟩
  obtain ⟨-, h2⟩ :=
    land N M hA hs hW (β := fun t => f (T * (1 - t))) (hf.comp (by fun_prop)).continuousOn
      (by simpa using hT.2)
      (fun t ht =>
        ⟨(hfV _).1.1, fun h1 => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h1
          by_cases hij : i = j
          · subst hij; exact hT1 _ (hR1 t ht).1 (hR1 t ht).2 hi
          · exact (hfV _).2.2 (mem_iUnion₂.2 ⟨i, hij, hi⟩)⟩)
      fun t ht l hl => by
        by_contra hne
        exact (hfV _).1.2 (mem_iUnion₂.2 ⟨l, hne, on_ry hl⟩)
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := h2 x hx (by simp [hf0]) hl
  exact ⟨F, f1, f2, f3, fun t ht => by rw [f4 t ht]; exact (hfV _).2.1, f5⟩

omit hs in
omit N [NeZero p] [NeZero q] M hA in
/-- two halves in the strips of `e.e` and `e.f` with a common point -/
lemma glue_halves (e : CanonProof.Arc P h) {g g' : ℝ → ℂ} (g1 : ContinuousOn g (Ioc 0 1))
    (g2 : MapsTo g (Ioc 0 1) (S (h e.e))) (g3 : Tendsto (fun t => (g t).im) (𝓝[>] 0) (𝓝 0))
    (k1 : ContinuousOn g' (Ioc 0 1)) (k2 : MapsTo g' (Ioc 0 1) (S (h e.f)))
    (k3 : Tendsto (fun t => (g' t).im) (𝓝[>] 0) (𝓝 0)) (hgk : g' 1 = e.T (g 1)) :
    ∃ G : ℝ → ℂ,
      ContinuousOn G (Ioo 0 1) ∧
        MapsTo G (Ioo 0 1) (S (h e.e)) ∧
          Tendsto (fun t => (G t).im) (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun t => (e.T (G t)).im) (𝓝[<] 1) (𝓝 0) ∧
              (∀ t ∈ Ioc (0 : ℝ) (1 / 2), G t = g (2 * t)) ∧
                ∀ t ∈ Ico (1 / 2 : ℝ) 1,
                  e.T (G t) = g' (2 - 2 * t) ∧ P e.e (G t) = P e.f (g' (2 - 2 * t)) :=
  by
  have m1 : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 2 * t ∈ Ioc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m2 : ∀ t ∈ Ico (1 / 2 : ℝ) 1, 2 - 2 * t ∈ Ioc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h11 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  let G : ℝ → ℂ := fun t => if t ≤ 1 / 2 then g (2 * t) else e.T' (g' (2 - 2 * t))
  have G1 : ∀ t ≤ (1 / 2 : ℝ), G t = g (2 * t) := fun t ht => ite_eq_left ht
  have G2 : ∀ t ≥ (1 / 2 : ℝ), G t = e.T' (g' (2 - 2 * t)) := fun t ht =>
    by
    rcases ht.eq_or_lt with h1 | h1
    · rw [← h1, G1 _ le_rfl, show (2 * (1 / 2) : ℝ) = 1 by norm_num,
        show (2 - 1 : ℝ) = 1 by norm_num, hgk, e.L.l _ (g2 h11)]
    · exact ite_eq_right (not_le.2 h1)
  have hsp : Ioo (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
    (Ioc_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
  have c1 : ContinuousOn G (Ioc 0 (1 / 2)) :=
    (g1.comp (by fun_prop) m1).congr fun t ht => G1 t ht.2
  have c2 : ContinuousOn G (Ico (1 / 2) 1) :=
    (e.L.d'.continuousOn.comp (k1.comp (by fun_prop) m2) fun t ht => k2 (m2 t ht)).congr
      fun t ht => G2 t ht.1
  have t1 : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((by fun_prop : Continuous fun t : ℝ => 2 * t).tendsto' 0 0 (mul_zero _)).mono_left
          nhdsWithin_le_nhds,
        by
        filter_upwards [self_mem_nhdsWithin] with t ht using mem_Ioi.2 (mul_pos two_pos ht)⟩
  have t2 : Tendsto (fun t : ℝ => 2 - 2 * t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((by fun_prop : Continuous fun t : ℝ => 2 - 2 * t).tendsto' 1 0
              (by norm_num)).mono_left
          nhdsWithin_le_nhds,
        by
        filter_upwards [self_mem_nhdsWithin] with t ht using
          mem_Ioi.2 (by linarith [mem_Iio.1 ht])⟩
  have e2 : ∀ t ∈ Ico (1 / 2 : ℝ) 1, e.T (G t) = g' (2 - 2 * t) := fun t ht => by
    rw [G2 t ht.1, e.L.r _ (k2 (m2 t ht))]
  have mG : MapsTo G (Ioo 0 1) (S (h e.e)) := fun t ht =>
    by
    rcases le_total t (1 / 2) with h1 | h1
    · rw [G1 t h1]; exact g2 (m1 t ⟨ht.1, h1⟩)
    · rw [G2 t h1]; exact e.L.m' (k2 (m2 t ⟨h1, ht.2⟩))
  refine ⟨G, ?_, mG, ?_, ?_, fun t ht => G1 t ht.2, fun t ht => ⟨e2 t ht, ?_⟩⟩
  · intro t ht
    rcases lt_trichotomy t (1 / 2) with h1 | h1 | h1
    · exact (c1.continuousAt (Ioc_mem_nhds ht.1 h1)).continuousWithinAt
    · rw [hsp]; exact (c1 t ⟨ht.1, h1.le⟩).union (c2 t ⟨h1.ge, ht.2⟩)
    · exact (c2.continuousAt (Ico_mem_nhds h1 ht.2)).continuousWithinAt
  · refine (g3.comp t1).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht using
      congrArg im (G1 t ht.2).symm
  · refine (k3.comp t2).congr' ?_
    filter_upwards [Ico_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht using
      congrArg im (e2 t ht).symm
  · rw [← e2 t ht, e.L.c _ (mG ⟨by linarith [ht.1], ht.2⟩)]

omit hs in
/--
**`StarNear`**: the arc of a star has curves close to two sets that touch at the center, through
the star point.
-/
theorem starNear {e : CanonProof.Arc P h} {z : ℂ} {κ : ℝ → ℂ} (hz : z ∈ Z)
    (X : StarPath r Z Θ e z κ) {L O : Bool → Set ℂ}
    (hL : ∀ b, IsPreconnected (L b) ∧ L b ⊆ U ∧ z ∈ Θ '' L b) (h1 : C e.e ⊆ L false)
    (h2 : C e.f ⊆ L true) (h3 : ∀ i, i ≠ e.e → Disjoint (C i) (L false))
    (h4 : ∀ i, i ≠ e.f → Disjoint (C i) (L true))
    (hr : ∀ w ∈ L false, ∀ l, fl l ≠ e.e → ¬On r θ l (Θ w))
    (hr' : ∀ w ∈ L true, ∀ l, fl l ≠ e.f → ¬On r θ l (Θ w))
    (hO : ∀ b, IsOpen (O b) ∧ L b ⊆ O b) :
    ∃ g : ℝ → ℂ,
      ContinuousOn g (Ioo 0 1) ∧
        MapsTo g (Ioo 0 1) (S (h e.e)) ∧
          Tendsto (fun t => (g t).im) (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun t => (e.T (g t)).im) (𝓝[<] 1) (𝓝 0) ∧
              g (1 / 2) = κ (1 / 2) ∧
                (∀ t ∈ Ioc (0 : ℝ) (1 / 2), P e.e (g t) ∈ O false) ∧
                  ∀ t ∈ Ico (1 / 2 : ℝ) 1, P e.e (g t) ∈ O true :=
  by
  choose s hs using fun j => Ga.fl_surj (p := p) (q := q) j
  have hp := fun j => (hA j).pos
  obtain ⟨W, hW⟩ := strip_rdr M hA N.toNestP e.e
  obtain ⟨W', hW'⟩ := strip_rdr M hA N.toNestP e.f
  have m1 := X.maps half_mem
  have k2 := star_lw N M hA hs hz (X.rev hp) hW'
  change Lw s W' e.f (h e.f) (e.T (κ (1 - 1 / 2))) at k2
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at k2
  have hin : ∀ b, P e.e (κ (1 / 2)) ∈ L b := fun b =>
    by
    obtain ⟨u, hu, e'⟩ := (hL b).2.2
    rw [← M.inj ((hL b).2.1 hu) (strip_maps hA e.e m1).1 (e'.trans X.mid.symm)]; exact hu
  obtain ⟨g, g1, g2, g3, g4, g5⟩ :=
    near_half N M hA hs hW m1 (star_lw N M hA hs hz X hW) (hL false).1 (hL false).2.1 h1
      (hin false) h3 hr (hO false).1 (hO false).2
  obtain ⟨g', k1, k3, k4, k5, k6⟩ :=
    near_half N M hA hs hW' (e.L.m m1) k2 (hL true).1 (hL true).2.1 h2
      (by rw [e.L.c _ m1]; exact hin true) h4 hr' (hO true).1 (hO true).2
  obtain ⟨G, G1, G2, G3, G4, G5, G6⟩ := glue_halves e g1 g2 g5 k1 k3 k6 (by rw [k4, g3])
  refine ⟨G, G1, G2, G3, G4, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [G5 _ ⟨by norm_num, le_rfl⟩, show (2 * (1 / 2) : ℝ) = 1 by norm_num, g3]
  · rw [G5 t ht]; exact g4 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [(G6 t ht).2]; exact k5 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
end
end
end MLC.Nc
