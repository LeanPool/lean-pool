/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaB
public import LeanPool.MandelbrotLocalConnectivity.NcC

/-! # C.2: periodic lifts of vertical arcs do not cross, I: tools

`notes-review/AL-blueprint-B.md`, package T5.
* `cat`, `Wd.cat`: concatenation of curves and of words;
* `Isl z w`: `z`, `w` are in the same petal of `f⁻¹(C)`; `isl_of_half`: the petal over `K m` is
  determined by the half from which a curve arrives;
* `join`: two points of a petal of `f⁻¹(C)` outside `C` are joined by a path off `C`, off the rays
  and off a lift of a vertical arc. **This replaces "slide along the side"**: the petal without
  the cusp is a connected set in an open set.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim

noncomputable section

/-! ## 1. Concatenation -/
/-- first `β`, then `γ` -/
def cat (β γ : ℝ → ℂ) : ℝ → ℂ := fun t => if t ≤ 1 / 2 then β (2 * t) else γ (2 * t - 1)

lemma cat_left {β γ : ℝ → ℂ} {t : ℝ} (h : t ≤ 1 / 2) : cat β γ t = β (2 * t) := ite_eq_left h
lemma cat_right {β γ : ℝ → ℂ} (e : β 1 = γ 0) {t : ℝ} (h : 1 / 2 ≤ t) :
    cat β γ t = γ (2 * t - 1) :=
  by
  rcases eq_or_lt_of_le h with h1 | h1
  · rw [cat_left h1.symm.le, ← h1]; norm_num [e]
  · exact ite_eq_right (not_le.2 h1)
lemma cat_zero {β γ : ℝ → ℂ} : cat β γ 0 = β 0 := by rw [cat_left (by norm_num)]; norm_num
lemma cat_one {β γ : ℝ → ℂ} : cat β γ 1 = γ 1 := by unfold cat; norm_num

lemma Icc_split : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
  (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm

lemma cat_cont {β γ : ℝ → ℂ} (e : β 1 = γ 0) (hβ : ContinuousOn β (Icc 0 1))
    (hγ : ContinuousOn γ (Icc 0 1)) : ContinuousOn (cat β γ) (Icc 0 1) :=
  by
  rw [Icc_split]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact
      (hβ.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        fun t ht => cat_left ht.2
  · exact
      (hγ.comp (f := fun t : ℝ => 2 * t - 1) (by fun_prop) fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        fun t ht => cat_right e ht.1

/-- a property of the points of a concatenation -/
lemma cat_all {β γ : ℝ → ℂ} {P : ℂ → Prop} (hβ : ∀ t ∈ Icc (0 : ℝ) 1, P (β t))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, P (γ t)) : ∀ t ∈ Icc (0 : ℝ) 1, P (cat β γ t) := fun t ht =>
  by
  unfold cat; split_ifs with h
  · exact hβ _ ⟨by linarith [ht.1], by linarith⟩
  · exact hγ _ ⟨by linarith, by linarith [ht.2]⟩
/-- a property of the inner points of a concatenation -/
lemma cat_int {β γ : ℝ → ℂ} {P : ℂ → Prop} (hβ : ∀ t ∈ Ioo (0 : ℝ) 1, P (β t))
    (hm : P (β 1)) (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, P (γ t)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, P (cat β γ t) := fun t ht =>
  by
  unfold cat; split_ifs with h
  · rcases eq_or_lt_of_le h with h1 | h1
    · rw [h1]; norm_num; exact hm
    · exact hβ _ ⟨by linarith [ht.1], by linarith⟩
  · exact hγ _ ⟨by linarith, by linarith [ht.2]⟩

section
variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

/-- the word of a concatenation -/
lemma Wd.cat {F : Set ℂ} (E : Ex r F) {β γ : ℝ → ℂ} {w w' : FL p q} (hβ : Wd r θ β w)
    (hγ : Wd r θ γ w') (e : β 1 = γ 0) : Wd r θ (cat β γ) (w * w') :=
  by
  obtain ⟨W, h1, h2, h3⟩ := hβ
  obtain ⟨W', h4, h5, h6⟩ := hγ
  refine
    ⟨fun t => if t ≤ 1 / 2 then W (2 * t) else w * W' (2 * t - 1), ?_, by norm_num [h2], by
      norm_num [h6]⟩
  rw [Icc_split]
  refine Rdr.union E ?_ ?_ isClosed_Icc isClosed_Icc
  · exact
      (h1.comp (φ := fun t : ℝ => 2 * t) (u := Icc 0 (1 / 2)) (by fun_prop) fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        (fun t ht => cat_left ht.2) fun t ht => ite_eq_left ht.2
  · refine
      ((h4.comp (φ := fun t : ℝ => 2 * t - 1) (u := Icc (1 / 2) 1) (by fun_prop) fun t ht =>
                ⟨by linarith [ht.1], by linarith [ht.2]⟩).mul
            w).congr
        (fun t ht => cat_right e ht.1) fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; norm_num [h3, h5]
    · exact ite_eq_right (not_le.2 h)

/-! ## 2. The petals of `f⁻¹(C)` -/
/-- `z`, `w` are in the same petal of `f⁻¹(C)` -/
def Isl (K : Pt p q → Set ℂ) (z w : ℂ) : Prop :=
  ∃ i, (z ∈ K i ∧ w ∈ K i) ∨ (i ≠ 0 ∧ -z ∈ K i ∧ -w ∈ K i)

namespace NestP
variable (N : NestP c r p q K a θ)
include N

/-- a point that is not over a cusp is in at most one petal -/
lemma uniq {z : ℂ} {i j : Pt p q} (h : ∀ m, f c z ≠ a m) (hi : z ∈ K i) (hj : z ∈ K j) : i = j := by
  by_contra hij
  by_cases e : fl i = fl j
  · have : z ∈ K i ∩ K j := ⟨hi, hj⟩
    rw [N.touch i j hij e, mem_singleton_iff] at this
    exact h _ (by rw [this, N.cyc])
  · exact disjoint_left.1 (N.disj i j e) hi hj

/-- a petal and the opposite of a non-periodic one -/
lemma no_opp {z : ℂ} {i j : Pt p q} (h : ∀ m, f c z ≠ a m) (hi : i ≠ 0) (hj : z ∈ K j) :
    -z ∉ K i := fun h' => h _ (by rw [N.fan i j hi z hj h', fz, N.cyc])

omit N [NeZero p] [NeZero q] in
lemma _root_.MLC.Nc.Isl.symm {z w : ℂ} (h : Isl K z w) : Isl K w z := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inl h.symm⟩
  · exact ⟨i, Or.inr ⟨h.1, h.2.2, h.2.1⟩⟩

lemma isl_trans {x y z : ℂ} (hy : ∀ m, f c y ≠ a m) (h : Isl K x y) (h' : Isl K y z) :
    Isl K x z :=
  by
  have hy' : ∀ m, f c (-y) ≠ a m := fun m => by rw [fz]; exact hy m
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h0, h1, h2⟩⟩ := h <;> obtain ⟨j, ⟨h3, h4⟩ | ⟨h0', h3, h4⟩⟩ := h'
  · obtain rfl := N.uniq hy h2 h3; exact ⟨i, Or.inl ⟨h1, h4⟩⟩
  · exact absurd h3 (N.no_opp hy h0' h2)
  · exact absurd h2 (N.no_opp hy h0 h3)
  · obtain rfl := N.uniq hy' h2 h3; exact ⟨i, Or.inr ⟨h0, h1, h4⟩⟩

lemma isl_K {z w : ℂ} {k : Pt p q} (hw : ∀ m, f c w ≠ a m) (h : Isl K z w) (hk : w ∈ K k) :
    z ∈ K k := by
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h0, h1, h2⟩⟩ := h
  · obtain rfl := N.uniq hw h2 hk; exact h1
  · exact absurd h2 (N.no_opp hw h0 hk)

/-- a curve that arrives at a petal of `f⁻¹(C)`, not at a cusp, is at last in one half -/
lemma arrive {st : ℂ → Bool} {sg sk : Pt p q → Bool} (H : Half r K θ st sg sk) {g : ℝ → ℂ}
    (hc : ContinuousOn g (Icc 0 1)) (hoff : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ K 0)
    (h0 : g 0 ∈ fill c) (ha : ∀ m, f c (g 0) ≠ a m) : ∃ b, ∀ᶠ t in 𝓝[>] 0, st (g t) = b :=
  by
  have h1 : ∀ᶠ z in 𝓝 (g 0), ¬On r θ (0 + 1) (f c z) :=
    by
    have h2 : f c (g 0) ∉ ry r (a (fl (0 + 1 : Pt p q))) (θ (0 + 1)) :=
      by
      rintro (h | ⟨t, ht, h⟩)
      · exact ha _ h
      · exact N.off_fill (l := 0 + 1) ⟨t, ht, h.symm⟩ (N.fill_f h0)
    have fc : Continuous (f c) := by unfold f; fun_prop
    filter_upwards [fc.continuousAt.eventually
        ((N.closed (0 + 1)).isOpen_compl.mem_nhds h2)] with
      z hz h using hz (on_ry h)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬On r θ (0 + 1) (f c (g t)) :=
    by
    have h3 : ContinuousWithinAt g (Ioo 0 1) 0 :=
      (hc 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
    rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos)]; exact h3.eventually h1
  obtain ⟨δ, hδ, h3⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one' ℝ)).1 (h2.and (Ioo_mem_nhdsGT one_pos))
  obtain ⟨b, hb⟩ :=
    const_on H.loc (S := g '' Ioo 0 δ)
      (isPreconnected_Ioo.image _ (hc.mono fun t ht => Ioo_subset_Icc_self (h3 ht).2))
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact
          ⟨hoff t (h3 ht).2, fun h => (h3 ht).1 (N.on_f h), fun h =>
            (h3 ht).1 (by have := N.on_f h; rwa [fz] at this)⟩)
  exact ⟨b, by filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using hb _ ⟨t, ht, rfl⟩⟩

/-- **the petal over `K m` is determined by the half** -/
lemma isl_of_half {st : ℂ → Bool} {sg sk : Pt p q → Bool} (H : Half r K θ st sg sk)
    {z w : ℂ} {m : Pt p q} (hz : f c z ∈ K m) (hw : f c w ∈ K m) (hz' : ∀ j, f c z ≠ a j)
    (hw' : ∀ j, f c w ≠ a j) {α β : Type} {A : Filter α} {B : Filter β} [A.NeBot] [B.NeBot]
    {g : α → ℂ} {h : β → ℂ} (hg : Tendsto g A (𝓝 z)) (hh : Tendsto h B (𝓝 w)) {b : Bool}
    (h1 : ∀ᶠ t in A, st (g t) = b) (h2 : ∀ᶠ t in B, st (h t) = b) : Isl K z w :=
  by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by ring⟩
  by_cases hi : i = 0
  · subst hi
    have key : ∀ x, f c x ∈ K (0 + 1) → x ∈ K 0 := fun x hx =>
      by
      rcases N.pre_iff.1 hx with h | h
      · exact h
      · simpa using N.sym _ h
    exact ⟨0, Or.inl ⟨key z hz, key w hw⟩⟩
  have key :
    ∀ x,
      f c x ∈ K (i + 1) →
        (∀ j, f c x ≠ a j) →
          ∀ {γ : Type} (C : Filter γ) [C.NeBot] (k : γ → ℂ),
            Tendsto k C (𝓝 x) →
              (∀ᶠ t in C, st (k t) = b) → (x ∈ K i ∧ b = sk i) ∨ (-x ∈ K i ∧ b = !sk i) :=
    fun x hx hx' γ C _ k hk hb =>
    by
    have h0 : x ∉ K 0 := fun h =>
      by
      rcases N.pre_iff.1 hx with h3 | h3
      · exact hi (N.uniq hx' h3 h)
      · exact N.no_opp hx' hi h h3
    have hf : x ∈ fill c := by
      rcases N.pre_iff.1 hx with h3 | h3
      · exact N.sub _ h3
      · simpa using N.fill_neg (N.sub _ h3)
    have h3 : st x = b :=
      by
      obtain ⟨t, h4, h5⟩ :=
        ((hk.eventually
                (H.loc x h0 (fun h => N.off_fill h hf) fun h =>
                  N.off_fill h (N.fill_neg hf))).and
            hb).exists
      rw [← h4, h5]
    rcases N.pre_iff.1 hx with h4 | h4
    · exact Or.inl ⟨h4, by rw [← h3, H.petal i hi x h4 h0]⟩
    · refine Or.inr ⟨h4, ?_⟩
      have h5 : -x ∉ K 0 := fun h => h0 (by simpa using N.sym _ h)
      have h6 := H.neg x h0
      rw [H.petal i hi _ h4 h5] at h6
      rw [← h3, h6, Bool.not_not]
  rcases key z hz hz' A g hg h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases key w hw hw' B h hh h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · exact ⟨i, Or.inl ⟨h3, h5⟩⟩
  · rw [h4] at h6; exact absurd h6 (by cases sk i <;> simp)
  · rw [h4] at h6; exact absurd h6 (by cases sk i <;> simp)
  · exact ⟨i, Or.inr ⟨hi, h3, h5⟩⟩

/--
**Joining at a petal.** `z`, `w` in the petal `-K i`, `i ≠ 0`, not at a cusp: a path between them
off `C`, off the rays and off the lift `g` of the vertical arc `v`.
-/
lemma join {k : Pt p q} {x x' : ℝ} {v g : ℝ → ℂ} (hv : Vrt r K a Z (k + 1) x v)
    (hg : Vrt r K a Z k x' g) (e : ∀ t, 0 ≤ t → f c (g t) = v (2 * t)) {i : Pt p q}
    (hi : i ≠ 0) {z w : ℂ} (hz : -z ∈ K i) (hw : -w ∈ K i) (hz' : ∀ j, f c z ≠ a j)
    (hw' : ∀ j, f c w ≠ a j) :
    ∃ δ : ℝ → ℂ,
      ContinuousOn δ (Icc 0 1) ∧
        δ 0 = z ∧
          δ 1 = w ∧
            (∀ t ∈ Icc (0 : ℝ) 1, (∀ j, δ t ∉ K j) ∧ (∀ s, 0 ≤ s → δ t ≠ g s)) ∧
              Wd r θ δ 1 :=
  by
  set F : Set ℂ := (⋃ j, K j) ∪ g '' Ici 0 ∪ ⋃ l, ry r (a (fl l)) (θ l)
  have hF : IsClosed F :=
    ((isClosed_iUnion_of_finite fun j => (N.cpt j).isClosed).union
          (Ga.vrt_closed N hg)).union
      (isClosed_iUnion_of_finite fun l => N.closed l)
  set J : Set ℂ := (fun y => -y) '' (K i \ {a (fl i)})
  have hJ : IsPreconnected J := (N.cut i).image _ continuous_neg.continuousOn
  have h1 : ∀ y ∈ J, y ∉ F := by
    rintro _ ⟨y, ⟨h2, h3⟩, rfl⟩
    have h3 : y ≠ a (fl i) := h3
    have k1 : ∀ j, -y ∉ K j := fun j hj =>
      by
      have h4 := N.fan i j hi _ hj (by rwa [neg_neg])
      have h5 : y = a 0 := neg_injective h4
      by_cases h6 : fl i = 0
      · exact h3 (by rw [h6]; exact h5)
      · have h7 := N.mem 0
        rw [show fl (0 : Pt p q) = 0 from map_zero _, ← h5] at h7
        exact
          disjoint_left.1
            (N.disj i 0 (by rw [show fl (0 : Pt p q) = 0 from map_zero _]; exact h6)) h2 h7
    rintro ((h4 | ⟨s, hs, h4⟩) | h4)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h4; exact k1 j hj
    · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h5 | h5
      · subst h5; exact k1 k (by have := hg.start; rwa [h4] at this)
      · refine hv.off (2 * s) (by positivity) (i + 1) ?_
        rw [← e s h5.le, h4]; exact N.pre_iff.2 (Or.inr (by rwa [neg_neg]))
    · obtain ⟨l, h5 | ⟨t, ht, h5⟩⟩ := mem_iUnion.1 h4
      · exact k1 l (by rw [show -y = a (fl l) from h5]; exact N.mem l)
      · exact N.off_fill (l := l) ⟨t, ht, h5.symm⟩ (N.fill_neg (N.sub i h2))
  have mJ : ∀ y, -y ∈ K i → (∀ j, f c y ≠ a j) → y ∈ J := fun y hy hy' =>
    ⟨-y, ⟨hy, fun h => hy' (fl i + 1) (by rw [← fz, show -y = a (fl i) from h, N.cyc])⟩,
      neg_neg y⟩
  have h2 := hJ.subset_connectedComponentIn (mJ z hz hz') (show J ⊆ Fᶜ from h1)
  have h3 : IsOpen (connectedComponentIn Fᶜ z) := hF.isOpen_compl.connectedComponentIn
  have h4 : IsPathConnected (connectedComponentIn Fᶜ z) :=
    h3.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 (h1 z (mJ z hz hz')))
  obtain ⟨P, hP⟩ := h4.joinedIn z (h2 (mJ z hz hz')) w (h2 (mJ w hw hw'))
  have h5 : ∀ t, P.extend t ∉ F := fun t =>
    by
    have : P.extend t ∈ range P.extend := ⟨t, rfl⟩
    rw [Path.extend_range] at this
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact connectedComponentIn_subset _ _ (hP u)
  refine
    ⟨P.extend, P.continuous_extend.continuousOn, P.extend_zero, P.extend_one, fun t _ =>
      ⟨fun j hj => h5 t (Or.inl (Or.inl (mem_iUnion.2 ⟨j, hj⟩))), fun s hs h =>
        h5 t (Or.inl (Or.inr ⟨s, hs, h.symm⟩))⟩,
      fun _ => 1, ?_, rfl, rfl⟩
  exact rdr_const 1 fun t _ l hl => h5 t (Or.inr (mem_iUnion.2 ⟨l, on_ry hl⟩))
end NestP
end
end
end MLC.Nc
