/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcG
public import LeanPool.MandelbrotLocalConnectivity.MrkA
public import LeanPool.MandelbrotLocalConnectivity.CanonL
public import LeanPool.MandelbrotLocalConnectivity.GaD
public import LeanPool.MandelbrotLocalConnectivity.RgH

/-! # The loop around a flower

`notes-review/AL-blueprint-B.md`, package T11. The strips `S (h j)` with the projections `P j` of
a disk with flowers, read in the plane of the polynomial through the marking `Θ`.
* `strip_cvr`: `Θ ∘ P j` is a covering of the plane without the flowers. `strip_inj`: the word
  determines the point (`WordInj`).
* `coll_wind`: the loop `z ↦ z + 1` has winding number `±1` around the flower `j`. (Compare with a
  circle of the exterior map of the flower; `Annul.Ext.exists_log`.)
* `shift_word`: **near the lower line the word changes under `z ↦ z + 1` by `j ^ (±1)`.** The
  logarithm of `Ga.cut` jumps by `±2πi` at the ray `s j`, so the exponent of `j` in the word is a
  winding number.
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

theorem rm : Ident.RiemannMapping := Unif.riemannMapping Uz.planeUnif schoenflies

/-! ## 1. Strips are coverings -/
section
variable (M : Mrk K U C Θ) (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j))
include M hA

omit [NeZero q] in
theorem exists_sys : ∃ h₀ P₀, Sys (U \ ⋃ i, C i) (allF U C) (allP P P₀) (allh h h₀) := by
  obtain ⟨h₀, P₀, hO⟩ := outerCoverExists Uz.planeUnif rm U p C M.holes
  exact ⟨h₀, P₀, sys M.holes (extRiemann rm) hA hO⟩

omit [NeZero p] [NeZero q] M in
lemma strip_maps (j : ZMod p) {z : ℂ} (hz : z ∈ S (h j)) : P j z ∈ U \ ⋃ i, C i := (hA j).cover.1 hz

omit [NeZero q] in
theorem strip_cvr (j : ZMod p) : Cvr (fun x : S (h j) => Θ (P j x)) (⋃ i, K i)ᶜ :=
  by
  obtain ⟨Λ, l1, l2, l3⟩ := M.exists_inv
  have h1 : ∀ u ∈ U \ ⋃ i, C i, Θ u ∈ (⋃ i, K i)ᶜ := fun u hu hc => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc; exact M.off hu i hi
  have h2 : ∀ w ∈ (⋃ i, K i)ᶜ, Λ w ∈ U \ ⋃ i, C i := fun w hw =>
    ⟨(l2 w).1, fun hc => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hc
      obtain ⟨i, -, hi⟩ := M.petal hj
      rw [(l2 w).2] at hi; exact hw (mem_iUnion.2 ⟨i, hi⟩)⟩
  let e : ↥(U \ ⋃ i, C i) ≃ₜ ↥(⋃ i, K i)ᶜ :=
    { toFun := fun u => ⟨Θ u, h1 u u.property⟩
      invFun := fun w => ⟨Λ w, h2 w w.property⟩
      left_inv := fun u => Subtype.ext (l3 u u.property.1)
      right_inv := fun w => Subtype.ext (l2 w).2
      continuous_toFun :=
        (continuousOn_iff_continuous_domRestrict.1 (M.cont.mono sdiff_subset)).subtype_mk _
      continuous_invFun := (l1.comp continuous_subtypeVal).subtype_mk _ }
  obtain ⟨hm, hc⟩ := (hA j).cover
  refine ⟨⟨fun x => h1 _ (hm x.property), ?_⟩, fun w hw => ?_⟩
  · exact hc.homeomorph_comp e
  · obtain ⟨z, hz, e'⟩ :=
      cov_surj M.holes.isOpen (M.holes.preconn (extRiemann rm)) (hA j).pos
        (cov_of M.holes.isOpen (hA j).holo (hA j).cover) hm _ (h2 w hw)
    exact ⟨⟨z, hz⟩, by change Θ (P j z) = w; rw [e', (l2 w).2]⟩

omit [NeZero q] in
lemma strip_cont (j : ZMod p) : ContinuousOn (fun z => Θ (P j z)) (S (h j)) :=
  (M.cont.comp (hA j).holo.continuousOn fun _ hz => (strip_maps hA j hz).1)

omit [NeZero p] M in
lemma strip_ne (j : ZMod p) : (S (h j)).Nonempty :=
  ⟨((h j / 2 : ℝ) : ℂ) * I, by have := (hA j).pos; simp only [S, mem_ofPred_eq,
      im_ofReal_mul, I_im, mul_one]; constructor <;> linarith⟩

lemma strip_off (N : NestP c r p q K a θ) (j : ZMod p) {z : ℂ} (hz : z ∈ S (h j))
    (i : ZMod p) : Θ (P j z) ≠ a i := fun e =>
  by
  obtain ⟨l, rfl⟩ : ∃ l : Pt p q, fl l = i := Ga.fl_surj i
  exact M.off (strip_maps hA j hz) l (e ▸ N.mem l)

lemma strip_rdr (N : NestP c r p q K a θ) (j : ZMod p) :
    ∃ W : ℂ → FL p q, Rdr r θ (fun z => Θ (P j z)) (S (h j)) W :=
  readerE N (convex_S _) (strip_cont M hA j) fun _ hz i => strip_off M hA N j hz i

/-- **`WordInj`** -/
theorem strip_inj (N : NestP c r p q K a θ) (hs : ∀ j, fl (s j) = j) (j : ZMod p)
    {W : ℂ → FL p q} (hW : Rdr r θ (fun z => Θ (P j z)) (S (h j)) W) {z z' : ℂ}
    (hz : z ∈ S (h j)) (hz' : z' ∈ S (h j)) (e : Θ (P j z) = Θ (P j z'))
    (e' : proj s (W z) = proj s (W z')) : z = z' :=
  by
  have := (convex_S (h j)).contractibleSpace (strip_ne hA j)
  have := (convex_S (h j)).locallyPathConnectedSpace
  exact
    congrArg Subtype.val
      (N.word_inj (E := S (h j)) (strip_cvr M hA j) hs (W := fun x => W x)
        (hW.comp continuous_subtypeVal.continuousOn fun x _ => x.property) (z := ⟨z, hz⟩) (z' :=
        ⟨z', hz'⟩) e e')
end

/-! ## 2. Relations between points of a strip -/
section
variable {X : Type*} [TopologicalSpace X]

/-- the words of `x` and `y` differ by a power of `j` on the right -/
def Rl (s : ZMod p → Pt p q) (W : X → FL p q) (j : ZMod p) (x y : X) : Prop :=
  ∃ m : ℤ, proj s (W y) = proj s (W x) * FreeGroup.of j ^ m

omit [NeZero p] [NeZero q] [TopologicalSpace X] in
lemma Rl.symm {W : X → FL p q} {j : ZMod p} {x y : X} (e : Rl s W j x y) : Rl s W j y x :=
  by obtain ⟨m, hm⟩ := e; exact ⟨-m, by rw [hm]; group⟩
omit [NeZero p] [NeZero q] [TopologicalSpace X] in
lemma Rl.trans {W : X → FL p q} {j : ZMod p} {x y z : X} (e : Rl s W j x y) (e' : Rl s W j y z)
    : Rl s W j x z := by
  obtain ⟨m, hm⟩ := e; obtain ⟨n, hn⟩ := e'; exact ⟨m + n, by rw [hn, hm]; group⟩

/-- a connected set that meets, of the rays `s i`, only the ray `s j` -/
lemma rl_of {F : Set ℂ} (E : Ex r F) {G : X → ℂ} {W : X → FL p q} {t : Set X}
    (hW : Rdr r θ G t W) (ht : IsPreconnected t) {j : ZMod p}
    (h : ∀ x ∈ t, ∀ l, On r θ l (G x) → fl l = j) {x y : X} (hx : x ∈ t) (hy : y ∈ t) :
    Rl s W j x y :=
  by
  refine
    ht.induction₂ (fun x y => Rl s W j x y) (fun x hx => ?_)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hx hy
  filter_upwards [(rdr_iff E).1 hW x hx] with y hy
  by_cases ho : ∃ l, On r θ l (G x)
  · obtain ⟨l, hl⟩ := ho
    rw [Rl, hy.1 l hl]; split_ifs
    · have := h x hx l hl
      rw [map_mul]; by_cases hj : s (fl l) = l
      · exact
          ⟨1, by
            rw [show proj s (FreeGroup.of l) = FreeGroup.of (fl l) by simp [proj, hj], this,
              zpow_one]⟩
      · exact ⟨0, by rw [show proj s (FreeGroup.of l) = 1 by simp [proj, hj]]; simp⟩
    · exact ⟨0, by simp⟩
  · push Not at ho; exact ⟨0, by rw [hy.2 ho]; simp⟩
end

/-! ## 3. The winding number of the loop -/
section
variable (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
  (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j))
include N

lemma flw_full (j : ZMod p) : IsPreconnected (Ga.Flw K j)ᶜ :=
  by
  have :=
    Rg.full_biUnion (K := K) (a := a j) (Finset.univ.filter fun i : Pt p q => fl i = j)
      (fun i _ => N.cpt i) (fun i _ => N.full i)
      (fun i hi => (Finset.mem_filter.1 hi).2 ▸ N.mem i)
      (fun i hi k hk hik => by
        rw [N.touch i k hik
            ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hk).2.symm),
          (Finset.mem_filter.1 hi).2])
  simpa [Ga.Flw] using this

omit N in
lemma cusp_flw (N : NestP c r p q K a θ) (j : ZMod p) : a j ∈ Ga.Flw K j := by
  obtain ⟨l, rfl⟩ : ∃ l : Pt p q, fl l = j := Ga.fl_surj j
  exact Ga.mem_flw.2 ⟨l, rfl, N.mem l⟩

omit [NeZero q] N in
include M hA in
/-- a logarithm on the strip -/
lemma strip_log (j : ZMod p) {b : ℂ} (hb : b ∈ Ga.Flw K j) :
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ (S (h j)) ∧ ∀ z ∈ S (h j), exp (ℓ z) = Θ (P j z) - b :=
  by
  obtain ⟨z₀, h0⟩ := strip_ne hA j
  obtain ⟨i, -, hi⟩ := Ga.mem_flw.1 hb
  have hne : ∀ z ∈ S (h j), Θ (P j z) - b ≠ 0 := fun z hz e =>
    M.off (strip_maps hA j hz) i (sub_eq_zero.1 e ▸ hi)
  obtain ⟨g, g1, g2, -⟩ :=
    CoverFacts.ex_lift (convex_S (h j)) ((strip_cont M hA j).sub continuousOn_const) hne h0
      (a := log (Θ (P j z₀) - b) / -(2 * π * I))
      (by
        rw [CoverFacts.ex, mul_div_cancel₀ _ (neg_ne_zero.2 two_pi_I_ne_zero),
          exp_log (hne _ h0)];
        rfl)
  exact ⟨fun z => -(2 * π * I) * g z, continuousOn_const.mul g1, g2⟩

omit N in
/-- a continuous function with values in `2πiℤ` is constant on a connected set -/
lemma int_const {X : Type*} [TopologicalSpace X] {f : X → ℂ} {t : Set X}
    (ht : IsPreconnected t) (hf : ContinuousOn f t)
    (hi : ∀ x ∈ t, ∃ n : ℤ, f x = n * (2 * π * I)) {x y : X} (hx : x ∈ t) (hy : y ∈ t) :
    f y = f x := by
  have := isPreconnected_iff_preconnectedSpace.1 ht
  have h1 : IsLocallyConstant fun x : t => f x :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      Ga.int_loc (f := fun x : t => f x)
        (continuousOn_iff_continuous_domRestrict.1 hf).continuousAt
        (Eventually.of_forall fun y => hi y y.property)
  exact
    h1.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨y, hy⟩ : t))
      (mem_univ (⟨x, hx⟩ : t))

include M hA in
/-- a circle of the exterior map, lifted to the collar -/
lemma circle_lift (j : ZMod p) :
    ∃ (φ Θe : ℂ → ℂ) (ρ : ℝ) (F : ℝ → S (h j)),
      Annul.Ext (Ga.Flw K j) φ Θe ∧
        0 < ρ ∧
          Continuous F ∧
            (∀ t, Θ (P j (F t)) = φ (exp ((ρ : ℝ) + t * (2 * π * I)))) ∧
              ∃ m : ℤ, (F 1 : ℂ) = F 0 + m :=
  by
  have hp := (hA j).pos
  have hCF : Θ '' C j = Ga.Flw K j := M.img j
  have hU : ∀ z ∈ S (h j), P j z ∈ U := fun z hz => (strip_maps hA j hz).1
  have hnt : (Ga.Flw K j).Nontrivial := by
    rw [← hCF]; exact (M.holes.nontriv j).image_of_injOn (M.inj.mono (M.holes.sub j))
  obtain ⟨φ, Θe, X⟩ :=
    extRiemann rm (Ga.Flw K j) (Ga.flw_cpt N.toNestP j)
      ⟨⟨a j, cusp_flw N.toNestP j⟩, Ga.flw_conn N.toNestP j⟩ (flw_full N j) hnt
  have hq : S (h j / 4) ⊆ S (h j / 2) := S_mono (by linarith)
  have hq' : S (h j / 2) ⊆ S (h j) := S_mono (by linarith)
  have hV : IsOpen (Θ '' (C j ∪ P j '' S (h j / 4))) :=
    M.opn _
      (union_subset (M.holes.sub j) (by rintro _ ⟨z, hz, rfl⟩; exact hU z (hq' (hq hz))))
      ((hA j).collar.nhd _ (by linarith) (by linarith))
  obtain ⟨ρ, hρ, hfar⟩ := X.far hV (by rw [← hCF]; exact image_mono subset_union_left)
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℂ, ∀ t, w t = exp ((ρ / 2 : ℝ) + t * (2 * π * I)) :=
    ⟨_, fun _ => rfl⟩
  have hwc : Continuous w := by
    rw [funext hw]
    exact
      Complex.continuous_exp.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hwn : ∀ t, ‖w t‖ = Real.exp (ρ / 2) := fun t =>
    by
    rw [hw, norm_exp]; congr 1
    rw [add_re, ofReal_re,
      show (t * (2 * π * I) : ℂ) = ((t * (2 * π) : ℝ) : ℂ) * I by push_cast; ring,
      re_ofReal_mul, I_re, mul_zero, add_zero]
  have hw1 : ∀ t, 1 < ‖w t‖ := fun t => by
    rw [hwn]
    exact Real.one_lt_exp_iff.2 (by linarith)
  have hz : ∀ t, ∃ z ∈ S (h j / 4), Θ (P j z) = φ (w t) := fun t =>
    by
    obtain ⟨u, hu | ⟨z, hz, rfl⟩, e⟩ :=
      hfar (w t) (hw1 t) (by rw [hwn]; exact Real.exp_lt_exp.2 (by linarith))
    · exact absurd (hCF ▸ mem_image_of_mem Θ hu) (e ▸ X.φ_notMem _ (hw1 t))
    · exact ⟨z, hz, e⟩
  have hφ : Continuous fun t => φ (w t) := X.φ_diff.continuousOn.comp_continuous hwc hw1
  obtain ⟨z₀, z1, z2⟩ := hz 0
  obtain ⟨F, f1, f2, f3⟩ :=
    (strip_cvr M hA j).lift hφ
      (fun t => by
        obtain ⟨z, z3, z4⟩ := hz t
        rw [← z4]
        exact (strip_cvr M hA j).maps ⟨z, hq' (hq z3)⟩)
      (a₀ := 0) (e₀ := ⟨z₀, hq' (hq z1)⟩) z2
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys M hA
  have hst : ∀ t, (F t : ℂ) ∈ S (h j / 2) := fun t =>
    stay Sy (e := some j) (α := fun t => (F t : ℂ)) isPreconnected_univ
      (continuous_subtypeVal.comp f1).continuousOn (fun t _ => (F t).property)
      (fun t _ => by
        obtain ⟨z, z3, z4⟩ := hz t
        exact
          ⟨some j, z, hq z3,
            M.inj (hU z (hq' (hq z3))) (hU _ (F t).property) (z4.trans (f3 t).symm)⟩)
      (mem_univ 0) (by rw [f2]; exact hq z1) t (mem_univ t)
  have hw01 : w 1 = w 0 := by rw [hw, hw, exp_add, exp_add]; simp
  obtain ⟨m, hm⟩ :=
    (hA j).collar.inj _ (hst 0) _ (hst 1)
      (M.inj (hU _ (F 0).property) (hU _ (F 1).property)
        ((f3 0).trans (by rw [← hw01]; exact (f3 1).symm)))
  exact ⟨φ, Θe, ρ / 2, F, X, by linarith, f1, fun t => by rw [← hw]; exact f3 t, m, hm⟩

include M hA in
theorem coll_wind (j : ZMod p) {ℓ : ℂ → ℂ} (l1 : ContinuousOn ℓ (S (h j)))
    (l2 : ∀ z ∈ S (h j), exp (ℓ z) = Θ (P j z) - a j) {n : ℤ}
    (hn : ∀ z ∈ S (h j), ℓ (z + 1) = ℓ z + n * (2 * π * I)) : n = 1 ∨ n = -1 :=
  by
  obtain ⟨φ, Θe, ρ, F, X, hρ, f1, f3, m, hm⟩ := circle_lift N M hA j
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℂ, ∀ t, w t = exp ((ρ : ℝ) + t * (2 * π * I)) := ⟨_, fun _ => rfl⟩
  have hwc : Continuous w := by
    rw [funext hw]
    exact Complex.continuous_exp.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hw1 : ∀ t, 1 < ‖w t‖ := fun t =>
    by
    rw [hw, norm_exp, add_re, ofReal_re,
      show (t * (2 * π * I) : ℂ) = ((t * (2 * π) : ℝ) : ℂ) * I by push_cast; ring,
      re_ofReal_mul, I_re, mul_zero, add_zero]
    exact Real.one_lt_exp_iff.2 hρ
  have hw01 : w 1 = w 0 := by rw [hw, hw, exp_add, exp_add]; simp
  obtain ⟨L, L1, L2⟩ := X.exists_log (cusp_flw N.toNestP j)
  have hexp : ∀ t : ℝ, exp (ℓ (F t)) = exp (L (w t) + ((ρ : ℝ) + t * (2 * π * I))) :=
    fun t => by rw [l2 _ (F t).property, exp_add, f3 t, ← hw]; exact (L2 _ (hw1 t)).symm
  have key :=
    int_const (f := fun t : ℝ => ℓ (F t) - (L (w t) + ((ρ : ℝ) + t * (2 * π * I))))
      isPreconnected_univ
      ((l1.comp_continuous (continuous_subtypeVal.comp f1) fun t => (F t).property).sub
          ((L1.comp_continuous hwc hw1).add
            (continuous_const.add
              (Complex.continuous_ofReal.mul continuous_const)))).continuousOn
      (fun t _ => Ga.exp_diff (hexp t)) (mem_univ 0) (mem_univ 1)
  have hit : ∀ m : ℤ, ∀ z ∈ S (h j), ℓ (z + m) = ℓ z + m * n * (2 * π * I) := fun m => by
    induction m using Int.induction_on with
    | zero => intro z _; simp
    | succ i ih =>
      intro z hz
      have := hn _ (add_mem hz i)
      rw [ih z hz] at this
      push_cast at this ⊢; rw [← add_assoc, this]; ring
    | pred i ih =>
      intro z hz
      have h1 := hn _ (add_mem hz (-(i : ℤ) - 1))
      have h2 := ih z hz
      push_cast at h1 h2 ⊢
      rw [show z + (-(i : ℂ) - 1) + 1 = z + -(i : ℂ) by ring, h2] at h1
      linear_combination -h1
  have h1 : ((m * n : ℤ) : ℂ) = 1 :=
    by
    have h2 := hit m _ (F 0).property
    rw [← hm] at h2
    simp only [hw01, h2] at key
    have h3 : ((m * n : ℤ) : ℂ) * (2 * π * I) = 1 * (2 * π * I) := by
      push_cast at key ⊢
      linear_combination key
    exact mul_right_cancel₀ two_pi_I_ne_zero h3
  have h2 : m * n = 1 := by exact_mod_cast h1
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ h2)
end

/-! ## 4. The word of the loop -/
section
variable (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
  (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) (hs : ∀ j, fl (s j) = j)
include N M hA

/-- near the lower line there are only rays of the flower `j` -/
lemma low_zone (j : ZMod p) :
    ∃ ε > 0, ∀ z ∈ S (h j), z.im < ε → ∀ l, On r θ l (Θ (P j z)) → fl l = j :=
  by
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys M hA
  have hc : IsClosed (⋃ l ∈ {l : Pt p q | fl l ≠ j}, ry r (a (fl l)) (θ l)) :=
    (toFinite _).isClosed_biUnion fun l _ => N.closed l
  have hO : IsOpen (U ∩ Θ ⁻¹' (⋃ l ∈ {l : Pt p q | fl l ≠ j}, ry r (a (fl l)) (θ l))ᶜ) :=
    M.cont.isOpen_inter_preimage M.holes.open' hc.isOpen_compl
  have hCO : C j ⊆ U ∩ Θ ⁻¹' (⋃ l ∈ {l : Pt p q | fl l ≠ j}, ry r (a (fl l)) (θ l))ᶜ :=
    fun u hu =>
    ⟨M.holes.sub j hu, fun h1 =>
      by
      obtain ⟨i, rfl, hi⟩ := M.petal hu
      obtain ⟨l, hl, e | ⟨t, ht, e⟩⟩ := mem_iUnion₂.1 h1
      · exact
          disjoint_left.1 (N.disj _ _ hl) (N.mem l)
            (by rw [← show Θ u = a (fl l) from e]; exact hi)
      · exact N.ex.esc _ t ht (by change r (θ l) t = Θ u at e; rw [e]; exact N.sub i hi)⟩
  obtain ⟨ε, h1, h2⟩ := (Sy.af (some j)).low _ (hO.mem_nhdsSet.2 hCO)
  exact
    ⟨ε, h1, fun z hz hd l hl => by
      by_contra hne
      exact (h2 z hz hd).2 (mem_iUnion₂.2 ⟨l, hne, on_ry hl⟩)⟩

include hs in
/-- the exponent of `j` is a winding number -/
lemma expo_wind (j : ZMod p) {W : ℂ → FL p q}
    (hW : Rdr r θ (fun z => Θ (P j z)) (S (h j)) W) {ℓ : ℂ → ℂ}
    (l1 : ContinuousOn ℓ (S (h j))) (l2 : ∀ z ∈ S (h j), exp (ℓ z) = Θ (P j z) - a j) :
    ∃ (d : ℤ) (χ : FreeGroup (ZMod p) →* Multiplicative ℤ),
      (d = 1 ∨ d = -1) ∧
        (∀ i, χ (FreeGroup.of i) = if i = j then Multiplicative.ofAdd 1 else 1) ∧
          ∀ z ∈ S (h j),
            ∀ z' ∈ S (h j),
              Θ (P j z) = Θ (P j z') →
                ℓ z + d * (χ (proj s (W z))).toAdd * (2 * π * I) =
                  ℓ z' + d * (χ (proj s (W z'))).toAdd * (2 * π * I) :=
  by
  classical
  obtain ⟨L, d, hd, L1, L2, L3⟩ :=
    Ga.cut N.ex (Ga.flw_cpt N.toNestP j) (Ga.flw_conn N.toNestP j) (Ga.flw_sub N.toNestP j)
      (cusp_flw N.toNestP j) (N.land' hs j)
  let χ : FreeGroup (ZMod p) →* Multiplicative ℤ :=
    FreeGroup.lift fun i => if i = j then Multiplicative.ofAdd 1 else 1
  have hχ : ∀ i, χ (FreeGroup.of i) = if i = j then Multiplicative.ofAdd 1 else 1 :=
    fun i => FreeGroup.lift_apply_of
  have hG := strip_cont M hA j
  have hoff : ∀ z ∈ S (h j), Θ (P j z) ∉ Ga.Flw K j := fun z hz hc => by
    obtain ⟨i, -, hi⟩ := Ga.mem_flw.1 hc; exact M.off (strip_maps hA j hz) i hi
  let v : ℂ → ℂ := fun z => ℓ z - L (Θ (P j z)) + d * (χ (proj s (W z))).toAdd * (2 * π * I)
  have hv : ∀ z ∈ S (h j), ∀ᶠ y in 𝓝[S (h j)] z, v z = v y := fun z hz =>
    by
    have hSz : 𝓝[S (h j)] z = 𝓝 z := (isOpen_S _).nhdsWithin_eq hz
    have hGz : ContinuousAt (fun z => Θ (P j z)) z :=
      hG.continuousAt ((isOpen_S _).mem_nhds hz)
    have hlz : ContinuousAt ℓ z := l1.continuousAt ((isOpen_S _).mem_nhds hz)
    have hr := proj_rdr N.ex hs hW hz
    rw [hSz] at hr ⊢
    by_cases ho : On r θ (s j) (Θ (P j z))
    · obtain ⟨t, ht, e⟩ := id ho
      obtain ⟨Λ, k1, k2⟩ := L3 t ht
      rw [← e] at k1 k2
      have k3 := hGz.eventually k2
      have k4 :=
        Ga.int_loc (f := fun y => ℓ y - Λ (Θ (P j y)))
          (hlz.sub (k1.comp (f := fun z => Θ (P j z)) hGz))
          (by
            filter_upwards [k3, (isOpen_S _).mem_nhds hz] with y h1 h2 using
              Ga.exp_diff (by rw [l2 y h2, h1.1]))
      have h0 := k3.self_of_nhds.2.2 (on_npl N.ex ho)
      filter_upwards [k3, k4, hr] with y h1 h2 h3
      have h4 := h3.1 j ho
      by_cases hP : Pl r θ (s j) (Θ (P j y))
      · rw [ite_eq_left hP] at h4
        simp only [v, h4, h0, h1.2.1 hP, map_mul, hχ, ite_true, toAdd_mul, toAdd_ofAdd]
        push_cast; linear_combination -h2
      · rw [ite_eq_right hP] at h4
        simp only [v, h4, h0, h1.2.2 hP]; linear_combination -h2
    · have k1 : ContinuousAt L (Θ (P j z)) :=
        L2 _ (hoff z hz) fun ⟨t, ht, e⟩ => ho ⟨t, ht, e.symm⟩
      have k4 :=
        Ga.int_loc (f := fun y => ℓ y - L (Θ (P j y)))
          (hlz.sub (k1.comp (f := fun z => Θ (P j z)) hGz))
          (by
            filter_upwards [(isOpen_S _).mem_nhds hz] with y h2 using
              Ga.exp_diff (by rw [l2 y h2, L1 _ (hoff y h2)]))
      filter_upwards [k4, hr] with y h2 h3
      have h4 : χ (proj s (W y)) = χ (proj s (W z)) :=
        by
        by_cases h5 : ∃ i, On r θ (s i) (Θ (P j z))
        · obtain ⟨i, hi⟩ := h5
          have hij : i ≠ j := by rintro rfl; exact ho hi
          rw [h3.1 i hi]; split_ifs
          · rw [map_mul, hχ, ite_eq_right hij, mul_one]
          · rfl
        · push Not at h5; rw [h3.2 h5]
      simp only [v, h4]; linear_combination -h2
  refine ⟨d, χ, hd, hχ, fun z hz z' hz' e => ?_⟩
  have h1 :=
    (convex_S (h j)).isPreconnected.induction₂ (fun x y => v x = v y) hv
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hz hz'
  simp only [v, e] at h1
  linear_combination h1

include hs in
/--
**The word of the loop**: `y ↦ y + 1` changes the word by `j ^ (±1)`, at all points `y` whose word
differs by a power of `j` from the words near the lower line.
-/
theorem shift_word (j : ZMod p) {W : ℂ → FL p q}
    (hW : Rdr r θ (fun z => Θ (P j z)) (S (h j)) W) :
    ∃ k : ℤ,
      (k = 1 ∨ k = -1) ∧
        ∃ ε > 0,
          (∀ x ∈ S (h j), x.im < ε → ∀ y ∈ S (h j), y.im < ε → Rl s W j x y) ∧
            ∀ x ∈ S (h j),
              x.im < ε →
                ∀ y ∈ S (h j),
                  Rl s W j x y → proj s (W (y + 1)) = proj s (W y) * FreeGroup.of j ^ k :=
  by
  obtain ⟨ε, e1, e2⟩ := low_zone N M hA j
  have hp := (hA j).pos
  have hz : ∀ x ∈ S (h j), x.im < ε → ∀ y ∈ S (h j), y.im < ε → Rl s W j x y :=
    fun x hx hx' y hy hy' =>
    rl_of N.ex (hW.mono inter_subset_left) (t := S (h j) ∩ {z | z.im < ε})
      ((convex_S _).inter (convex_halfSpace_im_lt ε)).isPreconnected
      (fun x hx => e2 x hx.1 hx.2) ⟨hx, hx'⟩ ⟨hy, hy'⟩
  have h1 : ∀ z ∈ S (h j), z + 1 ∈ S (h j) := fun z hz => by simpa using add_mem hz 1
  have hper : ∀ z ∈ S (h j), Θ (P j (z + 1)) = Θ (P j z) := fun z hz => by
    rw [(hA j).period z hz]
  obtain ⟨g, hg⟩ :=
    readerU (convex_S (h j)).isPreconnected hW
      (((hW.comp (φ := fun z => z + 1) (by fun_prop) h1).congr
        (fun z hz => (hper z hz).symm) fun _ _ => rfl))
        -- the base point
  obtain ⟨b, b1, b2⟩ : ∃ b ∈ S (h j), b.im < ε :=
    by
    refine ⟨((min ε (h j) / 2 : ℝ) : ℂ) * I, ?_, ?_⟩ <;> have h0 := lt_min e1 hp <;>
        have h2 := min_le_left ε (h j) <;>
      have h3 := min_le_right ε (h j)
    · simp only [S, mem_ofPred_eq, im_ofReal_mul, I_im, mul_one]; constructor <;> linarith
    · simp only [im_ofReal_mul, I_im, mul_one]; linarith
  obtain ⟨k, hk⟩ := hz b b1 b2 (b + 1) (h1 b b1) (by simpa using b2)
  have hall :
    ∀ y ∈ S (h j), Rl s W j b y → proj s (W (y + 1)) = proj s (W y) * FreeGroup.of j ^ k :=
    fun y hy ⟨i, hi⟩ => by
    have h2 := congrArg (proj s) (hg y hy)
    have h3 := congrArg (proj s) (hg b b1)
    simp only [map_mul] at h2 h3
    rw [h3] at hk
    have h4 : proj s g = proj s (W b) * FreeGroup.of j ^ k * (proj s (W b))⁻¹ :=
      eq_mul_inv_of_mul_eq hk
    rw [h2, h4, hi, mul_assoc _ (_ ^ i), ← zpow_add, add_comm, zpow_add]; group
  refine
    ⟨k, ?_, ε, e1, hz, fun x hx hx' y hy h => hall y hy ((hz b b1 b2 x hx hx').trans h)⟩
      -- the winding number
  obtain ⟨ℓ, l1, l2⟩ := strip_log M hA j (cusp_flw N.toNestP j)
  obtain ⟨d, χ, hd, hχ, hv⟩ := expo_wind N M hA hs j hW l1 l2
  have hint : ∀ z ∈ S (h j), ∃ n : ℤ, ℓ (z + 1) - ℓ z = n * (2 * π * I) := fun z hz =>
    Ga.exp_diff (by rw [l2 _ (h1 z hz), l2 z hz, hper z hz])
  obtain ⟨n, hn⟩ := hint b b1
  have hn' : ∀ z ∈ S (h j), ℓ (z + 1) = ℓ z + n * (2 * π * I) := fun z hz =>
    by
    have :=
      int_const (convex_S (h j)).isPreconnected (f := fun z => ℓ (z + 1) - ℓ z)
        ((l1.comp (by fun_prop) h1).sub l1) hint b1 hz
    beta_reduce  at this
    linear_combination this + hn
  have hu := coll_wind N M hA j l1 l2 hn'
  have h5 := hv (b + 1) (h1 b b1) b b1 (hper b b1)
  rw [hall b b1 ⟨0, by simp⟩, map_mul, map_zpow, hχ, ite_eq_left rfl, hn' b b1, toAdd_mul,
    toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at h5
  have h6 : ((n + d * k : ℤ) : ℂ) * (2 * π * I) = 0 := by push_cast at h5 ⊢; linear_combination h5
  have h7 : n + d * k = 0 := by
    exact_mod_cast (mul_eq_zero.1 h6).resolve_right two_pi_I_ne_zero
  rcases hu with rfl | rfl <;> rcases hd with rfl | rfl <;> omega
end
end
end MLC.Nc
