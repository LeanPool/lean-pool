/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Lemma63.Defs
public import LeanPool.PlanarHalvingLines.Packing

/-! # Congruence properties across leaves of a segment -/

@[expose] public section

noncomputable section


namespace Halving
namespace Lemma63

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

section Congr

variable (π : Proc N Φ C)

open Classical in
theorem centre_congr (prev : Fin N → C → List (SegRec N)) (l : ℕ) {h h' : C × List (SegRec N)}
    {c c' : C} {v v' : ℤ} {p : Fin N} (hg : π.Good h c v p) (hg' : π.Good h' c' v' p)
    (e1 : h = h') (e2 : c = c') (e3 : v = v') :
    π.centre prev l h c v p hg = π.centre prev l h' c' v' p hg' := by
  subst e1 e2 e3; rfl

open Classical in
theorem lmass_congr (prev : Fin N → C → List (SegRec N)) (l : ℕ) {h h' : C × List (SegRec N)}
    {c c' : C} {v v' : ℤ} {p : Fin N} (hg : π.Good h c v p) (hg' : π.Good h' c' v' p)
    (e1 : h = h') (e2 : c = c') (e3 : v = v') :
    π.lmass prev l h c v p hg = π.lmass prev l h' c' v' p hg' := by
  subst e1 e2 e3; rfl

variable {π}
open Classical in
theorem mem_atom_iff (l : ℕ) (g0 g : Φ) :
    g ∈ π.atom l g0 ↔
      (π.hist l g = π.hist l g0 ∧ π.cOf l g = π.cOf l g0 ∧ π.vOf l g = π.vOf l g0) ∧
        π.selected l g := by
  rw [π.mem_atom, π.model_obs, π.obs32_eq]

open Classical in
theorem atom_eq_of_mem {l : ℕ} {g0 g : Φ} (hg : g ∈ π.atom l g0) : π.atom l g = π.atom l g0 := by
  have h1 := ((π.mem_atom l g0 g).1 hg).1
  ext g'
  rw [π.mem_atom, π.mem_atom, h1]

open Classical in
theorem Dsc_eq_of_mem {l : ℕ} {g0 g : Φ} (hg : g ∈ π.atom l g0) : π.Dsc l g = π.Dsc l g0 := by
  have h1 := ((mem_atom_iff l g0 g).1 hg).1.1
  unfold Proc.Dsc
  rw [h1]

end Congr

section Records

variable {π : Proc N Φ C}

open Classical in
theorem card_over_records (hH : π.Hyp) (hδ : 0 ≤ π.δK) (l : ℕ) (g0 : Φ) :
    ((((π.atom l g0).filter (fun g => Proc.Over hH l g)).image (π.recOf l)).card : ℝ) ≤
      4 * 2 ^ π.Dsc l g0 := by
  have hg0 := Proc.good_of_flag hH l g0
  have hD0 : 0 ≤ π.Dsc l g0 := π.Dsc_nonneg hδ l g0
  let T0 := π.tree (π.RecF l) l (π.hist l g0) (π.cOf l g0) (π.vOf l g0) (π.P g0) hg0
  let D := π.scale l (π.hist l g0)
  let X := {q // q ∈ π.locSet (π.hist l g0) (π.cOf l g0) (π.vOf l g0)}
  have hgq : ∀ q : X, π.Good (π.hist l g0) (π.cOf l g0) (π.vOf l g0) q.val := fun q => ⟨q.property,
      hg0.2⟩
  have hmemP : ∀ g ∈ π.atom l g0, π.P g ∈ π.locSet (π.hist l g0) (π.cOf l g0) (π.vOf l g0) :=
    fun g hg => Proc.atom_sub_loc hH l g0 g hg
  let cenX : X → X := fun q => T0.cen D (T0.leafLevel D q - 1) q
  let SO : Finset X := univ.filter fun q => ∃ g ∈ π.atom l g0, Proc.Over hH l g ∧ π.P g = q.val
  have hlm : ∀ g (hg : g ∈ π.atom l g0), Proc.leafMass hH l g =
      T0.mass (T0.leafLevel D ⟨π.P g, hmemP g hg⟩) ⟨π.P g, hmemP g hg⟩ := by
    intro g hg
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (mem_atom_iff l g0 g).1 hg
    rw [Proc.leafMass_eq, lmass_congr π _ l _ (hgq ⟨π.P g, hmemP g hg⟩) h1 h2 h3]
    rfl
  have hlv : ∀ q ∈ SO, 1 ≤ T0.leafLevel D q := by
    intro q hq
    obtain ⟨g, hg, ho, hPq⟩ := (mem_filter.1 hq).2
    have hq' : q = ⟨π.P g, hmemP g hg⟩ := Subtype.ext hPq.symm
    subst hq'
    by_contra h0
    have h00 : T0.leafLevel D ⟨π.P g, hmemP g hg⟩ = 0 := by omega
    have hm1 : Proc.leafMass hH l g = 1 := by
      rw [hlm g hg, h00]; exact Proc.tree_mass_zero T0 _
    have hDg : π.Dsc l g = π.Dsc l g0 := Dsc_eq_of_mem hg
    have ha := ho.2.1
    have hb := ho.2.2
    rw [hm1, hDg] at ha hb
    rcases hD0.eq_or_lt with h | h
    · rw [← h] at hb; simp at hb
    · have : (2 : ℝ) ^ (-π.Dsc l g0) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
  have hsub : ((π.atom l g0).filter (fun g => Proc.Over hH l g)).image (π.recOf l) ⊆
      ((SO.image cenX) ×ˢ (univ : Finset (Bool × Bool))).image
        (fun a => π.recOver (π.hist l g0) (π.cOf l g0) (π.vOf l g0) (a.1.val, a.2)) := by
    intro r hr
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hr
    obtain ⟨hgA, ho⟩ := mem_filter.1 hg
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (mem_atom_iff l g0 g).1 hgA
    let q : X := ⟨π.P g, hmemP g hgA⟩
    refine mem_image.2 ⟨(cenX q,
        (π.farX l (π.hist l g) (π.cOf l g) (π.vOf l g) (Proc.leafDepth hH l g - 1) (π.P g),
         π.farY l (π.hist l g) (π.cOf l g) (π.vOf l g) (Proc.leafDepth hH l g - 1) (π.P g))),
      mem_product.2 ⟨mem_image_of_mem _
        (mem_filter.2 ⟨mem_univ _, g, hgA, ho, rfl⟩), mem_univ _⟩, ?_⟩
    have hc : π.centre (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
        (Proc.good_of_flag hH l g) = (cenX q).val := by
      rw [centre_congr π _ l _ (hgq q) h1 h2 h3]
      rfl
    rw [Proc.recOf_over hH l g ho, hc]
    unfold Proc.recOver Proc.stripOf
    rw [h1, h2, h3]
  have hcen : ((SO.image cenX).card : ℝ) < 2 ^ D := Proc.card_centres_lt T0 D SO hlv
  have e1 : ((((π.atom l g0).filter (fun g => Proc.Over hH l g)).image (π.recOf l)).card : ℝ) ≤
      (((SO.image cenX) ×ˢ (univ : Finset (Bool × Bool))).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_image_le
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_bool,
    show (2 : ℕ) * 2 = 4 by norm_num] at e1
  push_cast at e1
  change _ ≤ 4 * 2 ^ D
  linarith

end Records

section Small

variable {π : Proc N Φ C}

open Classical in
theorem atom_small_le (hH : π.Hyp) (hδ : 0 ≤ π.δK) (l : ℕ) (g0 : Φ) :
    ∑ g ∈ π.atom l g0, π.μ g *
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
      ≤ 4 * ∑ g ∈ π.atom l g0, π.μ g := by
  have hD0 : 0 ≤ π.Dsc l g0 := π.Dsc_nonneg hδ l g0
  have hA0 : 0 ≤ ∑ g ∈ π.atom l g0, π.μ g := sum_nonneg fun g _ => (π.μ_pos g).le
  have e1 : ∑ g ∈ π.atom l g0, π.μ g *
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0) =
      π.Dsc l g0 * ∑ g ∈ (π.atom l g0).filter (fun g => Proc.Over hH l g ∧
        classMass π l g < 2 ^ (-(2 * π.Dsc l g0))), π.μ g := by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [Dsc_eq_of_mem hg]
    split_ifs <;> ring
  rw [e1]
  set Sm := (π.atom l g0).filter (fun g => Proc.Over hH l g ∧
    classMass π l g < 2 ^ (-(2 * π.Dsc l g0))) with hSm
  have hfib : ∀ r ∈ Sm.image (π.recOf l), ∑ g ∈ Sm with π.recOf l g = r, π.μ g ≤
      2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g := by
    intro r hr
    obtain ⟨g1, hg1, rfl⟩ := mem_image.1 hr
    obtain ⟨hg1A, -, hsm1⟩ := mem_filter.1 hg1
    have hApos : 0 < ∑ g ∈ π.atom l g0, π.μ g :=
      lt_of_lt_of_le (π.μ_pos g1) (single_le_sum (fun g _ => (π.μ_pos g).le) hg1A)
    have hcm : classMass π l g1 * ∑ g ∈ π.atom l g0, π.μ g = π.model.toFilt.am (3 * (l +
        1)) g1 := by
      unfold classMass
      rw [atom_eq_of_mem hg1A, div_mul_cancel₀ _ hApos.ne']
    have hsub : Sm.filter (fun g => π.recOf l g = π.recOf l g1) ⊆
        univ.filter (fun g => π.obs (3 * (l + 1)) g = π.obs (3 * (l + 1)) g1) := by
      intro g hg
      obtain ⟨hgS, hr⟩ := mem_filter.1 hg
      have hgA := (mem_filter.1 hgS).1
      obtain ⟨⟨a1, a2, -⟩, -⟩ := (mem_atom_iff l g0 g).1 hgA
      obtain ⟨⟨b1, b2, -⟩, -⟩ := (mem_atom_iff l g0 g1).1 hg1A
      refine mem_filter.2 ⟨mem_univ _, (π.obs3_eq (l + 1) g g1).2 ?_⟩
      rw [π.hist_succ, π.hist_succ, a1, b1, a2, b2, hr]
    have ham : π.model.toFilt.am (3 * (l + 1)) g1 =
        ∑ g ∈ univ.filter (fun g => π.obs (3 * (l + 1)) g = π.obs (3 * (l + 1)) g1), π.μ g := rfl
    calc ∑ g ∈ Sm with π.recOf l g = π.recOf l g1, π.μ g
        ≤ ∑ g ∈ univ.filter (fun g => π.obs (3 * (l + 1)) g = π.obs (3 * (l + 1)) g1), π.μ g :=
          sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => (π.μ_pos g).le)
      _ = classMass π l g1 * ∑ g ∈ π.atom l g0, π.μ g := by rw [← ham, hcm]
      _ ≤ 2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g :=
          mul_le_mul_of_nonneg_right hsm1.le hA0
  have hcard : ((Sm.image (π.recOf l)).card : ℝ) ≤ 4 * 2 ^ π.Dsc l g0 := by
    refine le_trans ?_ (card_over_records hH hδ l g0)
    have hSmsub : Sm ⊆ (π.atom l g0).filter (fun g => Proc.Over hH l g) := by
      intro g hg
      rw [hSm, mem_filter] at hg
      exact mem_filter.2 ⟨hg.1, hg.2.1⟩
    exact_mod_cast card_le_card (image_subset_image hSmsub)
  have hsum : ∑ g ∈ Sm, π.μ g ≤
      (Sm.image (π.recOf l)).card * (2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g) := by
    rw [← sum_fiberwise_of_maps_to (fun g hg => mem_image_of_mem (π.recOf l) hg)]
    calc ∑ r ∈ Sm.image (π.recOf l), ∑ g ∈ Sm with π.recOf l g = r, π.μ g
        ≤ ∑ r ∈ Sm.image (π.recOf l), 2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g :=
          sum_le_sum hfib
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hpow : (2 : ℝ) ^ π.Dsc l g0 * 2 ^ (-(2 * π.Dsc l g0)) = 2 ^ (-π.Dsc l g0) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hmr := LowerBound.mul_rpow_neg_le_one hD0
  have hp0 : (0 : ℝ) ≤ 2 ^ (-(2 * π.Dsc l g0)) := by positivity
  calc π.Dsc l g0 * ∑ g ∈ Sm, π.μ g
      ≤ π.Dsc l g0 * ((Sm.image (π.recOf l)).card *
          (2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g)) :=
        mul_le_mul_of_nonneg_left hsum hD0
    _ ≤ π.Dsc l g0 * ((4 * 2 ^ π.Dsc l g0) *
          (2 ^ (-(2 * π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g)) := by
        apply mul_le_mul_of_nonneg_left _ hD0
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hp0 hA0)
    _ = 4 * (π.Dsc l g0 * 2 ^ (-π.Dsc l g0)) * ∑ g ∈ π.atom l g0, π.μ g := by
        rw [← hpow]; ring
    _ ≤ 4 * 1 * ∑ g ∈ π.atom l g0, π.μ g := by
        apply mul_le_mul_of_nonneg_right _ hA0; linarith
    _ = 4 * ∑ g ∈ π.atom l g0, π.μ g := by ring

open Classical in
theorem small_step_le (hH : π.Hyp) (hδ : 0 ≤ π.δK) (l : ℕ) :
    ∑ g, π.μ g *
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
      ≤ 4 := by
  set F : Φ → ℝ := fun g =>
    if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0 with hF
  set Sel := univ.filter (fun g => π.selected l g) with hSel
  set k : Φ → Proc.Obs N C := π.obs (3 * l + 2) with hk
  have h0 : ∑ g, π.μ g * F g = ∑ g ∈ Sel, π.μ g * F g := by
    rw [hSel, sum_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases hs : π.selected l g
    · rw [ite_eq_left hs]
    · have : ¬ (Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g))) :=
        fun h => hs h.1.1
      rw [ite_eq_right hs, hF]
      simp only [ite_eq_right this, mul_zero]
  have hmaps : ∀ g ∈ Sel, k g ∈ Sel.image k := fun g hg => mem_image_of_mem k hg
  have key : ∀ a ∈ Sel.image k, ∑ g ∈ Sel with k g = a, π.μ g * F g ≤
      4 * ∑ g ∈ Sel with k g = a, π.μ g := by
    intro a ha
    obtain ⟨g0, -, rfl⟩ := mem_image.1 ha
    have e : Sel.filter (fun g => k g = k g0) = π.atom l g0 := by
      ext g
      rw [mem_filter, π.mem_atom, π.model_obs, hSel, mem_filter, hk]
      simp only [mem_univ, true_and]
      tauto
    rw [e]
    exact atom_small_le hH hδ l g0
  calc ∑ g, π.μ g * F g = ∑ g ∈ Sel, π.μ g * F g := h0
    _ = ∑ a ∈ Sel.image k, ∑ g ∈ Sel with k g = a, π.μ g * F g :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ a ∈ Sel.image k, 4 * ∑ g ∈ Sel with k g = a, π.μ g := sum_le_sum key
    _ = 4 * ∑ g ∈ Sel, π.μ g := by rw [← mul_sum, sum_fiberwise_of_maps_to hmaps]
    _ ≤ 4 * ∑ g, π.μ g := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => (π.μ_pos g).le)
    _ = 4 := by rw [π.μ_sum, mul_one]

open Classical in
theorem small_classes_le (hH : π.Hyp) (hδ : 0 ≤ π.δK) (n : ℕ) :
    ∑ g, π.μ g * ∑ l ∈ range n,
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
      ≤ 4 * n := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc ∑ l ∈ range n, ∑ g, π.μ g *
        (if Proc.Over hH l g ∧ classMass π l g < 2 ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
      ≤ ∑ l ∈ range n, (4 : ℝ) := sum_le_sum fun l _ => small_step_le hH hδ l
    _ = 4 * n := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end Small

section Near

variable (π : Proc N Φ C)

open Classical in
/-- The near mid data in the lemma6 3 construction. -/
def NearMid (l : ℕ) (g : Φ) (j : ℕ) : Prop :=
  π.farX l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) = false ∨
    π.farY l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g) = false

variable {π}

open Classical in
/-- The numerical split info used in the lemma6 3 estimate. -/
def splitInfo (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : ℝ :=
  -Real.logb 2 ((Proc.treeOf hH l g).mass (j + 1) (Proc.ptOf hH l g) /
    (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g))

open Classical in
/-- The sum defining the b mid in the lemma6 3 calculation. -/
def bMid (hH : π.Hyp) (l : ℕ) (g : Φ) : ℝ :=
  ∑ j ∈ range (Proc.leafDepth hH l g),
    if (2 : ℝ) ^ (-π.Dsc l g) ≤ (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) ∧ NearMid π l g j
    then min (splitInfo hH l g j) (π.Cc * π.Dsc l g) else 0

open Classical in
theorem splitInfo_nonneg (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) : 0 ≤ splitInfo hH l g j := by
  unfold splitInfo
  have h1 : (Proc.treeOf hH l g).mass (j + 1) (Proc.ptOf hH l g) ≤
      (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) :=
    Rectangles.Tree.mass_anti (by omega) _
  have h0 := Rectangles.Tree.mass_nonneg (T := Proc.treeOf hH l g) (j + 1) (Proc.ptOf hH l g)
  rcases (Rectangles.Tree.mass_nonneg (T := Proc.treeOf hH l g) j (Proc.ptOf hH l g)).eq_or_lt
    with h | h
  · rw [← h, div_zero, Real.logb_zero, neg_zero]
  · have hle : (Proc.treeOf hH l g).mass (j + 1) (Proc.ptOf hH l g) /
        (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) ≤ 1 := (div_le_one h).2 h1
    have := Real.logb_nonpos (b := 2) (by norm_num) (div_nonneg h0 h.le) hle
    linarith

open Classical in
theorem bMid_term_nonneg (hH : π.Hyp) (hδ : 0 ≤ π.δK) (hC : 0 ≤ π.Cc) (l : ℕ) (g : Φ)
    (j : ℕ) :
    0 ≤ (if (2 : ℝ) ^ (-π.Dsc l g) ≤ (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) ∧
        NearMid π l g j then min (splitInfo hH l g j) (π.Cc * π.Dsc l g) else 0) := by
  split_ifs
  · exact le_min (splitInfo_nonneg hH l g j) (mul_nonneg hC (π.Dsc_nonneg hδ l g))
  · exact le_rfl

open Classical in
theorem sigmaE_pt_pos (hH : π.Hyp) (l : ℕ) (g : Φ) (hs : π.selected l g) :
    0 < (Proc.treeOf hH l g).σ (Proc.ptOf hH l g) := by
  rw [Proc.sigmaE_eq hH l g hs (Proc.ptOf hH l g)]
  apply div_pos
  · exact lt_of_lt_of_le (π.μ_pos g) (single_le_sum (f := π.μ) (fun g' _ => (π.μ_pos g').le)
      (mem_filter.2 ⟨Proc.self_mem_atom l g hs, rfl⟩))
  · exact lt_of_lt_of_le (π.μ_pos g) (single_le_sum (fun g' _ => (π.μ_pos g').le)
      (Proc.self_mem_atom l g hs))

open Classical in
theorem over_near_le_bMid (hH : π.Hyp) (hδ : 0 ≤ π.δK) (hC : 1 ≤ π.Cc) (l : ℕ) (g : Φ)
    (ho : Proc.Over hH l g) (hn : ¬ farLab (π.recOf l g).lab) :
    (π.Cc - 1) * π.Dsc l g ≤ bMid hH l g := by
  have hD0 : 0 ≤ π.Dsc l g := π.Dsc_nonneg hδ l g
  have hσx := sigmaE_pt_pos hH l g ho.1
  have hmτ : 0 < (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g) (Proc.ptOf hH l g) :=
    lt_of_lt_of_le hσx (single_le_sum (fun y _ => (Proc.treeOf hH l g).nonneg y)
      (Rectangles.Tree.self_mem_node _ _))
  have hleaf : Proc.leafMass hH l g =
      (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g) (Proc.ptOf hH l g) := rfl
  have hτ1 : 1 ≤ Proc.leafDepth hH l g := by
    by_contra h0
    have h00 : Proc.leafDepth hH l g = 0 := by omega
    have hm1 : Proc.leafMass hH l g = 1 := by
      rw [hleaf, h00]; exact Proc.tree_mass_zero _ _
    have ha := ho.2.1
    have hb := ho.2.2
    rw [hm1] at ha hb
    rcases hD0.eq_or_lt with h | h
    · rw [← h] at hb; simp at hb
    · have : (2 : ℝ) ^ (-π.Dsc l g) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
  have hpar : (2 : ℝ) ^ (-π.Dsc l g) <
      (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g - 1) (Proc.ptOf hH l g) := by
    have hlt : Proc.leafDepth hH l g - 1 < (Proc.treeOf hH l g).leafLevel (π.Dsc l g)
        (Proc.ptOf hH l g) := by
      change Proc.leafDepth hH l g - 1 < Proc.leafDepth hH l g
      omega
    have hns := Rectangles.Tree.not_stops_of_lt hlt
    unfold Rectangles.Tree.Stops at hns
    rw [not_or, not_le] at hns
    exact hns.1
  have hnm : NearMid π l g (Proc.leafDepth hH l g - 1) := by
    rw [Proc.recOf_over hH l g ho] at hn
    have hn' : ¬ (π.farX l (π.hist l g) (π.cOf l g) (π.vOf l g) (Proc.leafDepth hH l g - 1)
          (π.P g) = true ∧
        π.farY l (π.hist l g) (π.cOf l g) (π.vOf l g) (Proc.leafDepth hH l g - 1)
          (π.P g) = true) := hn
    unfold NearMid
    simp only [not_and_or, Bool.not_eq_true] at hn'
    exact hn'
  have hinfo : (π.Cc - 1) * π.Dsc l g ≤ splitInfo hH l g (Proc.leafDepth hH l g - 1) := by
    unfold splitInfo
    rw [show Proc.leafDepth hH l g - 1 + 1 = Proc.leafDepth hH l g by omega]
    have hp0 : 0 < (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g - 1) (Proc.ptOf hH l g) :=
      lt_trans (by positivity) hpar
    rw [Real.logb_div hmτ.ne' hp0.ne']
    have h1 : Real.logb 2 ((Proc.treeOf hH l g).mass (Proc.leafDepth hH l g) (Proc.ptOf hH l g))
        < -(π.Cc * π.Dsc l g) := by
      have hb := ho.2.2
      rw [hleaf] at hb
      have := Real.logb_lt_logb (b := 2) (by norm_num) hmτ hb
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have h2 : -π.Dsc l g < Real.logb 2
        ((Proc.treeOf hH l g).mass (Proc.leafDepth hH l g - 1) (Proc.ptOf hH l g)) := by
      have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpar
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have e : (π.Cc - 1) * π.Dsc l g = π.Cc * π.Dsc l g - π.Dsc l g := by ring
    rw [e]
    linarith
  have hCD : (π.Cc - 1) * π.Dsc l g ≤ π.Cc * π.Dsc l g := by
    have e : (π.Cc - 1) * π.Dsc l g = π.Cc * π.Dsc l g - π.Dsc l g := by ring
    rw [e]; linarith
  have hmem : Proc.leafDepth hH l g - 1 ∈ range (Proc.leafDepth hH l g) := mem_range.2 (by omega)
  calc (π.Cc - 1) * π.Dsc l g
      ≤ min (splitInfo hH l g (Proc.leafDepth hH l g - 1)) (π.Cc * π.Dsc l g) := le_min hinfo hCD
    _ = (if (2 : ℝ) ^ (-π.Dsc l g) ≤ (Proc.treeOf hH l g).mass (Proc.leafDepth hH l g - 1)
          (Proc.ptOf hH l g) ∧ NearMid π l g (Proc.leafDepth hH l g - 1)
        then min (splitInfo hH l g (Proc.leafDepth hH l g - 1)) (π.Cc * π.Dsc l g) else 0) := by
        rw [ite_eq_left ⟨hpar.le, hnm⟩]
    _ ≤ bMid hH l g :=
        single_le_sum (fun j _ => bMid_term_nonneg hH hδ (by linarith) l g j) hmem

end Near

end Lemma63
end Halving
