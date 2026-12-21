/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.HitEvaluations
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.TagDomains
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.HitMesh
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.CenterCell
import LeanPool.KPZDirectedLandscape.TASEP.Discrete.HitProduct2
import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Endpoints2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Strict prefix rewards and the anchor cells of the packed hitting term. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace KPZDirectedLandscape.TASEP

open KPZFixedPoint

private noncomputable def walkPay (reward : ℕ+ → ℤ → ℝ) :
    (N : ℕ) → List ℤ → ℤ → (Fin N → ℕ) → ℝ
  | 0, _, _, _ => 0
  | _ + 1, [], _, _ => 0
  | N + 1, b :: bs, z, w =>
    if b < z then reward ⟨bs.length + 1, Nat.succ_pos _⟩ z
    else walkPay reward N bs (z - ((w 0 : ℤ) + 1)) (fun j => w j.succ)

private theorem walkPay_bound (reward : ℕ+ → ℤ → ℝ) {N : ℕ} (bs : List ℤ)
    (z L : ℤ) (C : ℝ) (hC : 0 ≤ C) (hL : ∀ b ∈ bs, L ≤ b)
    (hbound : ∀ (n : ℕ+) (y : ℤ), n.val ≤ bs.length → L < y → y ≤ z → ‖reward n y‖ ≤ C)
    (w : Fin N → ℕ) : ‖walkPay reward N bs z w‖ ≤ C := by
  induction N generalizing bs z with
  | zero => simpa only [walkPay, norm_zero] using hC
  | succ N ih =>
    cases bs with
    | nil => simpa only [walkPay, norm_zero] using hC
    | cons b bs =>
      rw [walkPay]
      split
      · rename_i hb
        exact hbound _ _ le_rfl ((hL b (List.mem_cons_self ..)).trans_lt hb) le_rfl
      · apply ih
        · exact fun a ha => hL a (List.mem_cons_of_mem _ ha)
        · intro n y hn hy hyz
          apply hbound n y (by simp only [List.length_cons]; omega) hy
          omega

private theorem walkPay_eq_zero (reward : ℕ+ → ℤ → ℝ) {N : ℕ} (bs : List ℤ)
    {z L : ℤ} (hz : z ≤ L) (hL : ∀ b ∈ bs, L ≤ b) (w : Fin N → ℕ) :
    walkPay reward N bs z w = 0 := by
  have hn := walkPay_bound reward bs z L 0 le_rfl hL (fun _ _ _ h₁ h₂ =>
    False.elim (h₁.not_ge (h₂.trans hz))) w
  exact norm_le_zero_iff.mp hn

private theorem walkPay_integrable (reward : ℕ+ → ℤ → ℝ) {N : ℕ} (bs : List ℤ)
    (z L : ℤ) (hL : ∀ b ∈ bs, L ≤ b) :
    Integrable (walkPay reward N bs z) (geometricSteps N) := by
  let C := ∑ n : Fin (bs.length + 1), ∑ y ∈ Finset.Ioc L z,
    if hn : 0 < n.val then ‖reward ⟨n.val, hn⟩ y‖ else 0
  have hnon (n : Fin (bs.length + 1)) (y : ℤ) :
      0 ≤ (if hn : 0 < n.val then ‖reward ⟨n.val, hn⟩ y‖ else 0) := by
    split <;> positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun y _ => hnon n y
  refine (integrable_const C).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun w => walkPay_bound reward bs z L C hC hL ?_ w)
  intro n y hn hy hyz
  let i : Fin (bs.length + 1) := ⟨n.val, Nat.lt_succ_of_le hn⟩
  have h₁ := Finset.single_le_sum (f := fun y : ℤ =>
    if hi : 0 < i.val then ‖reward ⟨i.val, hi⟩ y‖ else 0)
    (fun y _ => hnon i y) (Finset.mem_Ioc.mpr ⟨hy, hyz⟩)
  have h₂ := Finset.single_le_sum (f := fun n : Fin (bs.length + 1) =>
    ∑ y ∈ Finset.Ioc L z, if hn : 0 < n.val then ‖reward ⟨n.val, hn⟩ y‖ else 0)
    (fun j _ => Finset.sum_nonneg fun y _ => hnon j y) (Finset.mem_univ i)
  have hh := h₁.trans h₂
  split_ifs at hh with hp
  · exact hh
  · exact (hp n.property).elim

private theorem integral_walkPay (reward : ℕ+ → ℤ → ℝ) {N : ℕ} (bs : List ℤ)
    (z L : ℤ) (hL : ∀ b ∈ bs, L ≤ b) (hlen : bs.length ≤ N) :
    (∫ w, walkPay reward N bs z w ∂geometricSteps N) = strictHitSum L reward bs z := by
  induction N generalizing bs z with
  | zero =>
    have hb : bs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst bs
    simp [walkPay, strictHitSum]
  | succ N ih =>
    cases bs with
    | nil => simp [walkPay, strictHitSum]
    | cons b bs =>
      rw [strictHitSum]
      by_cases hb : b < z
      · simp only [walkPay, hb, ite_true]
        rw [integral_const, probReal_univ, one_smul]
      · rw [ite_eq_right hb]
        let G := fun (w : ℕ × (Fin N → ℕ)) =>
          walkPay reward N bs (z - ((w.1 : ℤ) + 1)) w.2
        let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℕ) 0).symm
        have he : MeasurePreserving e (geometricStep.prod (geometricSteps N)) (geometricSteps (N+1))
          :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => geometricStep) 0).symm
        have hG : G = walkPay reward (N + 1) (b :: bs) z ∘ e := by
          funext w
          simp only [G, e, Function.comp_apply, walkPay, hb, ite_false,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
          congr
        have hi : Integrable G (geometricStep.prod (geometricSteps N)) := by
          rw [hG]
          exact he.integrable_comp_of_integrable (walkPay_integrable reward (b :: bs) z L hL)
        calc
          _ = ∫ w, G w ∂geometricStep.prod (geometricSteps N) := by
            rw [hG]
            exact (he.integral_comp' (walkPay reward (N + 1) (b :: bs) z)).symm
          _ = ∫ j, ∫ w, G (j, w) ∂geometricSteps N ∂geometricStep := integral_prod G hi
          _ = _ := by
            rw [integral_countable (Integrable.integral_prod_left hi)]
            simp only [geometricStep_real_singleton]
            let f := fun j : ℕ =>
              (1 / 2 : ℝ) ^ (j + 1) * (∫ w, G (j, w) ∂geometricSteps N)
            change (∑' j, f j) = _
            have hj (j : ℕ) : (∫ w, G (j, w) ∂geometricSteps N) =
                strictHitSum L reward bs (z - ((j : ℤ) + 1)) := by
              exact ih bs (z - ((j : ℤ) + 1)) (fun c hc => hL c (List.mem_cons_of_mem _ hc))
                (Nat.le_of_succ_le_succ hlen)
            let S := (Finset.Ioo L z).image (fun y => (z - y - 1).toNat)
            rw [tsum_eq_sum (s := S)]
            · rw [Finset.sum_image]
              · apply Finset.sum_congr rfl
                intro y hy
                obtain ⟨hyL, hyz⟩ := Finset.mem_Ioo.mp hy
                have hcast : ((z - y - 1).toNat : ℤ) = z - y - 1 := by omega
                change (1 / 2 : ℝ) ^ ((z - y - 1).toNat + 1) *
                  (∫ w, G ((z - y - 1).toNat, w) ∂geometricSteps N) = _
                rw [hj, show z - (((z - y - 1).toNat : ℤ) + 1) = y by omega,
                  qPower_one, ite_eq_left hyz, div_pow, one_pow, one_div, ← zpow_natCast,
                  ← zpow_neg, show -(((z - y - 1).toNat + 1 : ℕ) : ℤ) = y - z by omega]
              · intro x hx y hy heq
                have hxz := (Finset.mem_Ioo.mp hx).2
                have hyz := (Finset.mem_Ioo.mp hy).2
                change (z - x - 1).toNat = (z - y - 1).toNat at heq
                omega
            · intro j hjS
              have hjL : z - ((j : ℤ) + 1) ≤ L := by
                by_contra! h
                apply hjS
                refine Finset.mem_image.mpr ⟨z - ((j : ℤ) + 1), Finset.mem_Ioo.mpr ⟨h, by omega⟩,
                  ?_⟩
                omega
              have hz : (fun w => G (j, w)) = 0 := funext fun w =>
                walkPay_eq_zero reward bs hjL (fun c hc => hL c (List.mem_cons_of_mem _ hc)) w
              change (1 / 2 : ℝ) ^ (j + 1) * (∫ w, G (j, w) ∂geometricSteps N) = 0
              simp only [hz, Pi.zero_def, integral_zero, mul_zero]

private theorem walkPosition_succ {N : ℕ} (w : Fin (N + 1) → ℕ) (z : ℤ) (d : ℕ) :
    discreteWalkPosition w z (d + 1) =
      discreteWalkPosition (fun j => w j.succ) (z - ((w 0 : ℤ) + 1)) d := by
  rw [discreteWalkPosition, Fin.sum_univ_succ, discreteWalkPosition]
  simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.val_succ, Nat.add_lt_add_iff_right]
  ring

private theorem walkPay_before_hit (reward : ℕ+ → ℤ → ℝ) {N : ℕ} (bs : List ℤ)
    (hlen : bs.length ≤ N) (z : ℤ) (w : Fin N → ℕ) (d : ℕ)
    (hprev : ∀ j < d, ∀ b, bs[j]? = some b → discreteWalkPosition w z j ≤ b)
    (hcur : ∀ b, bs[d]? = some b → b < discreteWalkPosition w z d) :
    walkPay reward N bs z w =
      if hd : d < bs.length then reward ⟨bs.length - d, Nat.sub_pos_of_lt hd⟩
        (discreteWalkPosition w z d) else 0 := by
  induction N generalizing bs z d with
  | zero =>
    have hb : bs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst bs
    simp [walkPay]
  | succ N ih =>
    cases bs with
    | nil => simp [walkPay]
    | cons b bs =>
      cases d with
      | zero =>
        have hb := hcur b rfl
        have h0 : discreteWalkPosition w z 0 = z := by simp [discreteWalkPosition]
        rw [h0] at hb
        simp only [walkPay, hb, ite_true, List.length_cons, Nat.zero_lt_succ, dite_true,
          Nat.sub_zero, h0]
      | succ d =>
        have hb := hprev 0 (Nat.zero_lt_succ d) b rfl
        have h0 : discreteWalkPosition w z 0 = z := by simp [discreteWalkPosition]
        rw [h0] at hb
        rw [walkPay, ite_eq_right hb.not_gt,
          ih bs (Nat.le_of_succ_le_succ hlen) (z - ((w 0 : ℤ) + 1)) (fun j => w j.succ) d]
        · simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right,
            walkPosition_succ]
        · intro j hj c hc
          rw [← walkPosition_succ]
          exact hprev (j + 1) (Nat.succ_lt_succ hj) c hc
        · intro c hc
          rw [← walkPosition_succ]
          exact hcur c hc

private theorem packedLimit_hit_output {k : ℕ} (h : PackedWedge k)
    (ε : Positive) (z : ℝ) (w : Fin (packedSites h ε).card → ℕ)
    (n : Fin (packedSites h ε).card) (reward : ℕ+ → ℤ → ℝ) :
    let y := configOfSites (packedSites h ε)
    let pay := fun q : ℝ × ℝ =>
      let d := ⌊q.1 / ε.val⌋.toNat
      if hd : d < n.val + 1 then
        reward ⟨n.val + 1 - d, Nat.sub_pos_of_lt hd⟩
          (packedStart h ε q.2 - 2 * (d : ℤ))
      else 0
    ((packedFirstHit h ε z w).map pay).getD 0 =
      walkPay reward (packedSites h ε).card (particlePrefix y n) (packedStart h ε z) w := by
  classical
  dsimp only
  let y := configOfSites (packedSites h ε)
  let Y := fun q : Fin (packedSites h ε).card =>
    discreteWalkPosition w (packedStart h ε z) q.val
  let S := Finset.univ.filter fun q => y.val q < Y q
  let bs := particlePrefix y n
  have hlen : bs.length = n.val + 1 := List.length_ofFn
  have hle : bs.length ≤ (packedSites h ε).card := hlen ▸ (Nat.succ_le_of_lt n.isLt)
  unfold packedFirstHit
  change (((S.sort (· ≤ ·)).head?).map _ |>.map _).getD 0 = _
  cases he : (S.sort (· ≤ ·)).head? with
  | none =>
    have hS := (packed_sort_head_eq_none S).mp he
    have hno (j : ℕ) (hj : j < bs.length) (b : ℤ) (hb : bs[j]? = some b) :
        discreteWalkPosition w (packedStart h ε z) j ≤ b := by
      have hj' : j ≤ n.val := by omega
      have hjN : j < (packedSites h ε).card := hj.trans_le hle
      have hby : b = y.val ⟨j, hjN⟩ :=
        Option.some.inj (hb.symm.trans (particlePrefix_get y n j hj'))
      subst b
      apply le_of_not_gt
      intro hh
      have hm : (⟨j, hjN⟩ : Fin (packedSites h ε).card) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
      simp only [hS, Finset.notMem_empty] at hm
    simp only [Option.map_none, Option.getD_none]
    rw [walkPay_before_hit reward bs hle _ w bs.length hno]
    · simp
    · simp
  | some d =>
    have ⟨hd, hdmin⟩ := (packed_sort_head_eq_some S d).mp he
    have hprev (j : ℕ) (hj : j < d.val) (b : ℤ) (hb : bs[j]? = some b) :
        discreteWalkPosition w (packedStart h ε z) j ≤ b := by
      have hjb : j < bs.length := List.getElem?_eq_some_iff.mp hb |>.choose
      have hj' : j ≤ n.val := by omega
      have hjN : j < (packedSites h ε).card := hj.trans d.isLt
      have hby : b = y.val ⟨j, hjN⟩ :=
        Option.some.inj (hb.symm.trans (particlePrefix_get y n j hj'))
      subst b
      apply le_of_not_gt
      intro hh
      exact (not_le_of_gt hj) (hdmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
    have hcur (b : ℤ) (hb : bs[d.val]? = some b) :
        b < discreteWalkPosition w (packedStart h ε z) d.val := by
      have hdb : d.val < bs.length := List.getElem?_eq_some_iff.mp hb |>.choose
      have hd' : d.val ≤ n.val := by omega
      have hby : b = y.val d := Option.some.inj (hb.symm.trans (particlePrefix_get y n d.val hd'))
      subst b
      exact (Finset.mem_filter.mp hd).2
    rw [walkPay_before_hit reward bs hle _ w d.val hprev hcur]
    simp only [Option.map_some, Option.getD_some, packedFactors_hit_time_floor,
      packedFactors_hit_start_floor, hlen]

theorem packedLimit_integral_hitMeasure {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [SigmaFinite ν] (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : ∀ {V : Type} [MeasurableSpace V] (G : HitPoint → V), Measurable G →
      ∀ b : V, Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => G (p.1, q))).getD b))
    (F : HitPoint → ℝ) (hF : Measurable F) (hi : Integrable F (hitPointMeasure ν H)) :
    (∫ p, F p ∂hitPointMeasure ν H) =
      ∫ z, ∫ w, ((H z w).map (fun q => F (z, q))).getD 0 ∂ν := by
  let S : Set (ℝ × Ω) := {p | (H p.1 p.2).isSome}
  let f (p : ℝ × Ω) : HitPoint := (p.1, (H p.1 p.2).getD (0, 0))
  have hS : MeasurableSet S := by
    have hg := hH (fun _ => (1 : ℝ)) measurable_const 0 (measurableSet_singleton 1)
    convert hg using 1
    ext p
    cases hp : H p.1 p.2 <;> simp [S, hp]
  have hf : Measurable f := by
    apply measurable_fst.prodMk
    have he : (fun p : ℝ × Ω => (H p.1 p.2).getD (0, 0)) =
        (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => (p.1, q).2)).getD (0, 0)) := by
      funext p
      cases H p.1 p.2 <;> rfl
    rw [he]
    exact hH Prod.snd measurable_snd (0, 0)
  have he : S.indicator (fun p => F (f p)) =
      (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => F (p.1, q))).getD 0) := by
    funext p
    cases hp : H p.1 p.2 <;> simp [S, f, hp]
  have hj : Integrable (S.indicator (fun p => F (f p))) (volume.prod ν) :=
    (show IntegrableOn (fun p => F (f p)) S (volume.prod ν) from
      hi.comp_measurable hf).integrable_indicator hS
  change (∫ p, F p ∂((volume.prod ν).restrict S).map f) = _
  rw [integral_map hf.aemeasurable hF.aestronglyMeasurable, ← integral_indicator hS,
    he, integral_prod]
  rwa [he] at hj

private theorem packedLimit_map_anchor {k : ℕ} (h : PackedWedge k) (ε r : Positive) :
    volume.map (packedStart h ε) = ENNReal.ofReal (Real.sqrt ε.val) • Measure.count := by
  let c : ℤ := ⌊r.val / (ε.val * Real.sqrt ε.val)⌋
  let f : ℤ → ℤ := fun w => w - c
  have hf : Measurable f := measurable_of_countable _
  have he : packedStart h ε = f ∘ heatMiddleCell h ε r 0 := by
    funext z
    dsimp [f, c, heatMiddleCell, packedStart]
    omega
  rw [he, ← Measure.map_map hf (measurable_heatMiddleCell h ε r 0), map_heatMiddleCell,
    Measure.map_smul]
  · congr 1
    apply Measure.ext_of_singleton
    intro w
    rw [Measure.map_apply hf (measurableSet_singleton _), Measure.count_singleton,
      show f ⁻¹' {w} = {w + c} by ext y; simp [f, sub_eq_iff_eq_add], Measure.count_singleton]
  · exact hf.aemeasurable

theorem packedLimit_discreteHit_integral {k m : ℕ} (h : PackedWedge k)
    (ε r : Positive) (ξ b : Fin m → ℝ)
    (labels : Fin m ↪ Fin (packedSites h ε).card)
    (hl : ∀ i, ((labels i).val : ℤ) + 1 = observationLabel h ε r (ξ i) (b i))
    (u v : Fin m × ℝ)
    (hint : Integrable (fun p => packedHittingFactor h ε r ξ b p u *
      packedFreeFactor h ε r ξ b p.1 v) (packedHitMeasure h ε)) :
    let y := configOfSites (packedSites h ε)
    let i := labels v.1
    let n := labels u.1
    let x := packedCell h ε (ξ v.1) (b v.1) v.2
    let q := packedCell h ε (ξ u.1) (b u.1) u.2
    let t : ℝ := packedMicroTime ε r
    (∫ p, packedHittingFactor h ε r ξ b p u * packedFreeFactor h ε r ξ b p.1 v
      ∂packedHitMeasure h ε) =
      (Real.sqrt ε.val)⁻¹ *
        (∑ w ∈ Finset.Ioc (y.val n) (x + i.val + 1),
          discreteS t ⟨i.val + 1, Nat.succ_pos _⟩ w x *
          strictHitSum (y.val n) (fun d j => discreteSBar t d j q) (particlePrefix y n) w) *
        (packedConjugatingWeight ξ u / packedConjugatingWeight ξ v) := by
  intro y i n x q t
  let P := packedConjugatingWeight ξ
  let δ := Real.sqrt ε.val
  let reward := fun d w => discreteSBar t d w q
  let free := fun w => discreteS t ⟨i.val + 1, Nat.succ_pos _⟩ w x
  let g := fun w => free w * strictHitSum (y.val n) reward (particlePrefix y n) w
  let ν := geometricSteps (packedSites h ε).card
  let F := fun p : HitPoint => packedHittingFactor h ε r ξ b p u *
    packedFreeFactor h ε r ξ b p.1 v
  have hF : Measurable F := packedHitTail_eval_measurable (packedHittingFactor h ε r ξ b)
    (packedFreeFactor h ε r ξ b) (packedHitTail_hit_joint h ε r ξ b)
    (packedHitTail_free_joint h ε r ξ b) u v
  have hlv : packedLabel h ε r (ξ v.1) (b v.1) = i.val + 1 :=
    packedLabel_eq_succ_of_observationLabel h ε r _ _ _ (hl v.1)
  have hlu : packedLabel h ε r (ξ u.1) (b u.1) = n.val + 1 :=
    packedLabel_eq_succ_of_observationLabel h ε r _ _ _ (hl u.1)
  have hpay (z : ℝ) (w : Fin (packedSites h ε).card → ℕ) :
      ((packedFirstHit h ε z w).map (fun a => F (z, a))).getD 0 =
        (δ⁻¹ * δ⁻¹ * (P u / P v) * free (packedStart h ε z)) *
          walkPay reward (packedSites h ε).card (particlePrefix y n) (packedStart h ε z) w := by
    rw [← packedLimit_hit_output h ε z w n reward]
    cases packedFirstHit h ε z w with
    | none => simp
    | some a =>
      simp only [Option.map_some, Option.getD_some, F, packedHittingFactor, packedFreeFactor,
        hlu, hlv, dite_eq_left (Nat.succ_pos _)]
      split_ifs with h₁ h₂ h₂
      · change P u * (δ⁻¹ * reward _ _) * (δ⁻¹ * free _ / P v) = _
        ring
      · omega
      · omega
      · ring
  have hgSum := discrete_hasSum_hitProduct t y i n x q
  have hg : Integrable g Measure.count := integrable_count_iff.mpr hgSum.summable.norm
  have hmap : Integrable g (volume.map (packedStart h ε)) := by
    rw [packedLimit_map_anchor h ε r]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hstart : Measurable (packedStart h ε) :=
    measurable_const.sub ((measurable_id.div_const _).floor)
  rw [packedHitMeasure, packedLimit_integral_hitMeasure ν (packedFirstHit h ε)
    (measurable_packedFirstHit_output h ε) F hF hint]
  have hz (z : ℝ) :
      (∫ w, ((packedFirstHit h ε z w).map (fun a => F (z, a))).getD 0 ∂ν) =
        (δ⁻¹ * δ⁻¹ * (P u / P v)) * g (packedStart h ε z) := by
    have hh := integral_walkPay (N := (packedSites h ε).card) reward (particlePrefix y n)
      (packedStart h ε z) (y.val n) (reverse_particlePrefix_lower y n)
      (by simpa only [particlePrefix, List.length_ofFn] using Nat.succ_le_of_lt n.isLt)
    simp_rw [hpay z]
    rw [integral_const_mul, hh]
    exact mul_assoc _ _ _
  simp_rw [hz]
  change (∫ z, (δ⁻¹ * δ⁻¹ * (P u / P v)) * g (packedStart h ε z)) = _
  rw [integral_const_mul, ← integral_map hstart.aemeasurable hmap.aestronglyMeasurable,
    packedLimit_map_anchor h ε r, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul, integral_countable hg]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    show (∑' w, g w) = _ from hgSum.tsum_eq]
  change δ⁻¹ * δ⁻¹ * (P u / P v) * (δ * _) = δ⁻¹ * _ * (P u / P v)
  field_simp [show δ ≠ 0 from (Real.sqrt_pos_of_pos ε.property).ne']

end KPZDirectedLandscape.TASEP
