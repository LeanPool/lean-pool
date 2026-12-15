/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.Fast.Rectangles
import LeanPool.FPPFluctuations.Gate.Coords
import LeanPool.FPPFluctuations.Slab.Neg
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Covariance
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic
import Mathlib.Analysis.Convex.Measure

/-! # A favorable chain across the gate rectangle

The lower-probability event for (goodlow) in the proof of Lemma `fresh`
(`paper/growth.tex`, l.680–681). -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set
open scoped ENNReal

namespace FPPFluctuations.Fresh

universe u

open Strip Gate Record Exp BoundJ Slab

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem fresh_abs_eta_and_xi (p : Pt 1) (θ u v : ℝ)
    (t : Pt 1 ≃ᵃⁱ[ℝ] Pt 1) (h0 : t 0 = gatePt p θ u v)
    (h1 : t e₁ = gatePt p θ (u + 1) v) (x : Pt 1) :
    xi p θ (t x) = u + Pt.lon x ∧ |eta p θ (t x) - v| = |trv x| := by
  have he : trv (e₁ : Pt 1) = 0 := rfl
  have hd0 := congrArg (fun r : ℝ => r ^ 2) (t.isometry.dist_eq x 0)
  rw [dist_sq_eq_xi_eta p θ, gate_dist_sq_lon_trv, h0, xi_gatePt, eta_gatePt,
    Pt.lon_zero, show trv (0 : Pt 1) = 0 from rfl, sub_zero, sub_zero] at hd0
  have hd1 := congrArg (fun r : ℝ => r ^ 2) (t.isometry.dist_eq x e₁)
  rw [dist_sq_eq_xi_eta p θ, gate_dist_sq_lon_trv, h1, xi_gatePt, eta_gatePt,
    Pt.lon_e₁, he, sub_zero] at hd1
  have hxi : xi p θ (t x) = u + Pt.lon x := by
    linear_combination (hd0 - hd1) / 2
  refine ⟨hxi, (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) two_ne_zero).mp ?_⟩
  rw [sq_abs, sq_abs]
  rw [hxi, add_sub_cancel_left] at hd0
  linarith only [hd0]

private theorem fresh_exists_slab_motions (p : Pt 1) (θ : ℝ) :
    ∃ t : ℝ → ℝ → Pt 1 ≃ᵃⁱ[ℝ] Pt 1,
      (∀ u v, IsProperRigidMotion (t u v)) ∧
      (∀ u v x, xi p θ (t u v x) = u + Pt.lon x ∧
        |eta p θ (t u v x) - v| = |trv x|) ∧
      ∀ u v r : ℝ, t u v (r • e₁) = gatePt p θ (u + r) v := by
  have hn : ‖dirVec θ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
    rw [← dist_zero_right, gate_dist_sq_lon_trv]
    simpa only [dirVec, gate_lon_pt, gate_trv_pt, Pt.lon_zero,
      show trv (0 : Pt 1) = 0 from rfl, sub_zero, one_pow] using Real.cos_sq_add_sin_sq θ
  obtain ⟨L, hL, hLe⟩ := Proofs.Profiles.exists_rotation (m := 1) le_rfl hn
  let t (u v : ℝ) := L.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (Pt 1) (gatePt p θ u v))
  have ht (u v : ℝ) : ∀ x : Pt 1, t u v x = gatePt p θ u v + L x := fun _ => rfl
  have haxis (u v r : ℝ) : t u v (r • e₁) = gatePt p θ (u + r) v := by
    rw [ht, map_smul, hLe, ← gatePt_axis]
    rw [gatePt, gatePt, gatePt]
    apply gate_pt_ext
    · simp only [gate_lon_pt]
      ring
    · simp only [gate_trv_pt]
      ring
  refine ⟨t, fun u v => Proofs.Profiles.isProperRigidMotion_of_linear L hL (gatePt p θ u v),
    ?_, haxis⟩
  intro u v
  apply fresh_abs_eta_and_xi p θ u v (t u v)
  · rw [ht, map_zero, add_zero]
  · simpa only [one_smul] using haxis u v 1

private theorem fresh_rect_interior_lon {s b : ℝ} {x : Pt 1}
    (hx : x ∈ interior (rectE1 s b)) : Pt.lon x ∈ Ioo 0 s := by
  rw [← interior_Icc]
  apply interior_mono (t := Icc 0 s) (s := Pt.lon '' interior (rectE1 s b))
  · rintro _ ⟨y, hy, rfl⟩
    have hym : y ∈ rectE1 s b := interior_subset hy
    exact ⟨hym.1, hym.2.1⟩
  · rw [(Pt.isOpenMap_lon _ isOpen_interior).interior_eq]
    exact mem_image_of_mem _ hx

private theorem fresh_slab_event_move (X : Setting.{u} 1) (M s b c : ℝ)
    {E : Set X.Ω} (hE : MeasurableSet[X.info (rectE1 s b)] E)
    (hc : ∀ᵐ ω ∂X.P, ω ∈ E → X.setTime M (rectE1 s b) ω 0 (s • e₁) ≤ c)
    (t : Pt 1 ≃ᵃⁱ[ℝ] Pt 1) (ht : IsProperRigidMotion t) :
    ∃ A : Set X.Ω, MeasurableSet[X.info (t '' rectE1 s b)] A ∧ X.P A = X.P E ∧
      ∀ᵐ ω ∂X.P, ω ∈ A → X.setTime M (t '' rectE1 s b) ω (t 0) (t (s • e₁)) ≤ c := by
  have ht' : IsProperRigidMotion t.symm := by
    change LinearMap.det (t.linearIsometryEquiv.toLinearEquiv.symm : Pt 1 →ₗ[ℝ] Pt 1) = 1
    rw [LinearEquiv.det_coe_symm]
    change (LinearMap.det (t.linear : Pt 1 →ₗ[ℝ] Pt 1))⁻¹ = 1
    rw [show LinearMap.det (t.linear : Pt 1 →ₗ[ℝ] Pt 1) = 1 from ht, inv_one]
  have himg : t.symm '' (t '' rectE1 s b) = rectE1 s b := by
    rw [image_image]
    simp
  have hmp := X.measurePreserving_act t.symm ht'
  refine ⟨X.act t.symm ⁻¹' E,
    Proofs.Gain.measurableSet_info_preimage_act X ht' (himg.symm ▸ hE),
    hmp.measure_preimage ((X.info_le _) _ hE).nullMeasurableSet, ?_⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hc] with ω hω hmem
  have heq := Proofs.Labels.setTime_act X M ht' (t '' rectE1 s b) ω (t 0) (t (s • e₁))
  rw [himg, t.symm_apply_apply, t.symm_apply_apply] at heq
  exact heq ▸ hω hmem

private theorem fresh_stripDist_chain {m M n c : ℝ} {ρ : Pt 1 → ℝ}
    (hρ : DensityBounds m M ρ) (f : ℕ → Pt 1) (k : ℕ)
    (hf : ∀ i ≤ k, f i ∈ strip n)
    (hstep : ∀ i < k, stripDist M ρ n (f i) (f (i + 1)) ≤ c) :
    stripDist M ρ n (f 0) (f k) ≤ (k : ℝ) * c := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, dist_self, mul_zero] using
      stripDist_le_mul_dist hρ (hf 0 le_rfl) (hf 0 le_rfl)
  | succ k ih =>
    have hprefix := ih (fun i hi => hf i (Nat.le_succ_of_le hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep k (Nat.lt_succ_self k)
    calc
      _ ≤ stripDist M ρ n (f 0) (f k) + stripDist M ρ n (f k) (f (k + 1)) :=
        stripDist_triangle hρ (hf 0 (Nat.zero_le _)) (hf k (Nat.le_succ _)) (hf _ le_rfl)
      _ ≤ (k : ℝ) * c + c := add_le_add hprefix hlast
      _ = ((k + 1 : ℕ) : ℝ) * c := by rw [Nat.cast_succ, add_mul, one_mul]

/-- **FRESH-a** (`goodlow`, l.680–681). `k` consecutive slab rectangles of Corollary `slab`
(length `s`, width `B₁ w(s) ≤ k w(s) = w`) along the central segment of `ℛ`, moved by rigid
motions: their events are independent (disjoint interiors), so their intersection `S`, an event of
the noise in `ℛ`, has probability at least `p₁^k`; on `S` the chained slab passages give
`d(z₋, z₊) ≤ k(s − c₁R(s)) = ℓ − c₁H` in every strip frame in which `ℛ` stays two away from the
faces. -/
theorem exists_goodLow_event_of_neg (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L}) :
    ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ k₀ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → IsRecord X s →
    ∀ k : ℕ, k₀ ≤ k → ∀ (p : ℤ × ℤ) (θ σ K P : ℝ),
      ∃ S : Set X.Ω,
        MeasurableSet[X.info (gateRect (label p) θ σ K P (k * s) (k * envelope X s))] S ∧
        ENNReal.ofReal (p₁ ^ k) ≤ X.P S ∧
        ∀ᵐ ω ∂X.P, ω ∈ S → ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b),
          gateRect (label p) θ σ K P (k * s) (k * envelope X s) ⊆
            {x | 2 ≤ Pt.lon x ∧ Pt.lon x ≤ n - 2} →
          ∀ g : ℝ, g ≤ c₁ →
            GoodLow X hm hX n a b hn hab p θ σ K P (k * s) (k * envelope X s) g ω := by
  classical
  obtain ⟨B, c, q, s₀, hB, hc, hq, hslab⟩ := slab_of_neg m M X hnorm hm hX hneg
  let q₁ := min q 1
  have hq₁ : 0 < q₁ := lt_min hq zero_lt_one
  refine ⟨c, q₁, hc, hq₁, min_le_right _ _, B, s₀, ?_⟩
  intro s hs hrec k hk p θ σ K P
  obtain ⟨E, hE, hmass, hcost⟩ := hslab s hs hrec
  have hspos : 0 < s := zero_lt_one.trans_le hrec.1
  have henv : 0 ≤ envelope X s :=
    by
    unfold envelope
    exact mul_nonneg (Real.rpow_nonneg hspos.le _) (zero_le_one.trans (le_max_left _ _))
  let ℓ := (k : ℝ) * s
  let H := (k : ℝ) * envelope X s
  let w := Real.sqrt (ℓ * H)
  let v := σ * K * w
  let b₁ := B * wScale X s
  have hb₀ : 0 ≤ b₁ := mul_nonneg hB.le (Real.sqrt_nonneg _)
  have hw : w = (k : ℝ) * wScale X s := by
    change Real.sqrt (((k : ℝ) * s) * ((k : ℝ) * envelope X s)) = _
    rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg k)),
      ← pow_two, Real.sqrt_sq (Nat.cast_nonneg k), wScale]
  have hb₁ : b₁ ≤ w := by
    rw [hw]
    exact mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)
  let z := label p
  let G := gateRect z θ σ K P ℓ H
  obtain ⟨t, ht, hcoords, haxis⟩ := fresh_exists_slab_motions z θ
  let uAt (i : ℕ) := P * ℓ + (i : ℝ) * s
  let f (i : ℕ) := gatePt z θ (uAt i) v
  let T (i : Fin k) := t (uAt i) v
  let R (i : Fin k) := T i '' rectE1 s b₁
  have hstart (i : Fin k) : T i 0 = f i := by
    simpa only [zero_smul, add_zero] using haxis (uAt i) v 0
  have hend (i : Fin k) : T i (s • e₁) = f (i.val + 1) := by
    rw [show T i = t (uAt i) v from rfl, haxis]
    congr 1
    simp only [uAt, Nat.cast_succ, add_mul, one_mul]
    ring
  have hRsub (i : Fin k) : R i ⊆ G := by
    rintro _ ⟨x, ⟨hx0, hxs, hxb⟩, rfl⟩
    obtain ⟨hxi, heta⟩ := hcoords (uAt i) v x
    change P * ℓ ≤ xi z θ (T i x) ∧ xi z θ (T i x) ≤ (P + 1) * ℓ ∧
      |eta z θ (T i x) - v| ≤ w
    have hi0 : 0 ≤ (i : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hspos.le
    have hi1 : ((i : ℝ) + 1) * s ≤ ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hspos.le
    rw [show T i = t (uAt i) v from rfl, hxi, heta, add_mul, one_mul]
    exact ⟨by dsimp only [uAt]; linarith only [hi0, hx0],
      by dsimp only [uAt]; linarith only [hi1, hxs], hxb.trans hb₁⟩
  have hRclosed (i : Fin k) : IsClosed (R i) :=
    (T i).toHomeomorph.isClosedMap _ (Fast.fast_isClosed_rectE1 s b₁)
  have hRconv (i : Fin k) : Convex ℝ (R i) :=
    (Fast.fast_convex_rectE1 s b₁).affine_image (T i).toAffineEquiv.toAffineMap
  have hRdisj : Pairwise (Function.onFun Disjoint fun i => interior (R i)) := by
    have hordered (i j : Fin k) (hij : i < j) : Disjoint (interior (R i)) (interior (R j)) := by
      have himage (l : Fin k) : interior (R l) = T l '' interior (rectE1 s b₁) :=
        ((T l).toHomeomorph.image_interior _).symm
      rw [Set.disjoint_left, himage, himage]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      have hxy := congrArg (xi z θ) heq
      change xi z θ (t (uAt j) v y) = xi z θ (t (uAt i) v x) at hxy
      rw [(hcoords (uAt j) v y).1, (hcoords (uAt i) v x).1] at hxy
      have hsep : ((i : ℝ) + 1) * s ≤ (j : ℝ) * s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hspos.le
      have hxs := (fresh_rect_interior_lon hx).2
      have hy0 := (fresh_rect_interior_lon hy).1
      dsimp only [uAt] at hxy
      linarith only [hxy, hsep, hxs, hy0]
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (hordered i j) (fun h => (hordered j i h).symm)
  choose A hA hAprob hAcost using fun i : Fin k =>
    fresh_slab_event_move X M s b₁ (s - c * envelope X s) hE hcost (T i) (ht (uAt i) v)
  let S := ⋂ i, A i
  refine ⟨S, MeasurableSet.iInter (fun i => X.info_mono (hRsub i) _ (hA i)), ?_, ?_⟩
  · have hind := X.iIndep_info (Fin k) R (fun i => (hRclosed i).measurableSet)
      (fun i => (hRconv i).addHaar_frontier volume) hRdisj
    change ENNReal.ofReal (q₁ ^ k) ≤ X.P (⋂ i, A i)
    rw [hind.meas_iInter hA, ENNReal.ofReal_pow hq₁.le]
    calc
      _ = ∏ _i : Fin k, ENNReal.ofReal q₁ := by rw [Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
      _ ≤ ∏ i : Fin k, X.P (A i) := by
        apply Finset.prod_le_prod
        intro i _
        exact (ENNReal.ofReal_le_ofReal (min_le_left q 1)).trans ((hAprob i).symm ▸ hmass)
  · filter_upwards [ae_all_iff.mpr hAcost] with ω hω hmem
    intro n a b hn hab hG g hg
    have hGstrip : G ⊆ strip n := by
      intro x hx
      obtain ⟨h₁, h₂⟩ := hG hx
      exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
    have hf (i : ℕ) (hi : i ≤ k) : f i ∈ strip n := by
      apply hGstrip
      change P * ℓ ≤ xi z θ (f i) ∧ xi z θ (f i) ≤ (P + 1) * ℓ ∧
        |eta z θ (f i) - v| ≤ w
      dsimp only [f]
      rw [xi_gatePt, eta_gatePt, sub_self, abs_zero, add_mul, one_mul]
      have hi0 : 0 ≤ (i : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hspos.le
      have hi1 : (i : ℝ) * s ≤ ℓ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hspos.le
      exact ⟨by dsimp only [uAt]; linarith only [hi0],
        by dsimp only [uAt]; linarith only [hi1], Real.sqrt_nonneg _⟩
    let Fr := Shift.frameOf X hm hX n a b hn hab ω
    have hstep (i : ℕ) (hi : i < k) : Fr.d (f i) (f (i + 1)) ≤ s - c * envelope X s := by
      let j : Fin k := ⟨i, hi⟩
      have h0 : T j 0 ∈ R j := mem_image_of_mem _ (by
        change 0 ≤ Pt.lon (0 : Pt 1) ∧ Pt.lon (0 : Pt 1) ≤ s ∧ |trv 0| ≤ b₁
        rw [Pt.lon_zero, show trv (0 : Pt 1) = 0 from rfl, abs_zero]
        exact ⟨le_rfl, hspos.le, hb₀⟩)
      have h1 : T j (s • e₁) ∈ R j := mem_image_of_mem _ (by
        change 0 ≤ Pt.lon (s • (e₁ : Pt 1)) ∧ Pt.lon (s • (e₁ : Pt 1)) ≤ s ∧
          |trv (s • e₁)| ≤ b₁
        rw [Pt.lon_smul, Pt.lon_e₁, mul_one, trv, Pt.tr_smul_apply,
          show Pt.tr (e₁ : Pt 1) 0 = 0 from rfl, mul_zero, abs_zero]
        exact ⟨hspos.le, le_rfl, hb₀⟩)
      have hsub : R j ⊆ (e1Slab (m := 1) 0 n).set :=
        (strip_eq_set n) ▸ (hRsub j).trans hGstrip
      have hcomp := X.setTime_le_setTime (fun ω x => (hX ω x).2)
        (hRclosed j) (hRconv j) hsub ω h0 h1
      rw [X.setTime_slab _ (zero_lt_one.trans_le hn)] at hcomp
      rw [← hstart j, ← hend j]
      exact hcomp.trans (hω j (mem_iInter.mp hmem j))
    have hchain := fresh_stripDist_chain Fr.bounds f k hf hstep
    have hf0 : f 0 = gateLo z θ σ K P ℓ H := by
      change gatePt z θ (P * ℓ + (0 : ℕ) * s) v = gatePt z θ (P * ℓ) v
      rw [Nat.cast_zero, zero_mul, add_zero]
    have hfk : f k = gateHi z θ σ K P ℓ H := by
      change gatePt z θ (P * ℓ + ℓ) v = gatePt z θ ((P + 1) * ℓ) v
      rw [add_mul, one_mul]
    rw [hf0, hfk] at hchain
    exact hchain.trans (calc
      (k : ℝ) * (s - c * envelope X s) = ℓ - c * H := by dsimp [ℓ, H]; ring
      _ ≤ ℓ - g * H := sub_le_sub_left (mul_le_mul_of_nonneg_right hg
        (mul_nonneg (Nat.cast_nonneg k) henv)) _)

end FPPFluctuations.Fresh
