/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Defs, JensenArea
module

public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Nli.Kernels.TextBridges.IneqClosureDefs
public import LeanPool.Kepler.Text.Fan.GaussBonnet.DiscreteGaussBonnet
public import LeanPool.Kepler.Text.Packing.CellCluster.PeriodicModel
public import LeanPool.Kepler.Text.Packing.MarchalCells.SmallestAngle
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! ### Section: `Defs` -/

@[expose] public section

section
namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Public definitions (exact names & bodies exported by `PackingAuto22`) -/

/-- HOL `asn` (arcsin). -/
noncomputable def asn (x : ℝ) : ℝ := Real.arcsin x

/-- HOL `acs` (arccos). -/
noncomputable def acs (x : ℝ) : ℝ := Real.arccos x

/-- HOL `arclength` (sphere.hl:258). -/
noncomputable def arclength22 (r h d : ℝ) : ℝ := arcLengthICD r h d

/-- HOL `regular_spherical_polygon_area th k`. -/
noncomputable def regularSphericalPolygonAreaP22 (th : ℝ) (k : ℕ) : ℝ :=
  2 * Real.pi - 2 * k * asn (th * Real.sin (Real.pi / k))

/-- HOL `weakly_saturated V r c`. -/
def weaklySaturatedP22 (V : Set V3) (r c : ℝ) : Prop := weakly_saturated V r c

/-- HOL `6096597438 b` + `6096597438 a` (`UKBRPFE`). -/
def UKBRPFE_bank : Prop :=
  (∀ x1 x2 x3 x4 x5 x6 : ℝ, 3 ≤ x1 → x1 ≤ 64 → 1 ≤ x2 → x2 ≤ 1 → 1 ≤ x3 → x3 ≤ 1 →
    1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asn797k x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x1 + 0.506 * lfun 1 + 1) ∧
  (∀ h : ℝ, 1 ≤ h → h ≤ 1 → 0.591 - 0.0331 * 64 + 0.506 * lfun 1 + 1 < 0)

/-- HOL `8055810915` (`WAZLDCD`). -/
def WAZLDCD_bank : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    4 ≤ x1 → x1 ≤ (2.52 : ℝ) ^ 2 → 4 ≤ x2 → x2 ≤ 4 →
    (2 * h0) ^ 2 ≤ x3 → x3 ≤ (2 * h0) ^ 2 →
    1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    0.797 + acs (Real.sqrt x1 / 4) - Real.pi / 6 <
      arclength22 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)

/-- HOL `1965189142 a` + `1965189142 34` (`BIEFJHU`). -/
def BIEFJHU_bank : Prop :=
  (∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 3 ≤ x2 → x2 ≤ 34 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asnFnhk x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x2 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6) ∧
  (∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 1 ≤ x2 → x2 ≤ 1 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    0.591 - 0.0331 * 34 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6 < 0)

/-- HOL `pack_ineq_def_a` (YSSKQOY.hl:30-31). -/
def packIneqDefAP22 : Prop := UKBRPFE_bank ∧ WAZLDCD_bank ∧ BIEFJHU_bank

/-! ## Elementary annulus, `lmfun`, and `setSum` helpers -/

theorem fat_lemma1 (S : Set V3) (hP : Packing S) (hS : S ⊆ ballAnnulus) : S.Finite := by
  have hb : S ⊆ Metric.ball 0 (2 * h0 + 1) := fun v hv =>
    Metric.closedBall_subset_ball (by linarith) (Metric.mem_closedBall.mpr (hS hv).1)
  exact (hP.finite_inter_ball (2 * h0 + 1)).subset fun v hv => ⟨hv, hb hv⟩

theorem ckq_in_ball_annulus (v : V3) :
    v ∈ ballAnnulus ↔ 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 ∧ v ≠ 0 := by
  constructor
  · intro h
    have h2 : 2 ≤ ‖v‖ := by
      have hnb : ¬ ‖v‖ < 2 := by rw [← dist_zero_right]; exact h.2
      exact le_of_not_gt hnb
    have hle : ‖v‖ ≤ 2 * h0 := by
      have hm := Metric.mem_closedBall.mp h.1
      rwa [dist_zero_right] at hm
    exact ⟨h2, hle, fun hz => by rw [hz, norm_zero] at h2; norm_num at h2⟩
  · rintro ⟨h2, hle, -⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hle
    · rw [Metric.mem_ball, dist_zero_right]; exact not_lt.mpr h2

theorem cs_lmfun_nonneg (h : ℝ) : 0 ≤ lmfun h := by
  unfold lmfun; split
  · next hle => exact div_nonneg (by linarith) (by norm_num [h0])
  · exact le_refl 0

theorem cs_lmfun_le_one (h : ℝ) (hh : 1 ≤ h) : lmfun h ≤ 1 := by
  unfold lmfun; split
  · next hle =>
    rw [div_le_one (by norm_num [h0] : (0 : ℝ) < h0 - 1)]; linarith
  · norm_num

theorem cs_lmfun_eq_lfun {h : ℝ} (hle : h ≤ h0) : lmfun h = lfun h := by
  simp only [lmfun, lfun, ite_eq_left hle]

theorem cs_hl_center (v : V3) : hl [0, v] = ‖v‖ / 2 := by
  rw [HL_2, dist_zero_left]

theorem cs_cosg (h : ℝ) (hb : -2 ≤ h ∧ h ≤ 2) :
    Real.cos (acs (h / 2) - Real.pi / 6) =
      h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2 := by
  have hac : Real.cos (acs (h / 2)) = h / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hasin : Real.sin (acs (h / 2)) = Real.sqrt (1 - (h / 2) ^ 2) := Real.sin_arccos (h / 2)
  rw [Real.cos_sub, hac, hasin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  unfold sqrt3; field_simp; ring

theorem cs_setSum_le {α : Type*} {s : Set α} {f g : α → ℝ}
    (hf : s.Finite) (h : ∀ x ∈ s, f x ≤ g x) : setSum s f ≤ setSum s g := by
  rw [setSum, dite_eq_left hf, setSum, dite_eq_left hf]
  exact Finset.sum_le_sum fun x hx => h x (hf.mem_toFinset.mp hx)

theorem cs_setSum_const {α : Type*} {s : Set α} (hf : s.Finite) (c : ℝ) :
    setSum s (fun _ => c) = (s.ncard : ℝ) * c := by
  rw [setSum, dite_eq_left hf, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card s hf]

theorem cs_lmfun_ineq_center_imp_13 (V : Set V3) (hf : V.Finite) (hV : V ⊆ ballAnnulus)
    (hloc : ¬ localAnnulusInequality V) : 13 ≤ V.ncard := by
  unfold localAnnulusInequality at hloc
  have hterm : ∀ v ∈ V, lmfun (hl [0, v]) ≤ (1 : ℝ) := fun v hv => by
    rw [cs_hl_center]
    exact cs_lmfun_le_one (‖v‖ / 2) (by linarith [((ckq_in_ball_annulus v).mp (hV hv)).1])
  have hsum : setSum V (fun v => lmfun (hl [0, v])) ≤ (V.ncard : ℝ) := by
    calc setSum V (fun v => lmfun (hl [0, v]))
        ≤ setSum V (fun _ => (1 : ℝ)) := cs_setSum_le hf hterm
      _ = (V.ncard : ℝ) := by rw [cs_setSum_const hf 1, mul_one]
  by_contra hlt
  have h12 : (V.ncard : ℝ) ≤ 12 := by exact_mod_cast (show V.ncard ≤ 12 by omega)
  exact hloc (le_trans hsum h12)

theorem cs_lmfun_ineq_center_subset (V W : Set V3) (hfV : V.Finite) (hfW : W.Finite)
    (hWV : W ⊆ V) (h : localAnnulusInequality V) : localAnnulusInequality W := by
  unfold localAnnulusInequality at h ⊢
  refine le_trans ?_ h
  rw [setSum, dite_eq_left hfW, setSum, dite_eq_left hfV]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => hfV.mem_toFinset.mpr (hWV (hfW.mem_toFinset.mp hx)))
    (fun i _ _ => cs_lmfun_nonneg _)

/-! ## Bank-consuming `BIEFJHU_explicit`, `UKBRPFE_explicit`, `DLWCHEM_sum`, `XULJEPR_sum` -/

theorem cs_BIEFJHU_explicit (h : ℝ) (k : ℕ) (hpa : packIneqDefAP22)
    (hh : 1 ≤ h ∧ h ≤ h0) (hk : 3 ≤ k) :
    0.591 - 0.0331 * k + 0.506 * lfun h ≤
      max 0 (regularSphericalPolygonAreaP22
        (h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2) k) := by
  have hh0 : h ≤ (1.26 : ℝ) := by simpa [h0] using hh.2
  by_cases hk34 : k ≤ 34
  · have h1 := hpa.2.2.1 h (k : ℝ) 1 1 1 1 hh.1 hh0 (by exact_mod_cast hk) (by exact_mod_cast hk34)
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    have heq : 2 * Real.pi - 2 * asnFnhk h (k : ℝ) 1 1 1 1 =
        regularSphericalPolygonAreaP22 (h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2) k := by
      unfold asnFnhk regularSphericalPolygonAreaP22 asn
      have h4 : (4.0 : ℝ) = 4 := by norm_num
      rw [h4]; ring
    rw [heq] at h1
    exact le_trans (le_of_lt h1) (le_max_right _ _)
  · have h2 := hpa.2.2.2 h 1 1 1 1 1 hh.1 hh0 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl
    have hkgt : (34 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 34 ≤ k by omega)
    have hle0 : 0.591 - 0.0331 * (k : ℝ) + 0.506 * lfun h ≤ 0 := by
      unfold lfunY1 at h2; linarith
    exact le_trans hle0 (le_max_left _ _)

theorem cs_UKBRPFE_explicit (k : ℕ) (hpa : packIneqDefAP22) (hk : 3 ≤ k) :
    0.591 - 0.0331 * k + 0.506 * lfun 1 + 1 ≤
      max 0 (regularSphericalPolygonAreaP22 (Real.cos 0.797) k) := by
  by_cases hk64 : k ≤ 64
  · have h1 := hpa.1.1 (k : ℝ) 1 1 1 1 1 (by exact_mod_cast hk) (by exact_mod_cast hk64)
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    have heq : 2 * Real.pi - 2 * asn797k (k : ℝ) 1 1 1 1 1 =
        regularSphericalPolygonAreaP22 (Real.cos 0.797) k := by
      unfold asn797k regularSphericalPolygonAreaP22 asn; ring
    rw [heq] at h1
    exact le_trans (le_of_lt h1) (le_max_right _ _)
  · have h2 := hpa.1.2 1 le_rfl le_rfl
    have hkgt : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 64 ≤ k by omega)
    exact le_trans (by linarith) (le_max_left _ _)

theorem cs_DLWCHEM_sum {V : Finset V3} (k : V3 → ℕ) (hpa : packIneqDefAP22)
    (_hn : 12 < V.card)
    (hik : ∀ v ∈ V, 3 ≤ k v ∧ 1 ≤ ‖v‖ / 2 ∧ ‖v‖ / 2 ≤ h0)
    (hksum : ∑ v ∈ V, (k v : ℝ) ≤ ((6 * V.card - 12 : ℕ) : ℝ))
    (hasum : ∑ v ∈ V, max 0 (regularSphericalPolygonAreaP22
        (‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi)
    (hlsum : 12 < ∑ v ∈ V, lfun (‖v‖ / 2)) : V.card < 16 := by
  by_contra hge
  have hn16 : (16 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (show 16 ≤ V.card by omega)
  have hsumle : ∑ v ∈ V, (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2)) ≤ 4 * Real.pi :=
    le_trans (Finset.sum_le_sum fun v hv =>
      cs_BIEFJHU_explicit (‖v‖ / 2) (k v) hpa ⟨(hik v hv).2.1, (hik v hv).2.2⟩ (hik v hv).1) hasum
  have hsplit : ∑ v ∈ V, (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2)) =
      0.591 * (V.card : ℝ) - 0.0331 * (∑ v ∈ V, (k v : ℝ)) +
        0.506 * (∑ v ∈ V, lfun (‖v‖ / 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hka : ∑ v ∈ V, (k v : ℝ) ≤ 6 * (V.card : ℝ) - 12 := by
    have h12 : 12 ≤ 6 * V.card := by omega
    rwa [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hksum
  have hpi : (4 : ℝ) * Real.pi < 12.5664 := by linarith [Real.pi_lt_d4]
  linarith

theorem cs_XULJEPR_sum {V : Finset V3} (k : V3 → ℕ) (v0 : V3) (hpa : packIneqDefAP22)
    (hv0 : v0 ∈ V) (hn : 12 < V.card) (hv0n : ‖v0‖ = 2)
    (hik : ∀ v ∈ V, 3 ≤ k v ∧ 1 ≤ ‖v‖ / 2 ∧ ‖v‖ / 2 ≤ h0)
    (hksum : ∑ v ∈ V, (k v : ℝ) ≤ ((6 * V.card - 12 : ℕ) : ℝ))
    (hasum : ∑ v ∈ V, max 0 (regularSphericalPolygonAreaP22
        (if v = v0 then Real.cos 0.797
          else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi)
    (hlsum : 12 < ∑ v ∈ V, lfun (‖v‖ / 2)) : False := by
  have hn13 : (13 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (show 13 ≤ V.card by omega)
  have hterm : ∀ v ∈ V, (if v = v0 then (1 : ℝ) else 0) +
      (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2)) ≤
      max 0 (regularSphericalPolygonAreaP22
        (if v = v0 then Real.cos 0.797
          else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) := by
    intro v hv
    by_cases hvv0 : v = v0
    · simp only [ite_eq_left hvv0]
      have h1 : ‖v‖ / 2 = 1 := by rw [hvv0, hv0n]; norm_num
      rw [h1]; linarith [cs_UKBRPFE_explicit (k v) hpa (hik v hv).1]
    · simp only [ite_eq_right hvv0, zero_add]
      exact cs_BIEFJHU_explicit (‖v‖ / 2) (k v) hpa ⟨(hik v hv).2.1, (hik v hv).2.2⟩ (hik v hv).1
  have hsumle := le_trans (Finset.sum_le_sum hterm) hasum
  have hsplit : ∑ v ∈ V, ((if v = v0 then (1 : ℝ) else 0) +
      (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2))) =
      1 + 0.591 * (V.card : ℝ) - 0.0331 * (∑ v ∈ V, (k v : ℝ)) +
        0.506 * (∑ v ∈ V, lfun (‖v‖ / 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' V v0 (fun _ => (1 : ℝ)), ite_eq_left hv0,
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hka : ∑ v ∈ V, (k v : ℝ) ≤ 6 * (V.card : ℝ) - 12 := by
    have h12 : 12 ≤ 6 * V.card := by omega
    rwa [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hksum
  have hpi : (4 : ℝ) * Real.pi < 12.5664 := by linarith [Real.pi_lt_d4]
  linarith

/-! ## Saturation in `ballAnnulus` (`SATURATE_BALL_ANNULUS`) -/

private theorem cs_card_packing_ball (r : ℝ) (hr : 0 ≤ r) :
    ∃ n : ℕ, ∀ S : Set V3, Packing S → S ⊆ Metric.ball 0 r → S.Finite ∧ S.ncard ≤ n := by
  refine ⟨Nat.ceil ((r + 1) ^ 3), fun S hP hsub => ?_⟩
  have hfin : S.Finite := (hP.finite_inter_ball r).subset fun v hv => ⟨hv, hsub hv⟩
  refine ⟨hfin, ?_⟩
  obtain ⟨T, hT⟩ := hfin.exists_finset_coe
  have hdisj : (T : Set V3).PairwiseDisjoint (fun v => Metric.ball v 1) := by
    intro u hu v hv hne
    have hdist := hP.dist_ge_two (hT ▸ hu) (hT ▸ hv) hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_triangle u w v, dist_comm u w]
  have hsubB : (⋃ v ∈ T, Metric.ball v 1) ⊆ Metric.ball 0 (r + 1) := by
    intro w hw; simp only [mem_iUnion, exists_prop] at hw
    obtain ⟨v, hvT, hwv⟩ := hw
    have hvr := Metric.mem_ball.mp (hsub (by rw [← hT]; exact hvT))
    rw [Metric.mem_ball] at hwv ⊢; linarith [dist_triangle w v 0]
  have hle := MeasureTheory.measure_mono hsubB (μ := MeasureTheory.volume)
  rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hle
  simp only [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    Finset.sum_const, nsmul_eq_mul] at hle
  rw [← ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ r + 1), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hcard : (T.card : ℝ) ≤ (r + 1) ^ 3 := by nlinarith only [hle, Real.pi_pos]
  rw [← hT, Set.ncard_coe_finset]
  exact_mod_cast le_trans hcard (Nat.le_ceil _)

theorem cs_saturate_ball_annulus (W S : Set V3) (r : ℝ) (hP : Packing W)
    (hW : W ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequality W) (hSW : S ⊆ W)
    (hr : 2 ≤ r ∧ r ≤ 2 * h0)
    (hsep : ∀ v w : V3, v ∈ S → w ∈ W → dist v w < r → v = w) :
    ∃ V : Set V3, V ⊆ ballAnnulus ∧ Packing V ∧ weaklySaturatedP22 V r (2 * h0) ∧
      V.Finite ∧ W ⊆ V ∧ (∀ v w : V3, v ∈ S → w ∈ V → dist v w < r → v = w) ∧
      ¬ localAnnulusInequality V ∧ 13 ≤ V.ncard := by
  obtain ⟨n, hn⟩ := cs_card_packing_ball (2 * h0 + 1) (by norm_num [h0])
  let WW : Set (Set V3) :=
    {V | W ⊆ V ∧ Packing V ∧ V ⊆ ballAnnulus ∧
      ∀ v w : V3, v ∈ S → w ∈ V → dist v w < r → v = w}
  have hWmem : W ∈ WW := ⟨Subset.rfl, hP, hW, hsep⟩
  have hbound : ∀ V ∈ WW, V.Finite ∧ V.ncard ≤ n := fun V hV =>
    hn V hV.2.1 fun v hv =>
      Metric.closedBall_subset_ball (by linarith) (Metric.mem_closedBall.mpr (hV.2.2.1 hv).1)
  have hImgFin : (Set.ncard '' WW).Finite :=
    (Set.finite_Iic n).subset fun _ ⟨V, hV, h⟩ => h ▸ (hbound V hV).2
  obtain ⟨a, ⟨x, hxWW, hxa⟩, hamax⟩ :=
    Set.exists_max_image (Set.ncard '' WW) id hImgFin ⟨W.ncard, W, hWmem, rfl⟩
  obtain ⟨hWx, hxP, hxann, hxsep⟩ := hxWW
  have hxfin : x.Finite := (hbound x ⟨hWx, hxP, hxann, hxsep⟩).1
  have hws : weaklySaturatedP22 x r (2 * h0) := by
    intro v hv2 hvc
    by_contra hcon
    have hno : ∀ u ∈ x, ¬ dist u v < r := fun u hu hlt =>
      hcon ⟨u, hu, ((ckq_in_ball_annulus u).mp (hxann hu)).2.2, hlt⟩
    have hvx : v ∉ x := fun hv =>
      hcon ⟨v, hv, fun h => by rw [h, dist_self] at hv2; norm_num at hv2,
        by rw [dist_self]; linarith [hr.1]⟩
    have hvann : v ∈ ballAnnulus := (ckq_in_ball_annulus v).mpr
      ⟨by simpa only [dist_zero_left] using hv2,
       by simpa only [dist_zero_left] using hvc,
       fun h => by rw [h, dist_self] at hv2; norm_num at hv2⟩
    have hyP : Packing (insert v x) := fun u hu w hw hd => by
      rcases hu with rfl | hux <;> rcases hw with rfl | hwx
      · rfl
      · exact absurd (by rw [dist_comm]; linarith [hr.1]) (hno w hwx)
      · exact absurd (by linarith [hr.1]) (hno u hux)
      · exact hxP u hux w hwx hd
    have hyWW : insert v x ∈ WW := ⟨hWx.trans (Set.subset_insert _ _), hyP,
      Set.insert_subset hvann hxann, fun p q hp hq hd => by
        rcases hq with rfl | hqx
        · exact absurd hd (hno p (hWx (hSW hp)))
        · exact hxsep p q hp hqx hd⟩
    have hcard : (insert v x).ncard ≤ a := hamax _ ⟨insert v x, hyWW, rfl⟩
    rw [Set.ncard_insert_of_notMem hvx hxfin, hxa] at hcard; omega
  have hnot : ¬ localAnnulusInequality x := fun hlocx =>
    hloc (cs_lmfun_ineq_center_subset x W hxfin (fat_lemma1 W hP hW) hWx hlocx)
  exact ⟨x, hxann, hxP, hws, hxfin, hWx, hxsep, hnot,
    cs_lmfun_ineq_center_imp_13 x hxfin hxann hnot⟩

/-! ## Spherical disk separation (`YSSKQOY_VECTOR`, `YSSKQOY_VECTOR2_ALT`, `THETA_BOUNDS`) -/

private noncomputable def csYssF (x b : ℝ) : ℝ :=
  acs (x / 4) + (acs (b / 4) - Real.pi / 3) - Real.arccos ((x ^ 2 + b ^ 2 - 4) / (2 * x * b))

private lemma csYssF_two {b : ℝ} (hb : 2 ≤ b) : csYssF 2 b = 0 := by
  unfold csYssF
  have hd : ((2 : ℝ) ^ 2 + b ^ 2 - 4) / (2 * 2 * b) = b / 4 := by field_simp; ring
  have h1 : acs ((2 : ℝ) / 4) = Real.pi / 3 := by
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, acs, ← Real.cos_pi_div_three]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hd, h1, acs]; ring

private lemma csYssF_hasDerivAt {b x : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 2.52)
    (hx : 2 ≤ x) (hx' : x ≤ 2.52) :
    HasDerivAt (fun x => csYssF x b)
      (-(1 / Real.sqrt (16 - x ^ 2)) +
        (x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b) *
          (1 / Real.sqrt (1 - ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ^ 2))) x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hden0 : 2 * x * b ≠ 0 := by positivity
  have hacs1 : HasDerivAt (fun y : ℝ => acs (y / 4)) (-(1 / Real.sqrt (16 - x ^ 2))) x := by
    have hcomp := (Real.hasDerivAt_arccos (by linarith only [hx]) (by linarith only [hx'])).comp x
      (show HasDerivAt (fun y : ℝ => y / 4) (1 / 4) x by simpa using (hasDerivAt_id x).div_const 4)
    refine hcomp.congr_deriv ?_
    have hs : Real.sqrt (1 - (x / 4) ^ 2) = Real.sqrt (16 - x ^ 2) / 4 := by
      rw [show (1 : ℝ) - (x / 4) ^ 2 = (16 - x ^ 2) / 16 by ring,
        Real.sqrt_div (by nlinarith only [hx, hx'] : (0 : ℝ) ≤ 16 - x ^ 2) 16]; norm_num
    rw [hs]; field_simp
  have hd : HasDerivAt (fun y : ℝ => (y ^ 2 + b ^ 2 - 4) / (2 * y * b))
      ((x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b)) x := by
    have hnum : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2 - 4) (2 * x) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 x).add_const (b ^ 2 - 4)
    have hden : HasDerivAt (fun y : ℝ => 2 * y * b) (2 * b) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id x).const_mul (2 :
        ℝ)).mul_const b
    refine (hnum.div hden hden0).congr_deriv ?_; field_simp; ring
  have hd1 : (x ^ 2 + b ^ 2 - 4) / (2 * x * b) ≠ 1 := fun h => by
    rw [div_eq_one_iff_eq hden0] at h; nlinarith only [h, hx, hx', hb, hb', sq_nonneg (x - b)]
  have hd1' : (x ^ 2 + b ^ 2 - 4) / (2 * x * b) ≠ -1 := fun h => by
    rw [div_eq_iff hden0] at h; nlinarith only [h, hx, hx', hb, hb', sq_nonneg (x + b)]
  have hcompd := (Real.hasDerivAt_arccos hd1' hd1).comp x hd
  refine ((hacs1.add (hasDerivAt_const x _)).sub hcompd).congr_deriv ?_; ring

private lemma csYssF_deriv_nonpos {b x : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 2.52)
    (hx : 2 < x) (hx' : x < 2.52) :
    -(1 / Real.sqrt (16 - x ^ 2)) +
      (x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b) *
        (1 / Real.sqrt (1 - ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ^ 2)) ≤ 0 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  set Q : ℝ := x ^ 2 + b ^ 2 - 4 with hQ
  have hS1 : 0 < Real.sqrt (16 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith only [hx, hx'])
  have hrad : 0 < 4 * x ^ 2 * b ^ 2 - Q ^ 2 := by
    have hfac : 4 * x ^ 2 * b ^ 2 - Q ^ 2 = ((x + b) ^ 2 - 4) * (4 - (x - b) ^ 2) := by rw [hQ];
      ring
    rw [hfac]; exact mul_pos (by nlinarith only [hx, hb]) (by nlinarith only [hx, hx', hb, hb',
      sq_nonneg (x - b)])
  have hS2eq : Real.sqrt (1 - (Q / (2 * x * b)) ^ 2) =
      Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2) / (2 * x * b) := by
    rw [show 1 - (Q / (2 * x * b)) ^ 2 = (4 * x ^ 2 * b ^ 2 - Q ^ 2) / (2 * x * b) ^ 2 by
      field_simp; ring, Real.sqrt_div hrad.le, Real.sqrt_sq (by positivity)]
  have hkey : (x ^ 2 - b ^ 2 + 4) * Real.sqrt (16 - x ^ 2) ≤
      x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2) := by
    have hL0 : 0 ≤ (x ^ 2 - b ^ 2 + 4) * Real.sqrt (16 - x ^ 2) :=
      mul_nonneg (by nlinarith only [hx, hb, hb']) (Real.sqrt_nonneg _)
    have hR0 : 0 ≤ x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2) :=
      mul_nonneg hx0.le (Real.sqrt_nonneg _)
    have hsq : ((x ^ 2 - b ^ 2 + 4) * Real.sqrt (16 - x ^ 2)) ^ 2 ≤
        (x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith only [hx, hx']), Real.sq_sqrt hrad.le]
      have hD : 16 * (b - 2) * (b + 2) * (2 * x ^ 2 - b ^ 2 + 4) =
          x ^ 2 * (4 * x ^ 2 * b ^ 2 - Q ^ 2) - (x ^ 2 - b ^ 2 + 4) ^ 2 * (16 - x ^ 2) := by
        rw [hQ]; ring
      have hD0 : 0 ≤ 16 * (b - 2) * (b + 2) * (2 * x ^ 2 - b ^ 2 + 4) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hb])) (by linarith only
          [hb])) (by nlinarith only [hx, hb, hb'])
      linarith only [hD, hD0]
    have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg hL0, abs_of_nonneg hR0] at h
  have hB : (x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b) * (1 / Real.sqrt (1 - (Q / (2 * x * b)) ^ 2)) =
      (x ^ 2 - b ^ 2 + 4) / (x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2)) := by
    rw [hS2eq]; field_simp
  rw [hB]
  have hfin : (x ^ 2 - b ^ 2 + 4) / (x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2)) ≤
      1 / Real.sqrt (16 - x ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hS1]; simpa using hkey
  linarith

theorem cs_YSSKQOY_VECTOR (v w : V3) (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hd : 2 ≤ dist v w) :
    (acs (‖v‖ / 4) - Real.pi / 6) + (acs (‖w‖ / 4) - Real.pi / 6) ≤ arcV 0 v w := by
  have hvn := (ckq_in_ball_annulus v).mp hv
  have hwn := (ckq_in_ball_annulus w).mp hw
  have hv52 : ‖v‖ ≤ 2.52 := by linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  have hw52 : ‖w‖ ≤ 2.52 := by linarith [hwn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  have hant : AntitoneOn (fun x => csYssF x ‖w‖) (Set.Icc 2 2.52) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 2 2.52)
      (fun x hx => (csYssF_hasDerivAt hwn.1 hw52 hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (csYssF_hasDerivAt hwn.1 hw52 hx.1.le
          hx.2.le).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(csYssF_hasDerivAt hwn.1 hw52 hx.1.le hx.2.le).deriv]
        exact csYssF_deriv_nonpos hwn.1 hw52 hx.1 hx.2)
  have hle : csYssF ‖v‖ ‖w‖ ≤ 0 := by
    rw [← csYssF_two hwn.1]
    exact hant (by norm_num) ⟨hvn.1, hv52⟩ hvn.1
  have hdot : 2 * (v ⬝ᵥ w) = ‖v‖ ^ 2 + ‖w‖ ^ 2 - dist v w ^ 2 := by
    have h := norm_sub_sq_real v w; rw [inner_eq_dot] at h; rw [dist_eq_norm]; linarith
  have hfrac : (v ⬝ᵥ w) / (‖v‖ * ‖w‖) ≤ (‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / (2 * ‖v‖ * ‖w‖) := by
    have hden : 0 < ‖v‖ * ‖w‖ := mul_pos (by linarith [hvn.1]) (by linarith [hwn.1])
    rw [div_le_div_iff₀ hden (by linarith only [hden] : 0 < 2 * ‖v‖ * ‖w‖)]
    nlinarith only [hdot, hden, show (4 : ℝ) ≤ dist v w ^ 2 by nlinarith only [hd]]
  have hstep : Real.arccos ((‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / (2 * ‖v‖ * ‖w‖)) ≤ arcV 0 v w := by
    simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right]
    exact Real.arccos_le_arccos hfrac
  unfold csYssF at hle; linarith

private theorem cs_atn2_arccos {s t : ℝ} (hs : 0 ≤ s) (hr : 0 < s ^ 2 + t ^ 2) :
    Real.pi / 2 + atn2 s (-t) = Real.arccos (t / Real.sqrt (s * s + t * t)) := by
  have hr0 : 0 < s * s + t * t := by nlinarith only [hr]
  have hr' : Real.sqrt (s * s + t * t) ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
  rw [atn2]; split
  · next h =>
    have hs1 : 0 < s := by linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]
    have hden : Real.sqrt (1 + (-(t / s)) ^ 2) = Real.sqrt (s * s + t * t) / s := by
      rw [show 1 + (-(t / s)) ^ 2 = (s * s + t * t) / (s * s) by field_simp,
        Real.sqrt_div hr0.le, Real.sqrt_mul_self hs1.le]
    have hcos : t / Real.sqrt (s * s + t * t) = Real.cos (Real.pi / 2 + Real.arctan (-(t / s))) :=
      by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan, hden]
      field_simp [hs1.ne', hr']; ring
    rw [hcos, show -t / s = -(t / s) by ring]
    exact (Real.arccos_cos (by linarith [Real.neg_pi_div_two_lt_arctan (-(t / s))])
      (by linarith [Real.arctan_lt_pi_div_two (-(t / s))])).symm
  · next h1 =>
    split
    · next h2 =>
      have ht0 : t ≠ 0 := by linarith
      have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / -t := by
        rw [show 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) by field_simp; ring,
          Real.sqrt_div hr0.le, show t * t = t ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_neg (by
            linarith)]
      have hcos : t / Real.sqrt (s * s + t * t) =
          Real.cos (Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t))) := by
        rw [show Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t)) = Real.pi - Real.arctan (s / -t)
          by ring,
          Real.cos_pi_sub, Real.cos_arctan, hden]; field_simp [ht0, hr']
      rw [hcos]
      have hA0 : 0 ≤ s / -t := div_nonneg hs h2.le
      exact (Real.arccos_cos (by linarith [Real.arctan_lt_pi_div_two (s / -t), Real.pi_pos])
        (by linarith [Real.arctan_nonneg.mpr hA0])).symm
    · next h3 =>
      split
      · next h4 =>
        have ht0 : t ≠ 0 := by linarith
        have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / t := by
          rw [show 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) by field_simp; ring,
            Real.sqrt_div hr0.le, show t * t = t ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos (by
              linarith)]
        have hcos : t / Real.sqrt (s * s + t * t) =
            Real.cos (Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t))) := by
          rw [show Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t)) = -(Real.arctan (s / -t))
            by ring,
            Real.cos_neg, Real.cos_arctan, hden]; field_simp [ht0, hr']
        rw [hcos]
        have hA1 : Real.arctan (s / -t) ≤ 0 := by
          have := Real.arctan_nonneg.mpr (show 0 ≤ -(s / -t) from
            neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hs h4.le))
          rw [Real.arctan_neg] at this; linarith
        exact (Real.arccos_cos (by linarith) (by linarith [Real.neg_pi_div_two_lt_arctan (s /
          -t)])).symm
      · next h5 =>
        exfalso
        have ht0 : t = 0 := by linarith [le_antisymm (not_lt.mp h3) (not_lt.mp h5)]
        have hs0 : s = 0 := by
          have : ¬ (0 < s) := fun hc => h1 (by simpa [ht0] using hc)
          linarith
        rw [hs0, ht0] at hr0; norm_num at hr0

private theorem cs_arcLengthICD_eq_acs {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ a + b)
    (hc2 : a ≤ b + c) (hc3 : b ≤ c + a) :
    arcLengthICD a b c = acs ((a * a + b * b - c * c) / (2 * a * b)) := by
  have hu : 0 ≤ upsX (a * a) (b * b) (c * c) := by
    rw [show upsX (a * a) (b * b) (c * c) =
      (c - (a - b)) * (c + (a - b)) * ((a + b) - c) * ((a + b) + c) by simp [upsX]; ring]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by
      linarith)
  have hst : Real.sqrt (upsX (a * a) (b * b) (c * c)) ^ 2 + (a * a + b * b - c * c) ^ 2 =
      4 * a * a * b * b := by rw [Real.sq_sqrt hu]; simp [upsX]; ring
  have hkey := cs_atn2_arccos (Real.sqrt_nonneg _) (by rw [hst]; positivity)
  have hsqrt : Real.sqrt (Real.sqrt (upsX (a * a) (b * b) (c * c)) *
      Real.sqrt (upsX (a * a) (b * b) (c * c)) +
      (a * a + b * b - c * c) * (a * a + b * b - c * c)) = 2 * a * b := by
    have hsq1 : Real.sqrt (upsX (a * a) (b * b) (c * c)) *
        Real.sqrt (upsX (a * a) (b * b) (c * c)) +
        (a * a + b * b - c * c) * (a * a + b * b - c * c) = (2 * a * b) ^ 2 := by
      linarith [hst, sq (Real.sqrt (upsX (a * a) (b * b) (c * c))), sq (a * a + b * b - c * c)]
    rw [hsq1, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hkey
  unfold arcLengthICD acs
  rwa [show c * c - a * a - b * b = -(a * a + b * b - c * c) by ring]

theorem cs_YSSKQOY_VECTOR2 (v0 w : V3) (hw : w ∈ ballAnnulus)
    (hd : 2 * h0 ≤ dist w v0) (hpa : packIneqDefAP22) (hv0n : ‖v0‖ = 2) :
    0.797 + acs (‖w‖ / 4) - Real.pi / 6 ≤ arcV 0 v0 w := by
  have hwn := (ckq_in_ball_annulus w).mp hw
  have hw52 : ‖w‖ ≤ 2.52 := by linarith [hwn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  have hW := hpa.2.1 (‖w‖ ^ 2) 4 ((2 * h0) ^ 2) 1 1 1 (by nlinarith only [hwn.1])
    (pow_le_pow_left₀ (norm_nonneg w) hw52 2) (by norm_num) (by norm_num) le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  rw [Real.sqrt_sq (by linarith [hwn.1]),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_sq (by norm_num [h0] : (0 : ℝ) ≤ 2 * h0)] at hW
  have hA : arclength22 ‖w‖ 2 (2 * h0) = acs ((‖w‖ * ‖w‖ + 4 - (2 * h0) ^ 2) / (4 * ‖w‖)) := by
    unfold arclength22
    rw [cs_arcLengthICD_eq_acs (by linarith [hwn.1]) (by norm_num) (by norm_num [h0])
      (by linarith [hwn.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]])
      (by linarith [hwn.1, hwn.2.1]) (by linarith [hwn.1, show (2 : ℝ) * h0 = 2.52 by norm_num
        [h0]])]
    congr 1; ring
  have hdot : 2 * (v0 ⬝ᵥ w) = 4 + ‖w‖ ^ 2 - dist w v0 ^ 2 := by
    have h := norm_sub_sq_real w v0
    rw [inner_eq_dot, dotProduct_comm, hv0n] at h; rw [dist_eq_norm]; linarith
  have harc : arcV 0 v0 w = acs ((4 + ‖w‖ ^ 2 - dist w v0 ^ 2) / (4 * ‖w‖)) := by
    simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right, hv0n, acs]
    congr 1; field_simp [hwn.2.2]; linarith
  have hle : arclength22 ‖w‖ 2 (2 * h0) ≤ arcV 0 v0 w := by
    rw [hA, harc]; unfold acs
    refine Real.arccos_le_arccos ?_
    have h4w : (0 : ℝ) < 4 * ‖w‖ := by linarith [hwn.1]
    rw [div_le_div_iff₀ h4w h4w]
    nlinarith only [h4w, hdot, pow_le_pow_left₀ (by norm_num [h0] : (0 : ℝ) ≤ 2 * h0) hd 2]
  linarith

theorem cs_arcV_comm (a b : V3) : arcV 0 a b = arcV 0 b a := by
  simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right, dotProduct_comm, mul_comm]

theorem cs_YSSKQOY_VECTOR2_ALT (V : Set V3) (v w v0 : V3)
    (hV : V ⊆ ballAnnulus) (hP : Packing V) (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w)
    (hfar : ∀ u ∈ V, u ≠ v0 → 2 * h0 ≤ dist u v0)
    (hpa : packIneqDefAP22) (hv0n : ‖v0‖ = 2) :
    (if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) +
      (if w = v0 then (0.797 : ℝ) else acs (‖w‖ / 4) - Real.pi / 6) ≤ arcV 0 v w := by
  by_cases hvv : v = v0
  · subst hvv
    have hwv : w ≠ v := hvw.symm
    simp only [ite_true, ite_eq_right hwv]
    linarith [cs_YSSKQOY_VECTOR2 v w (hV hw) (hfar w hw hwv) hpa hv0n]
  · by_cases hwv : w = v0
    · subst hwv
      simp only [ite_eq_right hvv, ite_true]
      rw [cs_arcV_comm]
      linarith [cs_YSSKQOY_VECTOR2 w v (hV hv) (hfar v hv hvv) hpa hv0n]
    · simp only [ite_eq_right hvv, ite_eq_right hwv]
      exact cs_YSSKQOY_VECTOR v w (hV hv) (hV hw) (hP.dist_ge_two hv hw hvw)

theorem cs_THETA_BOUNDS (v : V3) (hv : v ∈ ballAnnulus) :
    0 < acs (‖v‖ / 4) - Real.pi / 6 ∧ acs (‖v‖ / 4) - Real.pi / 6 < Real.pi / 2 := by
  have hvn := (ckq_in_ball_annulus v).mp hv
  have hsq3 : (1.5 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt1 : ‖v‖ / 4 < Real.sqrt 3 / 2 := by
    linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  have h1 : Real.pi / 6 < acs (‖v‖ / 4) := by
    have h6 : acs (Real.sqrt 3 / 2) = Real.pi / 6 := by
      rw [acs, ← Real.cos_pi_div_six]
      exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← h6]
    exact Real.arccos_lt_arccos (by linarith [hvn.1]) hlt1
      (by
        have : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        linarith only [this])
  have h2 : acs (‖v‖ / 4) < 2 * Real.pi / 3 := by
    have h23 : acs (-1 / 2) = 2 * Real.pi / 3 := by
      rw [acs, show (-1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; ring]
      exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← h23]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith [hvn.1])
      (by linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]])
  exact ⟨by linarith, by linarith⟩

end Kepler.Text
end

/-! ### Section: `JensenArea` -/
section

namespace Kepler.Text.CountSpheres

open Kepler.Geom Kepler.Text Kepler.Text.Fan.GaussBonnet Set Classical
open scoped BigOperators

private lemma mul_sqrt_sq (a b : ℝ) (hb : 0 ≤ b) : (a * Real.sqrt b) ^ 2 = a ^ 2 * b := by
  rw [mul_pow, Real.sq_sqrt hb]

private lemma crossV_lin_comb (m e : V3) (x1 y1 x2 y2 : ℝ) :
    crossV (x1 • m + y1 • e) (x2 • m + y2 • e) = (x1 * y2 - y1 * x2) • crossV m e := by
  ext i; fin_cases i <;>
    simp [crossV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma unitize_norm {p : V3} (hp : p ≠ 0) : ‖‖p‖⁻¹ • p‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

/-! ## Part 1: Analytic convexity & symmetrization of `g_c(x) = x - arcsin (c * sin x)` -/

private lemma sin_mul_abs_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    |c * Real.sin x| < 1 := by
  rw [abs_mul, abs_of_pos hc0]
  have hs : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  nlinarith only [hc0, hc1, hs, abs_nonneg (Real.sin x)]

private lemma one_sub_c_sin_sq_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    0 < 1 - (c * Real.sin x) ^ 2 := by
  have := sin_mul_abs_lt_one hc0 hc1 x
  nlinarith only [(abs_lt.mp this).1, (abs_lt.mp this).2]

private lemma hasDerivAt_arcsin_mul_sin {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (g : ℝ) :
    HasDerivAt (fun s => Real.arcsin (s * Real.sin g))
      (Real.sin g / Real.sqrt (1 - (x * Real.sin g) ^ 2)) x := by
  have habs := sin_mul_abs_lt_one hx0 hx1 g
  have hlin : HasDerivAt (fun s : ℝ => s * Real.sin g) (Real.sin g) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.sin g)
  have h := (Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp habs).1])
    (by linarith [(abs_lt.mp habs).2])).comp x hlin
  refine h.congr_deriv ?_; ring

private lemma deriv_arcsin_c_sin {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    HasDerivAt (fun t => Real.arcsin (c * Real.sin t))
      (c * Real.cos x / Real.sqrt (1 - (c * Real.sin x) ^ 2)) x := by
  have habs := sin_mul_abs_lt_one hc0 hc1 x
  have h := (Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp habs).1])
    (by linarith [(abs_lt.mp habs).2])).comp x ((Real.hasDerivAt_sin x).const_mul c)
  refine h.congr_deriv ?_; ring

/-- For fixed `g1 < g2` in `(-π/2, π/2)`, `c ↦ arcsin (c * sin g2) - arcsin (c * sin g1)`
is increasing on `(0, 1)`, so replacing `c ≤ c0` only increases the subtracted term. -/
theorem arcsin_sub_mono_c {c c0 g1 g2 : ℝ} (hc0 : 0 < c) (hcc : c ≤ c0) (hc01 : c0 < 1)
    (hg1 : -(Real.pi / 2) < g1) (hg2 : g2 < Real.pi / 2) (h12 : g1 < g2) :
    Real.arcsin (c * Real.sin g2) - Real.arcsin (c * Real.sin g1) ≤
      Real.arcsin (c0 * Real.sin g2) - Real.arcsin (c0 * Real.sin g1) := by
  let F : ℝ → ℝ := fun t => Real.arcsin (t * Real.sin g2) - Real.arcsin (t * Real.sin g1)
  have hderiv : ∀ t ∈ Set.Icc c c0,
      HasDerivAt F (Real.sin g2 / Real.sqrt (1 - (t * Real.sin g2) ^ 2) -
        Real.sin g1 / Real.sqrt (1 - (t * Real.sin g1) ^ 2)) t := fun t ht =>
    (hasDerivAt_arcsin_mul_sin (lt_of_lt_of_le hc0 ht.1) (lt_of_le_of_lt ht.2 hc01) g2).sub
      (hasDerivAt_arcsin_mul_sin (lt_of_lt_of_le hc0 ht.1) (lt_of_le_of_lt ht.2 hc01) g1)
  have hmono : MonotoneOn F (Set.Icc c c0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c c0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc c c0 := interior_subset ht
    rw [(hderiv t ht').deriv]
    have ht0 : 0 < t := lt_of_lt_of_le hc0 ht'.1
    have ht1 : t < 1 := lt_of_le_of_lt ht'.2 hc01
    have hs12 : Real.sin g1 < Real.sin g2 :=
      Real.strictMonoOn_sin ⟨hg1.le, (lt_trans h12 hg2).le⟩ ⟨(lt_trans hg1 h12).le, hg2.le⟩ h12
    have hD1 := one_sub_c_sin_sq_pos ht0 ht1 g1
    have hD2 := one_sub_c_sin_sq_pos ht0 ht1 g2
    have hS1 : 0 < Real.sqrt (1 - (t * Real.sin g1) ^ 2) := Real.sqrt_pos.mpr hD1
    have hS2 : 0 < Real.sqrt (1 - (t * Real.sin g2) ^ 2) := Real.sqrt_pos.mpr hD2
    rw [sub_nonneg, div_le_div_iff₀ hS1 hS2]
    by_cases hsign : Real.sin g1 ≤ 0 ∧ 0 ≤ Real.sin g2
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hsign.1 hS2.le) (mul_nonneg hsign.2 hS1.le)
    · have hsq_diff : (Real.sin g2 * Real.sqrt (1 - (t * Real.sin g1) ^ 2)) ^ 2 -
          (Real.sin g1 * Real.sqrt (1 - (t * Real.sin g2) ^ 2)) ^ 2 =
          (Real.sin g2 - Real.sin g1) * (Real.sin g2 + Real.sin g1) := by
        rw [mul_sqrt_sq _ _ hD1.le, mul_sqrt_sq _ _ hD2.le]; ring
      rcases lt_or_ge 0 (Real.sin g1) with h1p | h1np
      · have h2p : 0 < Real.sin g2 := lt_trans h1p hs12
        have h := sq_le_sq.mp (by nlinarith only [hsq_diff, hs12, h1p, h2p] :
          (Real.sin g1 * Real.sqrt (1 - (t * Real.sin g2) ^ 2)) ^ 2 ≤
            (Real.sin g2 * Real.sqrt (1 - (t * Real.sin g1) ^ 2)) ^ 2)
        rwa [abs_of_nonneg (mul_nonneg h1p.le hS2.le),
          abs_of_nonneg (mul_nonneg h2p.le hS1.le)] at h
      · have h2n : Real.sin g2 < 0 := by
          by_contra h2ge; push Not at h2ge; exact hsign ⟨h1np, h2ge⟩
        have h := sq_le_sq.mp (by nlinarith only [hsq_diff, hs12, h1np, h2n] :
          (Real.sin g2 * Real.sqrt (1 - (t * Real.sin g1) ^ 2)) ^ 2 ≤
            (Real.sin g1 * Real.sqrt (1 - (t * Real.sin g2) ^ 2)) ^ 2)
        rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h2n.le hS1.le),
          abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h1np hS2.le)] at h
        linarith
  exact hmono ⟨le_rfl, hcc⟩ ⟨hcc, le_rfl⟩ hcc

private lemma cos_div_sqrt_anti {c a b : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hca : 0 ≤ Real.cos a) (hcb : 0 ≤ Real.cos b) (hcos : Real.cos b ≤ Real.cos a) :
    c * Real.cos b / Real.sqrt (1 - (c * Real.sin b) ^ 2) ≤
      c * Real.cos a / Real.sqrt (1 - (c * Real.sin a) ^ 2) := by
  have hDa := one_sub_c_sin_sq_pos hc0 hc1 a
  have hDb := one_sub_c_sin_sq_pos hc0 hc1 b
  have hSa : 0 < Real.sqrt (1 - (c * Real.sin a) ^ 2) := Real.sqrt_pos.mpr hDa
  have hSb : 0 < Real.sqrt (1 - (c * Real.sin b) ^ 2) := Real.sqrt_pos.mpr hDb
  rw [div_le_div_iff₀ hSb hSa]
  have hsq : (c * Real.cos b * Real.sqrt (1 - (c * Real.sin a) ^ 2)) ^ 2 ≤
      (c * Real.cos a * Real.sqrt (1 - (c * Real.sin b) ^ 2)) ^ 2 := by
    rw [mul_sqrt_sq _ _ hDa.le, mul_sqrt_sq _ _ hDb.le]
    have hs1 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
    have hs2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
    have hid : (c * Real.cos a) ^ 2 * (1 - (c * Real.sin b) ^ 2) -
        (c * Real.cos b) ^ 2 * (1 - (c * Real.sin a) ^ 2) =
        c ^ 2 * (1 - c ^ 2) * (Real.cos a ^ 2 - Real.cos b ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hs1, hs2]; ring
    linarith only [hid, mul_nonneg (mul_nonneg (sq_nonneg c) (by nlinarith only [hc0, hc1] : 0 ≤ 1 -
      c ^ 2))
      (by nlinarith only [hca, hcb, hcos] : 0 ≤ Real.cos a ^ 2 - Real.cos b ^ 2)]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h

/-- Symmetrization: for fixed `β ∈ (0, π)` and `g1, g2 ∈ (-π/2, π/2)` with `g2 - g1 = β`,
`arcsin (c * sin g2) - arcsin (c * sin g1) ≤ 2 * arcsin (c * sin (β / 2))`. -/
theorem arcsin_sub_le_symm {c g1 g2 : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hg1 : -(Real.pi / 2) < g1) (hg2 : g2 < Real.pi / 2) (h12 : g1 < g2) :
    Real.arcsin (c * Real.sin g2) - Real.arcsin (c * Real.sin g1) ≤
      2 * Real.arcsin (c * Real.sin ((g2 - g1) / 2)) := by
  set β := g2 - g1
  have hβ0 : 0 < β := sub_pos.mpr h12
  let H : ℝ → ℝ := fun t => Real.arcsin (c * Real.sin (t + β)) - Real.arcsin (c * Real.sin t)
  have hderiv : ∀ t : ℝ, HasDerivAt H
      (c * Real.cos (t + β) / Real.sqrt (1 - (c * Real.sin (t + β)) ^ 2) -
        c * Real.cos t / Real.sqrt (1 - (c * Real.sin t) ^ 2)) t := fun t => by
    have hadd : HasDerivAt (fun x : ℝ => x + β) 1 t := by
      simpa using (hasDerivAt_id t).add_const β
    have hcomp := (deriv_arcsin_c_sin hc0 hc1 (t + β)).comp t hadd
    have h1 : HasDerivAt (fun x : ℝ => Real.arcsin (c * Real.sin (x + β)))
        (c * Real.cos (t + β) / Real.sqrt (1 - (c * Real.sin (t + β)) ^ 2)) t := by
      simpa only [Function.comp_def, mul_one] using hcomp
    exact h1.sub (deriv_arcsin_c_sin hc0 hc1 t)
  have hcmp : ∀ a b : ℝ, -(Real.pi / 2) < a → a < Real.pi / 2 →
      -(Real.pi / 2) < b → b < Real.pi / 2 → |a| ≤ |b| →
      c * Real.cos b / Real.sqrt (1 - (c * Real.sin b) ^ 2) ≤
        c * Real.cos a / Real.sqrt (1 - (c * Real.sin a) ^ 2) := fun a b ha1 ha2 hb1 hb2 hab =>
    cos_div_sqrt_anti hc0 hc1
      (Real.cos_pos_of_mem_Ioo ⟨ha1, ha2⟩).le (Real.cos_pos_of_mem_Ioo ⟨hb1, hb2⟩).le (by
        rw [← Real.cos_abs b, ← Real.cos_abs a]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg a, by linarith [abs_lt.mpr ⟨ha1, ha2⟩]⟩
          ⟨abs_nonneg b, by linarith [abs_lt.mpr ⟨hb1, hb2⟩]⟩ hab)
  have hmid_val : H (-(β / 2)) = 2 * Real.arcsin (c * Real.sin (β / 2)) := by
    simp only [H, show -(β / 2) + β = β / 2 by ring, Real.sin_neg, mul_neg, Real.arcsin_neg]; ring
  rw [← hmid_val, show Real.arcsin (c * Real.sin g2) - Real.arcsin (c * Real.sin g1) = H g1 by
    simp only [H, β, add_sub_cancel]]
  rcases le_total g1 (-(β / 2)) with hle | hge
  · have hmono : MonotoneOn H (Set.Icc g1 (-(β / 2))) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc g1 (-(β / 2)) := interior_subset ht
      rw [(hderiv t).deriv, sub_nonneg]
      refine hcmp (t + β) t (by linarith [ht'.1]) (by linarith [ht'.2])
        (by linarith [ht'.1]) (by linarith [ht'.2]) ?_
      rw [abs_of_nonpos (show t ≤ 0 by linarith [ht'.2]), abs_le]
      exact ⟨by linarith [ht'.2], by linarith [ht'.2]⟩
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · have hanti : AntitoneOn H (Set.Icc (-(β / 2)) g1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc (-(β / 2)) g1 := interior_subset ht
      rw [(hderiv t).deriv, sub_nonpos]
      refine hcmp t (t + β) (by linarith [ht'.1]) (by linarith [ht'.2])
        (by linarith [ht'.1]) (by linarith [ht'.2]) ?_
      rw [abs_of_nonneg (show 0 ≤ t + β by linarith [ht'.1]), abs_le]
      exact ⟨by linarith [ht'.1], by linarith [ht'.1]⟩
    exact hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge

/-- Convexity of `f(β) = β - 2 * arcsin (c * sin (β / 2))` on `[0, π]` for `0 < c < 1`. -/
theorem convexOn_wedge_area {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ConvexOn ℝ (Set.Icc 0 Real.pi)
      (fun β => β - 2 * Real.arcsin (c * Real.sin (β / 2))) := by
  let f : ℝ → ℝ := fun β => β - 2 * Real.arcsin (c * Real.sin (β / 2))
  let f' : ℝ → ℝ := fun β => 1 - c * Real.cos (β / 2) / Real.sqrt (1 - (c * Real.sin (β / 2)) ^ 2)
  have hd1 : ∀ β : ℝ, HasDerivAt f (f' β) β := fun β => by
    have hcomp := (deriv_arcsin_c_sin hc0 hc1 (β / 2)).comp β (by simpa using (hasDerivAt_id
      β).div_const 2)
    exact ((hasDerivAt_id β).sub (hcomp.const_mul 2)).congr_deriv (by simp only [f']; ring)
  have hmono' : MonotoneOn (deriv f) (interior (Set.Icc 0 Real.pi)) := by
    intro a ha b hb hab
    have ha' : a ∈ Set.Icc 0 Real.pi := interior_subset ha
    have hb' : b ∈ Set.Icc 0 Real.pi := interior_subset hb
    rw [(hd1 a).deriv, (hd1 b).deriv]; simp only [f']
    have hpi : 0 < Real.pi := Real.pi_pos
    have hle := cos_div_sqrt_anti (a := a / 2) (b := b / 2) hc0 hc1
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha'.1, hpi], by linarith [ha'.2, hpi]⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb'.1, hpi], by linarith [hb'.2, hpi]⟩)
      (Real.strictAntiOn_cos.antitoneOn ⟨by linarith [ha'.1, hpi], by linarith [ha'.2, hpi]⟩
        ⟨by linarith [hb'.1, hpi], by linarith [hb'.2, hpi]⟩ (by linarith))
    linarith [hle]
  exact hmono'.convexOn_of_deriv (convex_Icc 0 Real.pi)
    (fun β _ => (hd1 β).continuousAt.continuousWithinAt)
    (fun β _ => (hd1 β).differentiableAt.differentiableWithinAt)

/-- Jensen lower bound: if `k ≥ 1` angles `β_i ∈ [0, π]` sum to `2π`, then
`∑ (β_i - 2 arcsin (c sin (β_i / 2))) ≥ regularSphericalPolygonAreaP22 c k`. -/
theorem jensen_rspa_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {k : ℕ} (hk : 1 ≤ k)
    (β : ℕ → ℝ) (hβ : ∀ i < k, β i ∈ Set.Icc 0 Real.pi)
    (hsum : ∑ i ∈ Finset.range k, β i = 2 * Real.pi) :
    regularSphericalPolygonAreaP22 c k ≤
      ∑ i ∈ Finset.range k, (β i - 2 * Real.arcsin (c * Real.sin (β i / 2))) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hconv := convexOn_wedge_area hc0 hc1
  have hw_nonneg : ∀ i ∈ Finset.range k, (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ Finset.range k, ((1 : ℝ) / (k : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hj := hconv.map_sum_le hw_nonneg hw_sum (fun i hi => hβ i (Finset.mem_range.mp hi))
  have havg : ∑ i ∈ Finset.range k, ((1 : ℝ) / (k : ℝ)) • β i = 2 * Real.pi / (k : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum]; ring
  rw [havg] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hk0.le
  have hR : (k : ℝ) * ∑ i ∈ Finset.range k, ((1 : ℝ) / (k : ℝ)) •
      (β i - 2 * Real.arcsin (c * Real.sin (β i / 2))) =
      ∑ i ∈ Finset.range k, (β i - 2 * Real.arcsin (c * Real.sin (β i / 2))) := by
    simp only [smul_eq_mul, ← Finset.mul_sum]; field_simp
  have hL : (k : ℝ) * (2 * Real.pi / (k : ℝ) -
      2 * Real.arcsin (c * Real.sin (2 * Real.pi / (k : ℝ) / 2))) =
      regularSphericalPolygonAreaP22 c k := by
    unfold regularSphericalPolygonAreaP22 asn
    rw [show 2 * Real.pi / (k : ℝ) / 2 = Real.pi / (k : ℝ) by ring]
    field_simp
  linarith

/-! ## Part 2: Exact single-triangle solid-angle evaluation & lower bound -/

/-- 3D Cramer identity: `(a × b · c) • w = (b × c · w) • a + (c × a · w) • b + (a × b · w) • c`. -/
theorem cramer_3d (a b c w : V3) :
    dotV (crossV a b) c • w =
      dotV (crossV b c) w • a + dotV (crossV c a) w • b + dotV (crossV a b) w • c := by
  ext i; fin_cases i <;>
    simp [crossV, dotV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma dihV_zero_unit {a b c : V3} (ha : dotV a a = 1) :
    dihV 0 a b c = Real.arccos
      (dotV (b - dotV b a • a) (c - dotV c a • a) /
        (‖b - dotV b a • a‖ * ‖c - dotV c a • a‖)) := by
  unfold dihV arcV
  simp only [sub_zero, WithLp.ofLp_zero, dotV_eq_dotProduct, ha, one_smul, dist_zero_right]

private lemma dihV_zero_smul_right {a b c : V3} {k1 k2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2)
    (ha : dotV a a = 1) :
    dihV 0 a (k1 • b) (k2 • c) = dihV 0 a b c := by
  rw [dihV_zero_unit ha, dihV_zero_unit ha]
  congr 1
  set ba := b - dotV b a • a
  set ca := c - dotV c a • a
  have hb : k1 • b - dotV (k1 • b) a • a = k1 • ba := by simp only [ba, dotV_smul_left, smul_sub,
    smul_smul]
  have hc : k2 • c - dotV (k2 • c) a • a = k2 • ca := by simp only [ca, dotV_smul_left, smul_sub,
    smul_smul]
  rw [hb, hc, dotV_smul_left, dotV_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk1, abs_of_pos hk2]
  by_cases h0 : ‖ba‖ * ‖ca‖ = 0
  · have h0' : k1 * ‖ba‖ * (k2 * ‖ca‖) = 0 := by
      rw [show k1 * ‖ba‖ * (k2 * ‖ca‖) = k1 * k2 * (‖ba‖ * ‖ca‖) by ring, h0, mul_zero]
    rw [h0, h0', div_zero, div_zero]
  · field_simp [hk1.ne', hk2.ne']

private lemma dihV_zero_smul_axis {a b c : V3} {k : ℝ} (hk : 0 < k) :
    dihV 0 (k • a) b c = dihV 0 a b c := by
  unfold dihV arcV
  simp only [sub_zero, WithLp.ofLp_zero, dotV_eq_dotProduct, dotV_smul_left, dotV_smul_right,
    smul_smul, dist_zero_right]
  have hk2 : 0 < k * k := mul_pos hk hk
  set va := dotV a a • b - dotV b a • a
  set vb := dotV a a • c - dotV c a • a
  have h1 : (k * (k * dotV a a)) • b - (k * dotV b a * k) • a = (k * k) • va := by
    simp only [va, smul_sub, smul_smul]; congr 1 <;> congr 1 <;> ring
  have h2 : (k * (k * dotV a a)) • c - (k * dotV c a * k) • a = (k * k) • vb := by
    simp only [vb, smul_sub, smul_smul]; congr 1 <;> congr 1 <;> ring
  rw [h1, h2, dotV_smul_left, dotV_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos
    hk2]
  congr 1
  by_cases h0 : ‖va‖ * ‖vb‖ = 0
  · have h0' : k * k * ‖va‖ * (k * k * ‖vb‖) = 0 := by
      rw [show k * k * ‖va‖ * (k * k * ‖vb‖) = (k * k) * (k * k) * (‖va‖ * ‖vb‖) by ring, h0,
        mul_zero]
    rw [h0, h0', div_zero, div_zero]
  · field_simp [hk2.ne']

private lemma spherical_angle_single {s c x y : ℝ} (hs0 : 0 < s) (hsc : c ^ 2 = 1 - s ^ 2)
    (hxy : x ^ 2 + y ^ 2 = 1) (hx : 0 < x) :
    let r := Real.sqrt ((s * x) ^ 2 + y ^ 2)
    let g := Real.arcsin (y / r)
    0 < r ∧ -(Real.pi / 2) < g ∧ g < Real.pi / 2 ∧
    Real.sin g = y / r ∧ Real.cos g = s * x / r ∧ r ^ 2 = 1 - (c * x) ^ 2 := by
  intro r g
  have hr_nn : 0 < (s * x) ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos hs0 hx))
    (sq_nonneg y)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_nn
  have hr2 : r ^ 2 = (s * x) ^ 2 + y ^ 2 := Real.sq_sqrt hr_nn.le
  have hy_lt : |y / r| < 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
    have : |y| ^ 2 < r ^ 2 := by rw [sq_abs, hr2]; linarith only [sq_pos_of_pos (mul_pos hs0 hx)]
    exact (sq_lt_sq₀ (abs_nonneg y) hr_pos.le).mp this
  obtain ⟨hy1, hy2⟩ := abs_lt.mp hy_lt
  refine ⟨hr_pos,
    by simpa [g, Real.arcsin_neg_one] using Real.arcsin_lt_arcsin (by norm_num) hy1 (by linarith
      only [hy2]),
    by simpa [g, Real.arcsin_one] using Real.arcsin_lt_arcsin (by linarith only [hy1]) hy2 (by
      norm_num),
    Real.sin_arcsin hy1.le hy2.le, ?_, by linear_combination hr2 + hxy + x ^ 2 * hsc⟩
  rw [Real.cos_arcsin, show 1 - (y / r) ^ 2 = (s * x / r) ^ 2 by
    rw [div_pow, div_pow, hr2]; field_simp [hr_nn.ne']; ring, Real.sqrt_sq (by positivity)]

/-- Pure scalar core of the spherical right-triangle angle identity: given `s, c > 0` with `s² + c²
= 1`
and two unit `(x_i, y_i)` with `x_i > 0` and `x1 * y2 - y1 * x2 > 0`, produces `g1 < g2 ∈ (-π/2,
π/2)`. -/
private lemma spherical_angles_core {s c x1 y1 x2 y2 : ℝ}
    (hs0 : 0 < s) (hsc : c ^ 2 = 1 - s ^ 2)
    (hxy1 : x1 ^ 2 + y1 ^ 2 = 1) (hxy2 : x2 ^ 2 + y2 ^ 2 = 1)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hdet : 0 < x1 * y2 - y1 * x2) :
    let r1 := Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)
    let r2 := Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)
    let g1 := Real.arcsin (y1 / r1)
    let g2 := Real.arcsin (y2 / r2)
    0 < r1 ∧ 0 < r2 ∧
    -(Real.pi / 2) < g1 ∧ g1 < g2 ∧ g2 < Real.pi / 2 ∧
    Real.sin g1 = y1 / r1 ∧ Real.sin g2 = y2 / r2 ∧
    Real.cos (g2 - g1) = (s ^ 2 * x1 * x2 + y1 * y2) / (r1 * r2) ∧
    r1 ^ 2 = 1 - (c * x1) ^ 2 ∧ r2 ^ 2 = 1 - (c * x2) ^ 2 := by
  intro r1 r2 g1 g2
  obtain ⟨hr1_pos, hg1_lo, _, hsing1, hcosg1, hr1_sq⟩ := spherical_angle_single hs0 hsc hxy1 hx1
  obtain ⟨hr2_pos, _, hg2_hi, hsing2, hcosg2, hr2_sq⟩ := spherical_angle_single hs0 hsc hxy2 hx2
  have hg12 : g1 < g2 := by
    have hsin_pos : 0 < Real.sin (g2 - g1) := by
      rw [Real.sin_sub, hsing2, hcosg1, hcosg2, hsing1,
        show y2 / r2 * (s * x1 / r1) - s * x2 / r2 * (y1 / r1) = s * (x1 * y2 - y1 * x2) / (r1 * r2)
          by ring]
      exact div_pos (mul_pos hs0 hdet) (mul_pos hr1_pos hr2_pos)
    by_contra hle; push Not at hle
    have h2 := Real.sin_nonneg_of_mem_Icc
      (show -(g2 - g1) ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    rw [Real.sin_neg] at h2; linarith
  exact ⟨hr1_pos, hr2_pos, hg1_lo, hg12, hg2_hi, hsing1, hsing2,
    by rw [Real.cos_sub, hcosg2, hcosg1, hsing2, hsing1]; ring, hr1_sq, hr2_sq⟩

private lemma proj_unit_norm_eq {a b : V3} {r : ℝ} (hr : 0 < r)
    (haa : dotV a a = 1) (hbb : dotV b b = 1) (hab : dotV a b = dotV b a)
    (hrq : r ^ 2 = 1 - (dotV a b) ^ 2) :
    ‖a - dotV a b • b‖ = r := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  rw [← dotV_self_eq_norm_sq, hrq]
  simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right, haa, hbb, hab]
  ring

private lemma proj_q12_norm_eq {q1 q2 : V3} {x1 y1 x2 y2 : ℝ}
    (h11 : dotV q1 q1 = 1) (h22 : dotV q2 q2 = 1) (h12 : dotV q1 q2 = x1 * x2 + y1 * y2)
    (hxy1 : x1 ^ 2 + y1 ^ 2 = 1) (hxy2 : x2 ^ 2 + y2 ^ 2 = 1) (hd : 0 < x1 * y2 - y1 * x2) :
    ‖q1 - dotV q1 q2 • q2‖ = x1 * y2 - y1 * x2 ∧
    ‖q2 - dotV q2 q1 • q1‖ = x1 * y2 - y1 * x2 := by
  have hsq : (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) - (x1 * x2 + y1 * y2) ^ 2 =
      (x1 * y2 - y1 * x2) ^ 2 := by ring
  rw [hxy1, hxy2] at hsq
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) hd.le).mp ?_, (sq_eq_sq₀ (norm_nonneg _) hd.le).mp ?_⟩ <;>
  · rw [← dotV_self_eq_norm_sq]
    simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right, h11, h22,
      dotV_comm q2 q1, h12]
    linarith

/-- Evaluate all 3 dihedral angles of a spherical triangle in an orthonormal frame without `let`
unfolding. -/
private lemma dih_eval_in_frame
    (u' q1' q2' : V3) (s' c' x1' y1' x2' y2' r1' r2' g1' g2' : ℝ)
    (hu1 : dotV u' u' = 1) (h11 : dotV q1' q1' = 1) (h22 : dotV q2' q2' = 1)
    (h1u : dotV q1' u' = c' * x1') (h2u : dotV q2' u' = c' * x2')
    (h12 : dotV q1' q2' = x1' * x2' + y1' * y2')
    (hsc' : c' ^ 2 = 1 - s' ^ 2) (hxy1' : x1' ^ 2 + y1' ^ 2 = 1) (hxy2' : x2' ^ 2 + y2' ^ 2 = 1)
    (hr1p : 0 < r1') (hr2p : 0 < r2') (hr1q : r1' ^ 2 = 1 - (c' * x1') ^ 2)
    (hr2q : r2' ^ 2 = 1 - (c' * x2') ^ 2) (hd' : 0 < x1' * y2' - y1' * x2')
    (hg1l : -(Real.pi / 2) < g1') (h12g : g1' < g2') (hg2h : g2' < Real.pi / 2)
    (hs1 : Real.sin g1' = y1' / r1') (hs2 : Real.sin g2' = y2' / r2')
    (hcd : Real.cos (g2' - g1') = (s' ^ 2 * x1' * x2' + y1' * y2') / (r1' * r2')) :
    dihV 0 u' q1' q2' = g2' - g1' ∧
    dihV 0 q1' q2' u' = Real.pi / 2 + Real.arcsin (c' * Real.sin g1') ∧
    dihV 0 q2' u' q1' = Real.pi / 2 - Real.arcsin (c' * Real.sin g2') := by
  have h21 : dotV q2' q1' = x1' * x2' + y1' * y2' := by rw [dotV_comm]; exact h12
  have hu1' : dotV u' q1' = c' * x1' := by rw [dotV_comm]; exact h1u
  have hu2' : dotV u' q2' = c' * x2' := by rw [dotV_comm]; exact h2u
  obtain ⟨hq12_n, hq21_n⟩ := proj_q12_norm_eq h11 h22 h12 hxy1' hxy2' hd'
  refine ⟨?_, ?_, ?_⟩
  · rw [dihV_zero_unit hu1]
    have hbn := proj_unit_norm_eq hr1p h11 hu1 (dotV_comm q1' u') (by rw [h1u]; exact hr1q)
    have hcn := proj_unit_norm_eq hr2p h22 hu1 (dotV_comm q2' u') (by rw [h2u]; exact hr2q)
    have hdot : dotV (q1' - dotV q1' u' • u') (q2' - dotV q2' u' • u') =
        s' ^ 2 * x1' * x2' + y1' * y2' := by
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        hu2', h1u, h2u, hu1, h12]
      calc x1' * x2' + y1' * y2' - c' * x1' * (c' * x2') - c' * x2' * (c' * x1' - c' * x1' * 1)
          = (1 - c' ^ 2) * x1' * x2' + y1' * y2' := by ring
        _ = s' ^ 2 * x1' * x2' + y1' * y2' := by rw [hsc']; ring
    rw [hdot, hbn, hcn, ← hcd, Real.arccos_cos (by linarith) (by linarith)]
  · rw [dihV_zero_unit h11]
    have hcn := proj_unit_norm_eq hr1p hu1 h11 (dotV_comm u' q1') (by rw [hu1']; exact hr1q)
    have hdot : dotV (q2' - dotV q2' q1' • q1') (u' - dotV u' q1' • q1') =
        -(c' * y1' * (x1' * y2' - y1' * x2')) := by
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        h21, hu1', h1u, h2u, h11]
      have : c' * x2' * (x1' ^ 2 + y1' ^ 2) - (x1' * x2' + y1' * y2') * (c' * x1') =
          -(c' * y1' * (x1' * y2' - y1' * x2')) := by ring
      rw [hxy1'] at this; linarith
    rw [hdot, hq21_n, hcn,
      show -(c' * y1' * (x1' * y2' - y1' * x2')) / ((x1' * y2' - y1' * x2') * r1') =
        -(c' * Real.sin g1') by rw [hs1]; field_simp [hd'.ne', hr1p.ne'],
      Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin]; ring
  · rw [dihV_zero_unit h22]
    have hbn := proj_unit_norm_eq hr2p hu1 h22 (dotV_comm u' q2') (by rw [hu2']; exact hr2q)
    have hdot : dotV (u' - dotV u' q2' • q2') (q1' - dotV q1' q2' • q2') =
        c' * y2' * (x1' * y2' - y1' * x2') := by
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        h21, h12, hu1', hu2', h22]
      have : c' * x1' * (x2' ^ 2 + y2' ^ 2) - (x1' * x2' + y1' * y2') * (c' * x2') =
          c' * y2' * (x1' * y2' - y1' * x2') := by ring
      rw [hxy2'] at this; linarith
    rw [hdot, hbn, hq12_n,
      show c' * y2' * (x1' * y2' - y1' * x2') / (r2' * (x1' * y2' - y1' * x2')) =
        c' * Real.sin g2' by rw [hs2, mul_div_mul_right _ _ hd'.ne']; ring,
      Real.arccos_eq_pi_div_two_sub_arcsin]

/-- Single spherical triangle lower bound: for unit `u`, unit normal `n` with `sin θ ≤ dotV n u < 1`
(where `θ ∈ (0, π/2)`), and `p1, p2` lying on `dotV n p = 0` with `dotV u p1 > 0`, `dotV u p2 > 0`,
and `0 < dotV (crossV u p1) p2`, the solid angle `sol 0 (affGt {0} {u, p1, p2})` is at least
`β - 2 * arcsin (cos θ * sin (β / 2))` where `β = dihV 0 u p1 p2 ∈ (0, π)`. -/
theorem sol_triangle_ge_symm {u n p1 p2 : V3} {θ : ℝ}
    (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hs_ge : Real.sin θ ≤ dotV n u) (hs_lt : dotV n u < 1)
    (hp1n : dotV n p1 = 0) (hp2n : dotV n p2 = 0)
    (hp1u : 0 < dotV u p1) (hp2u : 0 < dotV u p2)
    (hdet : 0 < dotV (crossV u p1) p2) :
    let β := dihV 0 u p1 p2
    0 < β ∧ β < Real.pi ∧
      β - 2 * Real.arcsin (Real.cos θ * Real.sin (β / 2)) ≤
        sol 0 (affGt ({0} : Set V3) {u, p1, p2}) := by
  set s := dotV n u
  have hsinθ0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hs0 : 0 < s := lt_of_lt_of_le hsinθ0 hs_ge
  set c := Real.sqrt (1 - s ^ 2)
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith only [hs0, hs_lt]
  have hc0 : 0 < c := Real.sqrt_pos.mpr h1s2
  have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s2.le
  have hcosθ0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ0, hθ1], hθ1⟩
  have hcosθ1 : Real.cos θ < 1 := by nlinarith only [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsinθ0,
    hcosθ0]
  have hcc0 : c ≤ Real.cos θ := by
    have h := sq_le_sq.mp (by nlinarith only [Real.sin_sq_add_cos_sq θ, hc_sq, hs_ge, hsinθ0] : c ^
      2 ≤ Real.cos θ ^ 2)
    rwa [abs_of_nonneg hc0.le, abs_of_nonneg hcosθ0.le] at h
  -- Orthonormal frame `(m, e, n)` with `u = c • m + s • n`.
  set m : V3 := c⁻¹ • (u - s • n)
  have hdu : dotV u u = 1 := by rw [dotV_self_eq_norm_sq, hu]; norm_num
  have hdn : dotV n n = 1 := by rw [dotV_self_eq_norm_sq, hn]; norm_num
  have hmn : dotV m n = 0 := by simp only [m, dotV_smul_left, dotV_sub_left, dotV_comm u n, hdn];
    ring
  have hmm : dotV m m = 1 := by
    simp only [m, dotV_smul_left, dotV_smul_right, dotV_sub_left, dotV_sub_right, hdu, hdn,
      dotV_comm u n]
    have hne : c ≠ 0 := hc0.ne'
    field_simp; linarith only [hc_sq]
  have hu_eq : u = c • m + s • n := by
    simp only [m, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]; abel
  set e : V3 := crossV n m
  have hen : dotV e n = 0 := crossV_dot_self_left n m
  have hem : dotV e m = 0 := crossV_dot_self_right n m
  have hee : dotV e e = 1 := by rw [crossV_dot_lagrange, hdn, hmm, dotV_comm n m, hmn]; norm_num
  have hcr_me : crossV m e = n := by
    have h1 : dotV (crossV m e - n) (crossV m e - n) = 0 := by
      simp only [dotV_sub_left, dotV_sub_right, crossV_dot_lagrange, hmm, hee, hdn,
        dotV_comm m e, hem, dotV_comm n (crossV m e)]
      rw [crossV_dot_cycle m e n, crossV_dot_cycle e n m, show crossV n m = e from rfl, hee]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ h1)))
  have hcr_en : crossV e n = m := by
    have h1 : dotV (crossV e n - m) (crossV e n - m) = 0 := by
      simp only [dotV_sub_left, dotV_sub_right, crossV_dot_lagrange, hee, hdn, hmm,
        hen, dotV_comm m (crossV e n)]
      rw [crossV_dot_cycle e n m, show crossV n m = e from rfl, hee]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ h1)))
  have hdecomp : ∀ p : V3, dotV n p = 0 → p = dotV p m • m + dotV p e • e := fun p hpn => by
    have hcram := cramer_3d m e n p
    rw [hcr_me, hcr_en, hdn, one_smul, show crossV n m = e from rfl, hpn, zero_smul, add_zero,
      dotV_comm m p, dotV_comm e p] at hcram
    exact hcram
  -- Normalize `p1, p2` to `q1, q2`.
  have hp1_ne : p1 ≠ 0 := fun h => by rw [h, dotV_zero_right] at hp1u; exact lt_irrefl 0 hp1u
  have hp2_ne : p2 ≠ 0 := fun h => by rw [h, dotV_zero_right] at hp2u; exact lt_irrefl 0 hp2u
  set q1 := ‖p1‖⁻¹ • p1
  set q2 := ‖p2‖⁻¹ • p2
  have hq1q1 : dotV q1 q1 = 1 := by rw [dotV_self_eq_norm_sq, unitize_norm hp1_ne]; norm_num
  have hq2q2 : dotV q2 q2 = 1 := by rw [dotV_self_eq_norm_sq, unitize_norm hp2_ne]; norm_num
  set x1 := dotV q1 m; set y1 := dotV q1 e
  set x2 := dotV q2 m; set y2 := dotV q2 e
  have hq1_eq : q1 = x1 • m + y1 • e := hdecomp q1 (by simp [q1, dotV_smul_right, hp1n])
  have hq2_eq : q2 = x2 • m + y2 • e := hdecomp q2 (by simp [q2, dotV_smul_right, hp2n])
  have hxy1 : x1 ^ 2 + y1 ^ 2 = 1 := by
    have h := hq1q1; rw [hq1_eq] at h
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hee, hem, dotV_comm m e] at h; linarith
  have hxy2 : x2 ^ 2 + y2 ^ 2 = 1 := by
    have h := hq2q2; rw [hq2_eq] at h
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hee, hem, dotV_comm m e] at h; linarith
  have hq1u : dotV q1 u = c * x1 := by
    rw [hq1_eq, hu_eq]; simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hmn, hem, hen]; ring
  have hq2u : dotV q2 u = c * x2 := by
    rw [hq2_eq, hu_eq]; simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hmn, hem, hen]; ring
  have hq1q2 : dotV q1 q2 = x1 * x2 + y1 * y2 := by
    rw [hq1_eq, hq2_eq]; simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hee, hem, dotV_comm m e]; ring
  have hx1_pos : 0 < x1 := by
    have h : 0 < dotV q1 u := by
      rw [dotV_comm]; simp only [q1, dotV_smul_right]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hp1_ne)) hp1u
    exact (mul_pos_iff_of_pos_left hc0).mp (hq1u ▸ h)
  have hx2_pos : 0 < x2 := by
    have h : 0 < dotV q2 u := by
      rw [dotV_comm]; simp only [q2, dotV_smul_right]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hp2_ne)) hp2u
    exact (mul_pos_iff_of_pos_left hc0).mp (hq2u ▸ h)
  have hdet_q : 0 < dotV (crossV u q1) q2 := by
    have hscale : dotV (crossV u q1) q2 = ‖p1‖⁻¹ * ‖p2‖⁻¹ * dotV (crossV u p1) p2 := by
      simp only [q1, q2, crossV, dotV, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hscale]
    exact mul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hp1_ne))
      (inv_pos.mpr (norm_pos_iff.mpr hp2_ne))) hdet
  have hcross_det : x1 * y2 - y1 * x2 > 0 := by
    have hval : dotV (crossV u q1) q2 = s * (x1 * y2 - y1 * x2) := by
      rw [crossV_dot_cycle u q1 q2, hq1_eq, hq2_eq, crossV_lin_comb, hcr_me, dotV_smul_left]; ring
    exact (mul_pos_iff_of_pos_left hs0).mp (hval ▸ hdet_q)
  set r1 := Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)
  set r2 := Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)
  set g1 := Real.arcsin (y1 / r1)
  set g2 := Real.arcsin (y2 / r2)
  obtain ⟨hr1_pos, hr2_pos, hg1_lo, hg12, hg2_hi, hsing1, hsing2, hcos_diff, hr1_sq, hr2_sq⟩ :=
    spherical_angles_core hs0 hc_sq hxy1 hxy2 hx1_pos hx2_pos hcross_det
  obtain ⟨hdih_uq, hdih_q1, hdih_q2⟩ := dih_eval_in_frame u q1 q2 s c x1 y1 x2 y2
    r1 r2 g1 g2 hdu hq1q1 hq2q2 hq1u hq2u hq1q2 hc_sq hxy1 hxy2 hr1_pos hr2_pos hr1_sq hr2_sq
    hcross_det hg1_lo hg12 hg2_hi hsing1 hsing2 hcos_diff
  have hp1_eq : p1 = ‖p1‖ • q1 := by
    simp only [q1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp1_ne), one_smul]
  have hp2_eq : p2 = ‖p2‖ • q2 := by
    simp only [q2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp2_ne), one_smul]
  have hdih_u : dihV 0 u p1 p2 = g2 - g1 := by
    conv_lhs => rw [hp1_eq, hp2_eq]
    rw [dihV_zero_smul_right (norm_pos_iff.mpr hp1_ne) (norm_pos_iff.mpr hp2_ne) hdu, hdih_uq]
  have hdih_p1 : dihV 0 p1 p2 u = Real.pi / 2 + Real.arcsin (c * Real.sin g1) := by
    conv_lhs => rw [hp1_eq, hp2_eq]
    rw [dihV_zero_smul_axis (norm_pos_iff.mpr hp1_ne), show u = (1 : ℝ) • u by simp,
      dihV_zero_smul_right (norm_pos_iff.mpr hp2_ne) zero_lt_one hq1q1, hdih_q1]
  have hdih_p2 : dihV 0 p2 u p1 = Real.pi / 2 - Real.arcsin (c * Real.sin g2) := by
    conv_lhs => rw [hp1_eq, hp2_eq]
    rw [dihV_zero_smul_axis (norm_pos_iff.mpr hp2_ne), show u = (1 : ℝ) • u by simp,
      dihV_zero_smul_right zero_lt_one (norm_pos_iff.mpr hp1_ne) hq2q2, hdih_q2]
  refine ⟨by rw [hdih_u]; linarith, by rw [hdih_u]; linarith, ?_⟩
  rw [sol_affGt_zero_triple hdet, hdih_u, hdih_p1, hdih_p2]
  have h1 := arcsin_sub_mono_c hc0 hcc0 hcosθ1 hg1_lo hg2_hi hg12
  have h2 := arcsin_sub_le_symm hcosθ0 hcosθ1 hg1_lo hg2_hi hg12
  linarith

end Kepler.Text.CountSpheres
end
