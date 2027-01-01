/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtU
public import LeanPool.MandelbrotLocalConnectivity.CtC
public import LeanPool.MandelbrotLocalConnectivity.CtG
public import LeanPool.MandelbrotLocalConnectivity.CsH
public import LeanPool.MandelbrotLocalConnectivity.CtT

/-!
# `Ct.Base` from the segments of the escaping lifts

After sections 17 to 21 of `MLC/SurfaceTrimG.lean`, `H`, `I`, for `EscData` in place of `SegData`:
the lifts are the curves `Γ.γ`, the map `g = F 0 ∘ ⋯ ∘ F (n-1)` is holomorphic on `V = g⁻¹(U)`
only, and the last segment of
every leaf escapes.
* `EscData.cls`: the oriented class of a segment; `sTgt_cls`, `src_ne`: its ends.
* `velS`, `EscData.lift_deriv`: the speed of a lift to an annular cover.
* `EscData.good_end`: a segment contains a piece that ends high and far from the ends of all arcs
  to which it does not project. For the last segment this follows from `esc_push`; the top height
  itself is not used.
* **`EscData.end_metric`** (Lemma 3.2), `EscData.test_len`, **`EscData.test_metric`**.
* **`EscData.base`**: the instance of `Ct.Base`, with `κ = 1`, `τ = T`, `d = 2 ^ T` for `n = T p`.
  The only hypotheses are the bounds for the widths. `EscData.base_Esc`: ALL its leaves escape.
* For a tower in the coordinates of the disk, **`Plane.baseData`**: all data for `EscData.base`
  exist; **`Plane.exists_base`**: the instance and its mass.
* **`countGoal_of`**: `CountGoal` follows from the existence of `Cover` for these instances
  (`CoverGoal`, a statement).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real
open scoped Finset

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)
open MLC.Surf.SegData (Pre vol_shift)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : FrameS F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce}
variable {φ : ℂ → ℂ} {V : Set ℂ} {Γ : Lifts D φ V (K n)}

/-- the velocity of `g ∘ γ` for the lift `γ` of the leaf `ℓ`, `g = F 0 ∘ ⋯ ∘ F (n-1)` -/
def velS (F : ℕ → ℂ → ℂ) (n : ℕ) (Γ : Lifts D φ V (K n)) (ℓ : Fin D.m × ℝ) (y : ℝ) : ℂ :=
  fderiv ℝ (ft F 0 n) (Γ.γ (ℓ, y)) (deriv (Γ.q ℓ.1) (ℓ.2 + y * I) * I)

omit [NeZero p] in
lemma StripsS.deriv_int (T : StripsS R U h P) (i : ZMod p) {z : ℂ} (hz : z ∈ S (h i))
    (m : ℤ) : deriv (P i) (z + m) = deriv (P i) z :=
  by
  rw [← deriv_comp_add_const]
  exact
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem ((isOpen_S _).mem_nhds hz) fun w hw => T.P_int i hw m)

namespace EscData
variable {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (Z : EscData R hn h P Γ t₀ η t)

/--
**The oriented class of the `i`-th segment**, as `Surf.SegData.cls`: its initial disk, and the
orbit of the component of the preimage of the thin disks in which the lift ends; `none` for the
last segment.
-/
def cls (ℓ : Fin D.m × ℝ) (i : ℕ) : R.Disk × Option (Set ℂ) :=
  (Z.src ℓ i,
    if i + 1 < Z.N ℓ then
      some (orb (Z.k (Z.src ℓ i)) (Cmp h (K 0) P t (Z.src ℓ i).val.1 (Z.lift ℓ i (Z.d ℓ i))))
    else none)

/-- the heights of the `i`-th segment -/
def piece (ℓ : Fin D.m × ℝ) (i : ℕ) : Set ℝ := if i < Z.N ℓ then Ioo (Z.c ℓ i) (Z.d ℓ i) else ∅

section Order
variable {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L)
include hℓ

lemma d_le_c' {i j : ℕ} (hij : i < j) (hj : j < Z.N ℓ) : Z.d ℓ i ≤ Z.c ℓ j := by
  induction j, hij using Nat.le_induction with
  | base => exact Z.d_le_c ℓ hℓ i hj
  | succ j hij ih => linarith [ih (by omega), Z.c_lt_d ℓ hℓ j (by omega), Z.d_le_c ℓ hℓ j hj]

lemma c_mem {i : ℕ} (hi : i < Z.N ℓ) : Z.c ℓ i ∈ Ioo 0 (Γ.s ℓ) :=
  (Z.J_sub ℓ hℓ i hi).2 ((Z.J_sub ℓ hℓ i hi).1 ⟨le_rfl, Z.c_lt_d ℓ hℓ i hi⟩)

lemma piece_sub' {i : ℕ} : Z.piece ℓ i ⊆ Ioo 0 (Γ.s ℓ) := by
  rw [piece]; split_ifs with hi
  · exact fun y hy => ⟨(Z.c_mem hℓ hi).1.trans hy.1, hy.2.trans_le (Z.d_le hℓ hi)⟩
  · exact empty_subset _

lemma piece_disj {i j : ℕ} (hi : i < Z.N ℓ) (hj : j < Z.N ℓ) (hij : i ≠ j) :
    Disjoint (Z.piece ℓ i) (Z.piece ℓ j) :=
  by
  simp only [piece, hi, hj, ite_true]
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact disjoint_left.2 fun y hy hy' => by linarith [Z.d_le_c' hℓ h1 hj, hy.2, hy'.1]
  · exact disjoint_left.2 fun y hy hy' => by linarith [Z.d_le_c' hℓ h1 hi, hy.1, hy'.2]

lemma src_ne {i : ℕ} (hi : i < Z.N ℓ) (h1 : 1 ≤ i) (j : ZMod p) : Z.src ℓ i ≠ R.prim hn j :=
  fun h2 => by
  have h3 := Z.src_mem ℓ hℓ i hi
  rw [h2] at h3
  refine Z.avoid ℓ hℓ _ ⟨?_, (Z.c_mem hℓ hi).2⟩ j h3
  rw [← Z.c_zero ℓ hℓ]
  exact (Z.c_lt_d ℓ hℓ 0 (Z.N_pos ℓ hℓ)).trans_le (Z.d_le_c' hℓ h1 hi)

end Order

lemma meas_piece (ℓ : Fin D.m × ℝ) (i : ℕ) : MeasurableSet (Z.piece ℓ i) := by
  rw [piece]; split_ifs
  · exact measurableSet_Ioo
  · exact .empty

variable (T : StripsS R U h P) (H : FineS R U h P t₀ η t)
include T H

/-! ## The ends of the classes -/

section Ends
variable {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ}
include hℓ

omit T in
lemma end_Pre (hi : i + 1 < Z.N ℓ) : Z.lift ℓ i (Z.d ℓ i) ∈ Pre h (K 0) P t (Z.src ℓ i).val.1 := by
  have h2 := Z.tgt_mem ℓ hℓ i hi
  have h3 := Z.lift_on ℓ hℓ i (by omega)
  have h4 := h3.mem _ (Z.J_end ℓ hℓ i hi)
  refine ⟨h4, (Z.src ℓ (i + 1)).val.1, ?_⟩
  rw [← Z.g_Q _ _ h4, h3.eq _ (Z.J_end ℓ hℓ i hi)]
  exact Strips.Vc_sub_Vt (by linarith [H.pos]) _ h2.2

lemma sTgt_cls : Z.sTgt t (Z.cls ℓ i) = if i + 1 < Z.N ℓ then some (Z.src ℓ (i + 1)) else none := by
  rw [cls]; split_ifs with hi
  · refine Z.sTgt_orb T H (Z.end_Pre H hℓ hi) ?_
    rw [(Z.lift_on ℓ hℓ i (by omega)).eq _ (Z.J_end ℓ hℓ i hi)]; exact (Z.tgt_mem ℓ hℓ i hi).1
  · rfl

omit T in
/-- the lift of a segment with projection `α` ends near the end of `α`, after a translation
-/
lemma lift_CC (E : D.Quads h P) {α : Fin D.m × Bool} {Y : R.Disk} {m : ℤ}
    (hcls : Z.cls ℓ i = (Y, some (orb (Z.k Y) ((fun z : ℂ => z + m) '' CC E t α)))) :
    Z.src ℓ i = Y ∧
      i + 1 < Z.N ℓ ∧ ∃ l : ℤ, Z.lift ℓ i (Z.d ℓ i) + Z.k Y * l - m ∈ CC E t α :=
  by
  have hY : Z.src ℓ i = Y := congrArg Prod.fst hcls
  subst hY
  have h4 := congrArg Prod.snd hcls
  simp only [cls] at h4
  split_ifs at h4 with h5
  have h7 :
    Z.lift ℓ i (Z.d ℓ i) ∈
      orb (Z.k (Z.src ℓ i)) (Cmp h (K 0) P t (Z.src ℓ i).val.1 (Z.lift ℓ i (Z.d ℓ i))) :=
    ⟨0, by simpa using mem_connectedComponentIn (Z.end_Pre H hℓ h5)⟩
  rw [Option.some.inj h4] at h7
  obtain ⟨l, u, hu, h8⟩ := h7
  refine ⟨rfl, h5, l, ?_⟩
  have : Z.lift ℓ i (Z.d ℓ i) + Z.k (Z.src ℓ i) * l - m = u := by simp only at h8; rw [← h8]; ring
  rw [this]; exact hu

/--
A segment contains a piece that ends high, and far from the ends of all arcs to which it does not
project.
-/
lemma good_end (E : D.Quads h P) (hV : V = ft F 0 n ⁻¹' U) (hi : i < Z.N ℓ) :
    ∃ d' ∈ Ioc (Z.c ℓ i) (Z.d ℓ i),
      Icc (Z.c ℓ i) d' ⊆ Z.J ℓ i ∧
        h (Z.src ℓ i).val.1 - η ≤ (Z.lift ℓ i d').im ∧
          ∀ α,
            D.src α = (Z.src ℓ i).val.1 →
              Z.proj E t (Z.cls ℓ i) ≠ some α →
                ∀ m : ℤ, t₀ ≤ (E.M' α (Z.lift ℓ i d' - m)).im :=
  by
  have hcd := Z.c_lt_d ℓ hℓ i hi
  have hJ := (Z.J_sub ℓ hℓ i hi).1
  have hlift := Z.lift_on ℓ hℓ i hi
  by_cases h1 : i + 1 < Z.N ℓ
  · have hdJ := Z.J_end ℓ hℓ i h1
    refine
      ⟨Z.d ℓ i, ⟨hcd, le_rfl⟩, fun s hs => ?_, (Z.lift_end ℓ hℓ i h1).le, fun α hα h3 m =>
        ?_⟩
    · rcases hs.2.lt_or_eq with h3 | h3
      · exact hJ ⟨hs.1, h3⟩
      · rw [h3]; exact hdJ
    · have h5 : Z.lift ℓ i (Z.d ℓ i) - m ∉ CC E t α := fun h6 =>
        h3 (by rw [cls, ite_eq_left h1]; exact Z.proj_eq T H hα h6)
      refine high_CC T H E ?_ h5
      rw [hα]; simpa [sub_eq_add_neg] using Pre_add T (Z.end_Pre H hℓ h1) (-m)
  · -- the last segment leaves every compact subset of `V`
    have h3 := Z.d_last ℓ hℓ i (by omega)
    have hη : 0 < η := by linarith [H.pos, H.le_η]
    obtain ⟨C, hC, hCU, hC1, hC2⟩ :=
      compact_part T H.thin (Z.src ℓ i).val.1 (r := h (Z.src ℓ i).val.1 - η) (by linarith)
    have h5 := esc_push R.dbl hV Γ (Z.L_sub hℓ) hCU hC
    rw [h3] at hcd hJ ⊢
    obtain ⟨y, h6, hy⟩ :=
      (h5.and
          (show ∀ᶠ y in 𝓝[<] (Γ.s ℓ), y ∈ Ioo (Z.c ℓ i) (Γ.s ℓ) from
            Ioo_mem_nhdsLT hcd)).exists
    have hyJ : y ∈ Z.J ℓ i := hJ ⟨hy.1.le, hy.2⟩
    have hφ := hlift.mem y hyJ
    have h7 : P (Z.src ℓ i).val.1 (Z.lift ℓ i y) = ft F 0 n (Γ.γ (ℓ, y)) := by
      rw [← Z.g_Q _ _ hφ, hlift.eq y hyJ]
    rw [← h7] at h6
    refine
      ⟨y, ⟨hy.1, hy.2.le⟩, fun s hs => hJ ⟨hs.1, hs.2.trans_lt hy.2⟩,
        le_of_not_gt fun h8 => h6 (hC1 _ hφ h8.le), fun α hα _ m =>
        le_of_not_gt fun h8 => h6 ?_⟩
    have hw : Z.lift ℓ i y - m ∈ S (h (D.src α)) :=
      by rw [hα]; simpa [sub_eq_add_neg] using add_S hφ (-m)
    have h9 : P (Z.src ℓ i).val.1 (Z.lift ℓ i y) = P (D.tgt α) (E.M' α (Z.lift ℓ i y - m)) :=
      by
      rw [E.P_M' α hw, hα]
      have h10 := T.P_int (Z.src ℓ i).val.1 hφ (-m)
      rw [Int.cast_neg, ← sub_eq_add_neg] at h10
      exact h10.symm
    rw [h9]
    exact hC2 (D.tgt α) (.inr ⟨_, ⟨(E.M'_mem α hw).1, h8⟩, rfl⟩)

end Ends

/-! ## The speed of the lifts, and the metrics -/

section Metric
variable (hV : V = ft F 0 n ⁻¹' U) (hF : DifferentiableOn ℂ (ft F 0 n) V)
include hV hF

omit [NeZero p] H hF in
lemma isOpen_V : IsOpen V := hV ▸ T.hU.preimage (ft_cont' R.dbl 0 n)

omit H in
/-- a metric on the strip, pushed to `V` by the annular cover -/
lemma push_Q (Y : R.Disk) {B : Set ℂ} (hB : MeasurableSet B) (hBS : B ⊆ S (h Y.val.1))
    {σ : ℂ → ℝ≥0∞} (hσ : Measurable σ) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ y, ρ y ^ 2 ∂(AN (ft F 0 n) V) ≤ ∫⁻ z in B, σ z ^ 2 ∧
          ∀ z ∈ B, σ z ≤ ρ (Z.Q Y z) * ENNReal.ofReal ‖deriv (P Y.val.1) z‖ :=
  by
  have hVo := isOpen_V T hV
  refine
    Surf.push (isOpen_S (h Y.val.1)) (T.cov Y.val.1).holo (fun z hz => T.P_deriv _ hz)
      (Z.cont Y) (Z.g_Q Y)
      (fun w hw => (hF.differentiableAt (hVo.mem_nhds hw)).restrictScalars ℝ)
      (fun w hw => by linarith [(fol_det hVo hF hw).1, sq_nonneg ‖fderiv ℝ (ft F 0 n) w‖])
      hB hBS hVo.measurableSet (fun z hz => ?_) hσ
  exact
    hV.symm.subset (by rw [mem_preimage, Z.g_Q Y z (hBS hz)]; exact (T.maps _ (hBS hz)).1)

variable {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ}
include hℓ

omit H in
lemma lift_deriv (hi : i < Z.N ℓ) :
    (∀ y ∈ Z.J ℓ i,
        HasDerivAt (Z.lift ℓ i) (velS F n Γ ℓ y / deriv (P (Z.src ℓ i).val.1) (Z.lift ℓ i y))
          y) ∧
      ContinuousOn (fun y => velS F n Γ ℓ y / deriv (P (Z.src ℓ i).val.1) (Z.lift ℓ i y))
          (Z.J ℓ i) ∧
        ∀ y ∈ Z.J ℓ i,
          ENNReal.ofReal ‖deriv (P (Z.src ℓ i).val.1) (Z.lift ℓ i y)‖ *
              ENNReal.ofReal ‖velS F n Γ ℓ y / deriv (P (Z.src ℓ i).val.1) (Z.lift ℓ i y)‖ =
            ENNReal.ofReal ‖velS F n Γ ℓ y‖ :=
  by
  have hJ := (Z.J_sub ℓ hℓ i hi).2
  have hlift := Z.lift_on ℓ hℓ i hi
  exact
    lift_derivO (isOpen_V T hV) hF (T.cov _).holo (fun z hz => T.P_deriv _ hz) (Z.g_Q _)
      (Z.J_open ℓ i) (fun y hy => Γ.leaf_deriv (Z.L_Lv hℓ) (hJ hy))
      ((Γ.leaf_deriv_cont (Z.L_Lv hℓ)).mono hJ) (fun y hy => Γ.mem ℓ (Z.L_Lv hℓ) y (hJ hy))
      hlift.cont hlift.mem hlift.eq

omit H in
/-- Comparison of the length of a segment with the length of its lift. -/
lemma len_le (hi : i < Z.N ℓ) {d' : ℝ} (hd : d' ∈ Ioc (Z.c ℓ i) (Z.d ℓ i))
    (hJ : Icc (Z.c ℓ i) d' ⊆ Z.J ℓ i) {ρ σ τ : ℂ → ℝ≥0∞} {A : Set ℂ}
    (hρ :
      ∀ z ∈ A, τ z ≤ ρ (Z.Q (Z.src ℓ i) z) * ENNReal.ofReal ‖deriv (P (Z.src ℓ i).val.1) z‖)
    (hσ :
      ∀ z ∈ S (h (Z.src ℓ i).val.1),
        ∃ m : ℤ, z + Z.k (Z.src ℓ i) * m ∈ A ∧ σ z = τ (z + Z.k (Z.src ℓ i) * m)) :
    ∫⁻ y in Ioc (Z.c ℓ i) d',
        σ (Z.lift ℓ i y) *
          ENNReal.ofReal ‖velS F n Γ ℓ y / deriv (P (Z.src ℓ i).val.1) (Z.lift ℓ i y)‖ ≤
      ∫⁻ y in Z.piece ℓ i, ρ (Γ.γ (ℓ, y)) * ENNReal.ofReal ‖velS F n Γ ℓ y‖ :=
  by
  have hlift := Z.lift_on ℓ hℓ i hi
  obtain ⟨-, -, h1⟩ := Z.lift_deriv T hV hF hℓ hi
  rw [piece, ite_eq_left hi, setLIntegral_congr Ioo_ae_eq_Ioc]
  refine
    le_trans (setLIntegral_mono' measurableSet_Ioc fun y hy => ?_)
      (lintegral_mono_set (Ioc_subset_Ioc_right hd.2))
  have hyJ := hJ ⟨hy.1.le, hy.2⟩
  have hφ := hlift.mem y hyJ
  obtain ⟨m, h2, h3⟩ := hσ _ hφ
  rw [← h1 y hyJ, ← mul_assoc, h3]
  refine mul_le_mul_left ((hρ _ h2).trans ?_) _
  have h4 := T.deriv_int (Z.src ℓ i).val.1 hφ (Z.k (Z.src ℓ i) * m)
  push_cast at h4
  rw [Z.period _ m _ hφ, hlift.eq y hyJ, h4]

/-- The length of a segment with projection `α`, for a test metric `σ` of `α`. -/
lemma test_len (E : D.Quads h P) (hi : i + 1 < Z.N ℓ) {α : Fin D.m × Bool} {σ ρ : ℂ → ℝ≥0∞}
    {m l : ℤ}
    (h1 :
      ∀ (c d : ℝ) (φ φ' : ℝ → ℂ),
        c ≤ d →
          (∀ y ∈ Icc c d, HasDerivAt φ (φ' y) y) →
            ContinuousOn φ' (Icc c d) →
              (∀ y ∈ Icc c d, φ y ∈ S (h (Z.src ℓ i).val.1)) →
                (φ c).im ≤ η →
                  (E.M' α (φ d)).im ≤ η →
                    1 ≤ ∫⁻ y in Ioc c d, σ (φ y) * ENNReal.ofReal ‖φ' y‖)
    (hl : Z.lift ℓ i (Z.d ℓ i) + Z.k (Z.src ℓ i) * l - m ∈ CC E t α)
    (h3 :
      ∀ z ∈ S (h (Z.src ℓ i).val.1),
        σ (z - m) ≤ ρ (Z.Q (Z.src ℓ i) z) * ENNReal.ofReal ‖deriv (P (Z.src ℓ i).val.1) z‖) :
    1 ≤ ∫⁻ y in Z.piece ℓ i, ρ (Γ.γ (ℓ, y)) * ENNReal.ofReal ‖velS F n Γ ℓ y‖ :=
  by
  have hi' : i < Z.N ℓ := by omega
  have hlift := Z.lift_on ℓ hℓ i hi'
  have hcd := Z.c_lt_d ℓ hℓ i hi'
  have hJ : Icc (Z.c ℓ i) (Z.d ℓ i) ⊆ Z.J ℓ i := fun s hs =>
    by
    rcases hs.2.lt_or_eq with h3 | h3
    · exact (Z.J_sub ℓ hℓ i hi').1 ⟨hs.1, h3⟩
    · rw [h3]; exact Z.J_end ℓ hℓ i hi
  obtain ⟨e1, e2, -⟩ := Z.lift_deriv T hV hF hℓ hi'
  obtain ⟨v, hv0⟩ : ∃ v : ℤ, v = Z.k (Z.src ℓ i) * l - m := ⟨_, rfl⟩
  have hv : ∀ z : ℂ, z + Z.k (Z.src ℓ i) * l - m = z + v := fun z => by
    rw [hv0]; push_cast
    ring
  rw [hv] at hl
  have h9 :=
    h1 (Z.c ℓ i) (Z.d ℓ i) (fun y => Z.lift ℓ i y + v) _ hcd.le
      (fun y hy => (e1 y (hJ hy)).add_const (v : ℂ)) (e2.mono hJ)
      (fun y hy => add_S (hlift.mem y (hJ hy)) _)
      (by have := Z.lift_start ℓ hℓ i hi'; simp only [add_im, intCast_im, add_zero,
          this]; linarith [H.pos, H.le_η])
      (((mem_CC H E (CC_sub_Pre H E hl).1).1 hl).le.trans H.le_η)
  refine
    h9.trans
      (Z.len_le T hV hF hℓ hi' ⟨hcd, le_rfl⟩ hJ (A := S (h (Z.src ℓ i).val.1)) (τ := fun z =>
        σ (z - m)) h3 (σ := fun z => σ (z + v)) fun z hz => ⟨l, ?_, by rw [hv]⟩)
  have := add_S hz (Z.k (Z.src ℓ i) * l); push_cast at this; exact this

omit hℓ

/-- **The metric at an end** ([Jas26a, Lemma 3.2 and its proof]). -/
theorem end_metric {E : D.Quads h P} (Tu : Tuned E t₀ η) (Y : R.Disk)
    (A : Finset (Fin D.m × Bool)) (hA : ∀ α ∈ A, D.src α = Y.val.1) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ y, ρ y ^ 2 ∂(AN (ft F 0 n) V) ≤
            ENNReal.ofReal (R.deg Y * (lw Y.val.1 - ∑ α ∈ A, D.XH α.1 + 2 * A.card + 2)) ∧
          ∀ ℓ ∈ Z.L,
            ∀ i < Z.N ℓ,
              Z.src ℓ i = Y →
                (∀ α ∈ A, Z.proj E t (Z.cls ℓ i) ≠ some α) →
                  1 ≤
                    ∫⁻ y in Z.piece ℓ i, ρ (Γ.γ (ℓ, y)) * ENNReal.ofReal ‖velS F n Γ ℓ y‖ :=
  by
  obtain ⟨σ, hσ, hσp, ⟨b, hb⟩, h1⟩ := Tu.ends Y.val.1 A hA
  have hk := Z.k_pos Y
  have hkR : (0 : ℝ) < Z.k Y := by exact_mod_cast hk
  set B : Set ℂ := Ico b (b + Z.k Y) ×ℂ Ioo 0 (h Y.val.1)
  have hBS : B ⊆ S (h Y.val.1) := fun z hz => hz.2
  obtain ⟨ρ, hρ, h2, h3⟩ :=
    Z.push_Q T hV hF Y (B := B)
      ((measurableSet_Ico.preimage measurable_re).inter
        (measurableSet_Ioo.preimage measurable_im))
      hBS hσ
  refine
    ⟨ρ, hρ,
      h2.trans
        ((hb (Z.k Y)).trans
          (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Z.k_le Y) ?_))),
      ?_⟩
  · have h7 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    linarith [Canon.Quads.sum_le_lw hA]
  rintro ℓ hℓ i hi rfl h4
  obtain ⟨d', hd, hJ, h5, h6⟩ := Z.good_end T H hℓ E hV hi
  have hlift := Z.lift_on ℓ hℓ i hi
  obtain ⟨e1, e2, -⟩ := Z.lift_deriv T hV hF hℓ hi
  refine
    (h1 (Z.c ℓ i) d' (Z.lift ℓ i) _ hd.1.le (fun y hy => e1 y (hJ hy)) (e2.mono hJ)
          (hlift.mem _ (hJ ⟨hd.1.le, le_rfl⟩))
          (by rw [Z.lift_start ℓ hℓ i hi]; linarith [H.pos, H.le_η]) h5 fun α hα m =>
          h6 α (hA α hα) (h4 α hα) m).trans
      ?_
  refine
    Z.len_le T hV hF hℓ hi hd hJ (A := B) h3 fun z hz =>
      ?_
        -- translation into the fundamental domain
  have h' : 0 < z.im ∧ z.im < h (Z.src ℓ i).val.1 := hz
  refine ⟨-⌊(z.re - b) / Z.k (Z.src ℓ i)⌋, ⟨⟨?_, ?_⟩, by simpa using h'⟩, ?_⟩
  · have := (le_div_iff₀ hkR).1 (Int.floor_le ((z.re - b) / Z.k (Z.src ℓ i)))
    simp; linarith
  · have := (div_lt_iff₀ hkR).1 (Int.lt_floor_add_one ((z.re - b) / Z.k (Z.src ℓ i)))
    simp; linarith
  · have := hσp (Z.k (Z.src ℓ i) * -⌊(z.re - b) / Z.k (Z.src ℓ i)⌋) z
    rw [← this]; push_cast; rfl

end Metric
end EscData

/-! ## The instance of `Base` -/

/-- **The arcs of the base**, as `Surf.Canon.arcs`; no lower bound for the widths is needed.
-/
def arcsS (D : Canon U (K 0) lw Ce) {κ w Wout : ℝ} (hκ : 1 ≤ κ) (hκ' : κ ≤ 1.05)
    (hw : 0 < w) (h1 : ∀ i, lw i ≤ κ * w) (hv : ∑ a, D.XV a ≤ Wout) : Arcs p κ w Wout Ce
    where
  Arc := Fin D.m × Bool
  rev α := (α.1, !α.2)
  asrc := D.src
  atgt := D.tgt
  X α := D.XH α.1
  V i := ∑ a with D.vs a = i, D.XV a
  lw := lw
  rev_rev α := by simp
  asrc_rev α := by rcases α with ⟨a, _ | _⟩ <;> simp [Canon.src, Canon.tgt]
  X_rev α := rfl
  X_nonneg α := D.rh.nonneg _
  V_nonneg i := Finset.sum_nonneg fun a _ => D.rv.nonneg a
  card_arc := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; have := D.card; omega
  w_pos := hw
  κ_ge := hκ
  κ_le := hκ'
  inc_le
    i := by
    have := D.inc i
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Canon.src, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rwa [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  lw_le := h1
  err := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) D.err
    congr 2
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Canon.src, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  vert := by rwa [Finset.sum_fiberwise]

namespace EscData
variable {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (Z : EscData R hn h P Γ t₀ η t)

/-- the points of the kept leaves below the heights where their lifts end -/
def Dm : Set ((Fin D.m × ℝ) × ℝ) := {z | z.1 ∈ Z.L ∧ z.2 ∈ Ioo 0 (Γ.s z.1)}

lemma meas_Dm : MeasurableSet Z.Dm := by
  have h1 : Z.Dm = {z | z.1 ∈ Lv D.XH ∧ z.2 ∈ Ioo 0 (Γ.s z.1)} ∩ Prod.fst ⁻¹' Z.L := by
    ext z; exact ⟨fun h => ⟨⟨Z.L_Lv h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [h1]; exact Γ.isOpen_Dom.measurableSet.inter (Z.meas_L.preimage measurable_fst)

/-- the flow along the lifts exists -/
lemma flow_ex (hVo : IsOpen V) (hF : DifferentiableOn ℂ (ft F 0 n) V) :
    ∃ Fl : Walks.Flow (lm D.XH) (AN (ft F 0 n) V) (ENNReal.ofReal 1),
      ∀ z ∈ Z.Dm, Fl.pos z = Γ.γ z ∧ Fl.speed z = ENNReal.ofReal ‖velS F n Γ z.1 z.2‖ :=
  by
  obtain ⟨Fl, h1, h2, -⟩ := Γ.exists_flow hVo hF Z.meas_Dm fun z hz => ⟨Z.L_Lv hz.1, hz.2⟩
  exact ⟨Fl, fun z hz => ⟨h1 z hz, h2 z hz⟩⟩

/-- the flow along the lifts of the leaves of `L` -/
def flow (hVo : IsOpen V) (hF : DifferentiableOn ℂ (ft F 0 n) V) :
    Walks.Flow ((lm D.XH).comap ((↑) : Z.L → Fin D.m × ℝ)) (AN (ft F 0 n) V)
      (ENNReal.ofReal 1) :=
  flowOn (Z.flow_ex hVo hF).choose Z.L Z.meas_L

lemma flow_spec (hVo : IsOpen V) (hF : DifferentiableOn ℂ (ft F 0 n) V) (ℓ : Z.L) {y : ℝ}
    (hy : y ∈ Ioo 0 (Γ.s ℓ)) :
    (Z.flow hVo hF).pos (ℓ, y) = Γ.γ (ℓ, y) ∧
      (Z.flow hVo hF).speed (ℓ, y) = ENNReal.ofReal ‖velS F n Γ ℓ y‖ :=
  (Z.flow_ex hVo hF).choose_spec (ℓ, y) ⟨ℓ.property, hy⟩

lemma flow_len (hVo : IsOpen V) (hF : DifferentiableOn ℂ (ft F 0 n) V) (ρ : ℂ → ℝ≥0∞)
    (ℓ : Z.L) (i : ℕ) :
    (Z.flow hVo hF).len ρ ℓ (Z.piece ℓ i) =
      ∫⁻ y in Z.piece ℓ i, ρ (Γ.γ (ℓ, y)) * ENNReal.ofReal ‖velS F n Γ ℓ y‖ :=
  by
  refine setLIntegral_congr_fun (Z.meas_piece ℓ i) fun y hy => ?_
  have h1 := Z.flow_spec hVo hF ℓ (Z.piece_sub' ℓ.property hy)
  simp only [h1.1, h1.2]

variable (T : StripsS R U h P) (H : FineS R U h P t₀ η t)

/--
**`Base` for the escaping lifts of a tower.** Every field is proved. `h1`, `hv` are bounds for the
local widths and for the width of the vertical arcs.
-/
def base {E : D.Quads h P} (Tu : Tuned E t₀ η) {N : ℕ} (hN : n = N * p)
    (hV : V = ft F 0 n ⁻¹' U) (hF : DifferentiableOn ℂ (ft F 0 n) V) {w Wout : ℝ}
    (hw : 0 < w) (h1 : ∀ i, lw i ≤ 1 * w) (hv : ∑ a, D.XV a ≤ Wout) :
    Base p N (2 ^ N) 1 w Wout Ce
    where
  toArcs := arcsS D le_rfl (by norm_num) hw h1 hv
  Sheet := R.Sheet
  nc := n
  idx k := (k : ZMod p) + 1
  card_idx i := by rw [hN, card_critical]
  loop := R.loop
  trans := R.trans
  Disk := R.Disk
  ov Y := Y.val.1
  dk := R.dk
  over_dk _ _ := rfl
  dk_surj := R.dk_surj
  dk_eq := R.dk_eq
  deg := R.deg
  deg_le Y := (R.diskGoal N hN Y).2
  comp_deg := R.orbit_deg
  prim := R.prim hn
  over_prim _ := rfl
  Seg := R.Disk × Option (Set ℂ)
  sSrc := Prod.fst
  sTgt := Z.sTgt t
  proj := Z.proj E t
  proj_src _ _ h2 := Z.proj_src h2
  proj_tgt _ _ h2 := Z.proj_tgt T H h2
  lift_card := Z.lift_card
  Leaf := Z.L
  μ := (lm D.XH).comap (↑)
  finμ := finite_comap Z.meas_L
  noatom
    ℓ := by
    rw [(MeasurableEmbedding.subtypeVal Z.meas_L).comap_apply]
    exact measure_mono_null (by simp) (lm_noatom (X := D.XH) (ℓ : Fin D.m × ℝ))
  start ℓ := Z.start ℓ
  slen ℓ := Z.N ℓ
  slen_pos ℓ := Z.N_pos ℓ ℓ.property
  seg ℓ i := Z.cls ℓ i
  seg_start ℓ := Z.src_zero ℓ ℓ.property
  chain ℓ i hi := by rw [Z.sTgt_cls T H ℓ.property, ite_eq_left hi]; rfl
  trim ℓ i h2 hi j := Z.src_ne ℓ.property hi h2 j
  piece ℓ i := Z.piece ℓ i
  piece_meas ℓ i := Z.meas_piece ℓ i
  piece_sub ℓ
    i := (Z.piece_sub' ℓ.property).trans (Ioo_subset_Ioo_right (Γ.s_mem ℓ (Z.L_Lv ℓ.property)).2)
  piece_disj ℓ i j hi hj hij := Z.piece_disj ℓ.property hi hj hij
  UN := ℂ
  AN := AN (ft F 0 n) V
  flow := Z.flow (isOpen_V T hV) hF
  end_metric Y A
    hA := by
    obtain ⟨ρ, r1, r2, r3⟩ := Z.end_metric T H hV hF Tu Y A hA
    refine ⟨ρ, r1, r2, fun ℓ i hi hY h4 => ?_⟩
    rw [Z.flow_len]
    exact r3 ℓ ℓ.property i hi hY h4

lemma base_Esc {E : D.Quads h P} (Tu : Tuned E t₀ η) {N : ℕ} (hN : n = N * p)
    (hV : V = ft F 0 n ⁻¹' U) (hF : DifferentiableOn ℂ (ft F 0 n) V) {w Wout : ℝ}
    (hw : 0 < w) (h1 : ∀ i, lw i ≤ 1 * w) (hv : ∑ a, D.XV a ≤ Wout) :
    (Z.base T H Tu hN hV hF hw h1 hv).Esc = univ :=
  eq_univ_of_forall fun (ℓ : Z.L) =>
    (Z.sTgt_cls T H ℓ.property).trans
      (ite_eq_right (by have := Z.N_pos ℓ ℓ.property; change ¬(Z.N ℓ - 1 + 1 < Z.N ℓ); omega))

/-- the mass of the leaves of `L` is the mass of all escaping leaves -/
lemma mass_L : ((lm D.XH).comap ((↑) : Z.L → Fin D.m × ℝ)) univ = lm D.XH Γ.Esc := by
  rw [(MeasurableEmbedding.subtypeVal Z.meas_L).comap_apply, image_univ, Subtype.range_coe]
  have h1 := measure_sdiff_add_inter (μ := lm D.XH) Γ.Esc Z.meas_L
  rwa [Z.null, zero_add, inter_eq_right.2 Z.L_sub] at h1

end EscData

/-! ## The case of a tower -/

section Tower
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  {F : ℕ → ℂ → ℂ} {x : ℕ → ℂ} {K : ℕ → ZMod p → Set ℂ} {r : ℕ → ℂ → ℂ}

/--
**`Base` for a tower**: all data that `EscData.base` needs, from the tower in the disk, its
diagram and quadrilaterals. The leaves of `Base` are the leaves whose lift is not complete, up to
a set of measure 0
(`EscData.mass_L`, `EscData.base_Esc`). `N` can be any multiple of `p`; the disks of the frame lie
in the unit disk.
-/
theorem Plane.baseData (H : Plane U C fs F x K r) (T : Tw.Tower p U C fs is)
    {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
    (hP : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) {Ce : ℝ}
    (D : Canon (U 0) (C 0) (fun i => 1 / h i) Ce) (E : D.Quads h P) (N : ℕ)
    (hN : (N : ZMod p) = 0) :
    ∃ (R : FrameS F x K N) (φ : ℂ → ℂ) (Γ :
      Lifts ((H.cnf T 0).canon (T.holes 0).sub (H.img 0) D) φ (ball 0 1) (K N)) (E' :
      ((H.cnf T 0).canon (T.holes 0).sub (H.img 0) D).Quads h (fun i z => r 0 (P i z))) (t₀
      η t : ℝ),
      (∀ i, R.W i ⊆ ball 0 1) ∧
        StripsS R (ball 0 1) h (fun i z => r 0 (P i z)) ∧
          FineS R (ball 0 1) h (fun i z => r 0 (P i z)) t₀ η t ∧
            Tuned E' t₀ η ∧
              Nonempty (EscData R hN h (fun i z => r 0 (P i z)) Γ t₀ η t) ∧
                Γ.Esc = {ℓ | ℓ ∈ Lv D.XH ∧ ¬Full is N D ℓ} :=
  by
  obtain ⟨R, φ, Γ, hR, hS, ⟨E'⟩, hE⟩ := H.data T hP D E N
  obtain ⟨t₀, H₀⟩ := hS.exists_thin
  obtain ⟨η₀, hη₀, hT⟩ := exists_tuned E' hS.pos (fun _ => rfl) H₀.pos
  have h0 := H₀.pos
  obtain ⟨t, ht⟩ :=
    hS.exists_fineS H₀ (η := min η₀ (t₀ / 4)) (by positivity)
      (by linarith [min_le_right η₀ (t₀ / 4)])
  exact
    ⟨R, φ, Γ, E', t₀, _, t, hR, hS, ht, hT _ (min_le_left _ _),
      exists_escData hS hN ht (H.pre_ft N).symm Γ, hE⟩

end Tower

/-! ## What is left for `CountGoal` -/

/-- the constant of a canonical diagram is not negative -/
lemma _root_.MLC.Surf.Canon.Ce_nonneg {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ}
    {lw : ZMod p → ℝ} {Ce : ℝ} (D : Canon U K lw Ce) : 0 ≤ Ce :=
  by
  have h1 := le_trans (Finset.sum_nonneg fun i _ => sub_nonneg.2 (D.inc i)) D.err
  exact nonneg_of_mul_nonneg_left h1 (by exact_mod_cast NeZero.pos p)

/--
A STATEMENT, not proved here: the Galois cover exists for the instances of `Base` that come from
towers at the level `n = N p`, with a bound `B` for the numbers of classes that depends on `N`
only.
-/
def CoverGoal (N : ℕ) (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : ℕ → ℂ → ℂ) (x : ℕ → ℂ) (p : ℕ) [NeZero p] (K : ℕ → ZMod p → Set ℂ) (n : ℕ)
    (R : FrameS F x K n) (h lw : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (Ce : ℝ)
    (D : Canon (ball 0 1) (K 0) lw Ce) (E : D.Quads h P) (φ : ℂ → ℂ)
    (Γ : Lifts D φ (ball 0 1) (K n)) (hn : (n : ZMod p) = 0) (t₀ η t : ℝ)
    (Z : EscData R hn h P Γ t₀ η t) (T : StripsS R (ball 0 1) h P)
    (H : FineS R (ball 0 1) h P t₀ η t) (Tu : Tuned E t₀ η) (hN : n = N * p)
    (hV : ball 0 1 = ft F 0 n ⁻¹' ball 0 1) (hF : DifferentiableOn ℂ (ft F 0 n) (ball 0 1))
    (w Wout : ℝ) (hw : 0 < w) (h1 : ∀ i, lw i ≤ 1 * w) (hv : ∑ a, D.XV a ≤ Wout),
    (∀ i, R.W i ⊆ ball 0 1) → Nonempty (Cover (Z.base T H Tu hN hV hF hw h1 hv) B)

/-- **`CountGoal` from the Galois covers.** So `EscData.base` is what the count needs. -/
theorem countGoal_of (hC : ∀ N, ∃ B, CoverGoal N B) (Ce : ℝ) : CountGoal Ce :=
  by
  intro N δ hδ
  rcases lt_or_ge Ce 0 with h0 | h0
  · exact ⟨1, one_pos, fun p _ U C fs is _ _ h P _ D => absurd D.Ce_nonneg (not_le.2 h0)⟩
  obtain ⟨B, hB⟩ := hC N
  obtain ⟨A₀, hA, h2⟩ := esc_small N (2 ^ N) B h0 hδ
  refine ⟨A₀, hA, fun p _ U C fs is T hc h P hPc D ⟨E⟩ k hp hk h1 hv => ?_⟩
  obtain ⟨F, x, K, r, H⟩ := planeGoal p U C fs is T hc
  obtain ⟨R, φ, Γ, E', t₀, η, t, hR, hS, ht, hT, ⟨Z⟩, hE⟩ :=
    H.baseData T hPc D E (N * p) (by simp)
  have hw : 0 < 2 * k := by linarith
  have h3 : ∀ i, 1 / h i ≤ 1 * (2 * k) := fun i => by rw [one_mul]; exact h1 i
  obtain ⟨Co⟩ :=
    hB F x p K _ R h _ _ Ce _ E' φ Γ _ t₀ η t Z hS ht hT rfl (H.pre_ft _).symm
      (H.hol_ft T _) _ k hw h3 hv hR
  have h4 := h2 p 1 k k _ Co hp hk le_rfl
  have h5 := Z.base_Esc hS ht hT rfl (H.pre_ft _).symm (H.hol_ft T _) hw h3 hv
  rw [h5] at h4
  rw [← hE]
  refine le_of_eq_of_le Z.mass_L.symm ?_
  have := finite_comap (μ := lm D.XH) Z.meas_L
  exact
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          (by
            have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; have : 0 < k := by linarith
            positivity)).2
      h4

end MLC.Ct
