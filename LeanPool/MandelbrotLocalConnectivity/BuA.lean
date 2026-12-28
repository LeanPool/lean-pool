/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArmLoop
public import LeanPool.MandelbrotLocalConnectivity.WalshProof
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.Defs.Geometric

/-! # Pieces: statements of the packages B11, B12 of Part B

Statements (`Prop`s) of `notes-review/PartB-blueprint.md`, sections 6 and 9, and the proof that
`Pie` and the hypotheses of `PieceQc` can be satisfied.

* `Pie`, `Mp`, `PieceQc`: a region with parametrized collars; the maps between two of them; one
  constant for all;
* `Chart`, `Cts`, `PcEx`, `OutEx`: the pieces of the construction, "there is some map in the
  class", the outer region;
* `Cts.pie`: the pieces of the construction satisfy `Pie`; `exists_pair`: a round ring with an
  inner hole of any size satisfies all hypotheses of `PieceQc`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Cusp MLC.ArmLoop

noncomputable section
namespace MLC.PBw

/-- quasiconformal with some constant -/
def QcH (f : ℂ → ℂ) : Prop := ∃ K, NoWanderingDomains.IsQCGeometric f K

/-! ## 1. Pieces (B11) -/

/--
`k + 1` disjoint collars `φ i {1/r < |w| < r}`, `|w| < 1` on the side outside the piece; `O` = the
region between them, with the collars. `R` normalizes: `O` is not large, the curves are not small.
`ends`: for `|w| → 1/r` the collar leaves `O` (so no hole is filled in). -/
structure Pie {k : ℕ} (r R : ℝ) (O : Set ℂ) (φ : Fin (k + 1) → ℂ → ℂ) : Prop where
  opn : IsOpen O ∧ IsConnected O ∧ O ⊆ ball 0 R
  holo : ∀ i, DifferentiableOn ℂ (φ i) {w | 1 / r < ‖w‖ ∧ ‖w‖ < r}
  inj : ∀ i, InjOn (φ i) {w | 1 / r < ‖w‖ ∧ ‖w‖ < r}
  sub : ∀ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < r} ⊆ O
  disj :
    ∀ i j,
      i ≠ j →
        Disjoint (φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < r}) (φ j '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < r})
  big : ∀ i, 1 / R ≤ diam (φ i '' sphere 0 1)
  cpt : IsCompact (O \ ⋃ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1})
  ends : ∀ C ⊆ O, IsCompact C → ∃ s > 1 / r, ∀ i w, 1 / r < ‖w‖ → ‖w‖ < s → φ i w ∉ C

/-- the hypotheses of `PieceQc` on the two pieces, without the map -/
def Pair {k : ℕ} (r R C : ℝ) (O O' : Set ℂ) (φ φ' : Fin (k + 1) → ℂ → ℂ) (p p' : ℂ → ℂ)
    (u v : Fin (k + 1) → ℂ) : Prop :=
  Pie r R O φ ∧
    Pie r R O' φ' ∧
      Univ O p ∧
        Univ O' p' ∧
          p 0 = φ 0 1 ∧
            p' 0 = φ' 0 1 ∧
              ∀ i,
                p (u i) = φ i 1 ∧
                  p' (v i) = φ' i 1 ∧
                    ‖u i‖ < 1 ∧ ‖v i‖ < 1 ∧ dd 0 (u i) ≤ C ∧ dd 0 (v i) ≤ C

/-! ## 2. "There is some map in the class" (B12) -/

/--
**8.7**: the exterior coordinate of a hole, continued into the hole: affine near a chosen point `a`
-/
def Chart : Prop :=
  ∀ (φ : ℂ → ℂ) (a : ℂ) (ρ : ℝ),
    1 < ρ →
      DifferentiableOn ℂ φ (closedBall 0 1)ᶜ →
        InjOn φ (closedBall 0 1)ᶜ →
          Tendsto φ (cocompact ℂ) (cocompact ℂ) →
            a ∉ φ '' (closedBall 0 1)ᶜ →
              ∃ χ : ℂ ≃ₜ ℂ,
                QcH χ ∧
                  (∀ w, ρ ≤ ‖w‖ → χ (φ w) = w) ∧
                    ∃ ε > 0, ∃ l : ℂ, l ≠ 0 ∧ ∀ z ∈ ball a ε, χ z = l * (z - a)

/-- first `γ`, then `δ` -/
def cat (γ δ : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 / 2 then γ (2 * t) else δ (2 * t - 1)
/-- a path from `a` to `b` in `P` -/
def Pth (P : Set ℂ) (a b : ℂ) (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) P ∧ γ 0 = a ∧ γ 1 = b
/--
homotopic with fixed ends, in `P` for all times before the end (the end point need not be in `P`)
-/
def Lnd (P : Set ℂ) (γ γ' : ℝ → ℂ) : Prop :=
  ∃ h : ℝ × ℝ → ℂ,
    ContinuousOn h (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, h (0, t) = γ t ∧ h (1, t) = γ' t) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, h (s, 0) = γ 0 ∧ h (s, 1) = γ 1) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, h (s, t) ∈ P

/--
**The pieces of the construction.** `χ i` = `R_{Z_i} / (1 + 2s)`, continued into `Z_i`, `χ i (a i)
= 0`; `χ₀ = R_X / (1 + s)`, continued into `X`, large at `∞`. The outer collar is `w ↦ χ₀⁻¹(1/w)`.
-/
structure Cts {k : ℕ} (r : ℝ) (O : Set ℂ) (φ : Fin (k + 1) → ℂ → ℂ) (a : Fin k → ℂ)
    (χ₀ : ℂ ≃ₜ ℂ) (χ : Fin k → ℂ ≃ₜ ℂ) : Prop where
  qc₀ : QcH χ₀
  qc : ∀ i, QcH (χ i)
  zero : ∀ i, χ i (a i) = 0
  outer : ∀ w, 1 / r < ‖w‖ → ‖w‖ < r → φ 0 w = χ₀.symm (1 / w)
  inner : ∀ i w, 1 / r < ‖w‖ → ‖w‖ < r → φ (Fin.succ i) w = (χ i).symm w
  disj : ∀ i j, i ≠ j → ∀ z, ‖χ i z‖ < r → r ≤ ‖χ j z‖
  disj₀ : ∀ i z, ‖χ i z‖ < r → ‖χ₀ z‖ ≤ 1 / r
  region : O = {z | ‖χ₀ z‖ < r ∧ ∀ i, 1 / r < ‖χ i z‖}

/-- the radius from the curve `χ = 1` to the centre of the hole -/
def rad (χ : ℂ ≃ₜ ℂ) (t : ℝ) : ℂ := χ.symm ((1 - t : ℝ) : ℂ)

/-! ## 3. The pieces of the construction satisfy `Pie` -/

variable {k : ℕ} {r R : ℝ} {O : Set ℂ} {φ : Fin (k + 1) → ℂ → ℂ} {a : Fin k → ℂ}
  {χ₀ : ℂ ≃ₜ ℂ} {χ : Fin k → ℂ ≃ₜ ℂ}

namespace Cts
variable (h : Cts r O φ a χ₀ χ) (hr : 1 < r)
include h

lemma c0 {w : ℂ} (h1 : 1 / r < ‖w‖) (h2 : ‖w‖ < r) : ‖χ₀ (φ 0 w)‖ = 1 / ‖w‖ := by
  rw [h.outer w h1 h2, Homeomorph.apply_symm_apply, norm_div, norm_one]
lemma ci {i : Fin k} {w : ℂ} (h1 : 1 / r < ‖w‖) (h2 : ‖w‖ < r) : χ i (φ i.succ w) = w := by
  rw [h.inner i w h1 h2, Homeomorph.apply_symm_apply]

include hr
/-- the outer collar is outside the holes -/
lemma o1 (i : Fin k) {w : ℂ} (h1 : 1 / r < ‖w‖) (h2 : ‖w‖ < r) : r ≤ ‖χ i (φ 0 w)‖ := by
  have r0 : 0 < r := by linarith
  by_contra h3
  have := h.disj₀ i _ (not_le.1 h3)
  rw [h.c0 h1 h2] at this
  exact absurd (one_div_lt_one_div_of_lt ((one_div_pos.2 r0).trans h1) h2) (not_lt.2 this)

lemma sub' (i : Fin (k + 1)) : φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < r} ⊆ O := by
  have r0 : 0 < r := by linarith
  have i1 : 1 / r < 1 := by rw [div_lt_one r0]; exact hr
  rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
  rw [h.region]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine ⟨?_, fun j => (i1.trans hr).trans_le (h.o1 hr j h1 h2)⟩
    rw [h.c0 h1 h2]
    simpa using one_div_lt_one_div_of_lt (one_div_pos.2 r0) h1
  · have h3 : ‖χ i (φ i.succ w)‖ < r := by rw [h.ci h1 h2]; exact h2
    refine ⟨(h.disj₀ i _ h3).trans_lt (i1.trans hr), fun j => ?_⟩
    by_cases hij : i = j
    · subst hij; rw [h.ci h1 h2]; exact h1
    · exact (i1.trans hr).trans_le (h.disj i j hij _ h3)

omit hr in
lemma opn : IsOpen O :=
  by
  rw [h.region,
    show
      {z | ‖χ₀ z‖ < r ∧ ∀ i, 1 / r < ‖χ i z‖} =
        {z | ‖χ₀ z‖ < r} ∩ ⋂ i, {z | 1 / r < ‖χ i z‖}
      by ext; simp]
  exact
    (isOpen_lt χ₀.continuous.norm continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (χ i).continuous.norm)

lemma dj (i : Fin k) (j : Fin (k + 1)) (hij : i.succ ≠ j) :
    Disjoint (φ i.succ '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < r})
      (φ j '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < r}) :=
  by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩ ⟨w', ⟨h3, h4⟩, h5⟩
  revert hij h5
  refine Fin.cases (fun _ h5 => ?_) (fun j hij h5 => ?_) j
  · have := h.o1 hr i h3 h4
    rw [h5, h.ci h1 h2] at this
    exact absurd h2 (not_lt.2 this)
  · have h6 :=
      h.disj i j (fun e => hij (by rw [e])) (φ i.succ w) (by rw [h.ci h1 h2]; exact h2)
    rw [← h5, h.ci h3 h4] at h6
    exact absurd h4 (not_lt.2 h6)

/-- the piece without the inner halves of the collars -/
lemma core :
    O \ ⋃ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1} =
      {z | ‖χ₀ z‖ ≤ 1} ∩ ⋂ i, {z | 1 ≤ ‖χ i z‖} :=
  by
  have r0 : 0 < r := by linarith
  have ir : 0 < 1 / r := by positivity
  have i1 : 1 / r < 1 := by rw [div_lt_one r0]; exact hr
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    rw [h.region] at h1
    simp only [mem_iUnion, not_exists] at h2
    refine ⟨?_, mem_iInter.2 fun i => ?_⟩
    · by_contra h3
      have h3 : 1 < ‖χ₀ z‖ := not_le.1 h3
      have h4 : 1 / r < ‖1 / χ₀ z‖ ∧ ‖1 / χ₀ z‖ < 1 :=
        by
        rw [norm_div, norm_one]
        exact ⟨one_div_lt_one_div_of_lt (by linarith) h1.1, by
          rw [div_lt_one (by linarith)]
          exact h3⟩
      exact
        h2 0
          ⟨_, h4, by
            rw [h.outer _ h4.1 (h4.2.trans hr), one_div_one_div,
              Homeomorph.symm_apply_apply]⟩
    · by_contra h3
      have h4 : 1 / r < ‖χ i z‖ ∧ ‖χ i z‖ < 1 := ⟨h1.2 i, not_le.1 h3⟩
      exact
        h2 i.succ
          ⟨_, h4, by rw [h.inner i _ h4.1 (h4.2.trans hr), Homeomorph.symm_apply_apply]⟩
  · rintro ⟨h1, h2⟩
    have h1 : ‖χ₀ z‖ ≤ 1 := h1
    have h2 : ∀ i, 1 ≤ ‖χ i z‖ := fun i => mem_iInter.1 h2 i
    refine
      ⟨by rw [h.region]; exact ⟨h1.trans_lt hr, fun i => i1.trans_le (h2 i)⟩, fun h3 => ?_⟩
    obtain ⟨i, w, ⟨h4, h5⟩, rfl⟩ := mem_iUnion.1 h3
    revert h1 h2
    refine Fin.cases (fun h1 _ => ?_) (fun i _ h2 => ?_) i
    · rw [h.c0 h4 (h5.trans hr), div_le_one (ir.trans h4)] at h1
      linarith
    · have := h2 i
      rw [h.ci h4 (h5.trans hr)] at this
      linarith

/-- the collars leave every compact part -/
lemma ends {C : Set ℂ} (hC : C ⊆ O) (hCc : IsCompact C) :
    ∃ s > 1 / r, ∀ i w, 1 / r < ‖w‖ → ‖w‖ < s → φ i w ∉ C :=
  by
  have r0 : 0 < r := by linarith
  have ir : 0 < 1 / r := by positivity
  have i1 : 1 / r < 1 := by rw [div_lt_one r0]; exact hr
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, i1, fun _ _ _ _ => notMem_empty _⟩
  have hCO : ∀ z ∈ C, ‖χ₀ z‖ < r ∧ ∀ i, 1 / r < ‖χ i z‖ := fun z hz => by
    have := hC hz; rwa [h.region] at this
  obtain ⟨z₀, z1, z2⟩ := hCc.exists_isMaxOn hne χ₀.continuous.norm.continuousOn
  have e2 : ∀ i, ∃ s > 1 / r, ∀ z ∈ C, s ≤ ‖χ i z‖ := fun i =>
    by
    obtain ⟨z₁, y1, y2⟩ := hCc.exists_isMinOn hne (χ i).continuous.norm.continuousOn
    exact ⟨_, (hCO z₁ y1).2 i, fun z hz => y2 hz⟩
  choose s hs1 hs2 using e2
  have m1 : 0 < max ‖χ₀ z₀‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have m2 : max ‖χ₀ z₀‖ 1 < r := max_lt (hCO z₀ z1).1 hr
  have ev :
    ∀ i : Fin (k + 1), ∀ᶠ t in 𝓝[>] (1 / r), ∀ w, 1 / r < ‖w‖ → ‖w‖ < t → φ i w ∉ C :=
    fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · filter_upwards [Ioo_mem_nhdsGT (one_div_lt_one_div_of_lt m1 m2)] with t ht w h1
        h2 h3
      have h4 := h2.trans ht.2
      have h5 : ‖w‖ < r :=
        (h4.trans_le ((div_le_one m1).2 (le_max_right _ _))).trans hr
      have h6 : ‖χ₀ (φ 0 w)‖ ≤ max ‖χ₀ z₀‖ 1 :=
        (z2 h3 : _ ≤ _).trans (le_max_left _ _)
      rw [h.c0 h1 h5, div_le_iff₀ (ir.trans h1)] at h6
      rw [lt_div_iff₀ m1] at h4
      linarith
    · filter_upwards [Ioo_mem_nhdsGT (lt_min (hs1 i) i1)] with t ht w h1 h2 h3
      have h4 := h2.trans ht.2
      have h5 := hs2 i _ h3
      rw [h.ci h1 ((h4.trans_le (min_le_right _ _)).trans hr)] at h5
      exact absurd (h4.trans_le (min_le_left _ _)) (not_lt.2 h5)
  obtain ⟨t, h1, h2⟩ := ((eventually_all.2 ev).and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

/--
**`Cts` gives `Pie`**, once `O` is connected and normalized, and the collars are conformal
-/
theorem pie (hO : IsConnected O) (hR : O ⊆ ball 0 R)
    (hd : ∀ i, DifferentiableOn ℂ (φ i) {w | 1 / r < ‖w‖ ∧ ‖w‖ < r})
    (hb : ∀ i, 1 / R ≤ diam (φ i '' sphere 0 1)) : Pie r R O φ :=
  by
  refine
    ⟨⟨h.opn, hO, hR⟩, hd, fun i => ?_, h.sub' hr, fun i j hij => ?_, hb, ?_, fun C hC hCc =>
      h.ends hr hC hCc⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · intro w hw w' hw' e
      rw [h.outer w hw.1 hw.2, h.outer w' hw'.1 hw'.2] at e
      simpa using χ₀.symm.injective e
    · intro w hw w' hw' e
      rw [← h.ci hw.1 hw.2 (i := i), ← h.ci hw'.1 hw'.2 (i := i), e]
  · revert hij
    refine Fin.cases (fun hij => ?_) (fun i hij => h.dj hr i j hij) i
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Ne.symm hij)
    exact (h.dj hr j 0 (Fin.succ_ne_zero j)).symm
  · rw [h.core hr]
    refine
      IsCompact.inter_right ?_
        (isClosed_iInter fun i => isClosed_le continuous_const (χ i).continuous.norm)
    have : {z | ‖χ₀ z‖ ≤ 1} = χ₀ ⁻¹' closedBall 0 1 := by ext; simp
    rw [this, ← Homeomorph.image_symm]
    exact (isCompact_closedBall 0 1).image χ₀.symm.continuous

end Cts

/-! ## 4. An instance -/

lemma ring_connected {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsConnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
  by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e :
    {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} =
      (fun z : ℂ => a * z) '' (ball 0 (b / a) \ closedBall 0 1) :=
    by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨z / a, ?_, mul_div_cancel₀ _ ha'⟩
      have : ‖z / (a : ℂ)‖ = ‖z‖ / a := by
        rw [norm_div, norm_real, Real.norm_of_nonneg ha.le]
      simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, this, not_le]
      exact ⟨by gcongr, by rwa [lt_div_iff₀ ha, one_mul]⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      rw [mem_ball_zero_iff, lt_div_iff₀ ha] at h1
      rw [mem_closedBall_zero_iff, not_le] at h2
      simp only [mem_ofPred_eq, norm_mul, norm_real, Real.norm_of_nonneg ha.le]
      constructor <;> nlinarith
  refine ⟨⟨(((a + b) / 2 : ℝ) : ℂ), ?_⟩, ?_⟩
  · simp only [mem_ofPred_eq, norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ (a + b) / 2)]
    constructor <;> linarith
  · rw [e]
    exact HC.ring_conn.image _ (by fun_prop)

end MLC.PBw
