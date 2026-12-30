/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulE
public import LeanPool.MandelbrotLocalConnectivity.CircleMap
public import LeanPool.MandelbrotLocalConnectivity.Pseudo
public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import LeanPool.MandelbrotLocalConnectivity.ArcOrder
public import LeanPool.MandelbrotLocalConnectivity.AreaMap

/-! # `Return`, `RayData` and `SmallJulia` for an actual renormalization [Jas26b, Section 3]

`MLC/AnnulA.lean` to `MLC/AnnulE.lean` construct the annular cover of `ℂ \ (K ∪ E)` as a strip and
prove `LoopBound` for the loop length `loopLen` of Definition 3.2 (`loopBound`). This file
continues them.
* `exists_circ`, `return_of_circ`: the circle map `A` of Section 3.3, by reflection, its lift `B`,
  and `Return`; `Circ.expands`: an iterate of `A` expands the circle.
* `dyn_of_quadLike`, `disjoint_crits`: Proposition 3.1(a), the restriction at the critical value
  `z₁ = c`, and `z₂, …, z_n ∉ K`.
* `RayFan`, `RayFan.raysCcw`, `fan_of_rays`: the rays that land at a repelling fixed point are in
  counterclockwise order around it in the order of their angles, and the return map rotates them.
* `rayData`, `smallJulia_of`: the hypotheses of Proposition 3.7, and `Bound.SmallJulia`.

ACCEPTED hypotheses: `FinOrb.CuspUniformization`, `Schoenflies`, `JordanIndex`, `ExtRiemann`; in
the statements `QuadLike` (Douady-Hubbard), `hmeet` [McM94, Theorem 7.3], `Boettcher`,
`VertexRays` [Mil00b]. -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real

namespace MLC.Annul
open MLC.Harnack

/-! ## 11. The exterior map near `K` -/

/-- the collar of `K` of width `η` in the exterior coordinate -/
def Wn (K : Set ℂ) (Θ : ℂ → ℂ) (η : ℝ) : Set ℂ := {u | u ∉ K → ‖Θ u‖ < Real.exp η}

variable {K : Set ℂ} {φ Θ : ℂ → ℂ}

lemma sub_Wn (η : ℝ) : K ⊆ Wn K Θ η := fun _ hu h => absurd hu h

lemma Wn_mono {η η' : ℝ} (h : η ≤ η') : Wn K Θ η ⊆ Wn K Θ η' := fun _ hu hK => (hu hK).trans_le
    (Real.exp_le_exp.2 h)

lemma Ext.isOpen_Wn (X : Ext K φ Θ) {η : ℝ} (hη : 0 < η) : IsOpen (Wn K Θ η) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  by_cases h : u ∈ K
  · have h1 : 0 < Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    filter_upwards [X.near h h1] with v hv hvK
    have := hv hvK; linarith
  · filter_upwards [(X.Θ_cont h).norm.eventually (gt_mem_nhds (hu h))] with v hv _ using hv

lemma Ext.mem_Wn (X : Ext K φ Θ) {η : ℝ} {ζ : ℂ} (h : 0 < ζ.re) : φ (exp ζ) ∈ Wn K Θ η ↔ ζ.re < η
    := by
  have h1 : 1 < ‖exp ζ‖ := by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 h
  constructor
  · intro h2
    have := h2 (X.φ_notMem _ h1)
    rwa [X.Θ_φ _ h1, Complex.norm_exp, Real.exp_lt_exp] at this
  · intro h2 _
    rwa [X.Θ_φ _ h1, Complex.norm_exp, Real.exp_lt_exp]

/-- a point off `K` in the logarithmic coordinate -/
lemma Ext.exists_log_coord (X : Ext K φ Θ) {u : ℂ} (hu : u ∉ K) : ∃ ζ : ℂ, 0 < ζ.re ∧ φ (exp ζ) =
    u ∧ exp ζ = Θ u := by
  have h1 := X.Θ_norm u hu
  have h0 : Θ u ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
  exact ⟨log (Θ u), by rw [log_re]; exact Real.log_pos h1, by rw [exp_log h0, X.φ_Θ u hu],
      exp_log h0⟩

lemma Ext.Wn_sub (X : Ext K φ Θ) {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) : ∃ η > 0,
    Wn K Θ η ⊆ O := by
  obtain ⟨η, h1, h2⟩ := X.far hO hKO
  refine ⟨η, h1, fun u hu => ?_⟩
  by_cases h : u ∈ K
  · exact hKO h
  · have := h2 (Θ u) (X.Θ_norm u h) (hu h)
    rwa [X.φ_Θ u h] at this

/-! ## 12. Maps of degree two near `K` -/

/-- `F : D' → D` is a proper map of degree two between open sets, `D' ⋐ D`, and `K` is the set of
the points that never leave `D'`; `K` is a full continuum. -/
structure Dyn (F : ℂ → ℂ) (K D D' : Set ℂ) : Prop where
  F_diff : Differentiable ℂ F
  D_open : IsOpen D
  D'_open : IsOpen D'
  cpt : IsCompact (closure D')
  sub : closure D' ⊆ D
  maps : ∀ z ∈ D', F z ∈ D
  proper : ∀ z ∈ closure D', F z ∈ D → z ∈ D'
  two : ∀ v ∈ D \ K, (D' ∩ F ⁻¹' {v}).ncard = 2
  filled : K = {z | ∀ n, F^[n] z ∈ D'}
  conn : IsConnected K
  full : IsPreconnected Kᶜ
  nontriv : K.Nontrivial

namespace Dyn
variable {F : ℂ → ℂ} {D D' : Set ℂ} (Y : Dyn F K D D')
include Y

lemma K_sub : K ⊆ D' := fun z hz => by rw [Y.filled] at hz; exact hz 0

lemma K_inv : ∀ z ∈ K, F z ∈ K := fun z hz => by rw [Y.filled] at hz ⊢; exact fun n => hz (n + 1)

lemma K_back : ∀ z ∈ D', F z ∈ K → z ∈ K := fun z hz h => by
  rw [Y.filled] at h ⊢
  rintro (_ | n)
  · exact hz
  · exact h n

/-- the points that stay in `D'` for `k` steps -/
def _root_.MLC.Annul.stay (F : ℂ → ℂ) (D' : Set ℂ) (k : ℕ) : Set ℂ := {z | ∀ i < k, F^[i] z ∈ D'}

lemma cont_iter (n : ℕ) : Continuous F^[n] := Y.F_diff.continuous.iterate n

lemma isOpen_stay (k : ℕ) : IsOpen (stay F D' k) := by
  have : stay F D' k = ⋂ i ∈ Finset.range k, F^[i] ⁻¹' D' := by ext z; simp [stay]
  rw [this]; exact isOpen_biInter_finset fun i _ => Y.D'_open.preimage (Y.cont_iter i)

lemma K_sub_stay (k : ℕ) : K ⊆ stay F D' k := fun z hz i _ => by rw [Y.filled] at hz; exact hz i

/-- the points that stay for a long time are close to `K` -/
lemma stay_sub {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) : ∃ k₀ ≥ 1, ∀ k ≥ k₀, stay F D' k ⊆ O := by
  set C : ℕ → Set ℂ := fun k => {z | ∀ i ≤ k, F^[i] z ∈ closure D'} \ O with hC
  have hcl : ∀ k, IsClosed (C k) := fun k => by
    have : C k = (⋂ i ∈ Finset.range (k + 1), F^[i] ⁻¹' closure D') \ O := by ext z; simp [hC]
    rw [this]; exact (isClosed_biInter fun i _ => isClosed_closure.preimage (Y.cont_iter i)).sdiff
        hO
  obtain ⟨k, hk⟩ : ∃ k, C k = ∅ := by
    by_contra! hne
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun i z hz => ⟨fun j hj => hz.1 j (hj.trans i.le_succ), hz.2⟩) hne
      (Y.cpt.of_isClosed_subset (hcl 0) fun z hz => hz.1 0 le_rfl) hcl
    rw [mem_iInter] at hz
    refine (hz 0).2 (hKO ?_)
    rw [Y.filled]
    intro n
    refine Y.proper _ ((hz n).1 n le_rfl) ?_
    rw [← Function.iterate_succ_apply' F]; exact Y.sub ((hz (n + 1)).1 _ le_rfl)
  refine ⟨k + 1, by omega, fun j hj z hz => ?_⟩
  by_contra h
  have : z ∈ C k := ⟨fun i hi => subset_closure (hz i (by omega)), h⟩
  rw [hk] at this; exact this

lemma isCompact_K : IsCompact K := by
  have h : K = ⋂ n : ℕ, F^[n] ⁻¹' closure D' := by
    ext z
    rw [mem_iInter]
    constructor
    · intro hz n; rw [Y.filled] at hz; exact subset_closure (hz n)
    · intro hz; rw [Y.filled]; intro n
      refine Y.proper _ (hz n) ?_
      rw [← Function.iterate_succ_apply' F]; exact Y.sub (hz (n + 1))
  have hcl : IsClosed K := by rw [h]; exact isClosed_iInter fun n =>
      isClosed_closure.preimage (Y.cont_iter n)
  exact Y.cpt.of_isClosed_subset hcl (Y.K_sub.trans subset_closure)

end Dyn

/-! ## 13. The lift `B` of the map in the exterior coordinate -/

/-- `B` is the map `F` in the coordinate `ζ`, `u = φ(e^ζ)`, on `0 < Re ζ < ρ`, extended by
reflection to `|Re ζ| < ρ`; `d` is its degree. `A` is the circle map: `A(e^ζ) = e^{B(ζ)}`. -/
structure Circ (F : ℂ → ℂ) (K : Set ℂ) (φ Θ A B : ℂ → ℂ) (ρ c : ℝ) (d : ℕ) : Prop where
  ρ_pos : 0 < ρ
  c_pos : 0 < c
  d_pos : 0 < d
  diff : ∀ s : ℂ, |s.re| < ρ → DifferentiableAt ℂ B s
  axis : ∀ s : ℂ, s.re = 0 → (B s).re = 0
  per : ∀ s : ℂ, |s.re| < ρ → B (s + 2 * π * I) = B s + d * (2 * π * I)
  exp_B : ∀ ζ ∈ vstrip ρ, exp (B ζ) = Θ (F (φ (exp ζ)))
  low : ∀ s : ℂ, 0 ≤ s.re → s.re < ρ → c * s.re ≤ (B s).re
  inj : InjOn B {s | |s.re| < ρ}
  A_exp : ∀ s : ℂ, |s.re| < ρ → A (exp s) = exp (B s)

lemma vstrip_abs {ρ : ℝ} {s : ℂ} (h : s ∈ vstrip ρ) : |s.re| < ρ := by rw [abs_of_pos h.1]; exact
    h.2

/-- positive real part of the derivative on a convex set -/
lemma re_lower {B : ℂ → ℂ} {ρ c : ℝ} (hd : ∀ s : ℂ, |s.re| < ρ → DifferentiableAt ℂ B s)
    (hc : ∀ s : ℂ, |s.re| < ρ → c ≤ (deriv B s).re)
    {a b : ℂ} (ha : |a.re| < ρ) (hb : |b.re| < ρ) (hab : a ≠ b) : c ≤ ((B b - B a)
        / (b - a)).re := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, |(a + t * (b - a)).re| < ρ := fun t ht => by
    have e : (a + t * (b - a)).re = (1 - t) * a.re + t * b.re := by simp; ring
    rw [e]
    have h1 := abs_lt.1 ha
    have h2 := abs_lt.1 hb
    rw [abs_lt]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; constructor <;> linarith
    · constructor <;> nlinarith [ht.2]
  set f : ℝ → ℝ := fun t => (B (a + t * (b - a)) / (b - a)).re with hf
  have hfd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (deriv B (a + t * (b - a))).re t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) t := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := ofRealCLM.hasDerivAt
      have := (h0.mul_const (b - a)).const_add a
      rwa [one_mul] at this
    have h2 := (HasDerivAt.comp t (hd _ (hm t ht)).hasDerivAt h1).div_const (b - a)
    rw [mul_div_cancel_right₀ _ hba] at h2
    exact reCLM.hasFDerivAt.comp_hasDerivAt t h2
  have h3 := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := f) (C := c)
    (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hfd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hfd t (interior_subset ht)).deriv]; exact hc _ (hm t (interior_subset ht)))
    0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hf, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, sub_zero, mul_one,
      add_sub_cancel] at h3
  rw [sub_div, sub_re]; exact h3

private lemma periodic_deriv_re_lower_bound {B : ℂ → ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hdc : ContinuousOn (deriv B) {s : ℂ | |s.re| < ρ₀ / 2})
    (hdax : ∀ y : ℝ, 0 < (deriv B (y * I)).re)
    (hdper : ∀ s : ℂ, |s.re| < ρ₀ / 2 → deriv B (s + 2 * π * I) = deriv B s) :
    ∃ c > 0, ∃ ρ₁ > 0, ρ₁ ≤ ρ₀ / 2 ∧ ∀ s : ℂ, |s.re| < ρ₁ → c ≤ (deriv B s).re := by
  have hSo : IsOpen {s : ℂ | |s.re| < ρ₀ / 2} := isOpen_lt (by fun_prop) continuous_const
  have hp := Real.two_pi_pos
  set S : Set ℂ := Icc 0 0 ×ℂ Icc 0 (2 * π) with hS
  have hSc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hSsub : S ⊆ {s : ℂ | |s.re| < ρ₀ / 2} := fun s hs => by
    have : s.re = 0 := le_antisymm hs.1.2 hs.1.1
    change |s.re| < ρ₀ / 2; rw [this, abs_zero]; exact half_pos hρ₀
  obtain ⟨z, hz, hmin⟩ := hSc.exists_isMinOn ⟨0, by simp [hS, mem_reProdIm, hp.le]⟩
    (continuous_re.comp_continuousOn (hdc.mono hSsub))
  have hz' : z = z.im * I := by
    have : z.re = 0 := le_antisymm hz.1.2 hz.1.1
    apply Complex.ext <;> simp [this]
  have hz0 : 0 < (deriv B z).re := by rw [hz']; exact hdax _
  set U : Set ℂ := {s : ℂ | |s.re| < ρ₀ / 2} ∩ (fun s => (deriv B s).re) ⁻¹' Ioi ((deriv B z).re /
    2) with hU
  have hUo : IsOpen U := (continuous_re.comp_continuousOn hdc).isOpen_inter_preimage hSo
    isOpen_Ioi
  have hSU : S ⊆ U := fun s hs => ⟨hSsub hs, by
    have : (deriv B z).re ≤ (deriv B s).re := hmin hs
    change (deriv B z).re / 2 < (deriv B s).re; linarith⟩
  obtain ⟨ε, hε, hthick⟩ := hSc.exists_thickening_subset_open hUo hSU
  refine ⟨_, half_pos hz0, min ε (ρ₀ / 2), lt_min hε (by positivity), min_le_right _ _,
    fun s hs => ?_⟩
  obtain ⟨n, hn⟩ := exists_shift s
  have hs1 : ∀ n : ℤ, (s + n * (2 * π * I)).re = s.re := fun n => by simp
  have hper' : ∀ n : ℤ, deriv B (s + n * (2 * π * I)) = deriv B s := fun n => by
    have hs2 : ∀ n : ℤ, |(s + n * (2 * π * I)).re| < ρ₀ / 2 :=
      fun n => by rw [hs1]; exact hs.trans_le (min_le_right _ _)
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← hdper _ (hs2 n)]; congr 1; push_cast; ring
    | pred n ih =>
      rw [← ih, ← hdper _ (hs2 _)]; congr 1; push_cast; ring
  have h1 : s + n * (2 * π * I) ∈ U := hthick (by
    rw [mem_thickening_iff]
    refine ⟨((s + n * (2 * π * I)).im : ℂ) * I, ⟨by simp, by simpa using hn⟩, ?_⟩
    have : s + n * (2 * π * I) - ((s + n * (2 * π * I)).im : ℂ) * I = (s.re : ℂ) := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, this, norm_real]; exact hs.trans_le (min_le_left _ _))
  have h2 : (deriv B z).re / 2 < (deriv B (s + n * (2 * π * I))).re := h1.2
  rw [hper'] at h2; exact h2.le

/-- **The circle map** [Jas26b, Section 3.3]: "By the reflection principle". -/
theorem exists_circ {F : ℂ → ℂ} {D D' : Set ℂ} (Y : Dyn F K D D') (X : Ext K φ Θ) :
    ∃ A B ρ c d, Circ F K φ Θ A B ρ c d ∧ Wn K Θ ρ ⊆ D' := by
  have hp := Real.two_pi_pos
  have hKc := Y.isCompact_K.isClosed
  obtain ⟨ρ₀, hρ₀, hsub₀⟩ := X.Wn_sub Y.D'_open Y.K_sub
  have hin : ∀ ζ ∈ vstrip ρ₀, φ (exp ζ) ∈ D' ∧ φ (exp ζ) ∉ K := fun ζ hζ =>
    ⟨hsub₀ ((X.mem_Wn hζ.1).2 hζ.2), X.φ_notMem _ (one_lt_exp_of hζ)⟩
  have hFK : ∀ ζ ∈ vstrip ρ₀, F (φ (exp ζ)) ∈ Kᶜ := fun ζ hζ h => (hin ζ hζ).2 (Y.K_back _ (hin ζ
    hζ).1 h)
  have hφe : DifferentiableOn ℂ (fun ζ => F (φ (exp ζ))) (vstrip ρ₀) :=
    Y.F_diff.comp_differentiableOn (X.φ_diff.comp differentiable_exp.differentiableOn fun ζ hζ =>
      one_lt_exp_of hζ)
  have hgd : DifferentiableOn ℂ (fun ζ => Θ (F (φ (exp ζ)))) (vstrip ρ₀) := (X.Θ_diff hKc).comp hφe
    hFK
  have hg1 : ∀ ζ ∈ vstrip ρ₀, 1 < ‖Θ (F (φ (exp ζ)))‖ := fun ζ hζ => X.Θ_norm _ (hFK ζ hζ)
  have hsc : IsSimplyConnected (vstrip ρ₀) := by
    have : ContractibleSpace (vstrip ρ₀) := (convex_vstrip (h := ρ₀)).contractibleSpace ⟨((ρ₀ / 2 :
      ℝ) : ℂ), by
      change (((ρ₀ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ₀
      rw [ofReal_re]; constructor <;> linarith⟩
    unfold IsSimplyConnected; infer_instance
  obtain ⟨B₀, hBc, hBe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_vstrip
    hgd.continuousOn (by
    rintro ⟨ζ, hζ, h⟩
    have := hg1 ζ hζ
    simp only at h; rw [h, norm_zero] at this; linarith)
  have hBe : ∀ ζ ∈ vstrip ρ₀, exp (B₀ ζ) = Θ (F (φ (exp ζ))) := fun ζ hζ => hBe hζ
  have hBd : DifferentiableOn ℂ B₀ (vstrip ρ₀) := differentiableOn_of_lift (p := exp)
    isOpen_vstrip hgd hBc hBe
    fun s _ => ⟨_, exp_ne_zero _, hasStrictDerivAt_exp _⟩
  have hBpos : ∀ ζ ∈ vstrip ρ₀, 0 < (B₀ ζ).re := fun ζ hζ => by
    rw [← Real.one_lt_exp_iff, re_of_exp (hBe ζ hζ)]; exact hg1 ζ hζ
  have hadd : ∀ ζ ∈ vstrip ρ₀, ζ + 2 * π * I ∈ vstrip ρ₀ := fun ζ hζ => by
    have := add_int_mem hζ 1; rwa [Int.cast_one, one_mul] at this
  have hexp1 : ∀ s : ℂ, exp (s + 2 * π * I) = exp s := fun s => by
    have := exp_add_int_I s 1; rwa [Int.cast_one, one_mul] at this
  -- `Re B₀ → 0`
  have hvan : ∀ η > 0, ∃ δ > 0, ∀ ζ ∈ vstrip ρ₀, ζ.re < δ → (B₀ ζ).re ≤ η := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := X.Wn_sub ((X.isOpen_Wn hη).preimage Y.F_diff.continuous) fun z hz => sub_Wn
      η (Y.K_inv z hz)
    refine ⟨δ, hδ, fun ζ hζ h1 => ?_⟩
    have h2 : F (φ (exp ζ)) ∈ Wn K Θ η := h ((X.mem_Wn hζ.1).2 h1)
    have h3 := h2 (hFK ζ hζ)
    rw [← hBe ζ hζ, Complex.norm_exp, Real.exp_lt_exp] at h3; exact h3.le
  -- the degree
  have hm : ((ρ₀ / 2 : ℝ) : ℂ) ∈ vstrip ρ₀ := by
    change (((ρ₀ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ₀
    rw [ofReal_re]; constructor <;> linarith
  have hE : ∀ ζ ∈ vstrip ρ₀, exp (B₀ (ζ + 2 * π * I) - B₀ ζ) = 1 := fun ζ hζ => by
    rw [exp_sub, hBe _ (hadd ζ hζ), hBe ζ hζ, hexp1, div_self]
    intro h; have := hg1 ζ hζ; rw [h, norm_zero] at this; linarith
  obtain ⟨d', hd'⟩ := Complex.exp_eq_one_iff.1 (hE _ hm)
  have hperZ : ∀ ζ ∈ vstrip ρ₀, B₀ (ζ + 2 * π * I) = B₀ ζ + d' * (2 * π * I) := fun ζ hζ => by
    have := const_of_exp_eq_one (f := fun ζ => B₀ (ζ + 2 * π * I) - B₀ ζ)
      convex_vstrip.isPreconnected
      ((hBc.comp (by fun_prop) hadd).sub hBc) hE hζ hm
    rw [hd'] at this; linear_combination this
  set M : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..2 * π, (B₀ (x + y * I)).re with hM
  have hline : ∀ x ∈ Ioo 0 ρ₀, ∀ y : ℝ, (x + y * I : ℂ) ∈ vstrip ρ₀ := fun x hx y => by
    change (x + y * I : ℂ).re ∈ Ioo 0 ρ₀
    simpa using hx
  have hlc : ∀ x ∈ Ioo 0 ρ₀, Continuous fun y : ℝ => (B₀ (x + y * I)).re := fun x hx =>
    continuous_re.comp (hBc.comp_continuous (by fun_prop) (hline x hx))
  have hMs : ∀ x ∈ Ioo 0 ρ₀, ∀ x' ∈ Ioo 0 ρ₀, M x - 2 * π * d' * x = M x' - 2 * π * d' * x' :=
    fun x hx x' hx' => by
    have h := mean_shift (J := Ioo 0 ρ₀) (g := fun s => B₀ s - (d' - 1) * s) ordConnected_Ioo
      (hBd.sub (by fun_prop)) (fun s hs => by
      simp only [hperZ s hs]; ring) hx hx'
    have e : ∀ x ∈ Ioo 0 ρ₀, ∫ y in (0 : ℝ)..2 * π, (B₀ (x + y * I) - (d' - 1) * (x + y * I)).re =
      M x - 2 * π * ((d' - 1) * x) := fun x hx => by
      have e1 : ∀ y : ℝ, (B₀ (x + y * I) - (d' - 1) * (x + y * I)).re = (B₀ (x + y * I)).re - (d' -
        1) * x := fun y => by
        rw [sub_re]; congr 1
        have : ((d' : ℂ) - 1) = ((d' - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, re_ofReal_mul]; simp
      simp only [e1]
      rw [intervalIntegral.integral_sub ((hlc x hx).intervalIntegrable _ _)
        intervalIntegrable_const]
      simp [hM]; ring
    rw [e x hx, e x' hx'] at h
    linarith
  have hMpos : ∀ x ∈ Ioo 0 ρ₀, 0 < M x := fun x hx =>
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hlc x hx).intervalIntegrable _ _)
      (fun y _ => hBpos _ (hline x hx y)) hp
  have hMsmall : ∀ η > 0, ∃ δ > 0, ∀ x ∈ Ioo 0 ρ₀, x < δ → M x ≤ 2 * π * η := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := hvan η hη
    refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
    have := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (μ := MeasureTheory.volume)
      hp.le ((hlc x hx).intervalIntegrable _ _)
      (intervalIntegrable_const (c := η)) fun y _ => h _ (hline x hx y) (by simpa using hxδ)
    simpa using this
  have hdpos : 0 < d' := by
    by_contra! hneg
    have hneg' : (d' : ℝ) ≤ 0 := by exact_mod_cast hneg
    have hx₀ : ρ₀ / 2 ∈ Ioo 0 ρ₀ := ⟨by positivity, by linarith⟩
    have h1 := hMpos _ hx₀
    obtain ⟨δ, hδ, h⟩ := hMsmall (M (ρ₀ / 2) / (4 * π)) (by positivity)
    set x := min δ (ρ₀ / 2) / 2 with hx
    have hm0 : 0 < min δ (ρ₀ / 2) := lt_min hδ (by positivity)
    have hx1 : x < δ := by have := min_le_left δ (ρ₀ / 2); linarith
    have hx2 : x < ρ₀ / 2 := by have := min_le_right δ (ρ₀ / 2); linarith
    have hx3 : x ∈ Ioo 0 ρ₀ := ⟨by positivity, by linarith⟩
    have h2 := h x hx3 hx1
    have h3 := hMs x hx3 _ hx₀
    have h4 : 2 * π * (M (ρ₀ / 2) / (4 * π)) = M (ρ₀ / 2) / 2 := by field_simp; ring
    have h5 : 2 * π * d' * (ρ₀ / 2) ≤ 2 * π * d' * x := by
      have : 2 * π * d' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hneg'
      exact mul_le_mul_of_nonpos_left hx2.le this
    linarith
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, d' = d := ⟨d'.toNat, (Int.toNat_of_nonneg hdpos.le).symm⟩
  have hd0 : 0 < d := by exact_mod_cast hdpos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hdiv : ∀ s, (B₀ s / d).re = (B₀ s).re / d := fun s => by
    rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, div_ofReal_re]
  -- reflection
  have hH : Half (fun s => B₀ s / d) (ρ₀ / 2) (2 * π) := by
    have e : 2 * (ρ₀ / 2) = ρ₀ := by ring
    refine ⟨by positivity, hp, ?_, fun s h0 h1 => ?_, fun η hη => ?_, fun s h0 h1 => ?_⟩
    · rw [e]; exact hBd.div_const _
    · rw [e] at h1; rw [hdiv]; exact div_pos (hBpos s ⟨h0, h1⟩) hdR
    · obtain ⟨δ, h1, h2⟩ := hvan (η * d) (by positivity)
      refine ⟨δ, h1, fun s h3 h4 h5 => ?_⟩
      rw [e] at h5; rw [hdiv, div_le_iff₀ hdR]; exact h2 s ⟨h3, h5⟩ h4
    · rw [e] at h1
      have := hperZ s ⟨h0, h1⟩
      push_cast at this ⊢
      rw [this]; field_simp
  obtain ⟨G, hG, hGe⟩ := hH.exists_lift
  set B : ℂ → ℂ := fun s => d * G s with hB
  have hBB : ∀ s : ℂ, 0 < s.re → B s = B₀ s := fun s hs => by simp only [hB, hGe s hs]; field_simp
  have hre : ∀ s, (B s).re = d * (G s).re := fun s => by
    simp only [hB]; rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, re_ofReal_mul]
  have hGd : ∀ s : ℂ, |s.re| < ρ₀ / 2 → DifferentiableAt ℂ G s := fun s hs => hG.diffAt (abs_lt.1
    hs).1 (by linarith [(abs_lt.1 hs).2])
  have hBdiff : ∀ s : ℂ, |s.re| < ρ₀ / 2 → DifferentiableAt ℂ B s := fun s hs => (hGd s
    hs).const_mul _
  have hBper : ∀ s : ℂ, |s.re| < ρ₀ / 2 → B (s + 2 * π * I) = B s + d * (2 * π * I) :=
    fun s hs => by
    have := hG.period s (abs_lt.1 hs).1 (by linarith [(abs_lt.1 hs).2])
    simp only [hB]
    rw [show s + 2 * π * I = s + (2 * π : ℝ) * I by push_cast; ring, this]; ring
  -- the derivative on the axis, and near it
  have hdax : ∀ y : ℝ, 0 < (deriv B (y * I)).re := fun y => by
    have h1 := (hG.deriv_bounds y).1
    have h2 : deriv B (y * I) = d * deriv G (y * I) := ((hG.diffAt_axis y).hasDerivAt.const_mul (d :
      ℂ)).deriv
    rw [h2, show (d : ℂ) = ((d : ℝ) : ℂ) by simp, re_ofReal_mul]
    exact mul_pos hdR (lt_of_lt_of_le (by positivity) h1)
  have hSo : IsOpen {s : ℂ | |s.re| < ρ₀ / 2} := isOpen_lt (by fun_prop) continuous_const
  have hdc : ContinuousOn (deriv B) {s : ℂ | |s.re| < ρ₀ / 2} :=
    ((show DifferentiableOn ℂ B {s : ℂ | |s.re| < ρ₀ / 2} from fun s hs => (hBdiff s
      hs).differentiableWithinAt).deriv hSo).continuousOn
  have hdper : ∀ s : ℂ, |s.re| < ρ₀ / 2 → deriv B (s + 2 * π * I) = deriv B s := fun s hs => by
    have h1 : (fun s => B (s + 2 * π * I)) =ᶠ[𝓝 s] fun s => B s + d * (2 * π * I) := by
      filter_upwards [hSo.mem_nhds hs] with z hz using hBper z hz
    rw [← deriv_comp_add_const, h1.deriv_eq, deriv_add_const]
  obtain ⟨c, hc0, ρ₁, hρ₁, hρ₁', hlow⟩ := periodic_deriv_re_lower_bound hρ₀ hdc hdax hdper
  have hsm : ∀ s : ℂ, |s.re| < ρ₁ → |s.re| < ρ₀ / 2 := fun s hs => hs.trans_le hρ₁'
  have hv : vstrip ρ₁ ⊆ vstrip ρ₀ := vstrip_mono (by linarith)
  have hax : ∀ s : ℂ, s.re = 0 → (B s).re = 0 := fun s hs => by rw [hre, hG.re_zero s hs, mul_zero]
  refine ⟨fun w => exp (B (log w)), B, ρ₁, c, d, ⟨hρ₁, hc0, hd0, fun s hs => hBdiff s (hsm s hs),
    hax, fun s hs => hBper s (hsm s hs), fun ζ hζ => ?_, fun s h0 h1 => ?_,
    fun a ha b hb hab => ?_, fun s hs => ?_⟩, (Wn_mono (by linarith)).trans hsub₀⟩
  · rw [hBB ζ hζ.1, hBe ζ (hv hζ)]
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, mul_zero, hax s h.symm]
    · have h2 := re_lower (fun s hs => hBdiff s (hsm s hs)) hlow (a := s.im * I) (b :=
      s) (by simpa using hρ₁) (by rwa [abs_of_pos h]) (fun h3 => by
        have := congrArg Complex.re h3; simp at this; linarith)
      have h3 : s - s.im * I = (s.re : ℂ) := by apply Complex.ext <;> simp
      rw [h3, div_ofReal_re, sub_re, hax (s.im * I) (by simp), sub_zero, le_div_iff₀ h] at h2
      exact h2
  · by_contra hne
    have h2 := re_lower (fun s hs => hBdiff s (hsm s hs)) hlow ha hb hne
    rw [hab, sub_self, zero_div, zero_re] at h2; linarith
  · -- the principal branch
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero s))
    have hpn : ∀ n : ℤ, B (s + n * (2 * π * I)) = B s + (d * n : ℤ) * (2 * π * I) := fun n => by
      have hs2 : ∀ n : ℤ, |(s + n * (2 * π * I)).re| < ρ₀ / 2 := fun n => by
        have : (s + n * (2 * π * I)).re = s.re := by simp
        rw [this]; exact hsm s hs
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have := hBper _ (hs2 n)
        rw [ih] at this
        push_cast at this ⊢
        rw [show s + (n + 1) * (2 * π * I) = s + n * (2 * π * I) + 2 * π * I by ring, this]; ring
      | pred n ih =>
        have := hBper _ (hs2 (-n - 1))
        push_cast at this ih ⊢
        rw [show s + (-n - 1) * (2 * π * I) + 2 * π * I = s + -n * (2 * π * I) by ring, ih] at this
        linear_combination -this
    rw [hn, hpn, exp_add_int_I]

end MLC.Annul

namespace MLC.Annul
open MLC.Harnack

variable {K D D' : Set ℂ} {F φ Θ A B : ℂ → ℂ} {ρ c : ℝ} {d : ℕ}

/-! ## 14. Preimages in the exterior coordinate -/

namespace Circ
variable (C : Circ F K φ Θ A B ρ c d)
include C

lemma diffOn : DifferentiableOn ℂ B (vstrip ρ) := fun s hs => (C.diff s (vstrip_abs
    hs)).differentiableWithinAt

lemma injOn : InjOn B (vstrip ρ) := C.inj.mono fun _ hs => vstrip_abs hs

lemma re_pos {s : ℂ} (hs : s ∈ vstrip ρ) : 0 < (B s).re := lt_of_lt_of_le (mul_pos C.c_pos hs.1)
    (C.low s hs.1.le hs.2)

lemma per_int {s : ℂ} (hs : |s.re| < ρ) (n : ℤ) : B (s + n * (2 * π * I)) = B s + (d * n : ℤ)
    * (2 * π * I) := by
  have hs2 : ∀ n : ℤ, |(s + n * (2 * π * I)).re| < ρ := fun n => by
    have : (s + n * (2 * π * I)).re = s.re := by simp
    rw [this]; exact hs
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := C.per _ (hs2 n)
    rw [ih] at this
    push_cast at this ⊢
    rw [show s + (n + 1) * (2 * π * I) = s + n * (2 * π * I) + 2 * π * I by ring, this]; ring
  | pred n ih =>
    have := C.per _ (hs2 (-n - 1))
    push_cast at this ih ⊢
    rw [show s + (-n - 1) * (2 * π * I) + 2 * π * I = s + -n * (2 * π * I) by ring, ih] at this
    linear_combination -this

/-- `F` in the coordinate `ζ` -/
lemma conj (X : Ext K φ Θ) (Y : Dyn F K D D') (hs : Wn K Θ ρ ⊆ D') {ζ : ℂ} (hζ : ζ ∈ vstrip ρ)
    : F (φ (exp ζ)) ∉ K ∧ F (φ (exp ζ)) = φ (exp (B ζ)) := by
  have h1 : F (φ (exp ζ)) ∉ K := fun h => X.φ_notMem _ (one_lt_exp_of hζ) (Y.K_back _ (hs
      ((X.mem_Wn hζ.1).2 hζ.2)) h)
  exact ⟨h1, by rw [C.exp_B ζ hζ, X.φ_Θ _ h1]⟩

/-- the image of a thin strip under `B` contains a thin strip -/
lemma cover (X : Ext K φ Θ) (Y : Dyn F K D D') (hs : Wn K Θ ρ ⊆ D') : ∃ m > 0, ∀ s ∈ vstrip m,
    ∃ ζ ∈ vstrip ρ, B ζ = s := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast C.d_pos
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast C.d_pos.ne'
  have hdiv : ∀ s, (B s / d).re = (B s).re / d := fun s => by rw [show (d : ℂ) = ((d : ℝ) : ℂ)
      by simp, div_ofReal_re]
  have H : Eqv (Ioi 0) ρ (fun s => B s / d) := by
    refine ⟨C.ρ_pos, isOpen_Ioi, ordConnected_Ioi, C.diffOn.continuousOn.div_const _,
        fun ζ hζ => ?_, fun ζ hζ N hN => ?_, fun ζ hζ => ?_⟩
    · rw [mem_Ioi, hdiv]; exact div_pos (C.re_pos hζ) hd0
    · have h1 := ((C.diffOn.div_const (d : ℂ)).analyticAt (isOpen_vstrip.mem_nhds
        hζ)).hasStrictDerivAt
      have h2 := MLC.Koebe.deriv_ne_zero_of_injOn isOpen_vstrip (C.diffOn.div_const (d : ℂ))
          (fun a ha b hb hab => C.injOn ha hb (by
        simp only at hab; field_simp at hab; exact hab)) hζ
      rw [← h1.map_nhds_eq h2]; exact image_mem_map hN
    · simp only [C.per ζ (vstrip_abs hζ)]; field_simp
  have hl : ToLeft (Ioi 0) ρ (fun s => B s / d) := fun x hx => by
    have hx : 0 < x := hx
    have hη : 0 < x * d := by positivity
    obtain ⟨δ, hδ, h⟩ := X.Wn_sub ((X.isOpen_Wn hη).preimage Y.F_diff.continuous)
        fun z hz => sub_Wn _ (Y.K_inv z hz)
    refine ⟨δ, hδ, fun ζ hζ h1 => ?_⟩
    have h2 : F (φ (exp ζ)) ∈ Wn K Θ (x * d) := h ((X.mem_Wn hζ.1).2 h1)
    rw [(C.conj X Y hs hζ).2, X.mem_Wn (C.re_pos hζ)] at h2
    rw [hdiv, div_lt_iff₀ hd0]; exact h2
  obtain ⟨x₁, hx₁, h⟩ := H.cover hl C.ρ_pos
  have hx₁ : 0 < x₁ := hx₁
  refine ⟨x₁ * d, by positivity, fun s hs => ?_⟩
  have hsd : (s / d).re = s.re / d := by rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, div_ofReal_re]
  obtain ⟨ζ, hζ, he⟩ := h (s / d) (by rw [hsd]; exact div_pos hs.1 hd0)
      (by rw [hsd, div_lt_iff₀ hd0]; exact hs.2)
  exact ⟨ζ, hζ, by field_simp at he; exact he⟩

end Circ

/-- preimages of points near `K` are near `K` -/
lemma Dyn.pre_sub (Y : Dyn F K D D') (X : Ext K φ Θ) {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O)
    : ∃ r > 0, ∀ z ∈ D', F z ∈ Wn K Θ r → z ∈ O := by
  have h1 : IsCompact (closure D' \ O) := Y.cpt.diff hO
  have h2 := h1.image Y.F_diff.continuous
  obtain ⟨r, hr, h⟩ := X.Wn_sub h2.isClosed.isOpen_compl fun z hz hh => by
    obtain ⟨y, hy, rfl⟩ := hh
    exact hy.2 (hKO (Y.K_back y (Y.proper y hy.1 (Y.sub (subset_closure (Y.K_sub hz)))) hz))
  refine ⟨r, hr, fun z hz hF => ?_⟩
  by_contra hzO
  exact h hF ⟨z, ⟨subset_closure hz, hzO⟩, rfl⟩

/-- **The degree is two.** -/
lemma Circ.two (C : Circ F K φ Θ A B ρ c d) (X : Ext K φ Θ) (Y : Dyn F K D D') (hs : Wn K Θ ρ ⊆
    D') : d = 2 := by
  obtain ⟨m, hm, hcov⟩ := C.cover X Y hs
  obtain ⟨r, hr, hpre⟩ := Y.pre_sub X (X.isOpen_Wn C.ρ_pos) (sub_Wn ρ)
  obtain ⟨r', hr', hD⟩ := X.Wn_sub Y.D_open (Y.K_sub.trans (subset_closure.trans Y.sub))
  set t := min m (min r r') / 2 with ht
  have hm0 : 0 < min m (min r r') := lt_min hm (lt_min hr hr')
  have ht0 : 0 < t := by positivity
  have ht1 : t < m := by have := min_le_left m (min r r'); linarith
  have ht2 : t < r := by have := (min_le_right m (min r r')).trans (min_le_left _ _); linarith
  have ht3 : t < r' := by have := (min_le_right m (min r r')).trans (min_le_right _ _); linarith
  have htn : 1 < ‖exp (t : ℂ)‖ := by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 (by simpa
      using ht0)
  have hvD : φ (exp (t : ℂ)) ∈ D \ K := ⟨hD ((X.mem_Wn (by simpa using ht0)).2 (by simpa using
      ht3)), X.φ_notMem _ htn⟩
  have hk : ∀ k : ℕ, ∃ ζ ∈ vstrip ρ, B ζ = t + k * (2 * π * I) := fun k => hcov _ (by
    change (t + k * (2 * π * I) : ℂ).re ∈ Ioo 0 m
    simpa using ⟨ht0, ht1⟩)
  choose ζ hζ hBζ using hk
  have hexpt : ∀ k : ℕ, exp (t + k * (2 * π * I)) = exp (t : ℂ) :=
      fun k => by simpa using exp_add_int_I (t : ℂ) k
  have hset : D' ∩ F ⁻¹' {φ (exp (t : ℂ))} = (fun k => φ (exp (ζ k))) '' (Finset.range d : Set ℕ)
      := by
    ext z; constructor
    · rintro ⟨hz, hFz⟩
      have hFz : F z = φ (exp (t : ℂ)) := hFz
      have hzK : z ∉ K := fun h => hvD.2 (hFz ▸ Y.K_inv z h)
      obtain ⟨ξ, h1, rfl, -⟩ := X.exists_log_coord hzK
      have hξ : ξ ∈ vstrip ρ := ⟨h1, (X.mem_Wn h1).1 (hpre _ hz
        (by rw [hFz]; exact (X.mem_Wn (by simpa using ht0)).2 (by simpa using ht2)))⟩
      have h2 : exp (B ξ) = exp (t : ℂ) := by rw [C.exp_B ξ hξ, hFz, X.Θ_φ _ htn]
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
      have hd0 : (0 : ℤ) < d := by exact_mod_cast C.d_pos
      refine ⟨(n % d).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos n hd0
        have := Int.emod_nonneg n hd0.ne'
        simp only [Finset.coe_range, mem_Iio]; omega
      · have h3 : ((n % d).toNat : ℤ) = n % d := Int.toNat_of_nonneg (Int.emod_nonneg n hd0.ne')
        have h4 : (((n % d).toNat : ℕ) : ℂ) = n - d * (n / d : ℤ) := by
          have h5 : ((n % d).toNat : ℤ) = n - d * (n / d) := by rw [h3, Int.emod_def]
          exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h5
        have h6 : ζ (n % d).toNat = ξ + (-(n / d) : ℤ) * (2 * π * I) := C.injOn (hζ _)
            (add_int_mem hξ _) (by
          rw [hBζ, C.per_int (vstrip_abs hξ), hn, h4]; push_cast; ring)
        simp only [h6, exp_add_int_I]
    · rintro ⟨k, -, rfl⟩
      refine ⟨hs ((X.mem_Wn (hζ k).1).2 (hζ k).2), ?_⟩
      change F (φ (exp (ζ k))) = _
      rw [(C.conj X Y hs (hζ k)).2, hBζ, hexpt]
  have h2 := Y.two _ hvD
  rw [hset, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range] at h2
  · exact h2
  · intro j hj k hk h
    simp only [Finset.coe_range, mem_Iio] at hj hk
    have h3 := X.inj (one_lt_exp_of (hζ j)) (one_lt_exp_of (hζ k)) h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
    have h4 := congrArg B hn
    rw [C.per_int (vstrip_abs (hζ k)), hBζ, hBζ] at h4
    have h5 : ((j : ℂ) - k - (d * n : ℤ)) * (2 * π * I) = 0 := by linear_combination h4
    have h6 := (mul_eq_zero.1 h5).resolve_right two_pi_I_ne_zero
    have h7 : (j : ℤ) - k = d * n := by exact_mod_cast sub_eq_zero.1 h6
    have h8 : n = 0 := by
      by_contra hn0
      have h9 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      have h10 : (d : ℤ) ≤ |(j : ℤ) - k| := by rw [h7, abs_mul, Nat.abs_cast]; nlinarith
      have h11 : |(j : ℤ) - k| < d := by rw [abs_lt]; constructor <;> omega
      omega
    rw [h8] at h7; omega

/-! ## 15. `Return` -/

/-- **`Return` for a renormalization.** -/
theorem return_of_circ {P : Polynomial ℂ} {E : Set ℂ} (Y : Dyn (fun z => P.eval z) K D D')
    (X : Ext K φ Θ) (C : Circ (fun z => P.eval z) K φ Θ A B ρ c d)
    (hs : Wn K Θ ρ ⊆ D') (hcrit : ∀ c, P.derivative.eval c = 0 → P.eval c ∈ K ∪ E) :
    ∃ V V', IsOpen V ∧ K ⊆ V ∧ Return P K E V V' Θ A B ρ := by
  have hd := C.two X Y hs
  obtain ⟨r, hr, hpre⟩ := Y.pre_sub X (X.isOpen_Wn C.ρ_pos) (sub_Wn ρ)
  obtain ⟨r', hr', hD⟩ := X.Wn_sub Y.D_open (Y.K_sub.trans (subset_closure.trans Y.sub))
  have hm0 : 0 < min r r' := lt_min hr hr'
  have hVo := X.isOpen_Wn hm0
  have hV1 : Wn K Θ (min r r') ⊆ Wn K Θ r := Wn_mono (min_le_left _ _)
  have hV2 : Wn K Θ (min r r') ⊆ D := (Wn_mono (min_le_right _ _)).trans hD
  refine ⟨_, D' ∩ (fun z => P.eval z) ⁻¹' Wn K Θ (min r r'), hVo, sub_Wn _, ?_⟩
  have hcoord : ∀ z ∈ (D' ∩ (fun z => P.eval z) ⁻¹' Wn K Θ (min r r')) \ K, ∃ ζ ∈ vstrip ρ,
      φ (exp ζ) = z ∧ exp ζ = Θ z := fun z hz => by
    obtain ⟨ζ, h1, h2, h3⟩ := X.exists_log_coord hz.2
    refine ⟨ζ, ⟨h1, ?_⟩, h2, h3⟩
    have := hpre z hz.1.1 (hV1 hz.1.2)
    rwa [← h2, X.mem_Wn h1] at this
  exact {
    K_closed := Y.isCompact_K.isClosed
    K_inv := Y.K_inv
    crit := hcrit
    V'_open := Y.D'_open.inter (hVo.preimage Y.F_diff.continuous)
    proper := fun z hz h => ⟨Y.proper z (closure_mono inter_subset_left hz) (hV2 h), h⟩
    surj := fun v hv => by
      have h1 := Y.two v ⟨hV2 hv.1, hv.2⟩
      obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (h1 ▸ two_ne_zero)
      have hz2 : P.eval z = v := hz.2
      exact ⟨z, ⟨hz.1, by rw [mem_preimage, hz2]; exact hv.1⟩, hz2⟩
    Θ_diff := X.Θ_diff Y.isCompact_K.isClosed
    Θ_norm := X.Θ_norm
    Θ_collar := fun z hz => by
      obtain ⟨ζ, h1, -, h3⟩ := hcoord z hz
      rw [← h3]; exact exp_lt_of h1
    conj := fun z hz _ => by
      obtain ⟨ζ, h1, h2, h3⟩ := hcoord z hz
      rw [← h3, C.A_exp ζ (vstrip_abs h1), C.exp_B ζ h1, h2]
    A_diff := fun w hw => by
      have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
      have h1 : |(log w).re| < ρ := by rw [log_re, hw, Real.log_one, abs_zero]; exact C.ρ_pos
      have h2 : DifferentiableAt ℂ (fun v => exp (B (log w + log (v / w)))) w := by
        have h3 : DifferentiableAt ℂ (fun v => log w + log (v / w)) w :=
          ((differentiableAt_id.div_const w).clog (by simp [hw0])).const_add _
        have h4 : DifferentiableAt ℂ B (log w + log (w / w)) :=
            by rw [div_self hw0, log_one, add_zero]; exact C.diff _ h1
        exact (h4.comp w h3).cexp
      refine h2.congr_of_eventuallyEq ?_
      have h5 : ContinuousAt (fun v => log w + log (v / w)) w :=
        continuousAt_const.add ((continuousAt_id.div_const w).clog (by simp [hw0]))
      have h6 : {s : ℂ | |s.re| < ρ} ∈ 𝓝 (log w + log (w / w)) := (isOpen_lt (by fun_prop)
          continuous_const).mem_nhds (by
        rw [mem_ofPred_eq, div_self hw0, log_one, add_zero]; exact h1)
      filter_upwards [h5.eventually h6, isOpen_ne.mem_nhds hw0] with v hv hv0
      have h7 : exp (log w + log (v / w)) = v := by rw [exp_add,
        exp_log hw0, exp_log (div_ne_zero hv0 hw0)]; field_simp
      rw [← C.A_exp _ hv, h7]
    B_cont := C.diffOn.continuousOn
    B_inj := C.injOn
    B_exp := fun ζ hζ => (C.A_exp ζ (vstrip_abs hζ)).symm
    B_period := fun ζ hζ => by
      have := C.per ζ (vstrip_abs hζ)
      rw [hd] at this
      push_cast at this ⊢
      rw [this]; ring
    B_proper := fun η hη => ⟨c * η, mul_pos C.c_pos hη, fun ζ hζ h => by
      have := (C.low ζ hζ.1.le hζ.2).trans h
      exact le_of_mul_le_mul_left this C.c_pos⟩ }

/-! ## 16. The circle map expands -/

namespace Circ
variable (C : Circ F K φ Θ A B ρ c d)
include C

lemma A_diffAt {w : ℂ} (hw : ‖w‖ = 1) : ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ A v := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
  set l : ℂ → ℂ := fun v => log w + log (v / w) with hl
  have h1 : |(log w).re| < ρ := by rw [log_re, hw, Real.log_one, abs_zero]; exact C.ρ_pos
  have hS : IsOpen {s : ℂ | |s.re| < ρ} := isOpen_lt (by fun_prop) continuous_const
  have h5 : ContinuousAt l w := continuousAt_const.add ((continuousAt_id.div_const w).clog (by
      simp [hw0]))
  have h6 : {s : ℂ | |s.re| < ρ} ∈ 𝓝 (l w) := hS.mem_nhds (by
    rw [hl]; simp only [mem_ofPred_eq]; rw [div_self hw0, log_one, add_zero]; exact h1)
  have h8 : ∀ᶠ v in 𝓝 w, v / w ∈ slitPlane := (continuousAt_id.div_const w).eventually
      (isOpen_slitPlane.mem_nhds (by simp [hw0]))
  have hev : ∀ᶠ v in 𝓝 w, |(l v).re| < ρ ∧ v ≠ 0 ∧ v / w ∈ slitPlane := (h5.eventually h6).and
      ((isOpen_ne.eventually_mem hw0).and h8)
  have hAe : ∀ᶠ v in 𝓝 w, A v = exp (B (l v)) := by
    filter_upwards [hev] with v hv
    have h7 : exp (l v) = v := by rw [hl]; simp only; rw [exp_add, exp_log hw0, exp_log
        (div_ne_zero hv.2.1 hw0)]; field_simp
    rw [← C.A_exp _ hv.1, h7]
  filter_upwards [hAe.eventually_nhds, hev] with v hv hv2
  have h3 : DifferentiableAt ℂ l v := ((differentiableAt_id.div_const w).clog hv2.2.2).const_add _
  exact ((C.diff _ hv2.1).comp v h3).cexp.congr_of_eventuallyEq hv

lemma A_an {w : ℂ} (hw : ‖w‖ = 1) : AnalyticAt ℂ A w :=
    analyticAt_iff_eventually_differentiableAt.2 (C.A_diffAt hw)

lemma A_circle {w : ℂ} (hw : ‖w‖ = 1) : ‖A w‖ = 1 := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
  have h0 : (log w).re = 0 := by rw [log_re, hw, Real.log_one]
  rw [← exp_log hw0, C.A_exp _ (by rw [h0, abs_zero]; exact C.ρ_pos), Complex.norm_exp,
      C.axis _ h0, Real.exp_zero]

lemma iter_circle (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) : ‖A^[n] w‖ = 1 ∧ DifferentiableAt ℂ A^[n] w := by
  induction n generalizing w with
  | zero => exact ⟨hw, differentiableAt_id⟩
  | succ n ih =>
    have h1 := ih (C.A_circle hw)
    rw [Function.iterate_succ]
    exact ⟨h1.1, h1.2.comp w (C.A_diffAt hw).self_of_nhds⟩

/-- the points whose first `n` iterates under `B` are defined -/
def _root_.MLC.Annul.Ob (B : ℂ → ℂ) (ρ : ℝ) : ℕ → Set ℂ
  | 0 => univ
  | n + 1 => vstrip ρ ∩ B ⁻¹' Ob B ρ n

lemma Ob_open (n : ℕ) : IsOpen (Ob B ρ n) := by
  induction n with
  | zero => exact isOpen_univ
  | succ n ih => exact C.diffOn.continuousOn.isOpen_inter_preimage isOpen_vstrip ih

lemma Ob_diff (n : ℕ) : DifferentiableOn ℂ B^[n] (Ob B ρ n) := by
  induction n with
  | zero => exact differentiableOn_id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp (C.diffOn.mono
      inter_subset_left) fun s hs => hs.2

lemma Ob_inj (n : ℕ) : InjOn B^[n] (Ob B ρ n) := by
  induction n with
  | zero => exact fun a _ b _ h => h
  | succ n ih =>
    intro a ha b hb h
    rw [Function.iterate_succ, Function.comp, Function.comp] at h
    exact C.injOn ha.1 hb.1 (ih ha.2 hb.2 h)

lemma Ob_per (n : ℕ) {s : ℂ} (hs : s ∈ Ob B ρ n) (k : ℤ) : s + k * (2 * π * I) ∈ Ob B ρ n ∧ B^[n]
    (s + k * (2 * π * I)) = B^[n] s + (d ^ n * k : ℤ) * (2 * π * I) := by
  induction n generalizing s k with
  | zero => exact ⟨mem_univ _, by simp⟩
  | succ n ih =>
    have h1 := C.per_int (vstrip_abs hs.1) k
    obtain ⟨h2, h3⟩ := ih hs.2 (d * k)
    refine ⟨⟨add_int_mem hs.1 k, by rw [mem_preimage, h1]; exact h2⟩, ?_⟩
    rw [Function.iterate_succ, Function.comp, Function.comp, h1, h3]
    push_cast; ring

lemma Ob_exp (n : ℕ) {s : ℂ} (hs : s ∈ Ob B ρ n) : A^[n] (exp s) = exp (B^[n] s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ, Function.comp, Function.iterate_succ, Function.comp,
      C.A_exp s (vstrip_abs hs.1), ih hs.2]

lemma Ob_low (n : ℕ) {s : ℂ} (hs : s ∈ Ob B ρ n) : c ^ n * s.re ≤ (B^[n] s).re := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, Function.comp]
    refine le_trans ?_ (ih hs.2)
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (C.low s hs.1.1.le hs.1.2) (pow_nonneg C.c_pos.le _)
/-- **Expansion** [Jas26b, Section 3.3]: "`A` expands the hyperbolic metric". An iterate of the
circle map has derivative larger than `1` on the circle. The inverse branches `Bⁿ ↦ B⁻ⁿ` are
defined on a fixed
strip and their real part tends uniformly to `0`, because the points that stay near `K` for a long
time are close to `K`. -/
theorem expands (X : Ext K φ Θ) (Y : Dyn F K D D') (hs : Wn K Θ ρ ⊆ D') : ∃ N : ℕ, ∀ w : ℂ, ‖w‖ =
    1 → 1 < ‖deriv A^[N] w‖ := by
  obtain ⟨m, hm, hcov⟩ := C.cover X Y hs
  obtain ⟨k, -, hk⟩ := Y.stay_sub (X.isOpen_Wn hm) (sub_Wn m)
  obtain ⟨m', hm', hsub'⟩ := X.Wn_sub (Y.isOpen_stay k) (Y.K_sub_stay k)
  -- inverse branches
  have hinv : ∀ n : ℕ, ∀ η ∈ vstrip m', ∃ ζ ∈ Ob B ρ n, B^[n] ζ = η ∧ 0 < ζ.re ∧ φ (exp ζ)
      ∈ stay F D' (k + n) := by
    intro n η hη
    induction n with
    | zero => exact ⟨η, mem_univ _, rfl, hη.1, hsub' ((X.mem_Wn hη.1).2 hη.2)⟩
    | succ n ih =>
      obtain ⟨ξ, h1, h2, h3, h4⟩ := ih
      have h5 : ξ ∈ vstrip m := ⟨h3, (X.mem_Wn h3).1 (hk k le_rfl fun i hi => h4 i (by omega))⟩
      obtain ⟨ζ, hζ, h6⟩ := hcov ξ h5
      refine ⟨ζ, ⟨hζ, by rw [mem_preimage, h6]; exact h1⟩, by rw [Function.iterate_succ,
          Function.comp, h6, h2], hζ.1, ?_⟩
      rintro (_ | i) hi
      · exact hs ((X.mem_Wn hζ.1).2 hζ.2)
      · rw [Function.iterate_succ, Function.comp, (C.conj X Y hs hζ).2, h6]; exact h4 i (by omega)
  set x₀ := m' / 2 with hx₀
  have hx0 : 0 < x₀ := by positivity
  have e2 : 2 * x₀ = m' := by rw [hx₀]; ring
  obtain ⟨n₀, -, hn₀⟩ := Y.stay_sub (X.isOpen_Wn (η := x₀ / 2) (by positivity)) (sub_Wn _)
  choose! H h1 h2 h3 h4 using hinv n₀
  have hHs : ∀ η ∈ vstrip m', (H η).re < x₀ / 2 := fun η hη => (X.mem_Wn (h3 η hη)).1 (hn₀ (k +
      n₀) (by omega) (h4 η hη))
  have hdH : DifferentiableOn ℂ H (vstrip m') := fun η hη => by
    have a1 := ((C.Ob_diff n₀).analyticAt ((C.Ob_open n₀).mem_nhds (h1 η hη))).hasStrictDerivAt
    have a2 := MLC.Koebe.deriv_ne_zero_of_injOn (C.Ob_open n₀) (C.Ob_diff n₀) (C.Ob_inj n₀)
        (h1 η hη)
    have a3 := a1.to_localInverse a2
    rw [h2 η hη] at a3
    refine (a3.hasDerivAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    have a4 := (a1.hasStrictFDerivAt_equiv a2).eventually_right_inverse
    have a5 : a1.localInverse B^[n₀] _ (H η) a2 η = H η := by
      have := (a1.hasStrictFDerivAt_equiv a2).localInverse_apply_image
      rw [h2 η hη] at this; exact this
    have a6 : ∀ᶠ y in 𝓝 η, a1.localInverse B^[n₀] _ (H η) a2 y ∈ Ob B ρ n₀ :=
      a3.hasDerivAt.continuousAt.eventually ((C.Ob_open n₀).mem_nhds (by rw [a5]; exact h1 η hη))
    rw [h2 η hη] at a4
    filter_upwards [a4, a6, isOpen_vstrip.mem_nhds hη] with y b1 b2 b3
    exact C.Ob_inj n₀ (h1 y b3) b2 (by rw [h2 y b3]; exact b1.symm)
  have hcn : 0 < c ^ n₀ := pow_pos C.c_pos _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast C.d_pos
  have hH : Half H x₀ (d ^ n₀ * (2 * π)) := by
    refine ⟨hx0, by positivity, ?_, fun s a b => h3 s ⟨a, e2 ▸ b⟩, fun η hη => ⟨c ^ n₀ * η,
        by positivity, fun s a b b' => ?_⟩, fun s a b => ?_⟩
    · rw [e2]; exact hdH
    · have hs : s ∈ vstrip m' := ⟨a, e2 ▸ b'⟩
      have := C.Ob_low n₀ (h1 s hs)
      rw [h2 s hs] at this
      exact le_of_mul_le_mul_left (this.trans b.le) hcn
    · have hs : s ∈ vstrip m' := ⟨a, e2 ▸ b⟩
      obtain ⟨p1, p2⟩ := C.Ob_per n₀ (h1 s hs) 1
      have hs' : s + ((d ^ n₀ : ℤ) : ℂ) * (2 * π * I) ∈ vstrip m' :=
          by exact_mod_cast add_int_mem hs (d ^ n₀ : ℤ)
      have e : s + ((d ^ n₀ * (2 * π) : ℝ) : ℂ) * I = s + ((d ^ n₀ : ℤ) : ℂ) * (2 * π * I) :=
          by push_cast; ring
      rw [e]
      have := C.Ob_inj n₀ (h1 _ hs') p1 (by rw [h2 _ hs', p2, h2 s hs]; push_cast; ring)
      rw [this]; push_cast; ring
  obtain ⟨G, hG, hGe⟩ := hH.exists_lift
  refine ⟨n₀, fun w hw => ?_⟩
  obtain ⟨y, hy⟩ := hG.surj_circle hw
  -- the derivative of `G` on the axis is at most `1/2`
  have hline : ∀ y : ℝ, 1 * (G (x₀ + y * I)).re ≤ 1 / 2 * x₀ := fun y => by
    have hr : (x₀ + y * I : ℂ).re = x₀ := by simp
    rw [hGe _ (by rw [hr]; exact hx0), one_mul]
    have := hHs (x₀ + y * I) (by change (x₀ + y * I : ℂ).re ∈ Ioo 0 m'; rw [hr]; constructor <;>
        linarith)
    linarith
  have hGd := hG.diffAt_axis y
  have hle : (deriv G (y * I)).re ≤ 1 / 2 := by
    have t1 : HasDerivAt (fun t : ℝ => (G (y * I + t)).re) (deriv G (y * I)).re 0 := by
      have t0 : HasDerivAt (fun t : ℝ => (y * I + (t : ℂ))) 1 0 := (ofRealCLM.hasDerivAt (x :=
          (0 : ℝ))).const_add _
      have t2 : HasDerivAt G (deriv G (y * I)) (y * I + ((0 : ℝ) : ℂ)) := by simpa using
          hGd.hasDerivAt
      have t3 := HasDerivAt.comp (0 : ℝ) t2 t0
      rw [mul_one] at t3
      exact reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) t3
    have t4 := t1.hasDerivWithinAt (s := Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at t4
    refine le_of_tendsto t4 ?_
    filter_upwards [Ioo_mem_nhdsGT hx0] with t ht
    have hr : (y * I + (t : ℂ)).re = t := by simp
    have t5 := hG.compare hline (s := y * I + t) (by rw [hr]; exact ht.1.le) (by rw [hr]; exact
        ht.2.le)
    rw [hr, one_mul] at t5
    rw [slope_def_field, sub_zero, ofReal_zero, add_zero, hG.re_zero (y * I) (by simp), sub_zero,
        div_le_iff₀ ht.1]
    exact t5
  -- the relation `Aⁿ (e^{G}) = e^s`
  have hAd := (C.iter_circle n₀ hw).2
  have hD : DifferentiableAt ℂ (fun s => A^[n₀] (exp (G s)) - exp s) (y * I) := by
    refine DifferentiableAt.sub ?_ differentiable_exp.differentiableAt
    exact DifferentiableAt.comp (g := A^[n₀]) (y * I) (by rw [hy]; exact hAd) hGd.cexp
  have hzero := (deriv_eq_zero_of_right hD (by
    filter_upwards [Ioo_mem_nhdsGT hm'] with t ht
    have hr : (y * I + (t : ℂ)).re = t := by simp
    have hmem : (y * I + t : ℂ) ∈ vstrip m' :=
      by change (y * I + (t : ℂ)).re ∈ Ioo 0 m'; rw [hr]; exact ht
    rw [hGe _ (by rw [hr]; exact ht.1), C.Ob_exp n₀ (h1 _ hmem), h2 _ hmem, sub_self])).2
  have hAd' : HasDerivAt A^[n₀] (deriv A^[n₀] w) (exp (G (y * I))) := by rw [hy]; exact
      hAd.hasDerivAt
  have h5 := (HasDerivAt.comp (y * I : ℂ) hAd' hGd.hasDerivAt.cexp).sub (Complex.hasDerivAt_exp (y
      * I))
  have h6 := h5.deriv
  have h7 : deriv A^[n₀] w * (exp (G (y * I)) * deriv G (y * I)) = exp (y * I) := by
    refine sub_eq_zero.1 (h6.symm.trans ?_)
    exact hzero
  have h8 := congrArg norm h7
  rw [norm_mul, norm_mul, hy, hw, one_mul, Complex.norm_exp_ofReal_mul_I, hG.norm_deriv_eq] at h8
  have h9 : 0 ≤ ‖deriv A^[n₀] w‖ := norm_nonneg _
  by_contra! hcon
  nlinarith

end Circ
end MLC.Annul

namespace MLC.Annul
open MLC.Harnack MLC.Pseudo

variable {c : ℂ} {n : ℕ} {U' U K₀ : Set ℂ}

/-! ## 17. The restriction near the critical value [Jas26b, Proposition 3.1(a)] -/

lemma f_eq_iff (c a b : ℂ) : f c a = f c b ↔ b = a ∨ b = -a := by
  unfold f
  rw [add_left_inj, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, neg_neg]
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, neg_neg]

lemma isOpenMap_f (c : ℂ) : IsOpenMap (f c) := isOpenMap_iter c 1

lemma cont_f (c : ℂ) : Continuous (f c) := by unfold f; fun_prop

lemma iter_comm (c : ℂ) (n : ℕ) (u : ℂ) : (f c)^[n] (f c u) = f c ((f c)^[n] u) := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

section
variable (H : QuadLike (f c)^[n] U' U K₀) (hn : 0 < n) (h0 : (0 : ℂ) ∈ K₀)
include H hn h0

lemma ql_symm : ∀ u ∈ U', -u ∈ U' := by
  have hc : Continuous (f c)^[n] := (f_iter_diff c n).continuous
  have h0U := H.sub_U h0
  have hneg : IsPreconnected (Neg.neg '' U') := H.disk'.2.1.isPreconnected.image _
      continuous_neg.continuousOn
  have key : Neg.neg '' U' ⊆ U' := by
    refine hneg.subset_of_closure_inter_subset H.disk'.1 ⟨0, ⟨0, h0U, neg_zero⟩, h0U⟩ ?_
    rintro x ⟨hx, y, hy, rfl⟩
    have h1 : (f c)^[n] (-y) ∈ U := by rw [f_iter_even c y hn, ← H.image]; exact ⟨y, hy, rfl⟩
    obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds (H.disk.1.mem_nhds h1)
    have h2 := (H.proper C hCU hCc).isClosed
    have h3 : -y ∈ closure (U' ∩ (f c)^[n] ⁻¹' C) := by
      rw [mem_closure_iff_nhds] at hx ⊢
      intro t ht
      obtain ⟨z, hz1, hz2⟩ := hx (t ∩ (f c)^[n] ⁻¹' C) (inter_mem ht (hc.continuousAt hC))
      exact ⟨z, hz1.1, hz2, hz1.2⟩
    rw [h2.closure_eq] at h3
    exact h3.1
  exact fun u hu => key ⟨u, hu, rfl⟩

lemma ql_K_symm : ∀ u ∈ K₀, -u ∈ K₀ := fun u hu =>
  H.pull (ql_symm H hn h0 u (H.sub_U hu)) (by rw [f_iter_even c u hn]; exact H.maps hu)

/-- two points of `U'` with the same image are opposite -/
lemma ql_opp {a b : ℂ} (ha : a ∈ U') (hb : b ∈ U') (h : (f c)^[n] a = (f c)^[n] b) : b = a ∨ b =
    -a := by
  have hs := ql_symm H hn h0
  obtain ⟨v, -, ⟨ζ₀, h1⟩, h2⟩ := H.two
  have hz : ζ₀ = 0 := by
    have h3 : ζ₀ ∈ U' ∩ (f c)^[n] ⁻¹' {v} := h1 ▸ mem_singleton _
    have h4 : -ζ₀ ∈ U' ∩ (f c)^[n] ⁻¹' {v} := ⟨hs _ h3.1, by
      have : (f c)^[n] ζ₀ = v := h3.2
      change (f c)^[n] (-ζ₀) = v; rw [f_iter_even c _ hn, this]⟩
    rw [h1] at h4
    have h5 : -ζ₀ = ζ₀ := h4
    have h6 : (2 : ℂ) * ζ₀ = 0 := by linear_combination -h5
    exact (mul_eq_zero.1 h6).resolve_left two_ne_zero
  by_cases hv : (f c)^[n] a = v
  · have a1 : a ∈ U' ∩ (f c)^[n] ⁻¹' {v} := ⟨ha, hv⟩
    have b1 : b ∈ U' ∩ (f c)^[n] ⁻¹' {v} := ⟨hb, h.symm.trans hv⟩
    rw [h1] at a1 b1
    left; exact (show b = ζ₀ from b1).trans (show a = ζ₀ from a1).symm
  · have h3 := h2 _ (H.image ▸ ⟨a, ha, rfl⟩) hv
    by_contra! hc
    have ha0 : a ≠ -a := fun h4 => by
      have h5 : a = 0 := by
        have h6 : (2 : ℂ) * a = 0 := by linear_combination h4
        exact (mul_eq_zero.1 h6).resolve_left two_ne_zero
      have h7 : ζ₀ ∈ U' ∩ (f c)^[n] ⁻¹' {v} := h1 ▸ mem_singleton _
      exact hv (by rw [h5, ← hz]; exact h7.2)
    have h4 : ({b, a, -a} : Set ℂ) ⊆ U' ∩ (f c)^[n] ⁻¹' {(f c)^[n] a} := by
      rintro x (rfl | rfl | rfl)
      · exact ⟨hb, h.symm⟩
      · exact ⟨ha, rfl⟩
      · exact ⟨hs a ha, f_iter_even c a hn⟩
    have h5 := Set.ncard_le_ncard h4 (H.finite ha)
    rw [h3, Set.ncard_eq_three.2 ⟨b, a, -a, hc.1, hc.2, ha0, rfl⟩] at h5
    omega

lemma ql_nontriv : ∃ a ∈ K₀, a ≠ 0 := by
  by_contra! hc
  obtain ⟨a, ha, ha0⟩ := H.image.symm.subset (H.sub (subset_closure (H.sub_U h0)))
  have h1 := hc a (H.pull ha (by rw [ha0]; exact h0))
  rw [h1] at ha0
  -- `0` is superattracting
  have hd : HasDerivAt (f c)^[n] 0 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have e1 : HasDerivAt (f c) (2 * 0) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).pow 2).add_const c
      have e : f c = fun x => x ^ 2 + c := rfl
      rw [e]; simpa using this
    have := HasDerivAt.comp (0 : ℂ) ((f_iter_diff c m) (f c 0)).hasDerivAt e1
    rw [mul_zero, mul_zero] at this
    exact this
  have h2 := hd.isLittleO.def (c := 1) one_pos
  rw [ha0] at h2
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (H.disk'.1.mem_nhds (H.sub_U h0)))
  have h3 : ∀ z ∈ ball (0 : ℂ) ε, (f c)^[n] z ∈ ball (0 : ℂ) ε := fun z hz => by
    have := (hb z hz).1
    simp only [sub_zero, smul_zero, one_mul] at this
    rw [mem_ball_zero_iff] at hz ⊢; exact this.trans_lt hz
  have h4 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have h5 : ((ε / 2 : ℝ) : ℂ) ∈ K₀ := by
    rw [H.filled]
    intro j
    have : ((f c)^[n])^[j] ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
      induction j with
      | zero => exact h4
      | succ j ih => rw [Function.iterate_succ_apply']; exact h3 _ ih
    exact (hb _ this).2
  have := hc _ h5
  rw [ofReal_eq_zero] at this; linarith

/-- **The quadratic-like map at the critical value** [Jas26b, Proposition 3.1(a)]: with `K =
f(K₀)`, `D = f(U')` and `D' = f(U' ∩ f⁻ⁿ(U'))`, the map `fⁿ : D' → D` is proper of degree two and
`K` is
its filled Julia set. -/
theorem dyn_of_quadLike : Dyn (f c)^[n] (f c '' K₀) (f c '' U') (f c '' (U' ∩ (f c)^[n] ⁻¹' U'))
    := by
  have hs := ql_symm H hn h0
  have hcn : Continuous (f c)^[n] := (f_iter_diff c n).continuous
  have hU2o : IsOpen (U' ∩ (f c)^[n] ⁻¹' U') := H.disk'.1.inter (H.disk'.1.preimage hcn)
  have hs2 : ∀ u ∈ U' ∩ (f c)^[n] ⁻¹' U', -u ∈ U' ∩ (f c)^[n] ⁻¹' U' := fun u hu => ⟨hs u hu.1, by
    rw [mem_preimage, f_iter_even c u hn]; exact hu.2⟩
  -- the closure of `U' ∩ f⁻ⁿ(U')` is in `U'`
  have hL := H.proper (closure U') H.sub H.compact
  have hcl : closure (U' ∩ (f c)^[n] ⁻¹' U') ⊆ U' ∩ (f c)^[n] ⁻¹' closure U' :=
    hL.isClosed.closure_subset_iff.2 fun u hu => ⟨hu.1, subset_closure hu.2⟩
  have hclc : IsCompact (closure (U' ∩ (f c)^[n] ⁻¹' U')) := hL.of_isClosed_subset
      isClosed_closure hcl
  have hclf : closure (f c '' (U' ∩ (f c)^[n] ⁻¹' U')) ⊆ f c '' closure (U' ∩ (f c)^[n] ⁻¹' U') :=
    (hclc.image (cont_f c)).isClosed.closure_subset_iff.2 (image_mono subset_closure)
  have hlift : ∀ {S : Set ℂ}, (∀ u ∈ S, -u ∈ S) → ∀ u, f c u ∈ f c '' S → u ∈ S := fun hS u ⟨v,
      hv, he⟩ => by
    rcases (f_eq_iff c v u).1 he with h | h
    · rw [h]; exact hv
    · rw [h]; exact hS v hv
  have hK0s := ql_K_symm H hn h0
  refine ⟨f_iter_diff c n, isOpenMap_f c _ H.disk'.1, isOpenMap_f c _ hU2o, (hclc.image (cont_f
      c)).of_isClosed_subset isClosed_closure hclf,
    hclf.trans (image_mono fun u hu => (hcl hu).1), ?_, ?_, ?_, ?_, H.conn.image _ (cont_f
        c).continuousOn, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [iter_comm]; exact ⟨_, hu.2, rfl⟩
  · intro x hx hFx
    obtain ⟨u, hu, rfl⟩ := hclf hx
    rw [iter_comm] at hFx
    exact ⟨u, ⟨(hcl hu).1, hlift hs _ hFx⟩, rfl⟩
  · rintro v ⟨⟨w, hw, rfl⟩, hvK⟩
    have hw0 : w ≠ 0 := fun h => hvK ⟨0, h0, by rw [h]⟩
    have hU'U : U' ⊆ U := subset_closure.trans H.sub
    obtain ⟨a, ha, hga⟩ := H.image.symm.subset (hU'U hw)
    obtain ⟨b, hb, hgb⟩ := H.image.symm.subset (hU'U (hs w hw))
    refine Set.ncard_eq_two.2 ⟨f c a, f c b, fun hab => ?_, ?_⟩
    · have h1 : (f c)^[n] b = (f c)^[n] a := by
        rcases (f_eq_iff c a b).1 hab with h | h
        · rw [h]
        · rw [h, f_iter_even c a hn]
      rw [hga, hgb] at h1
      have h6 : (2 : ℂ) * w = 0 := by linear_combination -h1
      exact hw0 ((mul_eq_zero.1 h6).resolve_left two_ne_zero)
    · ext x; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hx⟩
        have hx : (f c)^[n] (f c u) = f c w := hx
        rw [iter_comm] at hx
        rcases (f_eq_iff c w _).1 hx.symm with h | h
        · left
          exact ((f_eq_iff c a u).2 (ql_opp H hn h0 ha hu.1 (by rw [hga, h]))).symm
        · right
          exact ((f_eq_iff c b u).2 (ql_opp H hn h0 hb hu.1 (by rw [hgb, h]))).symm
      · rintro (rfl | rfl)
        · exact ⟨⟨a, ⟨ha, by rw [mem_preimage, hga]; exact hw⟩, rfl⟩,
            by change (f c)^[n] (f c a) = _; rw [iter_comm, hga]⟩
        · refine ⟨⟨b, ⟨hb, by rw [mem_preimage, hgb]; exact hs w hw⟩, rfl⟩, ?_⟩
          change (f c)^[n] (f c b) = _; rw [iter_comm, hgb]; exact ((f_eq_iff c w _).2 (Or.inr
              rfl)).symm
  · have hit : ∀ j u, ((f c)^[n])^[j] (f c u) = f c (((f c)^[n])^[j] u) := fun j u => by
      rw [← Function.iterate_mul, iter_comm]
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩ j
      rw [hit]
      rw [H.filled] at hu
      exact ⟨_, ⟨hu j, by have := hu (j + 1); rwa [Function.iterate_succ_apply'] at this⟩, rfl⟩
    · intro hx
      obtain ⟨u, hu, rfl⟩ := hx 0
      refine ⟨u, ?_, rfl⟩
      rw [H.filled]
      intro j
      have := hx j
      rw [hit] at this
      exact (hlift hs2 _ this).1
  · have : (f c '' K₀)ᶜ = f c '' K₀ᶜ := by
      ext x; constructor
      · intro hx
        obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x - c) (n := 2) two_pos
        have hu : f c u = x := by unfold f; rw [hu]; ring
        exact ⟨u, fun h => hx ⟨u, h, hu⟩, hu⟩
      · rintro ⟨u, hu, rfl⟩ h; exact hu (hlift hK0s u h)
    rw [this]; exact H.full.image _ (cont_f c).continuousOn
  · obtain ⟨a, ha, ha0⟩ := ql_nontriv H hn h0
    refine ⟨f c a, ⟨a, ha, rfl⟩, f c 0, ⟨0, h0, rfl⟩, fun h => ?_⟩
    rcases (f_eq_iff c a 0).1 h with h | h
    · exact ha0 h.symm
    · exact ha0 (neg_eq_zero.1 h.symm)

omit H hn h0 in
/-- the points `z₂, …, z_n` of the critical orbit -/
def crits (c : ℂ) (n : ℕ) : Set ℂ := {z | ∃ i, 2 ≤ i ∧ i ≤ n ∧ z = (f c)^[i] 0}

omit H hn h0 in
lemma crits_finite (c : ℂ) (n : ℕ) : (crits c n).Finite :=
  ((Finset.range (n + 1)).finite_toSet.image fun i => (f c)^[i] 0).subset (by
      rintro _ ⟨i, -, h, rfl⟩; exact ⟨i, by simp; omega, rfl⟩)

/-- "None of `z₂, …, z_n` is in `K`" [Jas26b, Proposition 3.1(a)]. `hmeet` [McM94, Theorem 7.3],
ACCEPTED: distinct phases of a renormalization meet only in repelling fixed points of `fⁿ`. -/
theorem disjoint_crits (hmeet : ∀ i < n, ∀ j < n, i ≠ j → ∀ x ∈ (f c)^[i] '' K₀ ∩ (f c)^[j] '' K₀,
    (f c)^[n] x = x ∧ 1 < ‖deriv (f c)^[n] x‖) :
    Disjoint (f c '' K₀) (crits c n) := by
  rw [Set.disjoint_left]
  rintro _ hK ⟨i, hi2, hin, rfl⟩
  have hx : (f c)^[n] ((f c)^[i] 0) = (f c)^[i] 0 ∧ 1 < ‖deriv (f c)^[n] ((f c)^[i] 0)‖ := by
    rcases eq_or_lt_of_le hin with rfl | hlt
    · exact hmeet 1 (by omega) 0 (by omega) (by omega) _ ⟨by simpa using hK,
        by simpa using H.maps h0⟩
    · exact hmeet 1 (by omega) i hlt (by omega) _ ⟨by simpa using hK, ⟨0, h0, rfl⟩⟩
  obtain ⟨h1, h2⟩ := hx
  -- `fⁿ(0) = 0`
  have h3 : (f c)^[n] ((f c)^[n] 0) = (f c)^[n] 0 := by
    have := congrArg (f c)^[n - i] h1
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show n - i + n + i = n + n by omega, show n - i + i = n by omega] at this
    rw [← Function.iterate_add_apply]; exact this
  have h4 : (f c)^[n] 0 = 0 := by
    have hU := H.sub_U (H.maps h0)
    rcases ql_opp H hn h0 hU (H.sub_U h0) h3 with h | h
    · exact h.symm
    · exact neg_eq_zero.1 h.symm
  have h5 : deriv (f c)^[n] ((f c)^[i] 0) = 0 := by
    have hz : (f c)^[n - i] ((f c)^[i] 0) = 0 := by rw [←
        Function.iterate_add_apply, show n - i + i = n by omega]; exact h4
    have e : (f c)^[n] = (f c)^[i - 1] ∘ (f c) ∘ (f c)^[n - i] := by
      rw [← Function.iterate_succ', ← Function.iterate_add]; congr 1; omega
    have e1 : HasDerivAt (f c) (2 * 0) ((f c)^[n - i] ((f c)^[i] 0)) := by
      rw [hz]
      have := ((hasDerivAt_id (0 : ℂ)).pow 2).add_const c
      have e : f c = fun x => x ^ 2 + c := rfl
      rw [e]; simpa using this
    have e2 := HasDerivAt.comp ((f c)^[i] 0) e1 ((f_iter_diff c (n - i)) _).hasDerivAt
    have e3 := HasDerivAt.comp ((f c)^[i] 0) ((f_iter_diff c (i - 1)) _).hasDerivAt e2
    rw [e, e3.deriv]; ring
  rw [h5, norm_zero] at h2; linarith

omit H hn in
/-- the critical values of `fⁿ` are `z₁ ∈ K` and `z₂, …, z_n` -/
lemma crit_values : ∀ z, (MLC.Bound.quad c n).derivative.eval z = 0 → (MLC.Bound.quad c n).eval z
    ∈ f c '' K₀ ∪ crits c n := by
  intro z hz
  have hq : (fun z => (MLC.Bound.quad c n).eval z) = (f c)^[n] := funext fun z =>
      MLC.Bound.quad_eval c n z
  have h1 : deriv (f c)^[n] z = 0 := by rw [← hq, Polynomial.deriv]; exact hz
  obtain ⟨i, hi, hiz⟩ : ∃ i < n, (f c)^[i] z = 0 := by
    by_contra! h; exact deriv_iter_ne c n z h h1
  have h2 : (MLC.Bound.quad c n).eval z = (f c)^[n - i] 0 := by
    rw [congrFun hq z, ← hiz, ← Function.iterate_add_apply]; congr 2; omega
  rw [h2]
  rcases eq_or_lt_of_le (show 1 ≤ n - i by omega) with h | h
  · left; rw [← h]; exact ⟨0, h0, rfl⟩
  · right; exact ⟨n - i, h, by omega, rfl⟩

end
end MLC.Annul

namespace MLC.Annul
open MLC.ArcOrder (Arc Dis Boettcher VertexRays LogForm IsLog)

/-! ## 18. A fan of rays at a repelling fixed point -/

/-- The rays `P r`, `r ∈ ℤ`, at a repelling fixed point `z` of `G`, with logarithmic lifts `L r`,
numbered upwards; `G` moves the ray `r` to the ray `r + a` and the parameter by `e`. -/
structure RayFan (G : ℂ → ℂ) (z lam : ℂ) (p : ℕ) (a : ℤ) (e : ℝ) (P L : ℤ → ℝ → ℂ) : Prop where
  p_pos : 0 < p
  cop : IsCoprime a (p : ℤ)
  e_pos : 0 < e
  G_an : AnalyticAt ℂ G z
  G_z : G z = z
  G_d : HasDerivAt G lam z
  lam_gt : 1 < ‖lam‖
  cont : ∀ r, Continuous (P r)
  land : ∀ r, Tendsto (P r) atBot (𝓝 z)
  dis : ∀ i j s t, P i s = P j t → (∃ n : ℤ, i = j + p * n) ∧ s = t
  per : ∀ r, P (r + p) = P r
  dyn : ∀ r s, G (P r s) = P (r + a) (s + e)
  far : ∀ s₀ : ℝ, ∀ᶠ u in 𝓝 z, ∀ r s, P r s = u → s < s₀
  arc : ∀ r, Arc (L r)
  L_exp : ∀ r s, exp (L r s) = P r s - z
  L_per : ∀ r s, L (r + p) s = L r s + (2 * π : ℝ) * I
  L_succ : ∀ r, ArcOrder.Below (L r) (L (r + 1))

lemma const_of_exp {S : Set ℂ} (hS : IsPreconnected S) {h : ℂ → ℂ} (hh : ContinuousOn h S) {κ : ℂ}
    (he : ∀ w ∈ S, exp (h w) = κ) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : h x = h y := by
  have := Lin.lift_sub_log hS (L := h) (v := fun _ => 1) (κ := κ) hh continuousOn_const (fun _ _
      => one_mem_slitPlane) (fun w hw => by rw [he w hw, mul_one]) hx hy
  simpa using this

private lemma int_eq_zero_of_two_pi_im {z : ℂ} {n : ℤ}
    (h : z + (2 * π * n : ℝ) * I = z) : n = 0 := by
  have hi := congrArg Complex.im h
  rw [add_im, mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, zero_mul, add_zero] at hi
  have hmul : (2 * π : ℝ) * (n : ℝ) = 0 := by linarith only [hi]
  have hn := (mul_eq_zero.mp hmul).resolve_left Real.two_pi_pos.ne'
  exact_mod_cast hn

namespace RayFan
variable {G : ℂ → ℂ} {z lam : ℂ} {p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ} (Q : RayFan G z lam p a
    e P L)
include Q

lemma lam_ne : lam ≠ 0 := norm_pos_iff.1 (one_pos.trans Q.lam_gt)

lemma L_add (r n : ℤ) (s : ℝ) : L (r + p * n) s = L r s + (2 * π * n : ℝ) * I := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show r + (p : ℤ) * (n + 1) = r + p * n + p by ring,
      Q.L_per, ih]; push_cast; ring
  | pred n ih =>
    have := Q.L_per (r + p * (-n - 1)) s
    rw [show r + (p : ℤ) * (-n - 1) + p = r + p * (-n) by ring, ih] at this
    push_cast at this ⊢; linear_combination -this

lemma L_dis {r r' : ℤ} (h : r ≠ r') : Dis (L r) (L r') := fun s t e => by
  have h1 := congrArg exp e
  rw [Q.L_exp, Q.L_exp, sub_left_inj] at h1
  obtain ⟨⟨n, hn⟩, rfl⟩ := Q.dis _ _ _ _ h1
  rw [hn, Q.L_add] at e
  have h2 := int_eq_zero_of_two_pi_im e
  exact h (by rw [hn, h2]; simp)

lemma L_lt {r r' : ℤ} (h : r < r') : ArcOrder.Below (L r) (L r') := by
  have : ∀ n : ℕ, ArcOrder.Below (L r) (L (r + 1 + n)) := fun n => by
    induction n with
    | zero => simpa using Q.L_succ r
    | succ n ih =>
      have h1 := Q.L_succ (r + 1 + n)
      rw [show r + 1 + (n : ℤ) + 1 = r + 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
      exact ih.trans (Q.arc _) (Q.arc _) (Q.arc _) (Q.L_dis (by omega)) (Q.L_dis (by
          push_cast; omega)) h1
  have h1 := this (r' - r - 1).toNat
  rwa [Int.toNat_of_nonneg (by omega), show r + 1 + (r' - r - 1) = r' by ring] at h1

lemma lt_of_L {r r' : ℤ} (h : ArcOrder.Below (L r) (L r')) (hne : r ≠ r') : r < r' := by
  by_contra h1
  exact h.not (Q.arc _) (Q.arc _) (Q.L_dis hne) (Q.L_lt (by omega))

/-- **`G` shifts the lifts of all rays by the same number of places** ("a local homeomorphism that
preserves orientation acts on the rays as a rotation"). -/
lemma shift : ∃ (ρ : ℝ) (H : ℂ → ℂ) (n : ℤ), LogForm G z z ρ H ∧ ∀ r, ∀ᶠ s in atBot, H (L r s) =
    L (r + a + p * n) (s + e) := by
  obtain ⟨ρ, H, hG⟩ := ArcOrder.exists_logForm Q.G_an Q.G_z Q.G_d Q.lam_ne
  have h1 : ∀ r, ∃ n : ℤ, ∀ᶠ s in atBot, H (L r s) = L (r + a + p * n) (s + e) := fun r => by
    obtain ⟨n, hn⟩ := hG.adjust (Q.arc r) (g' := fun s => L (r + a) (s + e)) ((Q.arc _).shift
        e).cont fun s => by
      rw [Q.L_exp, Q.L_exp, ← Q.dyn, add_sub_cancel]
    exact ⟨n, hn.mono fun s hs => by rw [hs, Q.L_add]⟩
  choose n hn using h1
  set q : ℤ → ℤ := fun r => r + a + p * n r with hq
  have hmono : ∀ r r', r < r' → q r < q r' := fun r r' h => by
    have hne : q r ≠ q r' := fun h2 => by
      obtain ⟨T, hT⟩ := eventually_atBot.1 ((hn r).and ((hn r').and (((Q.arc
          r).bot.eventually_lt_atBot ρ).and ((Q.arc r').bot.eventually_lt_atBot ρ))))
      obtain ⟨c1, c2, c3, c4⟩ := hT T le_rfl
      have c5 := hG.near _ _ c3 c4
      have c6 : r + a + p * n r = r' + a + p * n r' := h2
      rw [c1, c2, c6, sub_self, zero_sub, norm_neg] at c5
      have c7 : 0 < ‖L r T - L r' T‖ := norm_pos_iff.2 (sub_ne_zero.2 (Q.L_dis h.ne T T))
      linarith
    refine Q.lt_of_L (ArcOrder.below_shift (a := e) (b := e) ?_) hne
    exact (Q.L_lt h).map (Q.arc _) (Q.arc _) ((Q.arc _).shift e) ((Q.arc _).shift e)
        (Q.L_dis h.ne) hG.near
      ((hn r).mono fun s hs => hs.symm) ((hn r').mono fun s hs => hs.symm)
  have hper : ∀ r, q (r + p) = q r + p := fun r => by
    by_contra hne
    obtain ⟨s, c1, c2⟩ := ((hn r).and (hn (r + p))).exists
    have c3 := hG.add (L r s) 1
    rw [c1, ← Q.L_add, mul_one, c2, ← Q.L_add, mul_one] at c3
    exact Q.L_dis hne _ _ c3
  have hge : ∀ (r : ℤ) (m : ℕ), q r + m ≤ q (r + m) := fun r m => by
    induction m with
    | zero => simp
    | succ m ih => have := hmono (r + m) (r + ((m + 1 : ℕ) : ℤ)) (by push_cast; omega); push_cast
        at this ⊢; omega
  have hsucc : ∀ r, q (r + 1) = q r + 1 := fun r => by
    have h1 := hmono r (r + 1) (by omega)
    have hk := Q.p_pos
    have h2 := hge (r + 1) (p - 1)
    rw [show r + 1 + ((p - 1 : ℕ) : ℤ) = r + p by omega, hper] at h2
    omega
  have hn1 : ∀ r, n (r + 1) = n r := fun r => by
    have h1 := hsucc r
    simp only [hq] at h1
    have h2 : (p : ℤ) * (n (r + 1) - n r) = 0 := by linear_combination h1
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast Q.p_pos.ne'
    have := (mul_eq_zero.1 h2).resolve_left hp
    omega
  have hn0 : ∀ r, n r = n 0 := fun r => by
    induction r using Int.induction_on with
    | zero => rfl
    | succ r ih => rw [hn1, ih]
    | pred r ih => rw [← ih, ← hn1 (-r - 1), sub_add_cancel]
  exact ⟨ρ, H, n 0, hG, fun r => by rw [← hn0 r]; exact hn r⟩

/-- In a linearizing coordinate `ψ` the lifts of the rays are moved by one and the same
translation `Λ`. -/
lemma linear {ψ : ℂ → ℂ} {δ : ℂ} (h1 : AnalyticAt ℂ ψ z) (h2 : ψ z = 0) (h3 : HasDerivAt ψ δ z)
    (h3' : δ ≠ 0) (h4 : ∀ᶠ u in 𝓝 z, ψ (G u) = lam * ψ u) :
    ∃ (R : ℝ) (H : ℂ → ℂ) (Λ : ℂ), LogForm ψ z 0 R H ∧ exp Λ = lam ∧ ∀ r, ∀ᶠ s in atBot,
        H (L (r + a) (s + e)) = H (L r s) + Λ := by
  obtain ⟨R, H, hH⟩ := ArcOrder.exists_logForm h1 h2 h3 h3'
  obtain ⟨ρ, J, n, hJ, hn⟩ := Q.shift
  -- a half-plane on which everything is defined
  have hG0 : Tendsto (fun w : ℂ => G (z + exp w) - z) (comap re atBot) (𝓝 0) := by
    have t1 : Tendsto (fun w : ℂ => exp w) (comap re atBot) (𝓝 0) := tendsto_exp_comap_re_atBot
    have t2 : Tendsto (fun w : ℂ => z + exp w) (comap re atBot) (𝓝 z) :=
        by simpa using t1.const_add z
    have t3 := (Q.G_an.continuousAt.tendsto.comp t2).sub_const z
    rwa [Q.G_z, sub_self] at t3
  have hz : Tendsto (fun w : ℂ => z + exp w) (comap re atBot) (𝓝 z) :=
      by simpa using tendsto_exp_comap_re_atBot.const_add z
  have ev : ∀ᶠ w in comap re atBot, w.re < ρ ∧ w.re < R ∧ ‖G (z + exp w) - z‖ < Real.exp R ∧ ψ (G
      (z + exp w)) = lam * ψ (z + exp w) := by
    refine (tendsto_comap.eventually_lt_atBot ρ).and ((tendsto_comap.eventually_lt_atBot R).and
        (Eventually.and ?_ (hz.eventually h4)))
    have := hG0.norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (Real.exp_pos R)
  obtain ⟨t, ht, hts⟩ := ev.exists_mem
  obtain ⟨t', ht', hts'⟩ := mem_comap.1 ht
  obtain ⟨T, hT⟩ := mem_atBot_sets.1 ht'
  have hS : ∀ w : ℂ, w.re < T → w.re < ρ ∧ w.re < R ∧ (J w).re < R ∧ ψ (G (z + exp w)) =
      lam * ψ (z + exp w) := fun w hw => by
    obtain ⟨c1, c2, c3, c4⟩ := hts w (hts' (hT w.re hw.le))
    refine ⟨c1, c2, ?_, c4⟩
    rw [← hJ.eq w c1, norm_exp, Real.exp_lt_exp] at c3
    exact c3
  have hconv : IsPreconnected {w : ℂ | w.re < T} := (convex_halfSpace_re_lt T).isPreconnected
  have hc : ContinuousOn (fun w => H (J w) - H w) {w : ℂ | w.re < T} :=
    (hH.cont.comp (hJ.cont.mono fun w hw => (hS w hw).1) fun w hw => (hS w hw).2.2.1).sub
        (hH.cont.mono fun w hw => (hS w hw).2.1)
  have he : ∀ w ∈ {w : ℂ | w.re < T}, exp (H (J w) - H w) = lam := fun w hw => by
    obtain ⟨c1, c2, c3, c4⟩ := hS w hw
    rw [exp_sub, hH.eq _ c3, hJ.eq _ c1, add_sub_cancel, sub_zero, c4, hH.eq _ c2, sub_zero,
        mul_div_cancel_right₀]
    intro h0
    have := hH.eq _ c2
    rw [h0, sub_zero] at this
    exact exp_ne_zero _ this
  have hw0 : ((T - 1 : ℝ) : ℂ) ∈ {w : ℂ | w.re < T} := by
    change ((T - 1 : ℝ) : ℂ).re < T
    rw [ofReal_re]; linarith
  refine ⟨R, H, H (J (T - 1 : ℝ)) - H (T - 1 : ℝ) - (2 * π * n : ℝ) * I, hH, ?_, fun r => ?_⟩
  · rw [exp_sub, he _ hw0, show ((2 * π * n : ℝ) * I : ℂ) = n * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, div_one]
  · filter_upwards [hn r, (Q.arc r).bot.eventually_lt_atBot T] with s hs hsT
    have c1 := const_of_exp hconv hc he hsT hw0
    rw [hs, Q.L_add, hH.add] at c1
    rw [← c1]; ring

end RayFan

/-- a curve on a left half-line that is shifted by a period extends to the line -/
lemma ext_arc {g : ℝ → ℂ} {E S : ℝ} {ν : ℂ} (hE : 0 < E) (hg : ContinuousOn g (Iic S)) (h : ∀ s,
    s + E ≤ S → g (s + E) = g s + ν) :
    ∃ T : ℝ → ℂ, Continuous T ∧ (∀ s ≤ S, T s = g s) ∧ ∀ s, ∀ k : ℕ, T (s - k * E) =
        T s - k * ν := by
  set κ : ℝ → ℕ := fun s => ⌈(s - S) / E⌉₊ with hκ
  have hκS : ∀ s, s - κ s * E ≤ S := fun s => by
    have := (div_le_iff₀ hE).1 (Nat.le_ceil ((s - S) / E))
    change s - (⌈(s - S) / E⌉₊ : ℝ) * E ≤ S
    linarith
  set T : ℝ → ℂ := fun s => g (s - κ s * E) + κ s * ν with hT
  have step : ∀ s, ∀ k : ℕ, s - k * E ≤ S → ∀ m : ℕ, g (s - (k + m : ℕ) * E) + (k + m : ℕ) * ν =
      g (s - k * E) + k * ν := fun s k hk m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := h (s - (k + (m + 1) : ℕ) * E) (by push_cast; nlinarith [(Nat.cast_nonneg m : (0 :
          ℝ) ≤ m)])
      rw [show s - ((k + (m + 1) : ℕ) : ℝ) * E + E = s - ((k + m : ℕ) : ℝ) * E by push_cast; ring]
          at h1
      rw [h1] at ih
      rw [← ih]; push_cast; ring
  have key : ∀ s, ∀ k : ℕ, s - k * E ≤ S → T s = g (s - k * E) + k * ν := fun s k hk => by
    rcases le_total k (κ s) with h1 | h1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
      simp only [hT]; rw [hm]; exact step s k hk m
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
      simp only [hT]; rw [hm]; exact (step s (κ s) (hκS s) m).symm
  refine ⟨T, continuous_iff_continuousAt.2 fun s => ?_, fun s hs => by simpa using key s 0 (by
      simpa using hs), fun s k => ?_⟩
  · have h1 : ∀ᶠ t in 𝓝 s, T t = g (t - (κ s + 1 : ℕ) * E) + (κ s + 1 : ℕ) * ν := by
      filter_upwards [Iio_mem_nhds (show s < s + E by linarith)] with t ht
      refine key t _ ?_
      have := hκS s
      have : t < s + E := ht
      push_cast; linarith
    refine ContinuousAt.congr ?_ (h1.mono fun _ h => h.symm)
    have h2 : s - (κ s + 1 : ℕ) * E < S := by have := hκS s; push_cast; linarith
    have h3 : ContinuousAt g (s - (κ s + 1 : ℕ) * E) := hg.continuousAt (Iic_mem_nhds h2)
    exact (ContinuousAt.comp (g := g) (f := fun t : ℝ => t - (κ s + 1 : ℕ) * E) h3 (by
        fun_prop)).add continuousAt_const
  · have h1 : s - (κ s + k : ℕ) * E ≤ S := by
      have := hκS s
      have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      push_cast
      nlinarith
    rw [key s _ h1, key (s - k * E) (κ s) (by have := hκS s; have :=
            (Nat.cast_nonneg k : (0 : ℝ) ≤ k); nlinarith),
      show s - k * E - κ s * E = s - (κ s + k : ℕ) * E by push_cast; ring]
    push_cast; ring

end MLC.Annul

namespace MLC.Annul
open MLC.Bound MLC.Lin
open MLC.ArcOrder (Arc Dis Boettcher VertexRays LogForm IsLog)

/-- **The rays are in counterclockwise order around the landing point**, if they are numbered in
the order of their lifts. The rotation number is the shift of the numbers. -/
theorem RayFan.raysCcw {F Θ φ A : ℂ → ℂ} {K U : Set ℂ} {z lam : ℂ} {ρ : ℝ → ℂ} {m p : ℕ} {a : ℤ}
    {e : ℝ} {P L : ℤ → ℝ → ℂ}
    (Q : RayFan F^[m] z lam p a e P L) (D : RayData F Θ φ A K U z lam ρ (fun j => range (P j))
        m p a) : RaysCcw F m p z lam fun j => range (P j) := by
  obtain ⟨χ, hχ⟩ := D.exists_koenigs
  obtain ⟨d1, d2, -⟩ := D.linear hχ
  obtain ⟨h1, h2, h3, h4⟩ := id hχ
  refine ⟨χ, hχ, ?_⟩
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := exists_local_inverse h1 h2 h3 one_ne_zero
  have tψ := p1.tendsto p2
  have tχ := h1.tendsto h2
  have hl0 := Q.lam_ne
  have hlin : ∀ᶠ u in 𝓝 z, ψ (F^[m] u) = lam * ψ u := by
    have tl : Tendsto (fun u => lam * ψ u) (𝓝 z) (𝓝 0) := by simpa using tψ.const_mul lam
    filter_upwards [p5, tψ.eventually h4, tl.eventually p4] with u a1 a2 a3
    rw [a1] at a2
    rw [a2, a3]
  obtain ⟨R, H, Λ, hH, hΛ, hs⟩ := Q.linear p1 p2 p3 (inv_ne_zero one_ne_zero) hlin
  set κ : ℂ := lam ^ p with hκ
  have hκ1 : 1 < ‖κ‖ := by rw [hκ, norm_pow]; exact one_lt_pow₀ Q.lam_gt Q.p_pos.ne'
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (one_pos.trans hκ1)
  have hκi : ‖κ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hκ1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Q.p_pos
  set E : ℝ := p * e with hE
  have hE0 : 0 < E := mul_pos hp0 Q.e_pos
  set ν : ℂ := p * Λ - 2 * π * I * a with hν
  have hexpν : exp ν = κ := by
    rw [hν, exp_sub, exp_natCast_mul, hΛ, show (2 * π * I * a : ℂ) = a * (2 * π * I) by ring,
        exp_int_mul_two_pi_mul_I, div_one]
  have hνre : 0 < ν.re := by
    have := congrArg norm hexpν
    rw [norm_exp] at this
    exact Real.one_lt_exp_iff.1 (this ▸ hκ1)
  -- `p` steps
  have hiter : ∀ k : ℕ, ∀ᶠ s in atBot, H (L (k * a) (s + k * e)) = H (L 0 s) + k * Λ := fun k => by
    induction k with
    | zero => exact Eventually.of_forall fun s => by simp
    | succ k ih =>
      have t : Tendsto (fun s : ℝ => s + k * e) atBot atBot := tendsto_atBot_add_const_right _ _
          tendsto_id
      filter_upwards [ih, t.eventually (hs (k * a))] with s b1 b2
      rw [b1] at b2
      rw [show ((k + 1 : ℕ) : ℤ) * a = k * a + a by push_cast; ring, show s + ((k + 1 : ℕ) : ℝ)
          * e = s + k * e + e by push_cast; ring, b2]
      push_cast; ring
  have hper : ∀ᶠ s in atBot, H (L 0 (s + E)) = H (L 0 s) + ν := by
    filter_upwards [hiter p] with s b1
    have b2 := Q.L_add 0 a (s + E)
    rw [zero_add] at b2
    rw [← hE, b2, hH.add] at b1
    rw [hν]; push_cast at b1 ⊢; linear_combination b1
  -- one curve on the line
  obtain ⟨S, hS⟩ := eventually_atBot.1 (hper.and ((Q.arc 0).bot.eventually_lt_atBot R))
  obtain ⟨T, hTc, hTS, hTk⟩ := ext_arc (g := fun s => H (L 0 s)) (S := S) hE0
    (hH.cont.comp (Q.arc 0).cont.continuousOn fun s hs => (hS s hs).2) fun s hs => (hS s (by
        linarith)).1
  have hTψ : ∀ s ≤ S, exp (T s) = ψ (P 0 s) := fun s hs => by
    rw [hTS s hs, hH.eq _ (hS s hs).2, Q.L_exp, add_sub_cancel, sub_zero]
  have hTexp : ∀ s, ∀ k : ℕ, exp (T (s - k * E)) = κ⁻¹ ^ k * exp (T s) := fun s k => by
    rw [hTk, exp_sub, exp_natCast_mul, hexpν, inv_pow]; field_simp
  have hback : ∀ s, Tendsto (fun k : ℕ => s - k * E) atTop atBot := fun s => by
    have : Tendsto (fun k : ℕ => (k : ℝ) * E) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hE0
    exact tendsto_atBot_add_const_left _ s (tendsto_neg_atTop_atBot.comp this)
  -- the parametrization
  have hPer : Per (fun t => T (-t * E)) ν := ⟨hTc.comp (by fun_prop), hνre, fun t => by
    have := hTk (-t * E) 1
    rw [Nat.cast_one, one_mul, Nat.cast_one, one_mul] at this
    rw [← this]; congr 1; ring⟩
  have hinj : Function.Injective fun t => exp (T (-t * E)) := fun t t' he => by
    have he : exp (T (-t * E)) = exp (T (-t' * E)) := he
    have ev : ∀ s, ∀ᶠ k : ℕ in atTop, s - k * E ≤ S ∧ χ (ψ (P 0 (s - k * E))) = P 0 (s - k * E) :=
        fun s =>
      ((hback s).eventually_le_atBot S).and ((((Q.land 0).comp (hback s)).eventually p5))
    obtain ⟨k, ⟨b1, b2⟩, b3, b4⟩ := ((ev (-t * E)).and (ev (-t' * E))).exists
    have b5 : exp (T (-t * E - k * E)) = exp (T (-t' * E - k * E)) := by rw [hTexp, hTexp, he]
    rw [hTψ _ b1, hTψ _ b3] at b5
    rw [b5, b4] at b2
    have b6 := (Q.dis _ _ _ _ b2).2
    have b7 : (t - t') * E = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 b7).resolve_right hE0.ne')
  have hrange : linRay χ κ (range (P 0)) = range fun t => exp (T (-t * E)) := by
    ext v
    constructor
    · intro hv
      have hv : ∀ᶠ k : ℕ in atTop, χ (κ⁻¹ ^ k * v) ∈ range (P 0) := hv
      have t0 : Tendsto (fun k : ℕ => κ⁻¹ ^ k * v) atTop (𝓝 0) :=
          by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hκi).mul_const v
      obtain ⟨k, ⟨s, b1⟩, b2, b3⟩ := (hv.and ((t0.eventually p4).and ((tχ.comp t0).eventually
          (Q.far S)))).exists
      have b4 := b3 0 s b1
      rw [← b1, ← hTψ s b4.le] at b2
      have b5 := hTexp (s + k * E) k
      rw [add_sub_cancel_right, b2] at b5
      have b6 : v = exp (T (s + k * E)) := mul_left_cancel₀ (pow_ne_zero k (inv_ne_zero hκ0)) b5
      refine ⟨-(s + k * E) / E, ?_⟩
      simp only
      rw [b6]; congr 2; field_simp
    · rintro ⟨t, rfl⟩
      change ∀ᶠ k : ℕ in atTop, χ (κ⁻¹ ^ k * exp (T (-t * E))) ∈ range (P 0)
      filter_upwards [(hback (-t * E)).eventually_le_atBot S, ((Q.land 0).comp (hback (-t *
          E))).eventually p5] with k b1 b2
      simp only [Function.comp] at b2
      rw [← hTexp, hTψ _ b1, b2]
      exact ⟨_, rfl⟩
  obtain ⟨a', u, k, c1, c2, c3, c4, c5⟩ := exists_ccw Q.p_pos Q.cop d1 hl0 d2 hPer hinj hrange hexpν
  -- `u ≡ 1`
  obtain ⟨q, hq⟩ : ∃ q : ℤ, Λ = log lam + q * (2 * π * I) := exp_eq_exp_iff_exists_int.1 (by rw
      [hΛ, exp_log hl0])
  have c6 : (a' : ℂ) = a + p * (k - q) := by
    have h5 : (2 * π * I : ℂ) * (a' - (a + p * (k - q))) = 0 :=
      by rw [hν, hq] at c5; linear_combination c5
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left two_pi_I_ne_zero)
  have c7 : a' = a + p * (k - q) := by exact_mod_cast c6
  have c8 : (p : ℤ) ∣ u - 1 := by
    refine (Q.cop.symm).dvd_of_dvd_mul_right (?_ : (p : ℤ) ∣ (u - 1) * a)
    obtain ⟨r, hr⟩ := c3
    exact ⟨r - u * (k - q), by rw [c7] at hr; linear_combination hr⟩
  obtain ⟨r, hr⟩ := c8
  have hP : ∀ n j : ℤ, P (j + p * n) = P j := fun n j => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [show j + (p : ℤ) * (n + 1) = j + p * n + p by ring, Q.per, ih]
    | pred n ih => rw [← ih, ← Q.per (j + p * (-n - 1))]; congr 1; ring
  have c9 : (fun j => linRay χ κ (range (P (u * j)))) = fun j => linRay χ κ (range (P j)) :=
      funext fun j => by
    rw [show u * j = j + p * (r * j) by linear_combination j * hr, hP]
  rwa [c9] at c4

end MLC.Annul

namespace MLC.Annul
open MLC.Bound MLC.Lin MLC.Harnack
open MLC.ArcOrder (Arc Dis Boettcher VertexRays LogForm IsLog exists_isLog log_tendsto below_or
    exp_shift)

/-! ## 19. The external rays -/

/-- the point with parameter `s` on the external ray of angle `x`, of potential `e^s` -/
noncomputable def ray (Φ : ℂ → ℂ) (x s : ℝ) : ℂ := Φ (exp (Real.exp s + 2 * π * I * x))

lemma norm_ray (x s : ℝ) : ‖exp (Real.exp s + 2 * π * I * x)‖ = Real.exp (Real.exp s) :=
    Crossing.norm_exp_ray _ _

lemma one_lt_ray (x s : ℝ) : 1 < ‖exp (Real.exp s + 2 * π * I * x)‖ :=
    by rw [norm_ray]; exact Real.one_lt_exp_iff.2 (Real.exp_pos _)

section
variable {c : ℂ} {Φ : ℂ → ℂ} (hΦ : Boettcher c Φ)
include hΦ

/-- the points of potential bounded below are not near a point with bounded orbit -/
lemma far_of {z : ℂ} {C : ℝ} (hz : ∀ n, ‖(f c)^[n] z‖ ≤ C) (s₀ : ℝ) : ∀ᶠ u in 𝓝 z, ∀ x s,
    ray Φ x s = u → s < s₀ := by
  have hne : ∀ w : ℂ, 1 < ‖w‖ → Φ w ≠ z := fun w hw h => by
    obtain ⟨n, hn⟩ := hΦ.escape hw C
    rw [h] at hn; exact absurd (hz n) (not_le.2 hn)
  have h1 : ∀ᶠ w in Bornology.cobounded ℂ, 1 / 2 < ‖Φ w / w‖ := by
    have := hΦ.norm.norm
    rw [norm_one] at this
    exact this.eventually_const_lt (by norm_num)
  obtain ⟨R, hR⟩ := (Filter.HasBasis.eventually_iff (Metric.hasBasis_cobounded_compl_closedBall (0
      : ℂ))).1 h1
  set R₁ := max (max R 1) (2 * (‖z‖ + 1)) with hR₁
  set r := Real.exp (Real.exp s₀) with hr
  have hr1 : 1 < r := Real.one_lt_exp_iff.2 (Real.exp_pos _)
  have hA : IsCompact (closedBall (0 : ℂ) R₁ ∩ {w : ℂ | r ≤ ‖w‖}) := (isCompact_closedBall _
      _).inter_right (isClosed_le continuous_const continuous_norm)
  have hAi : IsCompact (Φ '' (closedBall (0 : ℂ) R₁ ∩ {w : ℂ | r ≤ ‖w‖})) :=
      hA.image_of_continuousOn (hΦ.diff.continuousOn.mono fun w hw => hr1.trans_le hw.2)
  have hzA : z ∉ Φ '' (closedBall (0 : ℂ) R₁ ∩ {w : ℂ | r ≤ ‖w‖}) := by
    rintro ⟨w, hw, h⟩; exact hne w (hr1.trans_le hw.2) h
  filter_upwards [hAi.isClosed.isOpen_compl.mem_nhds hzA, ball_mem_nhds z one_pos]
      with u hu hu1 x s hxs
  by_contra hs
  have hs : s₀ ≤ s := not_lt.1 hs
  have h2 : r ≤ ‖exp (Real.exp s + 2 * π * I * x)‖ :=
    by rw [norm_ray]; exact Real.exp_le_exp.2 (Real.exp_le_exp.2 hs)
  by_cases h3 : exp (Real.exp s + 2 * π * I * x) ∈ closedBall (0 : ℂ) R₁
  · exact hu ⟨_, ⟨h3, h2⟩, hxs⟩
  · set w := exp (Real.exp s + 2 * π * I * x) with hw
    have h4 : R₁ < ‖w‖ := by rw [mem_closedBall_zero_iff] at h3; exact not_le.1 h3
    have h5 : w ∈ (closedBall (0 : ℂ) R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact ((le_max_left _ _).trans
          (le_max_left _ _)).trans_lt h4
    have h6 := hR.2 h5
    rw [norm_div, lt_div_iff₀ (one_pos.trans (hr1.trans_le h2))] at h6
    have h7 : Φ w = u := hxs
    rw [h7] at h6
    rw [mem_ball_iff_norm] at hu1
    have h8 := norm_sub_norm_le u z
    have h9 := (le_max_right (max R 1) (2 * (‖z‖ + 1))).trans_lt h4
    linarith

/-- **The rays that land at a repelling fixed point of `f_c^N` form a fan.** The numbers are those
of the angles; the order of the lifts is found at the other end of the rays, at `∞`. -/
theorem fan_of_rays {N p : ℕ} {a : ℤ} {z lam : ℂ} {th : ℤ → ℝ} (hp : 0 < p) (hcop : IsCoprime a (p
    : ℤ)) (hN : 0 < N) (hz : (f c)^[N] z = z)
    (hd : HasDerivAt (f c)^[N] lam z) (hl : 1 < ‖lam‖) (hR : VertexRays p N a z Φ th) : ∃ L,
        RayFan (f c)^[N] z lam p a (N * Real.log 2) (fun r => ray Φ (th r)) L := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n, ‖(f c)^[n] z‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((Finset.range N).image fun i => ‖(f c)^[i] z‖).bddAbove
    refine ⟨C, fun n => hC ?_⟩
    have h1 : (f c)^[n] z = (f c)^[n % N] z := by
      conv_lhs => rw [← Nat.mod_add_div n N, Function.iterate_add_apply, Function.iterate_mul,
          Function.iterate_fixed hz]
    rw [h1]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem (fun i => ‖(f c)^[i] z‖) (Finset.mem_range.2
        (Nat.mod_lt _ hN)))
  set W : ℤ → ℝ → ℂ := fun r s => exp (Real.exp s + 2 * π * I * th r) with hW
  have hWn : ∀ r s, ‖W r s‖ = Real.exp (Real.exp s) := fun r s => Crossing.norm_exp_ray _ _
  have hW1 : ∀ r s, 1 < ‖W r s‖ := fun r s => by rw [hWn]; exact Real.one_lt_exp_iff.2 (Real.exp_pos
    _)
  have hWc : ∀ r, Continuous (W r) := fun r => by
    refine continuous_exp.comp ((continuous_ofReal.comp Real.continuous_exp).add continuous_const)
  have hne_v : ∀ r s, Φ (W r s) ≠ z := fun r s h => by
    obtain ⟨n, hn⟩ := hΦ.escape (hW1 r s) C
    rw [h] at hn
    exact absurd (hC _) (not_le.2 hn)
  have hcΦ : ∀ r, Continuous fun s => Φ (W r s) := fun r =>
    continuousOn_univ.1 (hΦ.diff.continuousOn.comp (hWc r).continuousOn fun s _ => hW1 r s)
  have hland : ∀ r, Tendsto (fun s => Φ (W r s)) atBot (𝓝 z) := fun r =>
    (hR.land r).comp (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot, Eventually.of_forall fun s
        => Real.exp_pos s⟩)
  have h1 : ∀ r, ∃ R : ℝ → ℂ, IsLog z (fun s => Φ (W r s)) R ∧ Tendsto (fun s => R s - (Real.exp s
      + 2 * π * I * th r)) atTop (𝓝 0) := fun r => by
    obtain ⟨M, hM⟩ := exists_isLog (hcΦ r) (hne_v r) (hland r)
    have hinf : Tendsto (W r) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp only [hWn]; exact Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop
    have h2 : Tendsto (fun s => exp (M s - (Real.exp s + 2 * π * I * th r))) atTop (𝓝 1) := by
      have h3 := (hΦ.norm.comp hinf).sub ((tendsto_inv₀_cobounded.comp hinf).const_mul z)
      rw [mul_zero, sub_zero] at h3
      refine h3.congr fun s => ?_
      rw [exp_sub, hM.eq, sub_div]; rfl
    obtain ⟨l, hl, h4⟩ := log_tendsto (M := fun s => M s - (Real.exp s + 2 * π * I * th r))
        (hM.arc.cont.sub ((continuous_ofReal.comp Real.continuous_exp).add continuous_const))
        one_ne_zero h2
    obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 hl
    refine ⟨_, hM.add (-n), ?_⟩
    have h5 := h4.sub_const (n * (2 * π * I))
    rw [sub_self] at h5
    refine h5.congr fun s => ?_
    push_cast; ring
  choose R hRl hRt using h1
  have hth : ∀ r n : ℤ, th (r + p * n) = th r + n := fun r n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [show r + (p : ℤ) * (n + 1) = r + p * n + p by ring,
        hR.per, ih]; push_cast; ring
    | pred n ih =>
      have := hR.per (r + p * (-n - 1))
      rw [show r + (p : ℤ) * (-n - 1) + p = r + p * (-n) by ring, ih] at this
      push_cast at this ⊢; linarith
  have hWp : ∀ r n : ℤ, W (r + p * n) = W r := fun r n => funext fun s => by
    simp only [hW]; rw [hth, exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
  have hRp : ∀ r (n : ℤ) s, R (r + p * n) s = R r s + (2 * π * n : ℝ) * I := by
    intro r n
    obtain ⟨m, hm⟩ := (hRl r).unique (by have := hRl (r + p * n); rwa [hWp] at this)
    have h3 := (hRt (r + p * n)).sub (hRt r)
    rw [sub_zero, hm] at h3
    have h4 : Tendsto (fun _ : ℝ => ((2 * π * m : ℝ) * I - 2 * π * I * n : ℂ)) atTop (𝓝 0) :=
        h3.congr fun s => by
      rw [hth]; push_cast; ring
    have h5 := tendsto_nhds_unique tendsto_const_nhds h4
    have h6 : (m : ℂ) = n := by
      have : (2 * π * I : ℂ) * (m - n) = 0 := by rw [← h5]; push_cast; ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two_pi_I_ne_zero)
    have h7 : m = n := by exact_mod_cast h6
    intro s; rw [hm, h7]
  have hdis : ∀ r r' s t, Φ (W r s) = Φ (W r' t) → (∃ n : ℤ, r = r' + p * n) ∧ s = t :=
      fun r r' s t h2 => by
    have h3 := hΦ.inj (hW1 r s) (hW1 r' t) h2
    have h4 := congrArg norm h3
    rw [hWn, hWn] at h4
    have hst : s = t := Real.exp_injective (Real.exp_injective h4)
    subst hst
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
    have h5 : (2 * π * I : ℂ) * (th r - th r' - n) = 0 := by linear_combination hn
    have h6 := (mul_eq_zero.1 h5).resolve_left two_pi_I_ne_zero
    have h7 : th r = th r' + n := by
      have : ((th r - th r' - n : ℝ) : ℂ) = 0 := by push_cast; exact h6
      have := ofReal_eq_zero.1 this; linarith
    exact ⟨⟨n, hR.mono.injective (by rw [h7, hth])⟩, rfl⟩
  have hRd : ∀ r r', r ≠ r' → Dis (R r) (R r') := fun r r' hne s t h => by
    have h2 := congrArg exp h
    rw [(hRl r).eq, (hRl r').eq, sub_left_inj] at h2
    obtain ⟨⟨n, h8⟩, rfl⟩ := hdis _ _ _ _ h2
    rw [h8, hRp] at h
    have h9 := int_eq_zero_of_two_pi_im h
    exact hne (by rw [h8, h9]; ring)
  have hre : ∀ r, Tendsto (fun s => (R r s).re) atTop atTop := fun r => by
    have h2 := (continuous_re.tendsto _).comp (hRt r)
    refine (h2.add_atTop Real.tendsto_exp_atTop).congr fun s => ?_
    have h3 : (Real.exp s + 2 * π * I * th r : ℂ).re = Real.exp s := by rw [add_re, ofReal_re]; simp
    rw [Function.comp_apply, sub_re, h3, sub_add_cancel]
  have him : ∀ r, Tendsto (fun s => (R r s).im) atTop (𝓝 (2 * π * th r)) := fun r => by
    have h2 := ((continuous_im.tendsto _).comp (hRt r)).add_const (2 * π * th r)
    rw [zero_im, zero_add] at h2
    refine h2.congr fun s => ?_
    simp
  refine ⟨R, ?_⟩
  exact {
    p_pos := hp
    cop := hcop
    e_pos := mul_pos (by exact_mod_cast hN) (Real.log_pos one_lt_two)
    G_an := (MLC.Pseudo.f_iter_diff c N).analyticAt z
    G_z := hz
    G_d := hd
    lam_gt := hl
    cont := hcΦ
    land := hland
    dis := hdis
    per := fun r => by
      have := hWp r 1
      rw [mul_one] at this
      funext s; exact congrArg Φ (congrFun this s)
    dyn := fun r s => by
      change (f c)^[N] (Φ (W r s)) = Φ (W (r + a) (s + N * Real.log 2))
      rw [hΦ.iter N _ (hW1 r s)]
      congr 1
      obtain ⟨m, hm⟩ := hR.rot r
      simp only [hW]
      rw [← exp_natCast_mul, exp_eq_exp_iff_exists_int, exp_shift]
      have hm' : (2 : ℂ) ^ N * th r = th (r + a) + m := by exact_mod_cast hm
      exact ⟨m, by push_cast; linear_combination (2 * π * I : ℂ) * hm'⟩
    far := fun s₀ => (far_of hΦ hC s₀).mono fun u hu r s h => hu _ s h
    arc := fun r => (hRl r).arc
    L_exp := fun r s => (hRl r).eq s
    L_per := fun r s => by have := hRp r 1 s; rwa [mul_one, Int.cast_one, mul_one] at this
    L_succ := fun r => by
      have hd := hRd r (r + 1) (by omega)
      rcases below_or (hRl r).arc (hRl (r + 1)).arc hd with h | h
      · exact h
      · have := h.le_end (hRl _).arc (hRl _).arc hd.symm (fun s => by
          filter_upwards [(hre r).eventually_gt_atTop (R r s).re, (hre r).eventually_gt_atTop (R
              (r + 1) s).re, (hre (r + 1)).eventually_gt_atTop (R r s).re,
            (hre (r + 1)).eventually_gt_atTop (R (r + 1) s).re] with t a1 a2 a3 a4 using ⟨a4, a3,
                a2, a1⟩) (him _) (him _)
        have h2 := hR.mono (lt_add_one r)
        have h3 := le_of_mul_le_mul_left this Real.two_pi_pos
        linarith }

end

/-! ## 20. `RayData` -/

/-- near `z` the map permutes the rays -/
lemma RayFan.perm {G : ℂ → ℂ} {z lam : ℂ} {p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ}
    (Q : RayFan G z lam p a e P L) (j : ℤ) :
    ∀ᶠ u in 𝓝 z, (u ∈ range (P j) ↔ G u ∈ range (P (j + a))) := by
  obtain ⟨g, -, -, -, h1, -⟩ := exists_local_inverse Q.G_an Q.G_z Q.G_d Q.lam_ne
  obtain ⟨S, hS⟩ := eventually_atBot.1 ((Q.land j).eventually h1)
  have t : Tendsto G (𝓝 z) (𝓝 z) := by have := Q.G_an.continuousAt.tendsto; rwa [Q.G_z] at this
  filter_upwards [h1, t.eventually (Q.far (S + e))] with u hu hf
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s + e, (Q.dyn _ _).symm⟩
  · rintro ⟨s, hs⟩
    have h2 := hf _ _ hs
    refine ⟨s - e, ?_⟩
    have h3 : G (P j (s - e)) = G u := by rw [Q.dyn, sub_add_cancel, hs]
    rw [← hS (s - e) (by linarith), h3, hu]

lemma RayFan.iter {G : ℂ → ℂ} {z lam : ℂ} {p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ}
    (Q : RayFan G z lam p a e P L) (k : ℕ) (r : ℤ) (s : ℝ) :
    G^[k] (P r s) = P (r + k * a) (s + k * e) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Q.dyn]; congr 1 <;> push_cast <;> ring

lemma RayFan.per_int {G : ℂ → ℂ} {z lam : ℂ} {p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ}
    (Q : RayFan G z lam p a e P L) (n j : ℤ) : P (j + p * n) = P j := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show j + (p : ℤ) * (n + 1) = j + p * n + p by ring, Q.per, ih]
  | pred n ih => rw [← ih, ← Q.per (j + p * (-n - 1))]; congr 1; ring

variable {F φ Θ A B : ℂ → ℂ} {K D D' : Set ℂ} {ρ c' : ℝ} {d : ℕ}

/-- **The hypotheses of Proposition 3.7** for the return map `F`, its exterior map and circle map,
and a fan of rays at a fixed point of `F^m` in `K`. -/
theorem rayData (Y : Dyn F K D D') (X : Ext K φ Θ) (C : Circ F K φ Θ A B ρ c' d) (hs : Wn K Θ ρ ⊆
    D') {z lam : ℂ} {m p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ}
    (Q : RayFan F^[m] z lam p a e P L) (hzK : z ∈ K) (hout : ∀ s, P 0 s ∉ K) :
    RayData F Θ φ A K (Wn K Θ ρ) z lam (fun t => P 0 (-t * (p * e))) (fun j => range (P j))
        m p a := by
  have hE : 0 < p * e := mul_pos (by exact_mod_cast Q.p_pos) Q.e_pos
  exact {
    F_diff := Y.F_diff
    U_open := X.isOpen_Wn C.ρ_pos
    K_sub := sub_Wn _
    K_inv := Y.K_inv
    K_back := fun u hu h => Y.K_back u (hs hu) h
    φ_diff := X.φ_diff
    φ_notMem := X.φ_notMem
    φ_bdd := by
      obtain ⟨B', hB'⟩ := X.bdd 2
      exact ⟨B', fun w h1 h2 => hB' w h1 h2⟩
    φ_inf := X.φ_inf
    Θ_norm := X.Θ_norm
    Θ_φ := X.Θ_φ
    φ_Θ := X.φ_Θ
    conj := fun u hu => by
      obtain ⟨ζ, h1, h2, h3⟩ := X.exists_log_coord hu.2
      have h4 : ζ.re < ρ := by rw [← X.mem_Wn h1, h2]; exact hu.1
      rw [← h3, C.A_exp ζ (by rw [abs_of_pos h1]; exact h4), C.exp_B ζ ⟨h1, h4⟩, h2]
    A_an := fun w hw => C.A_an hw
    A_circle := fun w hw => C.A_circle hw
    A_exp := C.expands X Y hs
    z_mem := hzK
    z_fix := Q.G_z
    z_deriv := Q.G_d
    lam_gt := Q.lam_gt
    p_pos := Q.p_pos
    coprime := Q.cop
    R_per := fun j => by simp only [Q.per]
    R_disj := fun i j hij => by
      rw [Set.disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨t, h⟩
      obtain ⟨⟨n, hn⟩, -⟩ := Q.dis _ _ _ _ h.symm
      exact hij ⟨n, by rw [hn]; ring⟩
    R_perm := Q.perm
    ρ_cont := ((Q.cont 0).comp (by fun_prop)).continuousOn
    ρ_inj := fun t _ t' _ h => by
      have h1 := (Q.dis _ _ _ _ h).2
      have h2 := mul_right_cancel₀ hE.ne' h1
      exact neg_injective h2
    ρ_out := fun t _ => hout _
    ρ_ray := fun t _ => ⟨_, rfl⟩
    ρ_dyn := fun t _ => by
      rw [Function.iterate_mul, Q.iter, zero_add, show (p : ℤ) * a = 0 + p * a by ring, Q.per_int]
      congr 1; ring
    ρ_land := (Q.land 0).comp ((tendsto_neg_atTop_atBot).atBot_mul_const hE)
    ρ_germ := fun T => by
      filter_upwards [Q.far (-T * (p * e))] with u hu
      rintro ⟨s, h⟩
      have h1 := hu 0 s h
      refine ⟨-s / (p * e), ?_, ?_⟩
      · change T ≤ _
        rw [le_div_iff₀ hE]; linarith
      · rw [← h, neg_div, neg_neg, div_mul_cancel₀ _ hE.ne'] }

end MLC.Annul

namespace MLC.Annul
open MLC.Bound MLC.Harnack MLC.Pseudo MLC.ArmLoop
open MLC.ArcOrder (Boettcher VertexRays)

/-! ## 21. `SmallJulia` -/

lemma bdd_orbit {c : ℂ} {n : ℕ} {K : Set ℂ} (hn : 0 < n) (hK : IsCompact K) (hKi : ∀ u ∈ K,
    (f c)^[n] u ∈ K) : ∃ C : ℝ, ∀ u ∈ K, ∀ k, ‖(f c)^[k] u‖ ≤ C := by
  have h1 : ∀ i, ∃ C : ℝ, ∀ u ∈ K, ‖(f c)^[i] u‖ ≤ C := fun i => hK.exists_bound_of_continuousOn
      (f_iter_diff c i).continuous.continuousOn
  choose C hC using h1
  obtain ⟨C', hC'⟩ := ((Finset.range n).image C).bddAbove
  have h2 : ∀ (q : ℕ) (u : ℂ), u ∈ K → (f c)^[n * q] u ∈ K := fun q => by
    induction q with
    | zero => intro u hu; simpa using hu
    | succ q ih => intro u hu; rw [Nat.mul_succ, Function.iterate_add_apply]; exact ih _ (hKi u hu)
  refine ⟨C', fun u hu k => ?_⟩
  rw [← Nat.mod_add_div k n, Function.iterate_add_apply]
  exact (hC (k % n) _ (h2 _ u hu)).trans (hC' (Finset.mem_coe.2 (Finset.mem_image_of_mem C
      (Finset.mem_range.2 (Nat.mod_lt _ hn)))))

/-- **[Jas26b, Proposition 3.1] in the form in which Section 3 uses it.** Let `fⁿ : U' → U` be a
quadratic-like restriction with filled Julia set `K₀ ∋ 0` whose phases meet only in repelling
fixed points, and
let `p` rays land at `f(z₀)`, `z₀ ∈ K₀` a repelling fixed point of `(fⁿ)^m`, with rotation number
`a/p`. Then the small filled Julia set `K = f(K₀)` at the critical value has all the properties
`SmallJulia`, with the loop length `loopLen K {z₂, …, z_n}` of Definition 3.2. -/
theorem smallJulia_of (hU : MLC.FinOrb.CuspUniformization) (hS : Schoenflies) (hJI : JordanIndex)
    (hR : ExtRiemann) {c : ℂ} {n m p : ℕ} {a : ℤ} {U' U K₀ : Set ℂ} {Φ : ℂ → ℂ} {th : ℤ → ℝ}
    {z₀ μ : ℂ} (H : QuadLike (f c)^[n] U' U K₀) (hn : 0 < n) (hm : 0 < m) (h0 : (0 : ℂ) ∈ K₀)
    (hmeet : ∀ i < n, ∀ j < n, i ≠ j → ∀ x ∈ (f c)^[i] '' K₀ ∩ (f c)^[j] '' K₀, (f c)^[n] x =
        x ∧ 1 < ‖deriv (f c)^[n] x‖)
    (hΦ : Boettcher c Φ) (hz : z₀ ∈ K₀) (hfix : (f c)^[n * m] z₀ = z₀) (hmul : deriv (f c)^[n * m]
        z₀ = μ) (hμ : 1 < ‖μ‖) (hp : 0 < p) (hcop : IsCoprime a (p : ℤ))
    (hV : VertexRays p (n * m) a (f c z₀) Φ th) : SmallJulia (quad c n) m p a μ (loopLen (f c ''
        K₀) (crits c n)) := by
  have hF : (fun z => (quad c n).eval z) = (f c)^[n] := funext fun z => quad_eval c n z
  have Y := dyn_of_quadLike H hn h0
  have hdis := disjoint_crits H hn h0 hmeet
  obtain ⟨φ, Θ, X⟩ := hR _ Y.isCompact_K Y.conn Y.full Y.nontriv
  obtain ⟨A, B, ρ, c', d, C, hs⟩ := exists_circ Y X
  obtain ⟨V, V', hVo, hKV, hRet⟩ := return_of_circ (P := quad c n) (E := crits c n)
      (by rw [hF]; exact Y) X (by rw [hF]; exact C) hs (crit_values h0)
  have hL := loopBound hU hS hJI hR Y.isCompact_K Y.conn Y.full Y.nontriv X (crits_finite c n)
      hdis hVo hKV
  have hfix' : (f c)^[n * m] (f c z₀) = f c z₀ := by rw [iter_comm, hfix]
  have hmul' : HasDerivAt (f c)^[n * m] μ (f c z₀) := by
    have h1 := MLC.AMap.m_iter hfix 1
    rw [Function.iterate_one] at h1
    have h2 : deriv (f c)^[n * m] (f c z₀) = μ := h1.trans hmul
    rw [← h2]; exact ((f_iter_diff c (n * m)) _).hasDerivAt
  obtain ⟨L, Q⟩ := fan_of_rays hΦ hp hcop (Nat.mul_pos hn hm) hfix' hmul' hμ hV
  rw [Function.iterate_mul] at Q
  obtain ⟨M, hM⟩ := bdd_orbit hn Y.isCompact_K Y.K_inv
  have hout : ∀ s, ray Φ (th 0) s ∉ f c '' K₀ := fun s hsK => by
    obtain ⟨k, hk⟩ := hΦ.escape (one_lt_ray (th 0) s) M
    exact absurd (hM _ hsK k) (not_le.2 hk)
  have D := rayData Y X C hs Q ⟨z₀, hz, rfl⟩ hout
  have R' := Q.raysCcw D
  rw [← hF] at D R'
  exact ⟨f c '' K₀, crits c n, V, V', Wn (f c '' K₀) Θ ρ, Θ, φ, A, B, ρ, f c z₀, fun t => ray Φ
      (th 0) (-t * (p * ((n * m : ℕ) * Real.log 2))), fun j => range (ray Φ (th j)),
    hRet, hL, D, R'⟩

end MLC.Annul
