/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerPlaneContinuum
public import LeanPool.TopologyByExample.Theorems.MillerBoundaries
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Global connected-separator criterion for compact planar subsets

A compact subset of the complex plane fails to separate two points outside it if and only
if the ratio `(z - a) / (z - b)` admits a continuous complex logarithm on it. Consequently,
any compact planar separator of two points has a connected component that already separates
those two points. For any compact planar set `K` (in particular `MillerPlane.carrier`), a
subset `S ⊆ K` that meets every closed connected planar set whose trace separates `K` is
necessarily preconnected.

This file was written by Gemini (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Filter Metric unitInterval

namespace TopologyByExample.MillerPlane

/-- Two points outside a plane set are separated by it if they lie in disjoint open
sets covering its complement. -/
def SeparatesPoints (F : Set ℂ) (a b : ℂ) : Prop :=
  ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = Fᶜ ∧ a ∈ U ∧ b ∈ V

/-- Tietze extension for complex-valued continuous functions on closed subsets of normal spaces. -/
theorem exists_restrict_eq_complex {X : Type*} [TopologicalSpace X] [T4Space X]
    {s : Set X} (hs : IsClosed s) (f : C(s, ℂ)) :
    ∃ g : C(X, ℂ), ∀ x : s, g x = f x := by
  obtain ⟨gre, hgre⟩ := ContinuousMap.exists_restrict_eq hs
    ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  obtain ⟨gim, hgim⟩ := ContinuousMap.exists_restrict_eq hs
    ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
  refine ⟨⟨fun x ↦ (gre x : ℂ) + (gim x : ℂ) * Complex.I, by fun_prop⟩, fun x ↦ ?_⟩
  have h1 : gre x = (f x).re := congrFun (congrArg DFunLike.coe hgre) x
  have h2 : gim x = (f x).im := congrFun (congrArg DFunLike.coe hgim) x
  change (gre x : ℂ) + (gim x : ℂ) * Complex.I = f x
  rw [h1, h2, Complex.re_add_im]

/-- Points in the open unit disk around `1` lie in the slit plane. -/
theorem mem_slitPlane_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  left
  have hre : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (w - 1)
  linarith [(abs_le.mp (hre.trans hw.le)).1, abs_lt.mp (hre.trans_lt hw)]

/-- Points in the open unit disk around `1` are nonzero. -/
theorem ne_zero_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) : w ≠ 0 := by
  intro h
  subst h
  norm_num at hw

/-- Continuous complex logarithms transport across a nowhere-vanishing homotopy on a
compact metric space. -/
theorem exists_continuous_log_homotopy {X : Type*} [MetricSpace X] [CompactSpace X]
    (H : C(X × I, ℂ)) (hH : ∀ p, H p ≠ 0)
    (g₁ : C(X, ℂ)) (hg₁ : ∀ x, Complex.exp (g₁ x) = H (x, 1)) :
    ∃ g₀ : C(X, ℂ), ∀ x, Complex.exp (g₀ x) = H (x, 0) := by
  by_cases hX : IsEmpty X
  · exact ⟨g₁, fun x ↦ isEmptyElim x⟩
  have : Nonempty X := not_isEmpty_iff.mp hX
  obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X × I))
    (continuous_norm.comp H.continuous).continuousOn
  set m : ℝ := ‖H p₀‖
  have hm : 0 < m := norm_pos_iff.mpr (hH p₀)
  have huc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
  obtain ⟨δ, hδ, hδH⟩ := Metric.uniformContinuous_iff.mp huc m hm
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let step : ∀ k ≤ n, I := fun k hk ↦ ⟨(k : ℝ) / (n : ℝ), by
    constructor
    · positivity
    · exact (div_le_one hn_pos).mpr (by exact_mod_cast hk)⟩
  have hrec : ∀ j (hj : j ≤ n),
      ∃ g : C(X, ℂ), ∀ x, Complex.exp (g x) = H (x, step (n - j) (Nat.sub_le n j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨g₁, fun x ↦ ?_⟩
      have hstep : step (n - 0) (Nat.sub_le n 0) = 1 := by
        apply Subtype.ext
        simp [step]
      rw [hstep]
      exact hg₁ x
    | succ j ih =>
      intro hj
      obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hj)
      set k := n - (j + 1)
      have hk : k ≤ n := Nat.sub_le n (j + 1)
      have hk1 : k + 1 = n - j := by omega
      have hratio : ∀ x : X,
          ‖H (x, step k hk) / H (x, step (n - j) (Nat.sub_le n j)) - 1‖ < 1 := by
        intro x
        have hdist : dist (x, step k hk) (x, step (n - j) (Nat.sub_le n j)) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          change |(k : ℝ) / (n : ℝ) - ((n - j : ℕ) : ℝ) / (n : ℝ)| < δ
          have hsub : (k : ℝ) / (n : ℝ) - ((n - j : ℕ) : ℝ) / (n : ℝ) = - (1 / (n : ℝ)) := by
            have hcast : ((n - j : ℕ) : ℝ) = (k : ℝ) + 1 := by
              rw [← hk1]
              push_cast
              ring
            rw [hcast]
            field_simp [hn_pos.ne']
            ring
          rw [hsub, abs_neg, abs_of_pos (one_div_pos.mpr hn_pos)]
          simpa [n] using hN
        have hHdist : ‖H (x, step k hk) - H (x, step (n - j) (Nat.sub_le n j))‖ < m := by
          simpa [dist_eq_norm] using hδH hdist
        have hden : m ≤ ‖H (x, step (n - j) (Nat.sub_le n j))‖ :=
          hp₀ (mem_univ (x, step (n - j) (Nat.sub_le n j)))
        have hne : H (x, step (n - j) (Nat.sub_le n j)) ≠ 0 := hH _
        have heq : H (x, step k hk) / H (x, step (n - j) (Nat.sub_le n j)) - 1 =
            (H (x, step k hk) - H (x, step (n - j) (Nat.sub_le n j))) /
              H (x, step (n - j) (Nat.sub_le n j)) := by
          field_simp [hne]
        rw [heq, norm_div]
        exact (div_lt_one (hm.trans_le hden)).mpr (hHdist.trans_le hden)
      let f : X → ℂ := fun x ↦ H (x, step k hk) / H (x, step (n - j) (Nat.sub_le n j))
      have hf_cont : Continuous f := by
        apply Continuous.div
        · exact H.continuous.comp (continuous_id.prodMk continuous_const)
        · exact H.continuous.comp (continuous_id.prodMk continuous_const)
        · intro x
          exact hH _
      have hlog_cont : Continuous (fun x ↦ Complex.log (f x)) := by
        rw [continuous_iff_continuousAt]
        intro x
        exact ContinuousAt.comp (g := Complex.log) (f := f)
          (continuousAt_clog (mem_slitPlane_of_norm_sub_one_lt_one (hratio x)))
          hf_cont.continuousAt
      refine ⟨⟨fun x ↦ g x + Complex.log (f x), g.continuous.add hlog_cont⟩, fun x ↦ ?_⟩
      change Complex.exp (g x + Complex.log (f x)) = H (x, step k hk)
      rw [Complex.exp_add, hg x,
        Complex.exp_log (ne_zero_of_norm_sub_one_lt_one (hratio x))]
      exact mul_div_cancel₀ _ (hH _)
  obtain ⟨g₀, hg₀⟩ := hrec n le_rfl
  refine ⟨g₀, fun x ↦ ?_⟩
  have hstep0 : step (n - n) (Nat.sub_le n n) = 0 := by
    apply Subtype.ext
    simp [step]
  rw [← hstep0]
  exact hg₀ x

/-- The identity inclusion of the complex unit circle has no continuous logarithm. -/
theorem not_exists_continuous_log_circle :
    ¬ ∃ g : C(Circle, ℂ), ∀ z : Circle, Complex.exp (g z) = (z : ℂ) := by
  rintro ⟨g, hg⟩
  let φ : ℝ → ℂ := fun t ↦ g (Circle.exp t)
  have hφ : Continuous φ := g.continuous.comp Circle.exp.continuous
  let u : ℝ → ℝ := fun t ↦ ((φ t).im - t) / (2 * Real.pi)
  have hu : Continuous u := by
    unfold u
    fun_prop
  have hu_int : ∀ t : ℝ, ∃ k : ℤ, u t = (k : ℝ) := by
    intro t
    have hexp : Complex.exp (φ t - (t : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_sub, hg (Circle.exp t)]
      change Complex.exp ((t : ℂ) * Complex.I) / Complex.exp ((t : ℂ) * Complex.I) = 1
      exact div_self (Complex.exp_ne_zero _)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.intCast_re, Complex.intCast_im, mul_one, zero_mul, mul_zero, add_zero,
      sub_zero] at him
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    dsimp [u]
    rw [him]
    field_simp [hpi]
  have hu_eq : u 0 = u (2 * Real.pi) := by
    by_contra hne
    obtain ⟨k₀, hk₀⟩ := hu_int 0
    obtain ⟨k₁, hk₁⟩ := hu_int (2 * Real.pi)
    have hpi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmid_mem : (k₀ : ℝ) + 1 / 2 ∈ Icc (u 0) (u (2 * Real.pi)) := by
        rw [hk₀, hk₁] at hlt ⊢
        have hklt : k₀ < k₁ := Int.cast_lt.mp hlt
        have hkle : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hklt
        constructor <;> linarith
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc hpi_nonneg hu.continuousOn hmid_mem
      obtain ⟨k, hk⟩ := hu_int t
      rw [hk] at ht
      have hgt' : (k₀ : ℝ) < (k : ℝ) := by linarith
      have hlt' : (k : ℝ) < (k₀ : ℝ) + 1 := by linarith
      have hk1 : k₀ + 1 ≤ k := Int.add_one_le_iff.mpr (Int.cast_lt.mp hgt')
      have hk2 : k < k₀ + 1 := Int.cast_lt.mp (by exact_mod_cast hlt')
      omega
    · have hmid_mem : (k₁ : ℝ) + 1 / 2 ∈ Icc (u (2 * Real.pi)) (u 0) := by
        rw [hk₀, hk₁] at hgt ⊢
        have hklt : k₁ < k₀ := Int.cast_lt.mp hgt
        have hkle : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hklt
        constructor <;> linarith
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hpi_nonneg hu.continuousOn hmid_mem
      obtain ⟨k, hk⟩ := hu_int t
      rw [hk] at ht
      have hgt' : (k₁ : ℝ) < (k : ℝ) := by linarith
      have hlt' : (k : ℝ) < (k₁ : ℝ) + 1 := by linarith
      have hk1 : k₁ + 1 ≤ k := Int.add_one_le_iff.mpr (Int.cast_lt.mp hgt')
      have hk2 : k < k₁ + 1 := Int.cast_lt.mp (by exact_mod_cast hlt')
      omega
  have hφ_eq : φ (2 * Real.pi) = φ 0 := by
    dsimp [φ]
    congr 1
    apply Subtype.ext
    change Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I)
    push_cast
    simp [Complex.exp_two_pi_mul_I]
  dsimp [u] at hu_eq
  rw [hφ_eq] at hu_eq
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have h0 : (φ 0).im - 0 = (φ 0).im - 2 * Real.pi := by
    exact (div_left_inj₀ hpi).mp hu_eq
  linarith [Real.pi_pos]

/-- If a closed planar set does not separate two points outside it, they are joined by
a path in its complement. -/
theorem exists_path_compl_of_not_separatesPoints {F : Set ℂ} (hFc : IsClosed F)
    {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F) (hnot : ¬SeparatesPoints F a b) :
    ∃ γ : Path a b, ∀ t : I, γ t ∉ F := by
  let W : Set ℂ := connectedComponentIn Fᶜ a
  have hWopen : IsOpen W := hFc.isOpen_compl.connectedComponentIn
  have hWsub : W ⊆ Fᶜ := connectedComponentIn_subset Fᶜ a
  have haW : a ∈ W := mem_connectedComponentIn ha
  have hVopen : IsOpen (Fᶜ \ W) := by
    have hWcl : IsClosed ((Subtype.val : ↥Fᶜ → ℂ) ⁻¹' W) := by
      have ha' : a ∈ Fᶜ := ha
      have heq : (Subtype.val : ↥Fᶜ → ℂ) ⁻¹' W = connectedComponent (⟨a, ha⟩ : ↥Fᶜ) := by
        ext ⟨z, hz⟩
        change z ∈ connectedComponentIn Fᶜ a ↔ (⟨z, hz⟩ : ↥Fᶜ) ∈ connectedComponent ⟨a, ha⟩
        rw [connectedComponentIn_eq_image ha']
        constructor
        · rintro ⟨w, hw, hweq⟩
          have : (⟨z, hz⟩ : ↥Fᶜ) = w := Subtype.ext hweq.symm
          exact this ▸ hw
        · intro hz'
          exact ⟨⟨z, hz⟩, hz', rfl⟩
      rw [heq]
      exact isClosed_connectedComponent
    have hcomp_open : IsOpen ((Subtype.val : ↥Fᶜ → ℂ) ⁻¹' (Fᶜ \ W)) := by
      have heq : (Subtype.val : ↥Fᶜ → ℂ) ⁻¹' (Fᶜ \ W) = ((Subtype.val : ↥Fᶜ → ℂ) ⁻¹' W)ᶜ := by
        ext ⟨z, hz⟩
        simp
      rw [heq]
      exact hWcl.isOpen_compl
    have him : Subtype.val '' ((Subtype.val : ↥Fᶜ → ℂ) ⁻¹' (Fᶜ \ W)) = Fᶜ \ W := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr sdiff_subset]
    rw [← him]
    exact hFc.isOpen_compl.isOpenMap_subtype_val _ hcomp_open
  have hbW : b ∈ W := by
    by_contra hbnot
    apply hnot
    refine ⟨W, Fᶜ \ W, hWopen, hVopen, disjoint_sdiff_self_right, ?_, haW, ⟨hb, hbnot⟩⟩
    exact union_sdiff_cancel hWsub
  have hWconn : IsConnected W := ⟨⟨a, haW⟩, isPreconnected_connectedComponentIn⟩
  have hWpath : IsPathConnected W := hWopen.isConnected_iff_isPathConnected.mp hWconn
  obtain ⟨γ, hγ⟩ := hWpath.joinedIn a haW b hbW
  exact ⟨γ, fun t ↦ hWsub (hγ t)⟩

/-- If a compact planar set does not separate `a` from `b`, then `(z - a) / (z - b)` has
a continuous logarithm on it. -/
theorem exists_log_of_not_separatesPoints {F : Set ℂ} (hFc : IsCompact F)
    {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F) (hnot : ¬SeparatesPoints F a b) :
    ∃ g : C(F, ℂ), ∀ z : F, Complex.exp (g z) = ((z : ℂ) - a) / ((z : ℂ) - b) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hFc
  obtain ⟨γ, hγ⟩ := exists_path_compl_of_not_separatesPoints hFc.isClosed ha hb hnot
  let H : C(F × I, ℂ) :=
    ⟨fun p ↦ ((p.1 : ℂ) - γ p.2) / ((p.1 : ℂ) - b), by
      apply Continuous.div
      · exact (continuous_subtype_val.comp continuous_fst).sub (γ.continuous.comp continuous_snd)
      · exact (continuous_subtype_val.comp continuous_fst).sub continuous_const
      · intro p
        exact sub_ne_zero.mpr (fun he ↦ hb (he ▸ p.1.property))⟩
  have hH : ∀ p : F × I, H p ≠ 0 := by
    intro p
    apply div_ne_zero
    · exact sub_ne_zero.mpr (fun he ↦ hγ p.2 (he ▸ p.1.property))
    · exact sub_ne_zero.mpr (fun he ↦ hb (he ▸ p.1.property))
  obtain ⟨g₀, hg₀⟩ := exists_continuous_log_homotopy H hH (ContinuousMap.const F 0) (fun z ↦ by
    change Complex.exp 0 = ((z : ℂ) - γ 1) / ((z : ℂ) - b)
    rw [Complex.exp_zero, γ.target,
      div_self (sub_ne_zero.mpr (fun he : (z : ℂ) = b ↦ hb (he ▸ z.property)))])
  refine ⟨g₀, fun z ↦ ?_⟩
  simpa [H, γ.source] using hg₀ z

/-- The exterior of any closed ball in the complex plane is preconnected. -/
theorem isPreconnected_exterior_closedBall (a : ℂ) {R : ℝ} (hR : 0 < R) :
    IsPreconnected {z : ℂ | R < ‖z - a‖} := by
  let f : Ioi R × ℝ → ℂ := fun p ↦ a + (p.1 : ℝ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hrange : range f = {z : ℂ | R < ‖z - a‖} := by
    ext z
    constructor
    · rintro ⟨⟨⟨r, hr⟩, θ⟩, rfl⟩
      change R < ‖a + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - a‖
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR.trans hr).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr
    · intro hz
      refine ⟨(⟨‖z - a‖, hz⟩, Complex.arg (z - a)), ?_⟩
      change a + (‖z - a‖ : ℂ) * Complex.exp ((Complex.arg (z - a) : ℂ) * Complex.I) = z
      rw [Complex.norm_mul_exp_arg_mul_I]
      ring
  rw [← hrange, ← image_univ]
  have hprod : IsPreconnected (univ : Set (Ioi R × ℝ)) := by
    have : PreconnectedSpace (Ioi R) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
    exact isPreconnected_univ
  exact hprod.image f hf.continuousOn

/-- Helper for the backward direction when the open part containing `a` is bounded. -/
private theorem not_separatesPoints_of_exists_log_bounded {F U V : Set ℂ} (hFc : IsCompact F)
    {a b : ℂ} (hab : a ≠ b) (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (hcov : U ∪ V = Fᶜ) (haU : a ∈ U) (hbV : b ∈ V)
    {R : ℝ} (hR : 0 < R) (hVout : {z : ℂ | R < ‖z - a‖} ⊆ V)
    (g : C(F, ℂ)) (hg : ∀ z : F, Complex.exp (g z) = ((z : ℂ) - a) / ((z : ℂ) - b)) :
    False := by
  classical
  obtain ⟨gtilde, hgtilde⟩ := exists_restrict_eq_complex hFc.isClosed g
  have hgtildeF : ∀ z ∈ F, Complex.exp (gtilde z) = (z - a) / (z - b) := by
    intro z hz
    rw [hgtilde ⟨z, hz⟩]
    exact hg ⟨z, hz⟩
  let h : ℂ → ℂ := fun z ↦ if z ∈ U then (z - a) / (z - b) else Complex.exp (gtilde z)
  have hclU_sub : closure U ⊆ Vᶜ := closure_minimal (disjoint_left.mp hdis) hV.isClosed_compl
  have hclU_eq : ∀ z ∈ closure U, h z = (z - a) / (z - b) := by
    intro z hz
    dsimp [h]
    split_ifs with hzU
    · rfl
    · have hzF : z ∈ F := by
        by_contra hznF
        have hmem : z ∈ U ∪ V := hcov.symm ▸ hznF
        rcases hmem with h1 | h2
        · exact hzU h1
        · exact hclU_sub hz h2
      exact hgtildeF z hzF
  have hcont_clU : ContinuousOn h (closure U) := by
    refine ContinuousOn.congr ?_ hclU_eq
    apply ContinuousOn.div
    · exact (continuous_id.sub continuous_const).continuousOn
    · exact (continuous_id.sub continuous_const).continuousOn
    · intro z hz
      exact sub_ne_zero.mpr (fun he ↦ hclU_sub hz (he ▸ hbV))
  have hcont_Uc : ContinuousOn h Uᶜ := by
    refine ContinuousOn.congr (Complex.continuous_exp.comp gtilde.continuous).continuousOn ?_
    intro z hz
    dsimp [h]
    exact ite_eq_right (fun hU' ↦ False.elim (hz hU'))
  have hh_cont : Continuous h := by
    rw [← continuousOn_univ]
    have huniv : (univ : Set ℂ) = closure U ∪ Uᶜ := by
      ext z
      simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
      by_cases hz : z ∈ U
      · exact Or.inl (subset_closure hz)
      · exact Or.inr hz
    rw [huniv]
    exact hcont_clU.union_of_isClosed hcont_Uc isClosed_closure hU.isClosed_compl
  have hh_ne : ∀ z : ℂ, z ≠ a → h z ≠ 0 := by
    intro z hza
    dsimp [h]
    split_ifs with hzU
    · apply div_ne_zero (sub_ne_zero.mpr hza)
      exact sub_ne_zero.mpr (fun he ↦ disjoint_left.mp hdis hzU (he ▸ hbV))
    · exact Complex.exp_ne_zero _
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU a haU
  set ε : ℝ := min (min (R + 1) ‖a - b‖) δ / 2
  have hε_pos : 0 < ε := by
    have hab_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have hR1 : 0 < R + 1 := by linarith
    have : 0 < min (min (R + 1) ‖a - b‖) δ := lt_min (lt_min hR1 hab_pos) hδ
    dsimp [ε]
    linarith
  have hε_R1 : ε < R + 1 := by
    have h1 : min (min (R + 1) ‖a - b‖) δ ≤ R + 1 :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp [ε]
    linarith
  have hε_ab : ε < ‖a - b‖ := by
    have h1 : min (min (R + 1) ‖a - b‖) δ ≤ ‖a - b‖ :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hab_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    dsimp [ε]
    linarith
  have hε_δ : ε < δ := by
    have h1 : min (min (R + 1) ‖a - b‖) δ ≤ δ := min_le_right _ _
    dsimp [ε]
    linarith
  let rad : I → ℝ := fun t ↦ (1 - (t : ℝ)) * ε + (t : ℝ) * (R + 1)
  have hrad_cont : Continuous rad := by
    unfold rad
    fun_prop
  have hrad_pos : ∀ t : I, 0 < rad t := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    dsimp [rad]
    nlinarith
  let H : C(Circle × I, ℂ) :=
    ⟨fun p ↦ h (a + (rad p.2 : ℂ) * (p.1 : ℂ)), by
      have harg : Continuous (fun p : Circle × I ↦ a + (rad p.2 : ℂ) * (p.1 : ℂ)) :=
        continuous_const.add
          ((Complex.continuous_ofReal.comp (hrad_cont.comp continuous_snd)).mul
            (continuous_subtype_val.comp continuous_fst))
      exact hh_cont.comp harg⟩
  have hH_ne : ∀ p : Circle × I, H p ≠ 0 := by
    intro p
    apply hh_ne
    intro he
    have h0 : (rad p.2 : ℂ) * (p.1 : ℂ) = 0 := by linear_combination he
    have hn := congrArg norm h0
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrad_pos p.2).le,
      Circle.norm_coe, mul_one, norm_zero] at hn
    exact (hrad_pos p.2).ne' hn
  let g₁ : C(Circle, ℂ) :=
    ⟨fun w ↦ gtilde (a + ((R + 1 : ℝ) : ℂ) * (w : ℂ)),
      gtilde.continuous.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
  have hg₁ : ∀ w : Circle, Complex.exp (g₁ w) = H (w, 1) := by
    intro w
    have hrad1 : rad 1 = R + 1 := by simp [rad]
    change Complex.exp (gtilde (a + ((R + 1 : ℝ) : ℂ) * (w : ℂ))) =
      h (a + (rad 1 : ℂ) * (w : ℂ))
    rw [hrad1]
    have hmemV : a + ((R + 1 : ℝ) : ℂ) * (w : ℂ) ∈ V := by
      apply hVout
      change R < ‖a + ((R + 1 : ℝ) : ℂ) * (w : ℂ) - a‖
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ R + 1), Circle.norm_coe, mul_one]
      linarith
    have hnotU : a + ((R + 1 : ℝ) : ℂ) * (w : ℂ) ∉ U :=
      fun hU' ↦ disjoint_left.mp hdis hU' hmemV
    dsimp [h]
    exact (ite_eq_right (fun hU' ↦ False.elim (hnotU hU'))).symm
  obtain ⟨g₀, hg₀⟩ := exists_continuous_log_homotopy H hH_ne g₁ hg₁
  have hg₀_eq : ∀ w : Circle,
      Complex.exp (g₀ w) = ((ε : ℂ) * (w : ℂ)) / (a - b + (ε : ℂ) * (w : ℂ)) := by
    intro w
    have hrad0 : rad 0 = ε := by simp [rad]
    have hmemU : a + (ε : ℂ) * (w : ℂ) ∈ U := by
      apply hδU
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε_pos.le, Circle.norm_coe, mul_one]
      exact hε_δ
    have hspec := hg₀ w
    change Complex.exp (g₀ w) = h (a + (rad 0 : ℂ) * (w : ℂ)) at hspec
    rw [hrad0] at hspec
    dsimp [h] at hspec
    rw [ite_eq_left hmemU] at hspec
    rw [hspec]
    congr 1 <;> ring
  let qfun : Circle → ℂ := fun w ↦ (a - b + (ε : ℂ) * (w : ℂ)) / (a - b)
  have hq_norm : ∀ w : Circle, ‖qfun w - 1‖ < 1 := by
    intro w
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have heq : qfun w - 1 = ((ε : ℂ) * (w : ℂ)) / (a - b) := by
      dsimp [qfun]
      field_simp [hab_ne]
      ring
    rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      Circle.norm_coe, mul_one]
    exact (div_lt_one (norm_pos_iff.mpr hab_ne)).mpr hε_ab
  have hq_cont : Continuous qfun := by
    unfold qfun
    exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).div_const _
  have hlog_q : Continuous (fun w : Circle ↦ Complex.log (qfun w)) := by
    rw [continuous_iff_continuousAt]
    intro w
    exact (continuousAt_clog (mem_slitPlane_of_norm_sub_one_lt_one (hq_norm w))).comp
      hq_cont.continuousAt
  let c₀ : ℂ := Complex.log ((a - b) / (ε : ℂ))
  have hc₀ : Complex.exp c₀ = (a - b) / (ε : ℂ) :=
    Complex.exp_log (div_ne_zero (sub_ne_zero.mpr hab) (Complex.ofReal_ne_zero.mpr hε_pos.ne'))
  apply not_exists_continuous_log_circle
  refine ⟨⟨fun w ↦ g₀ w + Complex.log (qfun w) + c₀,
    (g₀.continuous.add hlog_q).add continuous_const⟩, fun w ↦ ?_⟩
  change Complex.exp (g₀ w + Complex.log (qfun w) + c₀) = (w : ℂ)
  rw [Complex.exp_add, Complex.exp_add, hg₀_eq w,
    Complex.exp_log (ne_zero_of_norm_sub_one_lt_one (hq_norm w)), hc₀]
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
  have hden_ne : a - b + (ε : ℂ) * (w : ℂ) ≠ 0 := by
    have hq_ne := ne_zero_of_norm_sub_one_lt_one (hq_norm w)
    intro h0
    apply hq_ne
    simp [qfun, h0]
  dsimp [qfun]
  field_simp [hab_ne, hε_ne, hden_ne]

/-- If `(z - a) / (z - b)` has a continuous logarithm on a compact planar set `F`, then
`F` does not separate `a` from `b`. -/
theorem not_separatesPoints_of_exists_log {F : Set ℂ} (hFc : IsCompact F)
    {a b : ℂ} (g : C(F, ℂ))
    (hg : ∀ z : F, Complex.exp (g z) = ((z : ℂ) - a) / ((z : ℂ) - b)) :
    ¬SeparatesPoints F a b := by
  rintro ⟨U, V, hU, hV, hdis, hcov, haU, hbV⟩
  have hab : a ≠ b := fun he ↦ disjoint_left.mp hdis haU (he ▸ hbV)
  obtain ⟨R₀, hR₀⟩ := hFc.isBounded.subset_ball a
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hFball : F ⊆ Metric.ball a R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  let Sout : Set ℂ := {z : ℂ | R < ‖z - a‖}
  have hSout_sub : Sout ⊆ U ∪ V := by
    rw [hcov]
    intro z hz hzF
    have hlt := hFball hzF
    rw [Metric.mem_ball, dist_eq_norm] at hlt
    exact not_lt_of_ge hlt.le hz
  have hSout_dis : Sout ∩ (U ∩ V) = ∅ := by
    rw [hdis.inter_eq, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_exterior_closedBall a hR)
      U V hU hV hSout_sub hSout_dis with hSoutU | hSoutV
  · set R' : ℝ := R + ‖b - a‖ + 1
    have hR' : 0 < R' := by positivity
    have hUout : {z : ℂ | R' < ‖z - b‖} ⊆ U := by
      intro z hz
      apply hSoutU
      change R < ‖z - a‖
      change R' < ‖z - b‖ at hz
      have htri : ‖z - b‖ ≤ ‖z - a‖ + ‖a - b‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (z - a) (a - b)
      rw [norm_sub_rev a b] at htri
      dsimp [R'] at hz
      linarith
    let gneg : C(F, ℂ) := ⟨fun z ↦ -g z, g.continuous.neg⟩
    have hgneg : ∀ z : F, Complex.exp (gneg z) = ((z : ℂ) - b) / ((z : ℂ) - a) := by
      intro z
      change Complex.exp (-g z) = _
      rw [Complex.exp_neg, hg z, inv_div]
    exact not_separatesPoints_of_exists_log_bounded hFc hab.symm hV hU hdis.symm
      (by rw [union_comm, hcov]) hbV haU hR' hUout gneg hgneg
  · exact not_separatesPoints_of_exists_log_bounded hFc hab hU hV hdis hcov haU hbV hR hSoutV g hg

/-- A compact planar set separating two points has a connected component that already
separates those two points. -/
theorem exists_connectedComponent_separatesPoints {F : Set ℂ} (hFc : IsCompact F)
    {a b : ℂ} (hsep : SeparatesPoints F a b) :
    ∃ C ⊆ F, IsCompact C ∧ IsPreconnected C ∧ SeparatesPoints C a b := by
  classical
  have : CompactSpace F := isCompact_iff_compactSpace.mp hFc
  have ⟨U₀, V₀, _, _, _, hcov₀, haU₀, hbV₀⟩ := hsep
  have haF : a ∉ F := by
    have : a ∈ Fᶜ := hcov₀ ▸ Or.inl haU₀
    exact this
  have hbF : b ∉ F := by
    have : b ∈ Fᶜ := hcov₀ ▸ Or.inr hbV₀
    exact this
  by_contra hno
  push Not at hno
  have hlocal : ∀ x : F, ∃ V : Set F, IsClopen V ∧ x ∈ V ∧
      ∃ g : C(F, ℂ), ∀ z ∈ V, Complex.exp (g z) = ((z : ℂ) - a) / ((z : ℂ) - b) := by
    intro x
    let Cx : Set F := connectedComponent x
    let Cplane : Set ℂ := Subtype.val '' Cx
    have hCsub : Cplane ⊆ F := by
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    have hCc : IsCompact Cplane :=
      isClosed_connectedComponent.isCompact.image continuous_subtype_val
    have hCp : IsPreconnected Cplane :=
      isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hCnot : ¬SeparatesPoints Cplane a b := hno Cplane hCsub hCc hCp
    obtain ⟨gC, hgC⟩ := exists_log_of_not_separatesPoints hCc
      (fun h ↦ haF (hCsub h)) (fun h ↦ hbF (hCsub h)) hCnot
    let gCx : C(Cx, ℂ) :=
      ⟨fun z ↦ gC ⟨(z.val : ℂ), ⟨z.val, z.property, rfl⟩⟩,
        gC.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
    obtain ⟨gtilde, hgtilde⟩ :=
      exists_restrict_eq_complex (isClosed_connectedComponent (x := x)) gCx
    let q : F → ℂ := fun z ↦ (((z : ℂ) - a) / ((z : ℂ) - b)) * Complex.exp (-gtilde z)
    have hq_cont : Continuous q := by
      apply Continuous.mul
      · apply Continuous.div
        · exact continuous_subtype_val.sub continuous_const
        · exact continuous_subtype_val.sub continuous_const
        · intro z
          exact sub_ne_zero.mpr (fun he ↦ hbF (he ▸ z.property))
      · exact Complex.continuous_exp.comp gtilde.continuous.neg
    let W : Set F := {z : F | ‖q z - 1‖ < 1}
    have hW_open : IsOpen W :=
      isOpen_Iio.preimage (continuous_norm.comp (hq_cont.sub continuous_const))
    have hCxW : Cx ⊆ W := by
      intro z hz
      have hgz : gtilde z = gC ⟨(z : ℂ), ⟨z, hz, rfl⟩⟩ := hgtilde ⟨z, hz⟩
      have hq1 : q z = 1 := by
        dsimp [q]
        rw [hgz, Complex.exp_neg, hgC ⟨(z : ℂ), ⟨z, hz, rfl⟩⟩]
        exact mul_inv_cancel₀ (div_ne_zero
          (sub_ne_zero.mpr (fun he ↦ haF (he ▸ z.property)))
          (sub_ne_zero.mpr (fun he ↦ hbF (he ▸ z.property))))
      change ‖q z - 1‖ < 1
      rw [hq1, sub_self, norm_zero]
      exact zero_lt_one
    let ι := {s : Set F // IsClopen s ∧ x ∈ s}
    have hdisW : Disjoint Wᶜ (⋂ s : ι, s.val) := by
      rw [← connectedComponent_eq_iInter_isClopen]
      exact disjoint_compl_left_iff_subset.mpr hCxW
    obtain ⟨u, hu⟩ := hW_open.isClosed_compl.isCompact.elim_finite_subfamily_closed
      (fun s : ι ↦ s.val) (fun s ↦ s.property.1.1) hdisW
    let V : Set F := ⋂ s ∈ u, s.val
    have hVclopen : IsClopen V := isClopen_biInter_finset fun s _ ↦ s.property.1
    have hxV : x ∈ V := mem_iInter₂.mpr fun s _ ↦ s.property.2
    have hVW : V ⊆ W := by
      intro z hzV
      by_contra hzW
      exact hu.notMem_of_mem_left hzW hzV
    let gVfun : F → ℂ := fun z ↦ if z ∈ V then gtilde z + Complex.log (q z) else 0
    have hgV_cont : Continuous gVfun := by
      rw [← continuousOn_univ]
      have huniv : (univ : Set F) = V ∪ Vᶜ := (union_compl_self V).symm
      rw [huniv]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hVclopen.isClosed hVclopen.isOpen.isClosed_compl
      · refine ContinuousOn.congr ?_ (fun z hz ↦ ite_eq_left hz)
        apply gtilde.continuous.continuousOn.add
        intro z hz
        exact ((continuousAt_clog
          (mem_slitPlane_of_norm_sub_one_lt_one (hVW hz))).comp
          hq_cont.continuousAt).continuousWithinAt
      · refine ContinuousOn.congr continuousOn_const
          (fun z hz ↦ ite_eq_right (fun h ↦ False.elim (hz h)))
    refine ⟨V, hVclopen, hxV, ⟨gVfun, hgV_cont⟩, fun z hzV ↦ ?_⟩
    change Complex.exp (if z ∈ V then gtilde z + Complex.log (q z) else 0) = _
    rw [ite_eq_left hzV, Complex.exp_add,
      Complex.exp_log (ne_zero_of_norm_sub_one_lt_one (hVW hzV))]
    dsimp [q]
    rw [Complex.exp_neg]
    have hexp_ne : Complex.exp (gtilde z) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp_ne]
  choose V hVclopen hxV gV hgV using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V (fun x ↦ (hVclopen x).isOpen)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩)
  have hglue : ∀ s : Finset F,
      ∃ g : C(F, ℂ), ∀ z ∈ ⋃ x ∈ s, V x,
        Complex.exp (g z) = ((z : ℂ) - a) / ((z : ℂ) - b) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨ContinuousMap.const F 0, fun z hz ↦ by simp at hz⟩
    | @insert x s _ ih =>
      obtain ⟨gs, hgs⟩ := ih
      let gfun : F → ℂ := fun z ↦ if z ∈ V x then gV x z else gs z
      have hgfun_cont : Continuous gfun := by
        rw [← continuousOn_univ]
        have huniv : (univ : Set F) = V x ∪ (V x)ᶜ := (union_compl_self (V x)).symm
        rw [huniv]
        refine ContinuousOn.union_of_isClosed ?_ ?_ (hVclopen x).isClosed
          (hVclopen x).isOpen.isClosed_compl
        · exact (gV x).continuous.continuousOn.congr fun z hz ↦ ite_eq_left hz
        · exact gs.continuous.continuousOn.congr fun z hz ↦ ite_eq_right (fun h ↦ False.elim (hz h))
      refine ⟨⟨gfun, hgfun_cont⟩, fun z hz ↦ ?_⟩
      simp only [Finset.mem_insert, mem_iUnion, exists_prop] at hz
      by_cases hzx : z ∈ V x
      · change Complex.exp (if z ∈ V x then gV x z else gs z) = _
        rw [ite_eq_left hzx]
        exact hgV x z hzx
      · change Complex.exp (if z ∈ V x then gV x z else gs z) = _
        rw [ite_eq_right hzx]
        rcases hz with ⟨y, rfl | hys, hzy⟩
        · exact False.elim (hzx hzy)
        · exact hgs z (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hys, hzy⟩⟩)
  obtain ⟨g, hg⟩ := hglue t
  exact not_separatesPoints_of_exists_log hFc g (fun z ↦ hg z (ht (mem_univ z))) hsep

/-- Global connected-separator criterion: a subset of a compact planar set `K` that meets
every closed connected planar set whose trace separates `K` is preconnected. -/
theorem isPreconnected_of_inter_closed_connected_separators
    {K : Set (ℝ × ℝ)} (hKc : IsCompact K) {S : Set K}
    (hmeet : ∀ B : Set (ℝ × ℝ), IsClosed B → IsPreconnected B →
      MillerTheory.SeparatingSet ((Subtype.val : K → ℝ × ℝ) ⁻¹' B) →
      (S ∩ (Subtype.val : K → ℝ × ℝ) ⁻¹' B).Nonempty) :
    IsPreconnected S := by
  by_contra hnot
  rw [isPreconnected_iff_subset_of_disjoint] at hnot
  push Not at hnot
  obtain ⟨U₀, V₀, hU₀, hV₀, hcov, hdis, hnotU, hnotV⟩ := hnot
  obtain ⟨xV, hxVS, hxVU⟩ := not_subset.mp hnotU
  obtain ⟨xU, hxUS, hxVV⟩ := not_subset.mp hnotV
  have hxU_in : xU ∈ S ∩ U₀ := ⟨hxUS, (hcov hxUS).resolve_right hxVV⟩
  have hxV_in : xV ∈ S ∩ V₀ := ⟨hxVS, (hcov hxVS).resolve_left hxVU⟩
  let A : Set (ℝ × ℝ) := Subtype.val '' (S ∩ U₀)
  let B : Set (ℝ × ℝ) := Subtype.val '' (S ∩ V₀)
  have hAne : A.Nonempty := ⟨xU.val, mem_image_of_mem _ hxU_in⟩
  have hBne : B.Nonempty := ⟨xV.val, mem_image_of_mem _ hxV_in⟩
  have hAsubK : A ⊆ K := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hBsubK : B ⊆ K := by rintro _ ⟨x, _, rfl⟩; exact x.property
  obtain ⟨W₀, hW₀open, hW₀eq⟩ := isOpen_induced_iff.mp hU₀
  obtain ⟨W₁, hW₁open, hW₁eq⟩ := isOpen_induced_iff.mp hV₀
  have hA_dis_clB : Disjoint A (closure B) := by
    rw [disjoint_left]
    rintro _ ⟨x, ⟨hxS, hxU⟩, rfl⟩ hxcl
    have hxW₀ : x.val ∈ W₀ := by
      have : x ∈ Subtype.val ⁻¹' W₀ := hW₀eq.symm ▸ hxU
      exact this
    obtain ⟨_, hyW₀, y, ⟨hyS, hyV⟩, rfl⟩ := mem_closure_iff.mp hxcl W₀ hW₀open hxW₀
    have hyU : y ∈ U₀ := hW₀eq ▸ hyW₀
    exact (eq_empty_iff_forall_notMem.mp hdis) y ⟨hyS, hyU, hyV⟩
  have hB_dis_clA : Disjoint B (closure A) := by
    rw [disjoint_left]
    rintro _ ⟨x, ⟨hxS, hxV⟩, rfl⟩ hxcl
    have hxW₁ : x.val ∈ W₁ := by
      have : x ∈ Subtype.val ⁻¹' W₁ := hW₁eq.symm ▸ hxV
      exact this
    obtain ⟨_, hyW₁, y, ⟨hyS, hyU⟩, rfl⟩ := mem_closure_iff.mp hxcl W₁ hW₁open hxW₁
    have hyV : y ∈ V₀ := hW₁eq ▸ hyW₁
    exact (eq_empty_iff_forall_notMem.mp hdis) y ⟨hyS, hyU, hyV⟩
  let U : Set (ℝ × ℝ) := {p | Metric.infDist p A < Metric.infDist p B}
  let V : Set (ℝ × ℝ) := {p | Metric.infDist p B < Metric.infDist p A}
  have hUopen : IsOpen U :=
    isOpen_lt (Metric.continuous_infDist_pt A) (Metric.continuous_infDist_pt B)
  have hVopen : IsOpen V :=
    isOpen_lt (Metric.continuous_infDist_pt B) (Metric.continuous_infDist_pt A)
  have hUVdis : Disjoint U V :=
    disjoint_left.mpr fun p hpU hpV ↦ not_lt_of_gt
      (show Metric.infDist p A < Metric.infDist p B from hpU)
      (show Metric.infDist p B < Metric.infDist p A from hpV)
  have hAU : A ⊆ U := by
    intro p hpA
    change Metric.infDist p A < Metric.infDist p B
    rw [Metric.infDist_zero_of_mem hpA]
    exact lt_of_le_of_ne Metric.infDist_nonneg fun he ↦
      hA_dis_clB.notMem_of_mem_left hpA ((Metric.mem_closure_iff_infDist_zero hBne).mpr he.symm)
  have hBV : B ⊆ V := by
    intro p hpB
    change Metric.infDist p B < Metric.infDist p A
    rw [Metric.infDist_zero_of_mem hpB]
    exact lt_of_le_of_ne Metric.infDist_nonneg fun he ↦
      hB_dis_clA.notMem_of_mem_left hpB ((Metric.mem_closure_iff_infDist_zero hAne).mpr he.symm)
  obtain ⟨R, hKR⟩ := hKc.isBounded.subset_ball (0 : ℝ × ℝ)
  let U' : Set (ℝ × ℝ) := U ∩ Metric.ball 0 R
  let V' : Set (ℝ × ℝ) := V ∪ (Metric.closedBall 0 R)ᶜ
  have hU'open : IsOpen U' := hUopen.inter Metric.isOpen_ball
  have hV'open : IsOpen V' := hVopen.union Metric.isClosed_closedBall.isOpen_compl
  have hU'V'dis : Disjoint U' V' := by
    rw [disjoint_left]
    rintro p ⟨hpU, hpball⟩ (hpV | hpout)
    · exact hUVdis.notMem_of_mem_left hpU hpV
    · exact hpout (Metric.ball_subset_closedBall hpball)
  let F : Set (ℝ × ℝ) := (U' ∪ V')ᶜ
  have hFclosed : IsClosed F := (hU'open.union hV'open).isClosed_compl
  have hFsub : F ⊆ Metric.closedBall 0 R := by
    intro p hpF
    by_contra hpout
    exact hpF (Or.inr (Or.inr hpout))
  have hFcompact : IsCompact F :=
    (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset hFclosed hFsub
  have hFdisS : Disjoint F (Subtype.val '' S) := by
    rw [disjoint_left]
    rintro _ hpF ⟨x, hxS, rfl⟩
    rcases hcov hxS with hxU | hxV
    · exact hpF (Or.inl ⟨hAU (mem_image_of_mem _ ⟨hxS, hxU⟩), hKR x.property⟩)
    · exact hpF (Or.inr (Or.inl (hBV (mem_image_of_mem _ ⟨hxS, hxV⟩))))
  let e : ℂ ≃ₜ (ℝ × ℝ) := Complex.equivRealProdCLM.toHomeomorph
  have hsep : SeparatesPoints (e ⁻¹' F) (e.symm xU.val) (e.symm xV.val) := by
    refine ⟨e ⁻¹' U', e ⁻¹' V', hU'open.preimage e.continuous, hV'open.preimage e.continuous,
      hU'V'dis.preimage e, ?_, ?_, ?_⟩
    · rw [← preimage_union]
      change e ⁻¹' (U' ∪ V') = (e ⁻¹' (U' ∪ V')ᶜ)ᶜ
      rw [preimage_compl, compl_compl]
    · change e (e.symm xU.val) ∈ U'
      rw [e.apply_symm_apply]
      exact ⟨hAU (mem_image_of_mem _ hxU_in), hKR xU.property⟩
    · change e (e.symm xV.val) ∈ V'
      rw [e.apply_symm_apply]
      exact Or.inl (hBV (mem_image_of_mem _ hxV_in))
  obtain ⟨C, hCF, hCc, hCp, ⟨UC, VC, hUC, hVC, hUVCdis, hUVCcov, haUC, hbVC⟩⟩ :=
    exists_connectedComponent_separatesPoints (e.isCompact_preimage.mpr hFcompact) hsep
  let Cplane : Set (ℝ × ℝ) := e '' C
  have hCplane_sub : Cplane ⊆ F := by
    rintro _ ⟨z, hzC, rfl⟩
    exact hCF hzC
  have hCplane_closed : IsClosed Cplane := (hCc.image e.continuous).isClosed
  have hCplane_preconn : IsPreconnected Cplane := hCp.image e e.continuous.continuousOn
  have hCplane_sep : MillerTheory.SeparatingSet ((Subtype.val : K → ℝ × ℝ) ⁻¹' Cplane) := by
    refine ⟨Subtype.val ⁻¹' (e '' UC), Subtype.val ⁻¹' (e '' VC),
      (e.isOpenMap _ hUC).preimage continuous_subtype_val,
      (e.isOpenMap _ hVC).preimage continuous_subtype_val,
      (hUVCdis.image e.injective.injOn (subset_univ _) (subset_univ _)).preimage Subtype.val,
      ⟨xU, ⟨e.symm xU.val, haUC, e.apply_symm_apply _⟩⟩,
      ⟨xV, ⟨e.symm xV.val, hbVC, e.apply_symm_apply _⟩⟩, ?_⟩
    rw [← preimage_union, ← image_union, hUVCcov]
    change Subtype.val ⁻¹' (e.toEquiv '' Cᶜ) = (Subtype.val ⁻¹' (e.toEquiv '' C))ᶜ
    rw [e.toEquiv.image_compl, preimage_compl]
  obtain ⟨x, hxS, hxC⟩ := hmeet Cplane hCplane_closed hCplane_preconn hCplane_sep
  exact hFdisS.notMem_of_mem_left (hCplane_sub hxC) (mem_image_of_mem _ hxS)

end TopologyByExample.MillerPlane
