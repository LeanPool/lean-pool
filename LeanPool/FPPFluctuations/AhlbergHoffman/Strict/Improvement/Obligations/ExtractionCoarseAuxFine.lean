/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FineIncrements
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DirectionNeighborhood
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtremeModulus

/-!
# Helpers for `extraction_coarse`: the fine increments of the comparison path
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux


/-- The endpoints of the maximal contact segment are extreme points of the unit ball. -/
theorem extreme_of_contact (μ : PlaneNorm) (h : Plane →L[ℝ] ℝ) (hdom : ∀ x, h x ≤ μ.val x) (a b :
  Plane)
    (hab : a ≠ b) (hc : {x : Plane | μ.val x ≤ 1 ∧ h x = 1} = segment ℝ a b) :
    a ∈ ({z : Plane | μ.val z ≤ 1}).extremePoints ℝ := by
  have haK : a ∈ {x : Plane | μ.val x ≤ 1 ∧ h x = 1} := by
    rw [hc]; exact left_mem_segment ℝ a b
  refine ⟨haK.1, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  obtain ⟨s, t, hs, ht, hst, hsum⟩ := hseg
  have h1 : h x₁ ≤ 1 := (hdom x₁).trans hx₁
  have h2 : h x₂ ≤ 1 := (hdom x₂).trans hx₂
  have ha1 : h a = 1 := haK.2
  have hmix : s * h x₁ + t * h x₂ = 1 := by
    have := congrArg h hsum
    simp only [map_add, map_smul, smul_eq_mul] at this
    rw [ha1] at this
    linarith
  have hx1 : h x₁ = 1 := by nlinarith only [h1, h2, hs, ht, hst, hmix]
  have hx2 : h x₂ = 1 := by nlinarith only [h1, h2, hs, ht, hst, hmix]
  have hm1 : x₁ ∈ segment ℝ a b := by rw [← hc]; exact ⟨hx₁, hx1⟩
  have hm2 : x₂ ∈ segment ℝ a b := by rw [← hc]; exact ⟨hx₂, hx2⟩
  obtain ⟨p₁, q₁, hp₁, hq₁, hpq₁, hx₁eq⟩ := hm1
  obtain ⟨p₂, q₂, hp₂, hq₂, hpq₂, hx₂eq⟩ := hm2
  -- x₁ = a + q₁ (b - a), x₂ = a + q₂ (b - a)
  have e1 : x₁ = a + q₁ • (b - a) := by
    rw [← hx₁eq]
    have : p₁ = 1 - q₁ := by linarith
    subst this
    module
  have e2 : x₂ = a + q₂ • (b - a) := by
    rw [← hx₂eq]
    have : p₂ = 1 - q₂ := by linarith
    subst this
    module
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hz : (s * q₁ + t * q₂) • (b - a) = 0 := by
    have : a = s • (a + q₁ • (b - a)) + t • (a + q₂ • (b - a)) := by
      rw [← e1, ← e2]; exact hsum.symm
    have h3 : s • (a + q₁ • (b - a)) + t • (a + q₂ • (b - a)) = a + (s * q₁ + t * q₂) • (b - a) :=
      by
      have : t = 1 - s := by linarith
      subst this
      module
    rw [h3] at this
    have := congrArg (fun w => w - a) this
    simpa using this.symm
  have hcoef : s * q₁ + t * q₂ = 0 := by
    rcases smul_eq_zero.mp hz with h | h
    · exact h
    · exact absurd h hba
  have hp₁ := mul_nonneg hs.le hq₁
  have hp₂ := mul_nonneg ht.le hq₂
  have hq1 : q₁ = 0 := by nlinarith only [hcoef, hs, ht, hq₁, hq₂, hp₁, hp₂]
  have hq2 : q₂ = 0 := by nlinarith only [hcoef, hs, ht, hq₁, hq₂, hp₁, hp₂]
  rw [e1, hq1]; simp

theorem flat_extreme (μ : PlaneNorm) (f : FlatFace μ) (e : Plane) (he : e = f.a ∨ e = f.b) :
    e ∈ ({z : Plane | μ.val z ≤ 1}).extremePoints ℝ := by
  rcases he with rfl | rfl
  · exact extreme_of_contact μ f.h f.dominated f.a f.b f.a_ne_b f.contact_eq
  · refine extreme_of_contact μ f.h f.dominated f.b f.a f.a_ne_b.symm ?_
    rw [segment_symm]; exact f.contact_eq

/-- The sequence of exit marks of any walk terminates. -/
theorem fine_exists_marks {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (n : ℕ+) (K : ℝ)
    {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) :
    ∃ (r : ℕ) (m : ℕ → ℕ), (∀ i, i ≤ r → exitMark g n K γ i = some (m i)) ∧
      exitMark g n K γ (r + 1) = none := by
  have hge : ∀ i t, exitMark g n K γ i = some t → i ≤ t ∧ t < γ.support.length := by
    intro i
    induction i with
    | zero =>
      intro t ht
      rw [exitMark_zero] at ht
      obtain rfl := Option.some.inj ht
      exact ⟨le_rfl, by simp⟩
    | succ i ih =>
      intro t ht
      obtain ⟨t', ht', hlt, hs, -⟩ := exitMark_succ_spec g n K γ ht
      have := (ih t' ht').1
      exact ⟨by omega, hs⟩
  have hex : ∃ i, exitMark g n K γ i = none := by
    refine ⟨γ.support.length, ?_⟩
    cases h : exitMark g n K γ γ.support.length with
    | none => rfl
    | some t => have := hge _ _ h; omega
  classical
  let j := Nat.find hex
  have hj : exitMark g n K γ j = none := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    have : exitMark g n K γ 0 = none := by rw [← h0]; exact hj
    rw [exitMark_zero] at this
    exact absurd this (Option.some_ne_none _)
  refine ⟨j - 1, fun i => (exitMark g n K γ i).getD 0, ?_, ?_⟩
  · intro i hi
    have hlt : i < j := by omega
    have hne : exitMark g n K γ i ≠ none := Nat.find_min hex hlt
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
    simp [ht]
  · rw [show j - 1 + 1 = j by omega]; exact hj

theorem maxMarkedCells_mono {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (n : ℕ+) (CK : ℕ)
  (ω : Config)
    {L L' : ℕ} (h : L ≤ L') : maxMarkedCells g n CK ω L ≤ maxMarkedCells g n CK ω L' := by
  unfold maxMarkedCells
  refine iSup_mono fun y => iSup_mono fun β => ?_
  exact iSup_mono' fun hβ => ⟨hβ.trans h, le_rfl⟩

open Classical in
theorem extreme_modulus' (μ : PlaneNorm) (a : Plane)
    (ha : a ∈ Set.extremePoints ℝ {z : Plane | μ.val z ≤ 1})
    (U : Set Plane) (hU : ∃ V : Set Plane, IsOpen V ∧ U = V ∩ {z : Plane | μ.val z = 1}) (haU : a ∈
      U) :
    ∃ ω : ℝ → ℝ≥0∞, Tendsto ω (𝓝[≥] 0) (𝓝 0) ∧
      ∀ (N d₀ : ℝ), 0 < N → 0 ≤ d₀ → d₀ < 1 / 2 → ∀ (m : ℕ) (z : Fin m → Plane),
        ‖(∑ i, z i) - N • a‖ ≤ d₀ * N → |(∑ i, μ.val (z i)) - N| ≤ d₀ * N →
          ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => z i ≠ 0 ∧ (μ.val (z i))⁻¹ • z i ∉ U),
            μ.val (z i)) ≤
            ENNReal.ofReal ((1 + d₀) * N) * ω (2 * (1 + ‖a‖) * d₀) := by
  have hem := extreme_modulus μ a ha U hU haU
  exact ⟨_, hem.1, hem.2⟩

theorem dn_tendsto (C_d : ℝ) (τ : ℕ+ → ℝ) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ+ => C_d * (1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 3 + (n : ℝ) ^ (-(1 / 10 : ℝ)) +
      τ n / (n : ℝ))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have h2 : Tendsto (fun n : ℕ+ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hn)
  have h3 : Tendsto (fun n : ℕ+ => 1 / (n : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hn)
  have h4 : Tendsto (fun n : ℕ+ => (n : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hn
  have h5 : Tendsto (fun n : ℕ+ => τ n / (n : ℝ)) atTop (𝓝 0) := hτ.div_atTop hn
  have := (((h2.add h3).add h4).add h5).const_mul C_d
  simpa using this

theorem sum_fin_filter (a : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => p i), a i = ∑ i ∈ (Finset.range m).filter p, a i :=
      by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if p i then a i else 0) m

theorem mass_le (M a : ℝ) (W : ℝ≥0∞) (ha : 0 ≤ a) (hW : W < ⊤)
    (h : ENNReal.ofReal M ≤ ENNReal.ofReal a * W) : M ≤ a * W.toReal := by
  have h1 : ENNReal.ofReal a * W = ENNReal.ofReal (a * W.toReal) := by
    conv_rhs => rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal hW.ne]
  rw [h1] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha ENNReal.toReal_nonneg)).1 h

theorem card_bad_le (rf : ℕ) (a : ℕ → ℝ) (Bf : Finset ℕ) (hBf : Bf ⊆ Finset.range (rf + 1))
    (hnn : ∀ i, 0 ≤ a i) (cc : ℝ) (hcc : 0 < cc) (ha : ∀ i, i < rf → cc ≤ a i) :
    (Bf.card : ℝ) * cc ≤ ∑ i ∈ Bf, a i + cc := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := Bf) (fun i => i < rf)
  have h1 : ((Bf.filter (fun i => i < rf)).card : ℝ) * cc ≤ ∑ i ∈ Bf, a i := by
    calc ((Bf.filter (fun i => i < rf)).card : ℝ) * cc
        = ∑ i ∈ Bf.filter (fun i => i < rf), cc := by simp
      _ ≤ ∑ i ∈ Bf.filter (fun i => i < rf), a i := by
          apply Finset.sum_le_sum
          intro i hi
          exact ha i (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i ∈ Bf, a i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hnn i)
  have h2 : (Bf.filter (fun i => ¬ i < rf)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro i hi j hj
    have hi' := Finset.mem_filter.1 hi
    have hj' := Finset.mem_filter.1 hj
    have hi2 := Finset.mem_range.1 (hBf hi'.1)
    have hj2 := Finset.mem_range.1 (hBf hj'.1)
    have := hi'.2
    have := hj'.2
    omega
  have h3 : (Bf.card : ℝ) ≤ ((Bf.filter (fun i => i < rf)).card : ℝ) + 1 := by
    have : Bf.card ≤ (Bf.filter (fun i => i < rf)).card + 1 := by omega
    exact_mod_cast this
  calc (Bf.card : ℝ) * cc ≤ (((Bf.filter (fun i => i < rf)).card : ℝ) + 1) * cc :=
        mul_le_mul_of_nonneg_right h3 hcc.le
    _ = ((Bf.filter (fun i => i < rf)).card : ℝ) * cc + cc := by ring
    _ ≤ _ := by linarith

theorem eps_arith (cc M P Nn n2 c : ℝ) (hcc : 0 < cc) (hM : M ≤ P) (hP : 0 ≤ P) (hn : 1 ≤ Nn / n2)
    (hcard : c * cc ≤ M + cc) (hM0 : 0 ≤ M) :
    c ≤ P * (1 + 1 / cc) + Nn / n2 ∧ M ≤ P * (1 + 1 / cc) + Nn / n2 := by
  have hinv : 0 ≤ 1 / cc := by positivity
  have hPi : 0 ≤ P * (1 / cc) := mul_nonneg hP hinv
  have hc : c ≤ (M + cc) / cc := by rw [le_div_iff₀ hcc]; exact hcard
  have hc2 : (M + cc) / cc = M * (1 / cc) + 1 := by field_simp
  have hMi : M * (1 / cc) ≤ P * (1 / cc) := mul_le_mul_of_nonneg_right hM hinv
  constructor <;> nlinarith

theorem total_mass_le (S Nn d dn : ℝ) (h : S - Nn ≤ d * Nn) (hd : d * Nn ≤ dn * Nn) (hdn : dn ≤
  1 / 2)
    (hN : 0 ≤ Nn) : S ≤ 2 * Nn := by
  have := mul_le_mul_of_nonneg_right hdn hN
  linarith

theorem kappa_bounds (s ε : ℝ) (hs0 : 0 < s) (hs1 : s < 1 / 4) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    0 ≤ s + (1 - s ^ 2) * ε ∧ s + (1 - s ^ 2) * ε ≤ 1 / 2 := by
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h2 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  refine ⟨add_nonneg hs0.le (mul_nonneg h1 hε0), ?_⟩
  have : (1 - s ^ 2) * ε ≤ 1 * (1 / 4) := mul_le_mul h2 hε1 hε0 (by norm_num)
  linarith

theorem good_incr {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (U : Set Plane) (ε_f η : ℝ)
    (hdirg : ∀ z : Plane, z ≠ 0 → (μ.val z)⁻¹ • z ∈ U →
      0 ≤ uyCoord g z 0 ∧ |uyCoord g z 1| ≤ ε_f * uyCoord g z 0 ∧
        ε_f * uyCoord g z 0 ≤ (1 / 2) * η * rowSpacing g * μ.val z ∧ 0 ≤ abCoord g z 0 ∧
        |abCoord g z 1| ≤ ((g.s : ℝ) + (1 - (g.s : ℝ) ^ 2) * ε_f) * abCoord g z 0)
    (w : Plane) (hw : ¬ (w ≠ 0 ∧ (μ.val w)⁻¹ • w ∉ U)) :
    0 ≤ abCoord g w 0 ∧ |abCoord g w 1| ≤ ((g.s : ℝ) + (1 - (g.s : ℝ) ^ 2) * ε_f) * abCoord g w 0 ∧
      |uyCoord g w 1| ≤ (1 / 2) * η * rowSpacing g * μ.val w := by
  by_cases h0 : w = 0
  · subst h0
    simp [abCoord, uyCoord]
  · have hU : (μ.val w)⁻¹ • w ∈ U := by
      by_contra hc
      exact hw ⟨h0, hc⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdirg w h0 hU
    exact ⟨h4, h5, h2.trans h3⟩

theorem fine_part (μ : PlaneNorm) (f : FlatFace μ) (e e' : Plane)
    (hee : (e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ η : ℝ, 0 < η →
      ∀ (ϱ : ℝ), 0 < ϱ → ∀ Rm : ℕ, ϱ + 1 ≤ (Rm : ℝ) →
      ∃ δ_d : ℝ, 0 < δ_d ∧ δ_d ≤ δ₀ ∧ ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ g : RoadGeometry f, (g.s : ℝ) =
        8000 / (q_s : ℝ) →
        ‖frameV g - e‖ ≤ δ_d → ‖frameW g - e'‖ ≤ δ_d →
        ∃ A_f : ℕ, ∀ τ : ℕ+ → ℝ, (∀ n, 0 ≤ τ n) → Tendsto τ atTop (𝓝 0) →
          ∃ ε : ℕ+ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ N₀ : ℕ+, ∀ n : ℕ+, N₀ ≤ n →
            ∀ Nn : ℕ, (n : ℕ) ^ 2 ≤ Nn → ∀ z : ℤ × ℤ, ‖toPlane z - ((n : ℝ) * (Nn : ℝ)) • e‖ ≤ 1 →
              ∀ γ : grid.Walk 0 z, γ.IsPath → (γ.length : ℝ) ≤ C₀ * (n : ℝ) * (Nn : ℝ) →
              ∀ ω : Config, walkExcess f.h n ω γ ≤ (Nn : ℝ) / (n : ℝ) →
              ∀ A : ℕ, A_f ≤ A →
                maxMarkedCells g n Rm ω (A * Nn) ≤ ENNReal.ofReal (τ n * (Nn : ℝ) / (n : ℝ) ^ 3) →
                ∃ (rf : ℕ) (mf : ℕ → ℕ) (Bf : Finset ℕ) (κ : ℝ) (incr : ℕ → Plane),
                  (∀ i, i ≤ rf → exitMark g n ϱ γ i = some (mf i)) ∧
                  exitMark g n ϱ γ (rf + 1) = none ∧
                  (∀ i, incr i = (1 / (n : ℝ)) • (toPlane (if i < rf then γ.support.getD (mf (i +
                    1)) 0 else z) -
                    toPlane (γ.support.getD (mf i) 0))) ∧
                  (Bf ⊆ Finset.range (rf + 1) ∧ (Bf.card : ℝ) ≤ ε n * Nn ∧
                      ∑ i ∈ Bf, μ.val (incr i) ≤
                    ε n * Nn ∧
                    ∑ i ∈ Finset.range (rf + 1), μ.val (incr i) ≤ 2 * Nn ∧ 0 ≤ κ ∧ κ ≤ 1 / 2 ∧
                    ∀ i, i ≤ rf → i ∉ Bf → 0 ≤ abCoord g (incr i) 0 ∧
                      |abCoord g (incr i) 1| ≤ κ * abCoord g (incr i) 0 ∧
                      |uyCoord g (incr i) 1| ≤ (1 / 2) * η * rowSpacing g * μ.val (incr i)) := by
  classical
  obtain ⟨δ₀, hδ₀, hdn⟩ := directionNeighborhood μ f e e' hee
  refine ⟨δ₀, hδ₀, ?_⟩
  intro q_s hq η hη ϱ hϱ Rm hRm
  obtain ⟨ε_f, δ_d, U, hεf0, hεf1, hδd0, hδd1, hUo, heU, hdir⟩ := hdn q_s hq η hη
  refine ⟨δ_d, hδd0, hδd1, ?_⟩
  intro C₀ hC₀ g hgs hV hW
  have he : e = f.a ∨ e = f.b := by
    rcases hee with ⟨h, _⟩ | ⟨h, _⟩
    exacts [Or.inl h, Or.inr h]
  obtain ⟨A_f, C_d, C_r, c_μ, N₁, hCd, hcμ, hfi⟩ := fineIncrements μ f g e he ϱ C₀ hϱ hC₀ Rm hRm
  refine ⟨A_f, ?_⟩
  intro τ hτ0 hτ
  have hext := flat_extreme μ f e he
  obtain ⟨om, hom, hsum⟩ := extreme_modulus' μ e hext U hUo heU
  have hdirg := hdir g hgs hV hW
  let dn : ℕ+ → ℝ := fun n => C_d * (1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 3 + (n : ℝ) ^ (-(1 / 10 : ℝ)) +
    τ n / (n : ℝ))
  have hdn0 : ∀ n, 0 ≤ dn n := by
    intro n
    have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
    have := hτ0 n
    have : 0 ≤ τ n / (n : ℝ) := by positivity
    have : 0 ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := by positivity
    change 0 ≤ C_d * _
    positivity
  have hdnT : Tendsto dn atTop (𝓝 0) := dn_tendsto C_d τ hτ
  let W : ℕ+ → ℝ≥0∞ := fun n => om (2 * (1 + ‖e‖) * dn n)
  have hWT : Tendsto W atTop (𝓝 0) := by
    refine hom.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using hdnT.const_mul (2 * (1 + ‖e‖))
    · have := hdn0 n
      change 0 ≤ 2 * (1 + ‖e‖) * dn n
      positivity
  have hWr : Tendsto (fun n => (W n).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hWT
    simpa [Function.comp_def] using this
  let ε : ℕ+ → ℝ := fun n => (1 + dn n) * (W n).toReal * (1 + 1 / (c_μ * ϱ)) + 1 / (n : ℝ) ^ 2
  have hεT : Tendsto ε atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
    have h2 : Tendsto (fun n : ℕ+ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hn)
    have h1 : Tendsto (fun n => (1 + dn n) * (W n).toReal * (1 + 1 / (c_μ * ϱ))) atTop (𝓝 0) := by
      have := (((tendsto_const_nhds (x := (1 : ℝ))).add hdnT).mul hWr).mul_const (1 + 1 / (c_μ * ϱ))
      simpa using this
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  refine ⟨ε, hεT, ?_⟩
  have hev : ∀ᶠ n : ℕ+ in atTop, N₁ ≤ n ∧ dn n < 1 / 2 ∧ W n < ⊤ := by
    refine (eventually_ge_atTop N₁).and ((hdnT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 /
      2))).and ?_)
    exact hWT.eventually (gt_mem_nhds (ENNReal.zero_lt_top))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, ?_⟩
  intro n hn Nn hNn z hz γ hγ hlen ω hexc A hA hmark
  obtain ⟨hN1, hdn2, hWtop⟩ := hN₀ n hn
  obtain ⟨rf, mf, hmf, hnone⟩ := fine_exists_marks g n ϱ γ
  have hnR : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hNn1 : 1 ≤ Nn := le_trans (Nat.one_le_pow _ _ n.pos) hNn
  have hNnR : (n : ℝ) ^ 2 ≤ (Nn : ℝ) := by exact_mod_cast hNn
  have hNpos : (0 : ℝ) < Nn := by
    have : (1 : ℝ) ≤ Nn := by exact_mod_cast hNn1
    linarith
  have hmark' : maxMarkedCells g n Rm ω (A_f * Nn) ≤ ENNReal.ofReal (τ n * (Nn : ℝ) / (n : ℝ) ^ 3)
    :=
    (maxMarkedCells_mono g n Rm ω (Nat.mul_le_mul_right Nn hA)).trans hmark
  set incr : ℕ → Plane := fun i => (1 / (n : ℝ)) •
    (toPlane (if i < rf then γ.support.getD (mf (i + 1)) 0 else z) - toPlane (γ.support.getD (mf i)
      0))
    with hincr
  obtain ⟨hr, hμ, hsumv, hsumμ⟩ := hfi n hN1 Nn hNn1 z hz γ hγ hlen ω hexc (τ n) (hτ0 n) hmark' rf
    mf hmf hnone
    incr (fun i => rfl)
    (C_d * (1 / (n : ℝ) ^ 2 + 1 / ((n : ℝ) * (Nn : ℝ)) + (n : ℝ) ^ (-(1 / 10 : ℝ)) + τ n / (n :
      ℝ))) rfl
  -- the actual `d` is at most `dn n`
  have hd_le : C_d * (1 / (n : ℝ) ^ 2 + 1 / ((n : ℝ) * (Nn : ℝ)) + (n : ℝ) ^ (-(1 / 10 : ℝ)) + τ n
    / (n : ℝ)) ≤
      dn n := by
    change _ ≤ C_d * _
    refine mul_le_mul_of_nonneg_left ?_ hCd.le
    have : 1 / ((n : ℝ) * (Nn : ℝ)) ≤ 1 / (n : ℝ) ^ 3 := by
      apply one_div_le_one_div_of_le (by positivity)
      calc (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 := by ring
        _ ≤ (n : ℝ) * (Nn : ℝ) := mul_le_mul_of_nonneg_left hNnR hnR.le
    linarith
  have hdNn : (C_d * (1 / (n : ℝ) ^ 2 + 1 / ((n : ℝ) * (Nn : ℝ)) + (n : ℝ) ^ (-(1 / 10 : ℝ)) +
      τ n / (n : ℝ))) * (Nn : ℝ) ≤ dn n * (Nn : ℝ) := mul_le_mul_of_nonneg_right hd_le hNpos.le
  -- sums over `Fin` versus `range`
  have hfin1 : ∑ i : Fin (rf + 1), incr (i : ℕ) = ∑ i ∈ Finset.range (rf + 1), incr i :=
    Fin.sum_univ_eq_sum_range incr (rf + 1)
  have hfin2 : ∑ i : Fin (rf + 1), μ.val (incr (i : ℕ)) = ∑ i ∈ Finset.range (rf +
      1), μ.val (incr i) :=
    Fin.sum_univ_eq_sum_range (fun i => μ.val (incr i)) (rf + 1)
  have hmain := hsum (Nn : ℝ) (dn n) hNpos (hdn0 n) hdn2 (rf + 1) (fun i : Fin (rf + 1) =>
    incr (i : ℕ))
    (by
      show ‖(∑ i : Fin (rf + 1), incr (i : ℕ)) - (Nn : ℝ) • e‖ ≤ dn n * (Nn : ℝ)
      rw [hfin1]
      exact hsumv.trans hdNn)
    (by
      show |(∑ i : Fin (rf + 1), μ.val (incr (i : ℕ))) - (Nn : ℝ)| ≤ dn n * (Nn : ℝ)
      rw [hfin2]
      exact hsumμ.trans hdNn)
  set Bf : Finset ℕ := (Finset.range (rf + 1)).filter
    (fun i => incr i ≠ 0 ∧ (μ.val (incr i))⁻¹ • incr i ∉ U) with hBf
  have hM : ∑ i ∈ Finset.univ.filter (fun i : Fin (rf + 1) =>
      (fun i : Fin (rf + 1) => incr (i : ℕ)) i ≠ 0 ∧
        (μ.val ((fun i : Fin (rf + 1) => incr (i : ℕ)) i))⁻¹ • (fun i : Fin (rf +
            1) => incr (i : ℕ))
          i ∉ U),
      μ.val ((fun i : Fin (rf + 1) => incr (i : ℕ)) i) = ∑ i ∈ Bf, μ.val (incr i) :=
    sum_fin_filter (fun i => μ.val (incr i)) (fun i => incr i ≠ 0 ∧ (μ.val (incr i))⁻¹ • incr i ∉ U)
      (rf + 1)
  rw [hM] at hmain
  have hdn1 := hdn0 n
  have hMle : ∑ i ∈ Bf, μ.val (incr i) ≤ (1 + dn n) * (Nn : ℝ) * (W n).toReal :=
    mass_le _ _ (W n) (by positivity) hWtop hmain
  have hM0 : 0 ≤ ∑ i ∈ Bf, μ.val (incr i) := Finset.sum_nonneg fun i _ => apply_nonneg _ _
  have hcp : 0 < c_μ * ϱ := mul_pos hcμ hϱ
  have hcard := card_bad_le rf (fun i => μ.val (incr i)) Bf (Finset.filter_subset _ _)
    (fun i => apply_nonneg _ _) (c_μ * ϱ) hcp (fun i hi => by simpa [mul_comm] using hμ i hi)
  have hWr0 : 0 ≤ (W n).toReal := ENNReal.toReal_nonneg
  have hPnn : 0 ≤ (1 + dn n) * (W n).toReal * (Nn : ℝ) := by positivity
  have hone : 1 ≤ (Nn : ℝ) / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hMle' : ∑ i ∈ Bf, μ.val (incr i) ≤ (1 + dn n) * (W n).toReal * (Nn : ℝ) := by
    have := hMle
    calc _ ≤ _ := this
      _ = _ := by ring
  obtain ⟨hA1, hA2⟩ := eps_arith (c_μ * ϱ) _ _ (Nn : ℝ) ((n : ℝ) ^ 2) _ hcp hMle' hPnn hone hcard
    hM0
  have hεNn : ε n * (Nn : ℝ) = (1 + dn n) * (W n).toReal * (Nn : ℝ) * (1 + 1 / (c_μ * ϱ)) +
      (Nn : ℝ) / (n : ℝ) ^ 2 := by
    change ((1 + dn n) * (W n).toReal * (1 + 1 / (c_μ * ϱ)) + 1 / (n : ℝ) ^ 2) * (Nn : ℝ) = _
    ring
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hs1 : (g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    simpa using h
  refine ⟨rf, mf, Bf, g.s + (1 - (g.s : ℝ) ^ 2) * ε_f, incr, hmf, hnone, fun i => rfl, ?_⟩
  refine ⟨Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hεNn]; exact hA1
  · rw [hεNn]; exact hA2
  · exact total_mass_le _ _ _ _ (abs_le.1 hsumμ).2 hdNn hdn2.le hNpos.le
  · exact (kappa_bounds (g.s : ℝ) ε_f hs0 hs1 hεf0.le hεf1).1
  · exact (kappa_bounds (g.s : ℝ) ε_f hs0 hs1 hεf0.le hεf1).2
  · intro i hi hiB
    have hw : ¬ (incr i ≠ 0 ∧ (μ.val (incr i))⁻¹ • incr i ∉ U) := by
      intro hcon
      exact hiB (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), hcon⟩)
    exact (fun ⟨a, b, c⟩ => ⟨a, b, c⟩) (good_incr g U ε_f η hdirg (incr i) hw)

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
