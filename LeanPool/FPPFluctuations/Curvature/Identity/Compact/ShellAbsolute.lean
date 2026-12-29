/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Absolute
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Ratio
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Scales
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The absolute bound of Proposition l:compact (1) from the shell hypothesis. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The statement assumed as `h_joinedTests_of_shellZ_le` in
`compact_cut_absolute_of_shellZ_le_of_inputs`. -/
private abbrev JoinedTestsOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω

/-- The statement assumed as `h_scaleR_growth` in `compact_cut_absolute_of_shellZ_le_of_inputs`.
-/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_profile` in `compact_cut_absolute_of_shellZ_le_of_inputs`. -/
private abbrev ProfileInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t)

/-- The statement assumed as `h_strict` in `compact_cut_absolute_of_shellZ_le_of_inputs`. -/
private abbrev StrictInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}

/-- The conclusion of `compact_cut_absolute_of_shellZ_le_of_inputs`. -/
private abbrev CompactCutAbsoluteOfShellZLeOfInputsConclusion (μ : PtNorm 1) : Prop :=
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ),
        0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          ∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t

/-- The proof of `compact_cut_absolute_of_shellZ_le_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem compact_cut_absolute_of_shellZ_le_of_inputs_core
    (h_joinedTests_of_shellZ_le : JoinedTestsOfShellZLeInput)
    (h_scaleR_growth : ScaleRGrowthInput) (h_profile : ProfileInput) (h_strict : StrictInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    CompactCutAbsoluteOfShellZLeOfInputsConclusion μ := by
  unfold CompactCutAbsoluteOfShellZLeOfInputsConclusion
  intro c₁ uStar hc₁ huStar huStar'
  let γ : ℝ := 1 / 100
  let ε' : ℝ := 1 / 20
  obtain ⟨ε₀, hε₀, hJ⟩ :=
    h_joinedTests_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
      γ ε' (by norm_num [γ]) (by norm_num [γ]) (by norm_num [ε']) (by norm_num [ε'])
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, hJ⟩ := hJ ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam' B hB
  obtain ⟨a, C, ha, hC, k₀, hJ⟩ := hJ lam hlam hlam'
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let D := B + 2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨K, hK, hscale⟩ := compact_scaleR_upper (D := 2 * D) hc
  let H₀ := 2 + 2 / c ^ 2
  have hH₀ : 1 ≤ H₀ := by dsimp [H₀]; linarith only [show 0 ≤ 2 / c ^ 2 by positivity]
  obtain ⟨E₀, hE₀, hErr⟩ := compact_joined_error hC hD
    (show 0 < γ by norm_num [γ]) (by norm_num [γ]) hK hH₀
  have hBpos : 0 < B := by linarith
  have hBa := hBpos.le
  let V := max B (1 / c ^ 2)
  have hV : 0 < V := hBpos.trans_le (le_max_left ..)
  obtain ⟨p₀, p, cP, CP, u, hp₀, hp, hcP, hCP, hu, hprofile⟩ := h_profile F hU P hP μ hμ
  have hp' : 0 ≤ p := by linarith
  let U := uStar / (4 * B ^ 2)
  have hU₀ : 0 < U := by dsimp [U]; positivity
  obtain ⟨m, hm, hmin⟩ := exists_le_secondDiff_of_strictConvex μ
    (h_strict F hU P hP μ hμ) (5 / 4) U hU₀
  obtain ⟨R, hR, hcut⟩ := profileScale_exists_scaleU_le μ hU₀ hm hmin
  obtain ⟨kR, hkR⟩ := exists_nat_ge R
  let A := (1 + ε') * CP * (1 + 2 * B * V) ^ p * K * (2 * D) ^ (1 / 10 : ℝ)
  let A' := (1 + E₀) * (1 + B) ^ (1 / 2 : ℝ) * (2 * D) ^ (1 / 20 : ℝ)
  let CB := max (A + A') C
  have hCB : 0 < CB := hC.trans_le (le_max_right ..)
  refine ⟨CB, hCB, max 2 (max k₀ kR), ?_⟩
  intro k hk t ht r hrL hrN i₀ y₀ ω Z hZ hshell
  dsimp only
  let L : ℕ := k ^ 19
  let o := cutSite L i₀ y₀
  let N := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
  let s := D * r
  let i : ℤ := i₀ - ⌊s / (L : ℝ)⌋₊
  let j : ℤ := i₀ + ⌊s / (L : ℝ)⌋₊
  let h := (y₀ : ℝ) - t * ((i₀ : ℝ) * L)
  let E := fun l x y => C * (Z + Real.log (profileH μ t h s x y)) ^ C *
    chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t
  let Q := scaleR μ r t
  let Y := scaledY μ t o r
  let X := scaledU o r
  let Cst := CB * (1 + Z) ^ CB
  have hk2 : 2 ≤ k := (le_max_left ..).trans hk
  have hL₂ : 2 ≤ L := hk2.trans (Nat.le_self_pow (by decide : 19 ≠ 0) k)
  have hL : 1 ≤ L := by omega
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLr : (L : ℝ) ≤ r := by simpa only [L, Nat.cast_pow] using hrL
  have hr₁ := hL₁.trans hLr
  have hrpos := zero_lt_one.trans_le hr₁
  have hrN' : r ≤ N / (2 * B) := hrN
  have hsN : s ≤ N := by
    have hh := (le_div_iff₀ (show 0 < 2 * B by linarith)).mp hrN'
    dsimp [s, D]
    nlinarith only [hh, mul_nonneg (show 0 ≤ B - 2 by linarith) hrpos.le]
  have hrs : r ≤ s := le_mul_of_one_le_left hrpos.le hD
  have htest : TestsWithError μ t L i j (2 * D * r) a (uStar / 2) ε' E ω := by
    rw [mul_assoc]
    simpa only [L, Nat.cast_pow, i, j, s, E, h] using hJ k ((le_max_left k₀ kR).trans
      ((le_max_right ..).trans hk)) t ht i₀ y₀ ω r Z
      hrL (hrs.trans hsN) hZ hshell s (hrL.trans hrs) hsN
  have hqpos (l : ℝ) (hl : 1 ≤ l) : 0 < scaleR μ l t :=
    (mul_pos hc (by positivity : 0 < l ^ (1 / 4 : ℝ))).trans_le ((hg t ht l l hl le_rfl).2.2)
  have hQ : 0 < Q := hqpos r hr₁
  have hgrowth : ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / l) * scaleR μ l t :=
    fun l s hl hls => ⟨(hg t ht l s hl hls).1, (hg t ht l s hl hls).2.1⟩
  have hqup := hscale (fun l => scaleR μ l t) r hr₁ hQ hgrowth
  have hcQ : c * Q ≤ scaleR μ s t := by
    have hh := hgrowth r s hr₁ hrs
    exact (show c * Q ≤ c * (s / r) ^ (1 / 10 : ℝ) * Q by
      have hp := Real.one_le_rpow ((one_le_div hrpos).mpr hrs) (by norm_num : 0 ≤ (1 / 10 : ℝ))
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le) hQ.le]).trans
        hh.1
  let T := 1 + E₀ * (1 + Z) ^ C
  have hT : 1 ≤ T := by dsimp [T]; exact le_add_of_nonneg_right (by positivity)
  have hE (M l : ℝ) (hM : 0 ≤ M) (hl : (L : ℝ) ≤ l) (hl' : l ≤ 2 * D * r)
      (x y : Vertex 1) (hx : |Y x| ≤ M) (hy : |Y y| ≤ M) :
      E l x y ≤ T * (1 + M) ^ (1 / 2 : ℝ) * (l / r) ^ (1 / 20 : ℝ) * Q := by
    refine (hErr μ t h Z r o hrpos hZ hQ hqup
      (fun m hm x y hx hy => compact_profileH_bound μ t r s L i₀ y₀ hc hQ hcQ hm hx hy)
      M l hM (hL₁.trans hl) hl' x y hx hy).trans ?_
    have hlpos : 0 < l := zero_lt_one.trans_le (hL₁.trans hl)
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨hspan, hwin⟩ := compact_square_window hL hLr hB i₀ y₀
  change ((j : ℝ) - i) * L ≤ 2 * s at hspan
  rw [← mul_assoc] at hspan
  intro i' j' y w hx hy hgap
  let l := ((j' : ℝ) - i') * L
  have hgap' : r / B ≤ l := by
    have hgap : 1 / B ≤ l / r := by simpa only [l, L, Nat.cast_pow] using hgap
    have hh := (le_div_iff₀ hrpos).mp hgap
    linarith only [show r / B = 1 / B * r by ring, hh]
  have hlpos : 0 < l := (div_pos hrpos hBpos).trans_le hgap'
  have hij : i' < j' := by
    by_contra! hh
    have hh' : (j' : ℝ) ≤ i' := by exact_mod_cast hh
    exact hlpos.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh') (by positivity))
  have hlL : (L : ℝ) ≤ l := by
    have hh : (1 : ℝ) ≤ (j' : ℝ) - i' := by
      exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + i' ≤ j' by omega))
    exact le_mul_of_one_le_left (by positivity) hh
  have hl₁ := hL₁.trans hlL
  have hLpos : 0 < (L : ℤ) := by omega
  have hi : i ≤ i' := le_of_mul_le_mul_right ((hwin _ hx.1).1.trans (by
    change i' * (L : ℤ) - L ≤ i' * L
    omega)) hLpos
  have hj : j' ≤ j := le_of_mul_le_mul_right ((show j' * (L : ℤ) ≤
    (cutSite L j' w).1 + L by change j' * (L : ℤ) ≤ j' * L + L; omega).trans
      (hwin _ hy.1).2) hLpos
  have hlhi : l ≤ 2 * D * r := by
    refine le_trans (b := ((j : ℝ) - i) * L) ?_ hspan
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub (by exact_mod_cast hj) (by exact_mod_cast hi)) (by positivity)
  have hcomp : scaleW μ r t ≤ V * scaleW μ l t := by
    change Q ^ 2 ≤ V * scaleR μ l t ^ 2
    have hql : 0 < scaleR μ l t := hqpos l hl₁
    rcases le_total l r with hh | hh
    · have hratio : r / l ≤ B := by
        apply (div_le_iff₀ hlpos).mpr
        exact (mul_comm l B) ▸ ((div_le_iff₀ hBpos).mp hgap')
      have hsqrt : Q ≤ Real.sqrt B * scaleR μ l t :=
        (hgrowth l r hl₁ hh).2.trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hratio) hql.le)
      calc
        _ ≤ (Real.sqrt B * scaleR μ l t) ^ 2 := pow_le_pow_left₀ hQ.le hsqrt 2
        _ = B * scaleR μ l t ^ 2 := by rw [mul_pow, Real.sq_sqrt hBa]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
    · have hcQ' : c * Q ≤ scaleR μ l t := by
        have hpow := Real.one_le_rpow ((one_le_div hrpos).mpr hh) (by norm_num : 0 ≤ (1 / 10 : ℝ))
        refine le_trans ?_ (hgrowth r l hr₁ hh).1
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hpow) hQ.le
      have hh' := pow_le_pow_left₀ (mul_nonneg hc.le hQ.le) hcQ' 2
      rw [mul_pow] at hh'
      calc
        _ ≤ scaleR μ l t ^ 2 / c ^ 2 := (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by rwa [mul_comm])
        _ = (1 / c ^ 2) * scaleR μ l t ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
  have hKr : R ≤ r := by
    have hkR' : kR ≤ k := (le_max_right k₀ kR).trans ((le_max_right ..).trans hk)
    have hkr : (k : ℝ) ≤ L := by exact_mod_cast (Nat.le_self_pow (by decide : 19 ≠ 0) k)
    exact hkR.trans ((by exact_mod_cast hkR' : (kR : ℝ) ≤ k).trans (hkr.trans hLr))
  have hsmall : 2 * B * scaleW μ r t ≤ (uStar / 2) * l := by
    have hu := (div_le_iff₀ hrpos).mp (hcut t ht r hKr)
    change scaleW μ r t ≤ U * r at hu
    calc
      _ ≤ 2 * B * (U * r) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (uStar / 2) * (r / B) := by dsimp [U]; field_simp [hBpos.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap' (by positivity)
  have hε₀' : 0 ≤ ε' := by norm_num [ε']
  have hε₁' : ε' ≤ 1 := by norm_num [ε']
  obtain ⟨S, hS, hSb⟩ := compact_cut_absolute hL₂ hrpos (by linarith : 1 ≤ 2 * D) hQ hBa
    hK hCP hp' hV hε₀' hε₁' (show 0 ≤ T * (1 + B) ^ (1 / 2 : ℝ) by positivity)
    htest hqpos hqup (fun l hl v => (hprofile t ht l hl).2 v) (fun l hl hl' => hE B l hBa hl hl')
    hi hij hj hlhi hcomp hsmall hx.2 hy.2
  refine ⟨S, hS, hSb.trans (mul_le_mul_of_nonneg_right ?_ hQ.le)⟩
  have hZ₁ : 1 ≤ 1 + Z := by linarith
  have hZC : 1 ≤ (1 + Z) ^ C := Real.one_le_rpow hZ₁ hC.le
  have hAT : T ≤ (1 + E₀) * (1 + Z) ^ C := by dsimp [T]; linarith only [hZC]
  have hAA : 0 ≤ A := by dsimp [A, ε']; positivity
  calc
    _ ≤ A * (1 + Z) ^ C + A' * (1 + Z) ^ C := by
      have hA' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAT
        (show 0 ≤ (1 + B) ^ (1 / 2 : ℝ) by positivity))
        (show 0 ≤ (2 * D) ^ (1 / 20 : ℝ) by positivity)
      change A + T * (1 + B) ^ (1 / 2 : ℝ) * (2 * D) ^ (1 / 20 : ℝ) ≤
        A * (1 + Z) ^ C + A' * (1 + Z) ^ C
      dsimp [A']
      linarith only [hA', le_mul_of_one_le_right hAA hZC]
    _ = (A + A') * (1 + Z) ^ C := by ring
    _ ≤ _ := mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow_of_exponent_le hZ₁ (le_max_right ..)) (by positivity) hCB.le

/-- The absolute cut-cost bound, conditional on the published profile and joined-test inputs. -/
theorem compact_cut_absolute_of_shellZ_le_of_inputs
    (h_joinedTests_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_profile : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_strict : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ),
        0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          ∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t :=
  compact_cut_absolute_of_shellZ_le_of_inputs_core h_joinedTests_of_shellZ_le h_scaleR_growth
    h_profile h_strict F hU P hP μ hμ

end FPPCurvature
