/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.SharedW0
public import LeanPool.Kepler.Nli.Certs.Gamma23.Cell3
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.SHGAMMA23KIT

/-!
# Shared W2

Kepler.Nli.RestCompact.SharedW2 — Shared W2 `SH_GAMMA23_KIT` Lemmas & `g3Fun` Bridge.

Exports:
1. `g3Fun`: `gamma3X (h0cut y1) 0 0 0 (y1^2) (y2^2) (y6^2) - 0.008 * dihXf (y1^2) (y2^2) 2 2 2
(y6^2)`
   with `g3Fun_eq_gamma3fTarget`, `g3Fun_symm`, `gamma23Full8_eq_g3Fun`, `gamma23Keep135_eq_g3Fun`.
2. Tightened 3D `g3Fun` kit (`sh_g3fun_lo_202`, `sh_g3fun_md_202`, `sh_g3fun_hi_202`,
   `sh_g3fun_md2008`, `sh_g3fun_ge202`, `sh_g3fun_pos`).
3. 0-`atan` `cosDih` bounds (`sh_dihY_gt_2089`, `sh_dihY_gt_107`) + reusable `cos_*_ge_thr` helper.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.SharedW2

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.Nli.Gamma23
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.Shards.SHGAMMA23KIT


/-! ## 1. `g3Fun` Definition, Symmetry & Exact `gamma23` Decomposition -/

/-- Real gamma-three target for the residual interval checker. -/
noncomputable def g3Fun (y1 y2 y6 : ℝ) : ℝ :=
  gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y2 * y2) (y6 * y6) -
    0.008 * dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6)

theorem g3Fun_symm (y1 y2 y6 : ℝ) : g3Fun y1 y6 y2 = g3Fun y1 y2 y6 := by
  unfold g3Fun
  have h1 : gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y6 * y6) (y2 * y2) =
      gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y2 * y2) (y6 * y6) := by
    rw [gamma3X_000_eq, gamma3X_000_eq]
    have hD : D6 (y1 * y1) (y6 * y6) (y2 * y2) = D6 (y1 * y1) (y2 * y2) (y6 * y6) := by
      unfold D6; ring
    have hdA : dihXf (y1 * y1) 2 (y2 * y2) 2 (y6 * y6) 2 = dihXf (y1 * y1) 2 (y6 * y6) 2 (y2 * y2) 2
      := by
      unfold dihXf; congr 1; congr 1
      · congr 1; unfold deltaX; ring
      · unfold deltaX4; ring
    have hdBC : dihXf (y6 * y6) 2 (y1 * y1) 2 (y2 * y2) 2 = dihXf (y6 * y6) 2 (y2 * y2) 2 (y1 * y1)
      2 := by
      unfold dihXf; congr 1; congr 1
      · congr 1; unfold deltaX; ring
      · unfold deltaX4; ring
    have hdCB : dihXf (y2 * y2) 2 (y6 * y6) 2 (y1 * y1) 2 = dihXf (y2 * y2) 2 (y1 * y1) 2 (y6 * y6)
      2 := by
      unfold dihXf; congr 1; congr 1
      · congr 1; unfold deltaX; ring
      · unfold deltaX4; ring
    have ha1 : dihXf 2 (y6 * y6) (y2 * y2) (y1 * y1) 2 2 = dihXf 2 (y2 * y2) (y6 * y6) (y1 * y1) 2 2
      := by
      unfold dihXf; congr 1; congr 1
      · congr 1; unfold deltaX; ring
      · unfold deltaX4; ring
    have ha2 : dihXf 2 (y2 * y2) (y1 * y1) (y6 * y6) 2 2 = dihXf 2 (y1 * y1) (y2 * y2) (y6 * y6) 2 2
      := by
      unfold dihXf; congr 1; congr 1
      · congr 1; unfold deltaX; ring
      · unfold deltaX4; ring
    have ha3 : dihXf 2 (y1 * y1) (y6 * y6) (y2 * y2) 2 2 = dihXf 2 (y6 * y6) (y1 * y1) (y2 * y2) 2 2
      := by
      unfold dihXf; congr 1; congr 1
      · congr 1; unfold deltaX; ring
      · unfold deltaX4; ring
    rw [hD, hdA, hdBC, hdCB, ha1, ha2, ha3]; ring
  have h2 : dihXf (y1 * y1) (y6 * y6) 2 2 2 (y2 * y2) = dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6) :=
    by
    unfold dihXf; congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · unfold deltaX4; ring
  rw [h1, h2]

theorem gamma23Full8_eq_g3Fun (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 =
      g3Fun y1 y2 y6 + g3Fun y1 y3 y5 + 0.008 * dihY y1 y2 y3 y4 y5 y6 := by
  unfold yOfX g3Fun dihY
  rw [gamma23X_eq]
  have hd135 : dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2 = dihXf (y1 * y1) (y3 * y3) 2 2 2 (y5 * y5)
    := by
    unfold dihXf; congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · unfold deltaX4; ring
  rw [hd135]; ring

theorem gamma23Keep135_eq_g3Fun (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6 =
      g3Fun y1 y3 y5 + 0.008 * dihY y1 y2 y3 y4 y5 y6 := by
  unfold yOfX g3Fun dihY
  change gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y3 * y3) (y5 * y5) +
      (dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2) * 0.008 = _
  have hd135 : dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2 = dihXf (y1 * y1) (y3 * y3) 2 2 2 (y5 * y5)
    := by
    unfold dihXf; congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · unfold deltaX4; ring
  rw [hd135]; ring

theorem g3Fun_eq_gamma3fTarget (lmY1 : Bool) (cC : ℝ) (x : Fin 6 → ℝ)
    (h0pos : 0 ≤ x 0) (h1pos : 0 ≤ x 1) (h5pos : 0 ≤ x 5)
    (hy0 : if lmY1 then x 0 ≤ 2 * h0 else 2 * h0 ≤ x 0)
    (h1 : x 1 ≤ 2 * h0) (h5 : x 5 ≤ 2 * h0) :
    g3Fun (x 0) (x 1) (x 5) + cC = gamma3fTarget lmY1 (1 / 125 : ℝ) cC x := by
  rw [← gamma3fExpr_eq_gamma3fTarget lmY1 (1 / 125 : ℝ) cC x hy0 h1 h5]
  unfold g3Fun gamma3fExpr; dsimp only
  set r := Real.sqrt 2
  have hr2 : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  rw [gamma3X_000_eq]
  have hs0 : Real.sqrt (x 0 * x 0) = x 0 := Real.sqrt_mul_self h0pos
  have hs1 : Real.sqrt (x 1 * x 1) = x 1 := Real.sqrt_mul_self h1pos
  have hs5 : Real.sqrt (x 5 * x 5) = x 5 := Real.sqrt_mul_self h5pos
  rw [hs0, hs1, hs5]
  have hvol : volY r r r (x 0) (x 1) (x 5) = Real.sqrt (D6 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) / 12
    := by
    unfold volY volXf; rw [hr2, deltaX_222]
  have hlm_eq : ∀ y : ℝ, y ≤ 2 * h0 → lmfun (y / 2) = lfun (y / 2) := fun y hy => by
    unfold lmfun lfun; rw [ite_eq_left (by linarith)]
  have hlm0 : lmfun (x 0 / 2) = lfun (x 0 / 2) * h0cut (x 0) := by
    unfold lmfun h0cut lfun
    by_cases hle : x 0 ≤ 2 * h0
    · rw [ite_eq_left (by linarith), ite_eq_left hle]; ring
    · rw [ite_eq_right (by linarith), ite_eq_right hle]; ring
  have hd_sub : dihY (x 0) (x 1) r r r (x 5) = dihXf (x 0 * x 0) (x 1 * x 1) 2 2 2 (x 5 * x 5) := by
    unfold dihY; rw [hr2]
  have hdA1 : dihXf (x 0 * x 0) (x 1 * x 1) 2 2 2 (x 5 * x 5) = dihXf (x 0 * x 0) 2 (x 5 * x 5) 2 (x
    1 * x 1) 2 := by
    unfold dihXf; congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · unfold deltaX4; ring
  have hdA2 : dihY (x 0) r (x 5) r (x 1) r = dihXf (x 0 * x 0) 2 (x 5 * x 5) 2 (x 1 * x 1) 2 := by
    unfold dihY; rw [hr2]
  have hdB1 : dihY (x 1) (x 5) r r r (x 0) = dihXf (x 1 * x 1) 2 (x 0 * x 0) 2 (x 5 * x 5) 2 := by
    unfold dihY dihXf; rw [hr2]; congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · unfold deltaX4; ring
  have hdB2 : dihY (x 1) r (x 0) r (x 5) r = dihXf (x 1 * x 1) 2 (x 0 * x 0) 2 (x 5 * x 5) 2 := by
    unfold dihY; rw [hr2]
  have hdC1 : dihY (x 5) (x 0) r r r (x 1) = dihXf (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2 := by
    unfold dihY dihXf; rw [hr2]; congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · unfold deltaX4; ring
  have hdC2 : dihY (x 5) r (x 1) r (x 0) r = dihXf (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2 := by
    unfold dihY; rw [hr2]
  have ha1 : dihY r (x 1) (x 5) (x 0) r r = dihXf 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) 2 2 := by
    unfold dihY; rw [hr2]
  have ha2 : dihY r (x 5) (x 0) (x 1) r r = dihXf 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) 2 2 := by
    unfold dihY; rw [hr2]
  have ha3 : dihY r (x 0) (x 1) (x 5) r r = dihXf 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) 2 2 := by
    unfold dihY; rw [hr2]
  unfold solY
  rw [hvol, hd_sub, hdA1, hdA2, hdB1, hdB2, hdC1, hdC2, ha1, ha2, ha3,
      hlm0, hlm_eq (x 1) h1, hlm_eq (x 5) h5]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; norm_num; ring

/-! ## 2. Generic `g3Fun` Tree Evaluator & 3-Doubling `cos` Lower-Bound Helper -/

theorem eval_g3fun_tree (lmY1 : Bool) (cC : OxI.QR) (sym : SymGroupKind)
    (hsym_ok : sym = .id ∨ sym = .z2_15_24)
    (box : CBox6) (tree : RestTree)
    (hok : checkGamma3fTree lmY1 ⟨(1 : Int), 124⟩ cC [.eta126Gt] [] sym box tree = true)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ))
    (_h0h : (qrToQ (box.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 28284 / 10000)
    (hlm0 : ∀ x : Fin 6 → ℝ, (tBox box).mem x → if lmY1 then x 0 ≤ 2 * h0 else 2 * h0 ≤ x 0)
    (hlm1 : (qrToQ (box.hi 1) : ℝ) ≤ 2 * h0) (hlm5 : (qrToQ (box.hi 5) : ℝ) ≤ 2 * h0)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) (hdom : RestCornerDom x) :
    0 < g3Fun (x 0) (x 1) (x 5) + (qrToQ cC : ℝ) ∨
      etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 > 1.34 ^ 2 := by
  have hsubDih : (qrToQ ⟨(1 : Int), 124⟩ : ℝ) = (1 / 125 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hsymG : SymInvariant sym (RestTreeGoal [gamma3fTarget lmY1 (qrToQ ⟨(1 : Int), 124⟩ : ℝ)
    (qrToQ cC : ℝ)] [.eta126Gt] []) := by
    rcases hsym_ok with rfl | rfl
    · trivial
    · intro z hz
      rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF
        refine Or.inl ⟨_, List.mem_singleton.mpr rfl, ?_⟩
        have heq : gamma3fTarget lmY1 (qrToQ ⟨(1 : Int), 124⟩ : ℝ) (qrToQ cC : ℝ) (permAct cOxIdx3
          z) =
            gamma3fTarget lmY1 (qrToQ ⟨(1 : Int), 124⟩ : ℝ) (qrToQ cC : ℝ) z := by
          unfold gamma3fTarget permAct cOxIdx3 vec6
          dsimp only
          have hd : deltaX 2 2 2 (z 0 * z 0) (z 5 * z 5) (z 1 * z 1) =
              deltaX 2 2 2 (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := by unfold deltaX; ring
          have hd0 : dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (z 0) (z 5) (z 1) =
              dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (z 0) (z 1) (z 5) := by
            unfold dihY dihXf; congr 1; congr 1
            · congr 1; unfold deltaX; ring
            · unfold deltaX4; ring
          have hd1 : dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (z 5) (z 1) (z 0) =
              dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (z 5) (z 0) (z 1) := by
            unfold dihY dihXf; congr 1; congr 1
            · congr 1; unfold deltaX; ring
            · unfold deltaX4; ring
          have hd2 : dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (z 1) (z 0) (z 5) =
              dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (z 1) (z 5) (z 0) := by
            unfold dihY dihXf; congr 1; congr 1
            · congr 1; unfold deltaX; ring
            · unfold deltaX4; ring
          have hd3 : dihY (z 0) (Real.sqrt 2) (z 5) (Real.sqrt 2) (z 1) (Real.sqrt 2) =
              dihY (z 0) (Real.sqrt 2) (z 1) (Real.sqrt 2) (z 5) (Real.sqrt 2) := by
            unfold dihY dihXf; congr 1; congr 1
            · congr 1; unfold deltaX; ring
            · unfold deltaX4; ring
          have hd4 : dihY (z 5) (Real.sqrt 2) (z 1) (Real.sqrt 2) (z 0) (Real.sqrt 2) =
              dihY (z 5) (Real.sqrt 2) (z 1) (Real.sqrt 2) (z 0) (Real.sqrt 2) := rfl
          have hd5 : dihY (z 1) (Real.sqrt 2) (z 5) (Real.sqrt 2) (z 0) (Real.sqrt 2) =
              dihY (z 1) (Real.sqrt 2) (z 5) (Real.sqrt 2) (z 0) (Real.sqrt 2) := rfl
          rw [hd, hd0, hd1, hd2, hd3]; ring
        rwa [heq] at hFp
      · simp only [List.mem_singleton] at hcg; subst hcg
        refine Or.inr (Or.inl ⟨.eta126Gt, List.mem_singleton.mpr rfl, ?_⟩)
        change etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 > 1.34 ^ 2
        have hp : etaAtEdgeLengths (z 0) (z 5) (z 1) ^ 2 =
          etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 := by
          unfold etaAtEdgeLengths etaY etaX upsX; ring_nf
        have hcgp' : etaAtEdgeLengths (z 0) (z 5) (z 1) ^ 2 > 1.34 ^ 2 := hcgp
        linarith
      · cases ho
  have h := gamma3f_tree_sound_g3analytic lmY1 ⟨(1 : Int), 124⟩ cC [.eta126Gt] [] sym box tree hok
    (fun _ => restBoxDom_of_rat h0l hlo)
    (fun y hy => ⟨lt_of_lt_of_le (by norm_num) (le_trans (hlo 0) (hy 0).1),
      lt_of_lt_of_le (by norm_num) (le_trans (hlo 1) (hy 1).1),
      lt_of_lt_of_le (by norm_num) (le_trans (hlo 5) (hy 5).1)⟩)
    (fun y hy hact => by
      have hnot : ¬ (etaAtEdgeLengths (y 0) (y 1) (y 5) ^ 2 > 1.34 ^ 2) :=
        hact.1 .eta126Gt (by simp)
      have hle : etaAtEdgeLengths (y 0) (y 1) (y 5) ^ 2 ≤ 1.34 ^ 2 := le_of_not_gt hnot
      have h0b : (2 : ℝ) ≤ y 0 ∧ y 0 ≤ 28284 / 10000 := ⟨le_trans (hlo 0) (hy 0).1, le_trans (hy
        0).2 (hhi 0)⟩
      have h1b : (2 : ℝ) ≤ y 1 ∧ y 1 ≤ 28284 / 10000 := ⟨le_trans (hlo 1) (hy 1).1, le_trans (hy
        1).2 (hhi 1)⟩
      have h5b : (2 : ℝ) ≤ y 5 ∧ y 5 ≤ 28284 / 10000 := ⟨le_trans (hlo 5) (hy 5).1, le_trans (hy
        5).2 (hhi 5)⟩
      have hups : 0 < upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5) := by
        have heq : upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5) =
            (y 0 + y 1 + y 5) * (y 0 + y 1 - y 5) * (y 0 + y 5 - y 1) * (y 1 + y 5 - y 0) := by
              unfold upsX; ring
        rw [heq]; exact mul_pos (mul_pos (mul_pos (by linarith [h0b.1, h1b.1, h5b.1]) (by linarith
          [h0b.1, h1b.1, h5b.2])) (by linarith [h0b.1, h5b.1, h1b.2])) (by linarith [h1b.1, h5b.1,
          h0b.2])
      have heta_eq : etaAtEdgeLengths (y 0) (y 1) (y 5) ^ 2 =
          (y 0 * y 0) * (y 1 * y 1) * (y 5 * y 5) / upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5) := by
        unfold etaAtEdgeLengths etaY etaX
        rw [Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg
          _)) (mul_self_nonneg _)) (le_of_lt hups))]
      rw [heta_eq, div_le_iff₀ hups] at hle
      exact gamma3f_delta3_pos_of_eta2_le h0b.1 h0b.2 h1b.1 h1b.2 h5b.1 h5b.2 (by linarith))
    hsymG x hx (fun _ => hdom)
  rcases h with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF
    rw [hsubDih] at hFp
    simp only [tBox] at hx
    have heq := g3Fun_eq_gamma3fTarget lmY1 (qrToQ cC : ℝ) x
      (by linarith [(hx 0).1, hlo 0]) (by linarith [(hx 1).1, hlo 1])
      (by linarith [(hx 5).1, hlo 5])
      (hlm0 x hx) (le_trans (hx 1).2 hlm1) (le_trans (hx 5).2 hlm5)
    exact Or.inl (by linarith)
  · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
  · cases ho

/-- Generic 3-angle-doubling cosine lower bound (`thr ≤ Real.cos ang`). -/
theorem cos_ge_of_3doublings {ang u c0 c1 c2 thr : ℝ}
    (hu_pos : 0 ≤ u) (hang : ang = 8 * u)
    (h0 : 0 ≤ c0) (hc0 : c0 ≤ Kepler.Nli.Engines.LpCompact.cosPoly10 u - u ^ 12 / 479001600)
    (h1 : 0 ≤ c1) (hc1 : c1 ≤ 2 * c0 ^ 2 - 1)
    (h2 : 0 ≤ c2) (hc2 : c2 ≤ 2 * c1 ^ 2 - 1)
    (h3 : thr ≤ 2 * c2 ^ 2 - 1) :
    thr ≤ Real.cos ang := by
  have hb := (Kepler.Nli.Engines.LpCompact.cosPoly10_sinPoly9_bound u).1
  rw [abs_of_nonneg hu_pos, abs_le] at hb
  have hcos0 : c0 ≤ Real.cos u := by linarith
  have hcos1 : c1 ≤ Real.cos (2 * u) := by
    rw [Real.cos_two_mul]; nlinarith
  have hcos2 : c2 ≤ Real.cos (4 * u) := by
    rw [show (4 * u : ℝ) = 2 * (2 * u) by ring, Real.cos_two_mul]; nlinarith
  rw [hang, show (8 * u : ℝ) = 2 * (4 * u) by ring, Real.cos_two_mul]; nlinarith

/-- Generic 4-angle-doubling cosine lower bound (`thr ≤ Real.cos ang`). -/
theorem cos_ge_of_4doublings {ang u c0 c1 c2 c3 thr : ℝ}
    (hu_pos : 0 ≤ u) (hang : ang = 16 * u)
    (h0 : 0 ≤ c0) (hc0 : c0 ≤ Kepler.Nli.Engines.LpCompact.cosPoly10 u - u ^ 12 / 479001600)
    (h1 : 0 ≤ c1) (hc1 : c1 ≤ 2 * c0 ^ 2 - 1)
    (h2 : 0 ≤ c2) (hc2 : c2 ≤ 2 * c1 ^ 2 - 1)
    (h3 : 0 ≤ c3) (hc3 : c3 ≤ 2 * c2 ^ 2 - 1)
    (h4 : thr ≤ 2 * c3 ^ 2 - 1) :
    thr ≤ Real.cos ang := by
  have hb := (Kepler.Nli.Engines.LpCompact.cosPoly10_sinPoly9_bound u).1
  rw [abs_of_nonneg hu_pos, abs_le] at hb
  have hcos0 : c0 ≤ Real.cos u := by linarith
  have hcos1 : c1 ≤ Real.cos (2 * u) := by rw [Real.cos_two_mul]; nlinarith
  have hcos2 : c2 ≤ Real.cos (4 * u) := by
    rw [show (4 * u : ℝ) = 2 * (2 * u) by ring, Real.cos_two_mul]; nlinarith
  have hcos3 : c3 ≤ Real.cos (8 * u) := by
    rw [show (8 * u : ℝ) = 2 * (4 * u) by ring, Real.cos_two_mul]; nlinarith
  rw [hang, show (16 * u : ℝ) = 2 * (8 * u) by ring, Real.cos_two_mul]; nlinarith

theorem cos_2089_ge_thr : (-9906409003457 : ℝ) / 20000000000000 ≤ Real.cos (2.089 : ℝ) := by
  refine cos_ge_of_3doublings (u := 2089 / 8000)
    (c0 := 966100151031047 / 1000000000000000)
    (c1 := 2166747509111059 / 2500000000000000)
    (c2 := 5023343258364731 / 10000000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num)
  unfold Kepler.Nli.Engines.LpCompact.cosPoly10; norm_num

theorem cos_107_ge_thr : (48012422902851 : ℝ) / 100000000000000 ≤ Real.cos (1.07 : ℝ) := by
  refine cos_ge_of_3doublings (u := 107 / 800)
    (c0 := 9910687949079309 / 10000000000000000)
    (c1 := 602771695300323 / 625000000000000)
    (c2 := 4301343146373771 / 5000000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num)
  unfold Kepler.Nli.Engines.LpCompact.cosPoly10; norm_num

/-! ## 3. All 10 `SH_GAMMA23_KIT` Exported Lemmas -/

private theorem mk3D_dom (y1 y2 y6 : ℝ) (h1l : 2.4635 ≤ y1) (h1h : y1 ≤ 2.6508)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h6l : 2 ≤ y6) (h6h : y6 ≤ Real.sqrt 8) :
    RestCornerDom (vec6 y1 y2 2 2 2 y6) := by
  have hs := Kepler.Nli.Engines.RestCompact.sqrt8_bounds
  refine restCornerDom_of_bounds (by simpa [vec6] using h1l) (by simpa [vec6] using h1h) (fun i =>
    ?_)
  fin_cases i <;> simp only [vec6] <;> constructor <;> linarith

theorem sh_g3fun_lo_202 (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2.515)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2.02) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2.02) :
    g3Fun y1 y2 y6 > 0.0006 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  have hx : (tBox g3funM1Lo202Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
    fin_cases i <;> simp only [g3funM1Lo202Box, vec6, tBox, qrToQ_toR] <;>
      constructor <;> linarith [two_hminus_lo_rat]
  have hdom := mk3D_dom y1 y2 y6 (by linarith [two_hminus_lo_rat]) (by linarith) h2l (by linarith
    [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]) h6l (by linarith
    [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  have hr := eval_g3fun_tree true ⟨(-3 : Int), 4999⟩ .z2_15_24 (Or.inr rfl)
    g3funM1Lo202Box g3funM1Lo202Tree g3fun_m1_lo_202_ok_any
    (by unfold g3funM1Lo202Box vec6; simp only [qrToQ_def]; norm_num)
    (by unfold g3funM1Lo202Box vec6; simp only [qrToQ_def]; norm_num)
    (fun i => by fin_cases i <;> (unfold g3funM1Lo202Box vec6; simp only [qrToQ_def]) <;>
      norm_num)
    (fun i => by fin_cases i <;> (unfold g3funM1Lo202Box vec6; simp only [qrToQ_def]) <;>
      norm_num)
    (fun y hy => by
      have hb := (hy 0).2
      simp only [tBox, g3funM1Lo202Box, vec6, SharedW0.qrToQ_toR] at hb
      norm_num at hb
      simp only [↓reduceIte]; linarith [two_h0_eq])
    (by unfold g3funM1Lo202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
    (by unfold g3funM1Lo202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
    (vec6 y1 y2 2 2 2 y6) hx hdom
  rcases hr with hp | he
  · left; have hc : (qrToQ ⟨(-3 : Int), 4999⟩ : ℝ) = -0.0006 := by simp only [qrToQ_def]; norm_num
    simp only [vec6] at hp; norm_num at hp; linarith
  · right; exact he

theorem sh_g3fun_md_202 (y1 y2 y6 : ℝ)
    (h1l : 2.515 ≤ y1) (h1h : y1 ≤ 2.526)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2.02) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2.02) :
    g3Fun y1 y2 y6 > 0.00018 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  have hdom := mk3D_dom y1 y2 y6 (by linarith) (by linarith) h2l (by linarith
    [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]) h6l (by linarith
    [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  have hc : (qrToQ ⟨(-9 : Int), 49999⟩ : ℝ) = -0.00018 := by simp only [qrToQ_def]; norm_num
  by_cases hm : y1 ≤ 2 * h0
  · have hx : (tBox g3funM1Md202Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [g3funM1Md202Box, vec6, tBox, qrToQ_toR] <;>
        constructor <;> linarith [two_h0_eq]
    have hr := eval_g3fun_tree true ⟨(-9 : Int), 49999⟩ .z2_15_24 (Or.inr rfl)
      g3funM1Md202Box g3funM1Md202Tree g3fun_m1_md_202_ok_any
      (by unfold g3funM1Md202Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold g3funM1Md202Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM1Md202Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM1Md202Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have hb := (hy 0).2
        simp only [tBox, g3funM1Md202Box, vec6, SharedW0.qrToQ_toR] at hb
        norm_num at hb
        simp only [↓reduceIte]; linarith [two_h0_eq])
      (by unfold g3funM1Md202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold g3funM1Md202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he
  · have hge : 2 * h0 ≤ y1 := le_of_not_ge hm
    have hx : (tBox g3funM0Md202Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [g3funM0Md202Box, vec6, tBox, qrToQ_toR] <;>
        constructor <;> linarith [two_h0_eq]
    have hr := eval_g3fun_tree false ⟨(-9 : Int), 49999⟩ .z2_15_24 (Or.inr rfl)
      g3funM0Md202Box g3funM0Md202Tree g3fun_m0_md_202_ok_any
      (by unfold g3funM0Md202Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold g3funM0Md202Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM0Md202Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM0Md202Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have h := (hy 0).1
        simp only [tBox, g3funM0Md202Box, vec6, SharedW0.qrToQ_toR] at h
        norm_num at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [two_h0_eq])
      (by unfold g3funM0Md202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold g3funM0Md202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he

theorem sh_g3fun_hi_202 (y1 y2 y6 : ℝ)
    (h1l : 2.526 ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2.02) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2.02) :
    g3Fun y1 y2 y6 > 0.0005 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  have hx : (tBox g3funM0Hi202Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
    fin_cases i <;> simp only [g3funM0Hi202Box, vec6, tBox, qrToQ_toR] <;>
      constructor <;> linarith [two_hplus_eq]
  have hdom := mk3D_dom y1 y2 y6 (by linarith) (by linarith [two_hplus_eq]) h2l (by linarith
    [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]) h6l (by linarith
    [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  have hr := eval_g3fun_tree false ⟨(-1 : Int), 1999⟩ .z2_15_24 (Or.inr rfl)
    g3funM0Hi202Box g3funM0Hi202Tree g3fun_m0_hi_202_ok_any
    (by unfold g3funM0Hi202Box vec6; simp only [qrToQ_def]; norm_num)
    (by unfold g3funM0Hi202Box vec6; simp only [qrToQ_def]; norm_num)
    (fun i => by fin_cases i <;> (unfold g3funM0Hi202Box vec6; simp only [qrToQ_def]) <;>
      norm_num)
    (fun i => by fin_cases i <;> (unfold g3funM0Hi202Box vec6; simp only [qrToQ_def]) <;>
      norm_num)
    (fun y hy => by
      have h := (hy 0).1
      simp only [tBox, g3funM0Hi202Box, vec6, SharedW0.qrToQ_toR] at h
      norm_num at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [two_h0_eq])
    (by unfold g3funM0Hi202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
    (by unfold g3funM0Hi202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
    (vec6 y1 y2 2 2 2 y6) hx hdom
  rcases hr with hp | he
  · left; have hc : (qrToQ ⟨(-1 : Int), 1999⟩ : ℝ) = -0.0005 := by simp only [qrToQ_def]; norm_num
    simp only [vec6] at hp; norm_num at hp; linarith
  · right; exact he

theorem sh_g3fun_md2008 (y1 y2 y6 : ℝ)
    (h1l : 2.515 ≤ y1) (h1h : y1 ≤ 2.526)
    (h2l : 2.008 ≤ y2) (h2h : y2 ≤ 2.02) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2.02) :
    g3Fun y1 y2 y6 > 0.0008 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  have hdom := mk3D_dom y1 y2 y6 (by linarith) (by linarith) (by linarith) (by linarith
    [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]) h6l (by linarith
    [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  have hc : (qrToQ ⟨(-1 : Int), 1249⟩ : ℝ) = -0.0008 := by simp only [qrToQ_def]; norm_num
  by_cases hm : y1 ≤ 2 * h0
  · have hx : (tBox g3funM1Md2008Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [g3funM1Md2008Box, vec6, tBox, qrToQ_toR] <;>
        constructor <;> linarith [two_h0_eq]
    have hr := eval_g3fun_tree true ⟨(-1 : Int), 1249⟩ .id (Or.inl rfl)
      g3funM1Md2008Box g3funM1Md2008Tree g3fun_m1_md2008_ok_any
      (by unfold g3funM1Md2008Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold g3funM1Md2008Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM1Md2008Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM1Md2008Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have hb := (hy 0).2
        simp only [tBox, g3funM1Md2008Box, vec6, SharedW0.qrToQ_toR] at hb
        norm_num at hb
        simp only [↓reduceIte]; linarith [two_h0_eq])
      (by unfold g3funM1Md2008Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold g3funM1Md2008Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he
  · have hge : 2 * h0 ≤ y1 := le_of_not_ge hm
    have hx : (tBox g3funM0Md2008Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [g3funM0Md2008Box, vec6, tBox, qrToQ_toR] <;>
        constructor <;> linarith [two_h0_eq]
    have hr := eval_g3fun_tree false ⟨(-1 : Int), 1249⟩ .id (Or.inl rfl)
      g3funM0Md2008Box g3funM0Md2008Tree g3fun_m0_md2008_ok_any
      (by unfold g3funM0Md2008Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold g3funM0Md2008Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM0Md2008Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM0Md2008Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have h := (hy 0).1
        simp only [tBox, g3funM0Md2008Box, vec6, SharedW0.qrToQ_toR] at h
        norm_num at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [two_h0_eq])
      (by unfold g3funM0Md2008Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold g3funM0Md2008Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he

theorem sh_g3fun_ge202 (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2.02 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    g3Fun y1 y2 y6 > 0.0026 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  have hdom := mk3D_dom y1 y2 y6 (by linarith [two_hminus_lo_rat]) (by linarith [two_hplus_eq])
    (by linarith) (le_trans h2h two_hminus_le_sqrt8) h6l (le_trans h6h two_hminus_le_sqrt8)
  have hc : (qrToQ ⟨(-13 : Int), 4999⟩ : ℝ) = -0.0026 := by simp only [qrToQ_def]; norm_num
  by_cases hm : y1 ≤ 2 * h0
  · have hx : (tBox g3funM1Ge202Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [g3funM1Ge202Box, vec6, tBox, qrToQ_toR] <;>
        constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_eq]
    have hr := eval_g3fun_tree true ⟨(-13 : Int), 4999⟩ .id (Or.inl rfl)
      g3funM1Ge202Box g3funM1Ge202Tree g3fun_m1_ge202_ok_any
      (by unfold g3funM1Ge202Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold g3funM1Ge202Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM1Ge202Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM1Ge202Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have hb := (hy 0).2
        simp only [tBox, g3funM1Ge202Box, vec6, SharedW0.qrToQ_toR] at hb
        norm_num at hb
        simp only [↓reduceIte]; linarith [two_h0_eq])
      (by unfold g3funM1Ge202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold g3funM1Ge202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he
  · have hge : 2 * h0 ≤ y1 := le_of_not_ge hm
    have hx : (tBox g3funM0Ge202Box).mem (vec6 y1 y2 2 2 2 y6) := fun i => by
      fin_cases i <;> simp only [g3funM0Ge202Box, vec6, tBox, qrToQ_toR] <;>
        constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_eq, two_hplus_eq]
    have hr := eval_g3fun_tree false ⟨(-13 : Int), 4999⟩ .id (Or.inl rfl)
      g3funM0Ge202Box g3funM0Ge202Tree g3fun_m0_ge202_ok_any
      (by unfold g3funM0Ge202Box vec6; simp only [qrToQ_def]; norm_num)
      (by unfold g3funM0Ge202Box vec6; simp only [qrToQ_def]; norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM0Ge202Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun i => by fin_cases i <;> (unfold g3funM0Ge202Box vec6; simp only [qrToQ_def]) <;>
        norm_num)
      (fun y hy => by
        have h := (hy 0).1
        simp only [tBox, g3funM0Ge202Box, vec6, SharedW0.qrToQ_toR] at h
        norm_num at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [two_h0_eq])
      (by unfold g3funM0Ge202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (by unfold g3funM0Ge202Box vec6; simp only [qrToQ_def]; linarith [two_h0_eq])
      (vec6 y1 y2 2 2 2 y6) hx hdom
    rcases hr with hp | he
    · left; simp only [vec6] at hp; norm_num at hp; linarith
    · right; exact he

/-- Global positivity of `g3Fun` on `M × S^2` (or `eta_y^2 > 1.34^2`). -/
theorem sh_g3fun_pos (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    g3Fun y1 y2 y6 > 0 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  by_cases h2g : 2.02 ≤ y2
  · rcases sh_g3fun_ge202 y1 y2 y6 h1l h1h h2g h2h h6l h6h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr h
  · by_cases h6g : 2.02 ≤ y6
    · rcases sh_g3fun_ge202 y1 y6 y2 h1l h1h h6g h6h h2l h2h with h | h
      · exact Or.inl (by rw [← g3Fun_symm]; linarith)
      · exact Or.inr (by
          have hs : etaAtEdgeLengths y1 y6 y2 ^ 2 = etaAtEdgeLengths y1 y2 y6 ^ 2 := by
            unfold etaAtEdgeLengths etaY etaX upsX; ring_nf
          linarith)
    · have h2le : y2 ≤ 2.02 := le_of_not_ge h2g
      have h6le : y6 ≤ 2.02 := le_of_not_ge h6g
      by_cases ha : y1 ≤ 2.515
      · rcases sh_g3fun_lo_202 y1 y2 y6 h1l ha h2l h2le h6l h6le with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr h
      · by_cases hb : y1 ≤ 2.526
        · rcases sh_g3fun_md_202 y1 y2 y6 (le_of_not_ge ha) hb h2l h2le h6l h6le with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr h
        · rcases sh_g3fun_hi_202 y1 y2 y6 (le_of_not_ge hb) h1h h2l h2le h6l h6le with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr h

private theorem cosDih_v4_inv_gt (thr : ℝ) (p : Fin 6 → Fin 6)
    (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (z : Fin 6 → ℝ) :
    cosDihCmpTarget thr true (permAct p z) = cosDihCmpTarget thr true z := by
  unfold cosDihCmpTarget permAct deltaX4 upsX
  rcases hp with rfl | rfl | rfl <;> simp only [cOxIdx1, cOxIdx2, cOxIdx3, vec6] <;> ring_nf

theorem eval_cosDih_gt_tree (ang : ℝ) (hang0 : 0 ≤ ang) (hangpi : ang ≤ Real.pi)
    (thr : OxI.QR) (hcos : (qrToQ thr : ℝ) ≤ Real.cos ang)
    (cgs : List CornerGuardKind) (sym : SymGroupKind)
    (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAnalytic56 ([RestDagSpec.cosDih thr true].map RestDagSpec.toAnalytic) cgs []
      sym box tree = true)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ))
    (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hsym_cgs : SymInvariant sym (RestTreeGoal ([RestDagSpec.cosDih thr true].map
      RestDagSpec.target) cgs []))
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) (hdom : cgs ≠ [] → RestCornerDom x) :
    dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > ang ∨ (∃ cg ∈ cgs, cornerGuardProp cg x) := by
  have h := restSpec_tree_sound_goal_analytic [.cosDih thr true] cgs [] sym box tree
    (RestTreeGoal ([RestDagSpec.cosDih thr true].map RestDagSpec.target) cgs []) hok
    (fun _ => restBoxDom_of_rat h0l hlo)
    (tBox_pos_of_ge2 hlo) (tBox_del_of_wide8001 h0l h0h hlo hhi)
    (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; trivial)
    (fun _ _ hg => hg) hsym_cgs.toOn
    (fun F x y hFs hcgs _ _ _ hle hy => by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hFs; subst F
      rw [hcgs] at hy
      rcases hy with ⟨F', hF', hp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF'; subst hF'
        exact Or.inl ⟨_, by simp, lt_of_lt_of_le hp hle⟩
      · cases hc
      · cases ho)
    x hx hdom
  rcases h with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF; subst hF
    have h0pos : 0 < x 0 := tBox_pos_of_ge2 hlo x hx 0
    have hdel : 0 < deltaXY x := tBox_del_of_wide8001 h0l h0h hlo hhi x hx
    have h48 : ∀ i : Fin 6, (4 : ℝ) ≤ x i * x i ∧ x i * x i ≤ 8.001 := fun i => by
      have h1 : (2 : ℝ) ≤ x i := le_trans (hlo i) (hx i).1
      have h2 : x i ≤ 22627417 / 8000000 := le_trans (hx i).2 (hhi i)
      exact ⟨by nlinarith, by nlinarith⟩
    have hu1 : 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
      unfold upsX; nlinarith [(h48 0).1, (h48 0).2, (h48 1).1, (h48 1).2, (h48 5).1, (h48 5).2]
    have hu2 : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by
      unfold upsX; nlinarith [(h48 0).1, (h48 0).2, (h48 2).1, (h48 2).2, (h48 4).1, (h48 4).2]
    exact Or.inl (dihY_gt_of_cosDihCmp_pos hang0 hangpi hcos h0pos hdel hu1 hu2 hFp)
  · exact Or.inr ⟨cg, hcg, hcgp⟩
  · cases ho

theorem sh_dihY_gt_2089 (x : Fin 6 → ℝ)
    (h1l : 2 * hminus ≤ x 0) (h1h : x 0 ≤ 2 * hplus)
    (h2l : 2 ≤ x 1) (h2h : x 1 ≤ 2.02) (h3l : 2 ≤ x 2) (h3h : x 2 ≤ 2.02)
    (h4l : 2 ≤ x 3) (h4h : x 3 ≤ Real.sqrt 8)
    (h5l : 2 ≤ x 4) (h5h : x 4 ≤ 2.02) (h6l : 2 ≤ x 5) (h6h : x 5 ≤ 2.02) :
    dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2.089 ∨
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < 2 := by
  have hx : (tBox cosDihGt2089Box).mem x := fun i => by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cosDihGt2089Box,
      vec6, tBox, qrToQ_toR] <;>
      constructor <;> linarith [two_hminus_lo_rat, two_hplus_eq, sqrt8_le_rat]
  have hdom : RestCornerDom x := restCornerDom_of_hminus h1l h1h (fun i => by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith
      [two_hminus_lo_rat, two_hplus_le_sqrt8, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  have hthr : (qrToQ ⟨(-9906409003457 : Int), 19999999999999⟩ : ℝ) ≤ Real.cos (2.089 : ℝ) := by
    have hq : (qrToQ ⟨(-9906409003457 : Int), 19999999999999⟩ : ℝ) = (-9906409003457 : ℝ) /
      20000000000000 := by rw [qrToQ_toR]; norm_num
    rw [hq]; exact cos_2089_ge_thr
  have hsym_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ z : Fin 6 → ℝ, RestTreeGoal ([RestDagSpec.cosDih ⟨(-9906409003457 : Int), 19999999999999⟩
        true].map RestDagSpec.target) [.rad2Lt2] [] (permAct p z) →
        RestTreeGoal ([RestDagSpec.cosDih ⟨(-9906409003457 : Int), 19999999999999⟩ true].map
          RestDagSpec.target) [.rad2Lt2] [] z := by
    intro p hp z hz
    rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF; subst hF
      exact Or.inl ⟨(RestDagSpec.cosDih ⟨(-9906409003457 : Int), 19999999999999⟩ true).target, by
        simp,
        by dsimp only [RestDagSpec.target] at hFp ⊢; rwa [cosDih_v4_inv_gt _ p hp z] at hFp⟩
    · simp only [List.mem_singleton] at hcg; subst hcg
      exact Or.inr (Or.inl ⟨.rad2Lt2, List.mem_singleton.mpr rfl, by
        dsimp only [cornerGuardProp] at hcgp ⊢
        rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
    · cases ho
  have hr := eval_cosDih_gt_tree 2.089 (by norm_num) (by linarith [Real.pi_gt_three])
    ⟨(-9906409003457 : Int), 19999999999999⟩ hthr [.rad2Lt2] .v4
    cosDihGt2089Box cosDihGt2089Tree cos_dih_gt_2089_ok
    (by unfold cosDihGt2089Box vec6; simp only [qrToQ_def]; norm_num)
    (by unfold cosDihGt2089Box vec6; simp only [qrToQ_def]; norm_num)
    (fun i => by fin_cases i <;> (unfold cosDihGt2089Box vec6; simp only [qrToQ_def]) <;>
      norm_num)
    (fun i => by fin_cases i <;> (unfold cosDihGt2089Box vec6; simp only [qrToQ_def]) <;>
      norm_num)
    ⟨hsym_p cOxIdx1 (Or.inl rfl), hsym_p cOxIdx2 (Or.inr (Or.inl rfl)), hsym_p cOxIdx3 (Or.inr
      (Or.inr rfl))⟩
    x hx (fun _ => hdom)
  rcases hr with hd | ⟨cg, hcg, hcgp⟩
  · exact Or.inl hd
  · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp

theorem sh_dihY_gt_107 (x : Fin 6 → ℝ)
    (h1l : 2 * hminus ≤ x 0) (h1h : x 0 ≤ 2 * hplus)
    (h2l : 2 ≤ x 1) (h2h : x 1 ≤ 2 * hminus) (h3l : 2 ≤ x 2) (h3h : x 2 ≤ 2 * hminus)
    (h4l : 2 ≤ x 3) (h4h : x 3 ≤ Real.sqrt 8)
    (h5l : 2 ≤ x 4) (h5h : x 4 ≤ 2 * hminus) (h6l : 2 ≤ x 5) (h6h : x 5 ≤ 2 * hminus) :
    dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 1.07 ∨
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < 2 ∨
      etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 > 1.34 ^ 2 ∨
        etaAtEdgeLengths (x 0) (x 2) (x 4) ^ 2 > 1.34 ^ 2 := by
  have hx : (tBox cosDihGt107Box).mem x := fun i => by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cosDihGt107Box,
      vec6, tBox, qrToQ_toR] <;>
      constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_hplus_eq, sqrt8_le_rat]
  have hdom : RestCornerDom x := restCornerDom_of_hminus h1l h1h (fun i => by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith
      [two_hminus_lo_rat, two_hminus_le_sqrt8, two_hplus_le_sqrt8])
  have hthr : (qrToQ ⟨(48012422902851 : Int), 99999999999999⟩ : ℝ) ≤ Real.cos (1.07 : ℝ) := by
    have hq : (qrToQ ⟨(48012422902851 : Int), 99999999999999⟩ : ℝ) = (48012422902851 : ℝ) /
      100000000000000 := by rw [qrToQ_toR]; norm_num
    rw [hq]; exact cos_107_ge_thr
  have hsym_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ z : Fin 6 → ℝ, RestTreeGoal ([RestDagSpec.cosDih ⟨(48012422902851 : Int), 99999999999999⟩
        true].map RestDagSpec.target)
        [.rad2Lt2, .eta126Gt, .eta135Gt] [] (permAct p z) →
        RestTreeGoal ([RestDagSpec.cosDih ⟨(48012422902851 : Int), 99999999999999⟩ true].map
          RestDagSpec.target)
        [.rad2Lt2, .eta126Gt, .eta135Gt] [] z := by
    intro p hp z hz
    rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF; subst hF
      exact Or.inl ⟨(RestDagSpec.cosDih ⟨(48012422902851 : Int), 99999999999999⟩ true).target, by
        simp,
        by dsimp only [RestDagSpec.target] at hFp ⊢; rwa [cosDih_v4_inv_gt _ p hp z] at hFp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
      rcases hcg with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨.rad2Lt2, by simp, by
          dsimp only [cornerGuardProp] at hcgp ⊢
          rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
      · rcases hp with rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨.eta135Gt, by simp, by
            change etaAtEdgeLengths (z 0) (z 2) (z 4) ^ 2 > 1.34 ^ 2
            have : etaAtEdgeLengths (permAct cOxIdx1 z 0) (permAct cOxIdx1 z 1)
              (permAct cOxIdx1 z 5) ^ 2 =
                etaAtEdgeLengths (z 0) (z 2) (z 4) ^ 2 := by
                  unfold permAct cOxIdx1 vec6 etaAtEdgeLengths etaY etaX upsX
                  ring_nf
            dsimp only [cornerGuardProp] at hcgp; linarith [hcgp]⟩)
        · exact Or.inr (Or.inl ⟨.eta135Gt, by simp, by
            change etaAtEdgeLengths (z 0) (z 2) (z 4) ^ 2 > 1.34 ^ 2
            have : etaAtEdgeLengths (permAct cOxIdx2 z 0) (permAct cOxIdx2 z 1)
              (permAct cOxIdx2 z 5) ^ 2 =
                etaAtEdgeLengths (z 0) (z 2) (z 4) ^ 2 := by
                  unfold permAct cOxIdx2 vec6 etaAtEdgeLengths etaY etaX upsX
                  ring_nf
            dsimp only [cornerGuardProp] at hcgp; linarith [hcgp]⟩)
        · exact Or.inr (Or.inl ⟨.eta126Gt, by simp, by
            change etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 > 1.34 ^ 2
            have : etaAtEdgeLengths (permAct cOxIdx3 z 0) (permAct cOxIdx3 z 1)
              (permAct cOxIdx3 z 5) ^ 2 =
                etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 := by
                  unfold permAct cOxIdx3 vec6 etaAtEdgeLengths etaY etaX upsX
                  ring_nf
            dsimp only [cornerGuardProp] at hcgp; linarith [hcgp]⟩)
      · rcases hp with rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨.eta126Gt, by simp, by
            change etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 > 1.34 ^ 2
            have : etaAtEdgeLengths (permAct cOxIdx1 z 0) (permAct cOxIdx1 z 2)
              (permAct cOxIdx1 z 4) ^ 2 =
                etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 := by
                  unfold permAct cOxIdx1 vec6 etaAtEdgeLengths etaY etaX upsX
                  ring_nf
            dsimp only [cornerGuardProp] at hcgp; linarith [hcgp]⟩)
        · exact Or.inr (Or.inl ⟨.eta126Gt, by simp, by
            change etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 > 1.34 ^ 2
            have : etaAtEdgeLengths (permAct cOxIdx2 z 0) (permAct cOxIdx2 z 2)
              (permAct cOxIdx2 z 4) ^ 2 =
                etaAtEdgeLengths (z 0) (z 1) (z 5) ^ 2 := by
                  unfold permAct cOxIdx2 vec6 etaAtEdgeLengths etaY etaX upsX
                  ring_nf
            dsimp only [cornerGuardProp] at hcgp; linarith [hcgp]⟩)
        · exact Or.inr (Or.inl ⟨.eta135Gt, by simp, by
            change etaAtEdgeLengths (z 0) (z 2) (z 4) ^ 2 > 1.34 ^ 2
            have : etaAtEdgeLengths (permAct cOxIdx3 z 0) (permAct cOxIdx3 z 2)
              (permAct cOxIdx3 z 4) ^ 2 =
                etaAtEdgeLengths (z 0) (z 2) (z 4) ^ 2 := by
                  unfold permAct cOxIdx3 vec6 etaAtEdgeLengths etaY etaX upsX
                  ring_nf
            dsimp only [cornerGuardProp] at hcgp; linarith [hcgp]⟩)
    · cases ho
  have hr := eval_cosDih_gt_tree 1.07 (by norm_num) (by linarith [Real.pi_gt_three])
    ⟨(48012422902851 : Int), 99999999999999⟩ hthr [.rad2Lt2, .eta126Gt, .eta135Gt] .v4
    cosDihGt107Box cosDihGt107Tree cos_dih_gt_107_ok
    (by unfold cosDihGt107Box vec6; simp only [qrToQ_def]; norm_num)
    (by unfold cosDihGt107Box vec6; simp only [qrToQ_def]; norm_num)
    (fun i => by fin_cases i <;> (unfold cosDihGt107Box vec6; simp only [qrToQ_def]) <;>
      norm_num)
    (fun i => by fin_cases i <;> (unfold cosDihGt107Box vec6; simp only [qrToQ_def]) <;>
      norm_num)
    ⟨hsym_p cOxIdx1 (Or.inl rfl), hsym_p cOxIdx2 (Or.inr (Or.inl rfl)), hsym_p cOxIdx3 (Or.inr
      (Or.inr rfl))⟩
    x hx (fun _ => hdom)
  rcases hr with hd | ⟨cg, hcg, hcgp⟩
  · exact Or.inl hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
    rcases hcg with rfl | rfl | rfl
    · exact Or.inr (Or.inl hcgp)
    · exact Or.inr (Or.inr (Or.inl hcgp))
    · exact Or.inr (Or.inr (Or.inr hcgp))

end Kepler.Nli.RestCompact.SharedW2
