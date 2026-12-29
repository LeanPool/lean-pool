/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop38.Hyp
public import LeanPool.PlanarHalvingLines.Process.RandomChoices
public import LeanPool.PlanarHalvingLines.Packing.FlagInput
public import LeanPool.PlanarHalvingLines.Prop37.Statement

/-! # The final contradiction from the segment bounds -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop38

open Finset Process SlopeTree TreeInput Packing

open Classical in
/-- The ks given by `![2 / Pa.A, Pa.κ, κx]`. -/
def ks (Pa : Params) (κx : ℝ) : Fin 3 → ℝ := ![2 / Pa.A, Pa.κ, κx]

open Classical in
/-- The fam given by `Choices.choiceFam (treeInput M σ) Pa n`. -/
abbrev fam (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n] :
    (Choices.Draw n Pa.nR Pa.J) → Proc M.N M.Φ (ℕ × ℤ) :=
  Choices.choiceFam (treeInput M σ) Pa n

open Classical in
theorem ks_zero (Pa : Params) (κx : ℝ) : ks Pa κx 0 = 2 / Pa.A := rfl
open Classical in
theorem ks_one (Pa : Params) (κx : ℝ) : ks Pa κx 1 = Pa.κ := rfl
open Classical in
theorem ks_two (Pa : Params) (κx : ℝ) : ks Pa κx 2 = κx := rfl

open Classical in
theorem avg_err_eq6_3 {Θ : Type} [Fintype Θ] {w : Θ → ℝ} (hw1 : ∑ θ, w θ = 1)
    (q Cq c3 c5 α ctK Cc δK : ℝ) (n : ℕ) (eN eS X : Θ → ℝ) :
    avg w (fun θ => Lemma63.errorEq63 q Cq c3 c5 α ctK Cc δK n (eN θ) (eS θ) (X θ)) =
      Lemma63.errorEq63 q Cq c3 c5 α ctK Cc δK n (avg w eN) (avg w eS) (avg w X) := by
  unfold Lemma63.errorEq63 avg
  have e : ∀ θ, w θ * (n * ((1 / q) * Real.logb 2 Cq + c5) + c3 / 2 * Cc * (δK + eN θ + eS θ +
      δK * ((4 / α) * (1 + (6 / ctK) * X θ)))) =
      (n * ((1 / q) * Real.logb 2 Cq + c5) + c3 / 2 * Cc * (δK + δK * (4 / α))) * w θ
        + c3 / 2 * Cc * (w θ * eN θ) + c3 / 2 * Cc * (w θ * eS θ)
        + c3 / 2 * Cc * δK * (4 / α) * (6 / ctK) * (w θ * X θ) := by
    intro θ; ring
  simp only [e, sum_add_distrib, ← mul_sum, hw1]
  ring

open Classical in
theorem avgDsel_fam (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ) [NeZero n]
    (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) :
    avg (Choices.wθ n Pa.δK) (fun ω => Dsel (fam M σ Pa n ω) n) =
      Rectangles.Dbar Pa.δK Pa.nR * Nsel (fam M σ Pa n (Choices.origin n Pa.J hR)) n :=
  avg_Dsel_eq (treeInput M σ) (fun _ => rfl) _ (Choices.hDbar (treeInput M σ) Pa n hδ hR)
    (Choices.origin n Pa.J hR) n

open Classical in
theorem avg_le_const {Θ : Type} [Fintype Θ] {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    {f : Θ → ℝ} {c : ℝ} (h : ∀ θ, f θ ≤ c) : avg w f ≤ c := by
  have := avg_mono hw h
  rwa [avg_const hw1] at this

open Classical in
private theorem average_segment_error_bound {Ω : Type} [Fintype Ω] {w : Ω → ℝ}
    (hw1 : ∑ ω, w ω = 1) (n : ℕ) {q Cq c3 c5 αE ctK Cc δK τ W Cs Cv' grid : ℝ}
    (hW0 : 0 ≤ W) (hc3 : 0 ≤ c3) (hCc0 : 0 ≤ Cc) (hδK0 : 0 ≤ δK)
    (hαE : 0 < αE) (hct : 0 < ctK)
    (eNear ev ez : Ω → ℝ) (hnearAvg : avg w eNear ≤ grid * (Cs * W))
    (hEvz : avg w ev + avg w ez ≤ Cv' * W)
    (he4a : n * ((1 / q) * Real.logb 2 (max Cq 1) + c5) ≤ τ * W)
    (he4b : c3 / 2 * Cc * (δK + 4 * n + δK * ((4 / αE) *
      (1 + (6 / ctK) * (n / Real.log 2)))) ≤ τ * W)
    (he4c : c3 / 2 * Cc * grid * Cs ≤ τ)
    (he4d : c3 / 2 * Cc * δK * (4 / αE) * (6 / ctK) * Cv' ≤ τ) :
    avg w (fun ω => Lemma63.errorEq63 q (max Cq 1) c3 c5 αE ctK Cc δK n
      (eNear ω) (4 * n) (ev ω + ez ω + n / Real.log 2)) ≤ 4 * τ * W := by
  rw [avg_err_eq6_3 hw1, avg_const hw1, avg_add, avg_add, avg_const hw1]
  unfold Lemma63.errorEq63
  have hcoef : 0 ≤ c3 / 2 * Cc := by positivity
  have hcoef2 : 0 ≤ c3 / 2 * Cc * δK * (4 / αE) * (6 / ctK) := by positivity
  have k1 := mul_le_mul_of_nonneg_left hnearAvg hcoef
  have k2 := mul_le_mul_of_nonneg_left hEvz hcoef2
  have k3 : c3 / 2 * Cc * (grid * (Cs * W)) ≤ τ * W := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he4c hW0
  have k4 : c3 / 2 * Cc * δK * (4 / αE) * (6 / ctK) * (Cv' * W) ≤ τ * W := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he4d hW0
  have hexp : n * ((1 / q) * Real.logb 2 (max Cq 1) + c5) + c3 / 2 * Cc * (δK +
      avg w eNear + 4 * n + δK * ((4 / αE) * (1 + (6 / ctK) *
        (avg w ev +
          avg w ez + n / Real.log 2)))) =
      n * ((1 / q) * Real.logb 2 (max Cq 1) + c5) +
      c3 / 2 * Cc * (δK + 4 * n + δK * ((4 / αE) * (1 + (6 / ctK) * (n / Real.log 2))))
      + c3 / 2 * Cc * avg w eNear
      + c3 / 2 * Cc * δK * (4 / αE) * (6 / ctK) *
        (avg w ev +
          avg w ez) := by ring
  rw [hexp]
  linarith only [he4a, he4b, k1, k2, k3, k4]

/-- The five error terms of the lower bound add up to at most the budget `η2 * W`. -/
private theorem error_sum_le {e57 e56 d Kg Dav Nav b m S V Cs τ η2 W : ℝ}
    (he1 : e57 ≤ τ * W) (he2 : e56 ≤ τ * W) (he56 : 0 ≤ e56) (hd : d ≤ 1)
    (hKg : 0 ≤ Kg) (hDav : Dav ≤ Cs * W) (hKgCs : 3 * Kg * Cs ≤ τ)
    (hb : 0 ≤ b) (hNav : Nav ≤ m) (hbm : b * m ≤ τ * W) (hS : S ≤ 4 * τ * W) (hV : V ≤ τ * W)
    (hW : 0 ≤ W) (hτη : 9 * τ ≤ η2) :
    e57 + d * e56 + (((3 : ℕ) : ℝ) * Kg * Dav + b * Nav) + S + V ≤ η2 * W := by
  have k1 := mul_le_mul_of_nonneg_left hDav (show (0 : ℝ) ≤ 3 * Kg by positivity)
  have k2 := mul_le_mul_of_nonneg_right hKgCs hW
  have e : 3 * Kg * (Cs * W) = 3 * Kg * Cs * W := by ring
  have k3 := mul_le_mul_of_nonneg_left hNav hb
  have k4 : d * e56 ≤ e56 := mul_le_of_le_one_left he56 hd
  have k5 := mul_le_mul_of_nonneg_right hτη hW
  push_cast
  linarith only [he1, he2, hbm, hS, hV, k1, k2, e, k3, k4, k5]

open Classical in
/-- The family of processes of `M` and `σ` satisfies the hypotheses of the estimates (5.7). -/
private theorem hypEq5_7_fam (hd : dExp < 1) (M : TreeModel) (σ : SegPar) (Pa : Params) (n : ℕ)
    [NeZero n] (hm2 : 2 ≤ M.F.m) (hNup : M.N ≤ 2 * M.F.m ^ 10) (hL2 : 0 < M.L2)
    {ε52 η : ℝ} (hε52 : 0 ≤ ε52) (hη : 0 ≤ η)
    (h52 : ∀ (I : Set ℝ), I.OrdConnected → ∀ (U : Finset (Fin M.N)) (E : Finset (ℕ × Fin M.N)),
      (∀ f ∈ E, f ∈ M.F.flags → M.F.flagSlope f ∈ I ∧ f.2 ∈ U) → 0 < M.F.prob E →
      -Real.logb 2 (M.F.r I U) ≤ dExp * (-Real.logb 2 (M.F.prob E)) +
        (1 - dExp) * max (-Real.logb 2 (M.F.prob E) - M.L2) 0 + ε52 * M.L2)
    (hJE : M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), M.flagTree.J i f) ≤ M.Θ + η * M.L2)
    (hnM : ∀ g, (pth M σ g).nM < bM σ.o σ.K n)
    (hA : 1 ≤ Pa.A) (hb : 1 ≤ Pa.b0) (hC : 1 ≤ Pa.Cc) (hδ : 0 < Pa.δK)
    {q Cq Cv C8 : ℝ} (hq : 0 < q) (hdq : 1 / q ≤ dExp) (hCq : 0 < Cq) (hCv : 0 < Cv) (hC8 : 0 < C8)
    {s x : ℝ} (hx : 0 < x)
    (hc1 : x + 2 * s + n * (Pa.Cc * Pa.δK + 2 * ((Pa.b0 : ℝ) + 1)) ≤
      (1 - (1 + dExp) / 2) * M.L2 / 4)
    (hc2 : (dExp - 1 / q) * M.L2 + dExp * (n * (Pa.Cc * Pa.δK + 2 * ((Pa.b0 : ℝ) + 1)) + s)
      + ε52 * M.L2 + (n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) + (1 + 1 / q) * s)
      ≤ (1 - dExp) * ((1 - (1 + dExp) / 2) * M.L2 / 4)) :
    HypEq5_7 (fam M σ Pa n) Pa q Cq Cv C8 n dExp M.L2 (ε52 * M.L2) ((1 + dExp) / 2)
      (η * M.L2) (12 * M.L2) s x := by
  have hell12 : Real.logb 2 ((M.F.m : ℝ) * M.F.c) ≤ 12 * M.L2 := by
    have h1 := M.log_card_le hNup hm2
    rw [M.card_Φ, M.log_m_eq] at h1
    push_cast at h1
    unfold Real.logb
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    simpa only [mul_assoc] using h1
  exact {
    hH := fun ω => hyp_A (fam M σ Pa n ω) rfl hA
    hPa := fun _ => rfl
    hCq := hCq
    hCv := hCv
    hC8 := hC8
    hq := hq
    hδ := hδ
    hC := hC
    hb := hb
    h52 := fun ω => R_eq5_2_A (fam M σ Pa n ω) rfl h52
    hC43a := fun ω g => Theta_le_aSum_A (fam M σ Pa n ω) rfl hnM g
    hC43b := fun ω => by
      change ∑ g, (fam M σ Pa n ω).μ g * (fam M σ Pa n ω).model.aSum n g ≤ _
      rw [EaSum_A (fam M σ Pa n ω) rfl hnM]
      exact hJE
    hellMax := fun ω g => (ell_le_tree M (fam M σ Pa n ω)
      (fields_A (fam M σ Pa n ω) rfl).2.2.2.2.1 n g).trans hell12
    hellMax0 := mul_nonneg (by norm_num) hL2.le
    hx := hx
    hd0 := (half_pos one_pos).le.trans half_le_dExp
    hd1 := hd
    hdq := hdq
    hL := hL2
    ha0 := by linarith only [hd]
    hE52 := mul_nonneg hε52 hL2.le
    heps := mul_nonneg hη hL2.le
    hc1 := hc1
    hc2 := hc2 }

open Classical in
/-- For each flag, at most one selected segment `l` has `al (l + 1)` below a third of the threshold. -/
private theorem sum_selected_lt_third_le_one (hnextS : NextSegStmt) (M : TreeModel) (σ : SegPar)
    (Pa : Params) (n : ℕ) [NeZero n] (hct : 0 < -Real.logb 2 (1 - σ.lam0) * σ.K)
    (ω : Choices.Draw n Pa.nR Pa.J) (g : M.Φ) :
    ∑ l ∈ range n, (if (fam M σ Pa n ω).selected l g ∧ (fam M σ Pa n ω).model.al (l + 1) g <
      -Real.logb 2 (1 - σ.lam0) * σ.K / 3 then (1 : ℝ) else 0) ≤ 1 := by
  refine le_trans (sum_le_sum fun l _ => ?_) (hnextS M σ (fam M σ Pa n ω) rfl n g)
  by_cases h1 : (fam M σ Pa n ω).selected l g ∧
      (fam M σ Pa n ω).model.al (l + 1) g < -Real.logb 2 (1 - σ.lam0) * σ.K / 3
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by linarith only [h1.2, hct]⟩]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

open Classical in
theorem horizontal_bounds_inst (hd : dExp < 1) (hnextS : NextSegStmt) (hrposS : RposStmt)
    (hnearS : NearStmt)
    (M : TreeModel) (σ : SegPar) (Pa : Params) (κx : ℝ) (Jt n : ℕ) [NeZero n]
    (hm2 : 2 ≤ M.F.m) (hNup : M.N ≤ 2 * M.F.m ^ 10) (hL2 : 0 < M.L2)
    (hpt0 : (1 / (M.F.c : ℝ)) * (2 : ℝ) ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2) ≤
      (2 : ℝ) ^ (-Pa.δK))
    {ε52 η : ℝ} (hε52 : 0 ≤ ε52) (hη : 0 ≤ η)
    (h52 : ∀ (I : Set ℝ), I.OrdConnected → ∀ (U : Finset (Fin M.N)) (E : Finset (ℕ × Fin M.N)),
      (∀ f ∈ E, f ∈ M.F.flags → M.F.flagSlope f ∈ I ∧ f.2 ∈ U) → 0 < M.F.prob E →
      -Real.logb 2 (M.F.r I U) ≤ dExp * (-Real.logb 2 (M.F.prob E)) +
        (1 - dExp) * max (-Real.logb 2 (M.F.prob E) - M.L2) 0 + ε52 * M.L2)
    (hJE : M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), M.flagTree.J i f) ≤ M.Θ + η * M.L2)
    {g0 : ℝ}
    (hnM : ∀ g, (pth M σ g).nM < bM σ.o σ.K n)
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hnCs : (n : ℝ) ≤ Cs * (M.L2 / σ.K))
    (hA : 4 ≤ Pa.A) (hb0 : 4 * Pa.A ≤ 2 ^ Pa.b0) (hb1 : 1 ≤ Pa.b0) (hC : 7 ≤ Pa.Cc)
    {δ : ℝ} (hδ : 0 < δ) (hδK : Pa.δK = δ * σ.K) (hR : 1 ≤ Pa.nR) (hJt : Jt ≤ Pa.J)
    (hκ0 : 0 < Pa.κ) (hκ1 : Pa.κ ≤ 1 / 2) (hκx0 : 0 < κx) (hκx1 : κx ≤ 1 / 2)
    (hdep : ∀ ω (hH : (fam M σ Pa n ω).Hyp) l g, Proc.leafDepth hH l g ≤ Jt)
    {q Cq Cv C8 : ℝ} (hq : 1 / dExp < q) (hCq : 0 < Cq) (hCv : 0 < Cv) (hC8 : 0 < C8)
    (hRd : ∀ ω, (fam M σ Pa n ω).Hyp →
      ∃ R : (fam M σ Pa n ω).model.RData q Cq Cv C8, R.rr = (fam M σ Pa n ω).rr)
    {C12 : ℝ} (hC12 : 1 ≤ C12)
    (hch : ∀ ω, Lemma61.pathsEq53 (fam M σ Pa n ω).x (fam M σ Pa n ω).y
      (fam M σ Pa n ω).r C12)
    {c2 c3 c5 αE : ℝ} (hc2p : 0 < c2) (hc3 : 0 < c3) (hc5 : 0 ≤ c5) (hαE : 0 < αE)
    (hL62 : ∀ ω, (fam M σ Pa n ω).Hyp → Lemma63.HypL62 (fam M σ Pa n ω) q c2 c3 c5 αE)
    (hDisp : ∀ ω (hH : (fam M σ Pa n ω).Hyp), Lemma63.HypDisp (fam M σ Pa n ω) hH αE)
    {Λ ε71 CB : ℝ} (hoK : σ.o < σ.K) (hα0 : 0 < σ.α) (hα1 : σ.α < 1) (hg10 : 0 < σ.g1)
    (hLam : 0 ≤ σ.Lam) (hδν : Pa.δK ≤ Prop71.nu σ.α σ.g1 * σ.K) (hΛ₀Λ : σ.Lam ≤ Λ)
    (hΛ : σ.Lam * σ.K + Prop71.nu σ.α σ.g1 * σ.K + (Pa.Cc + 1) * Pa.δK ≤ Λ * σ.K)
    (hP : Prop37.P71Concl σ.α σ.γ σ.g1 κx Pa.A Λ ε71 σ.r0 σ.B CB σ.K)
    (hCB : 0 ≤ CB)
    {s x τ η1 η2 ζ : ℝ} (hx0 : 0 < x)
    (hc1 : x + 2 * s + n * (Pa.Cc * Pa.δK + 2 * ((Pa.b0 : ℝ) + 1)) ≤ (1 - (1 +
        dExp) / 2) * M.L2 / 4)
    (hc2 : (dExp - 1 / q) * M.L2 + dExp * (n * (Pa.Cc * Pa.δK + 2 * ((Pa.b0 : ℝ) + 1)) + s)
      + ε52 * M.L2 + (n * (Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8) + (1 + 1 / q) * s)
      ≤ (1 - dExp) * ((1 - (1 + dExp) / 2) * M.L2 / 4))
    (hCbig : 1 ≤ c3 / 2 * Pa.Cc - dExp)
    (hthr : c2 * (Pa.Cc * Pa.δK / 2) < -Real.logb 2 (1 - σ.lam0) * σ.K / 6)
    (hct : 0 < -Real.logb 2 (1 - σ.lam0) * σ.K)
    (hq' : (dExp - 1 / q) * ((1 + dExp) / 2 * M.L2 + η * M.L2) ≤
      η1 * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he1 : errorEq57 dExp (ε52 * M.L2) (12 * M.L2) s x (η * M.L2) ≤
      τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he2 : errorEq56 Pa.b0 n ≤ τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (heB : errB q Cq Cv C8 n ≤ τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he3a : 3 * Choices.Kgrid (2 / Pa.A) Pa.Cc Jt Pa.J * Cs ≤ τ)
    (he3b : (2 + 2 * Real.logb 2 C12) * n ≤ τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he4a : n * ((1 / q) * Real.logb 2 (max Cq 1) + c5) ≤
      τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he4b : c3 / 2 * Pa.Cc * (Pa.δK + 4 * n + Pa.δK * ((4 / αE) * (1 + (6 /
      (-Real.logb 2 (1 - σ.lam0) * σ.K)) * (n / Real.log 2)))) ≤
      τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (he4c : c3 / 2 * Pa.Cc * (3 * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) * Cs ≤ τ)
    (he4d : c3 / 2 * Pa.Cc * Pa.δK * (4 / αE) *
      (6 / (-Real.logb 2 (1 - σ.lam0) * σ.K)) *
      ((1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (Pa.Cc + 1)) ≤ τ)
    (he5 : n * Real.logb 2 Cv ≤ τ * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (hτη : 9 * τ ≤ η2)
    (hsmall : (1 - dExp) * (Pa.δK * (n * (4 * (2 : ℝ) ^ (-s) + η * M.L2 / x))) +
      (η1 + η2) * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)) ≤
      (1 - dExp) * g0 / 2 * (Rectangles.Dbar Pa.δK Pa.nR * (M.L2 / σ.K)))
    (hu1 : 3 * Choices.Kgrid κx Pa.Cc Jt Pa.J * Cs ≤ ζ / 6)
    (hu2 : 3 * Pa.Cc * Cs * (2 : ℝ) ^ (-(Prop71.nu σ.α σ.g1 * σ.K / 3)) ≤ ζ / 6)
    (hu3 : 3 * Pa.Cc * ((1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (Pa.Cc + 1)) *
      Rectangles.Dbar Pa.δK Pa.nR / (Prop71.nu σ.α σ.g1 * σ.K) ≤ ζ / 6)
    (hu4 : Pa.Cc * Cs * ε71 ≤ ζ / 6) (hu5 : 2 * Pa.Cc * CB * Cs / Pa.nR ≤ ζ / 6)
    (hu6 : Cs * (1 + CB) / (Rectangles.Dbar Pa.δK Pa.nR * Real.log 2) ≤ ζ / 6)
    (hη13 : η1 + 3 * τ ≤ 1) :
    let D := Rectangles.Dbar Pa.δK Pa.nR
    let W := D * (M.L2 / σ.K)
    let Sel := M.flagTree.E (M.nsel σ.lam0 σ.α σ.γ σ.r0 σ.K σ.B σ.g1 σ.Lam σ.o)
    0 < W ∧ (1 - dExp) * (D * Sel) - (1 - dExp) * g0 / 2 * W ≤ ζ * W := by
  have hd0 : 0 < dExp := lt_of_lt_of_le (by norm_num) half_le_dExp
  have hK0 : 0 < σ.K := Nat.zero_lt_of_lt hoK
  have hKr : (0 : ℝ) < σ.K := by exact_mod_cast hK0
  have hδK0 : 0 < Pa.δK := hδK.symm ▸ mul_pos hδ hKr
  have hCc1 : 1 ≤ Pa.Cc := le_trans (by norm_num) hC
  have hCc0 : 0 ≤ Pa.Cc := le_trans zero_le_one hCc1
  have hA1 : 1 ≤ Pa.A := le_trans (by norm_num) hA
  set D := Rectangles.Dbar Pa.δK Pa.nR
  have hZ : 0 < Rectangles.Zsc Pa.δK Pa.nR := Rectangles.Zsc_pos hδK0 hR
  have hD0 : 0 < D := div_pos (by exact_mod_cast (Nat.succ_le_iff.mp hR)) hZ
  set W := D * (M.L2 / σ.K) with hW
  have hNcal0 : 0 < M.L2 / σ.K := div_pos hL2 hKr
  have hW0 : 0 < W := mul_pos hD0 hNcal0
  have hq0 : 0 < q := (one_div_pos.mpr hd0).trans hq
  have hdq : 1 / q ≤ dExp := by
    have := one_div_lt_one_div_of_lt (one_div_pos.mpr hd0) hq
    rw [one_div_one_div] at this
    exact this.le
  let w : Choices.Draw n Pa.nR Pa.J → ℝ := Choices.wθ n Pa.δK
  have hw : ∀ ω : Choices.Draw n Pa.nR Pa.J, 0 ≤ w ω := Choices.wθ_nonneg hδK0 hR
  have hw1 : ∑ ω : Choices.Draw n Pa.nR Pa.J, w ω = 1 := Choices.sum_wθ hδK0 hR
  have hH : ∀ ω, (fam M σ Pa n ω).Hyp := fun ω =>
    hyp_A (fam M σ Pa n ω) rfl hA1
  have hμ : ∀ ω, (fam M σ Pa n ω).μ = fun _ => 1 / (Fintype.card M.Φ : ℝ) := fun ω =>
    (fields_A (fam M σ Pa n ω) rfl).2.2.2.2.1
  have hPpt : ∀ ω, (fam M σ Pa n ω).P = M.pt := fun ω =>
    (fields_A (fam M σ Pa n ω) rfl).2.2.1
  have H : HypEq5_7 (fam M σ Pa n) Pa q Cq Cv C8 n dExp M.L2 (ε52 * M.L2) ((1 + dExp) / 2)
      (η * M.L2) (12 * M.L2) s x :=
    hypEq5_7_fam hd M σ Pa n hm2 hNup hL2 hε52 hη h52 hJE hnM hA1 hb1 hCc1 hδK0 hq0 hdq hCq hCv hC8
      hx0 hc1 hc2
  have hRd' : ∀ ω, ∃ R : (fam M σ Pa n ω).model.RData q Cq Cv C8,
      R.rr = (fam M σ Pa n ω).rr := fun ω => hRd ω (hH ω)
  choose Rd hRr using hRd'
  have hDselEq := avgDsel_fam M σ Pa n hδK0 hR
  have hNsel0 := Nsel_le n (fam M σ Pa n (Choices.origin n Pa.J hR))
  have hDselCs : avg w (fun ω => Dsel (fam M σ Pa n ω) n) ≤ Cs * W := by
    rw [hDselEq]
    calc D * Nsel (fam M σ Pa n (Choices.origin n Pa.J hR)) n ≤ D * (Cs * (M.L2 / σ.K)) :=
          mul_le_mul_of_nonneg_left (hNsel0.trans hnCs) hD0.le
      _ = Cs * W := by rw [hW]; ring
  have hNselAvg : avg w (fun ω => Nsel (fam M σ Pa n ω) n) ≤ n :=
    avg_le_const hw hw1 fun ω => Nsel_le n _
  let Sel := M.flagTree.E (M.nsel σ.lam0 σ.α σ.γ σ.r0 σ.K σ.B σ.g1 σ.Lam σ.o)
  have hsel : D * Sel ≤ avg w (fun ω => Dsel (fam M σ Pa n ω) n) := by
    rw [hDselEq]
    exact mul_le_mul_of_nonneg_left
      (Nsel_ge (fam M σ Pa n (Choices.origin n Pa.J hR)) rfl hK0 n hnM) hD0.le
  set Cv' := (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (Pa.Cc + 1) with hCv'
  have hC11 : 0 ≤ (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) := by
    have : 0 < 1 - dExp := sub_pos.mpr hd
    positivity
  have hrest : (dExp - 1 / q) * ((1 + dExp) / 2 * M.L2 + η * M.L2) + errorEq56 Pa.b0 n +
      errB q Cq Cv C8 n + errorEq57 dExp (ε52 * M.L2) (12 * M.L2) s x (η * M.L2) ≤ W := by
    change _ ≤ η1 * W at hq'
    change _ ≤ τ * W at he1 he2 heB
    have hbudget := mul_le_mul_of_nonneg_right hη13 hW0.le
    linarith only [hq', he1, he2, heB, hbudget]
  have hEvz : avg w (fun ω => Ev (fam M σ Pa n ω) n) +
      avg w (fun ω => Ez (fam M σ Pa n ω) n) ≤ Cv' * W := by
    have h63 := eq5_9 hw hw1 H Rd hRr Cs W hCs hW0.le hDselCs
    have hin : Pa.Cc * W + (dExp - 1 / q) * ((1 + dExp) / 2 * M.L2 + η * M.L2) +
        errorEq56 Pa.b0 n + errB q Cq Cv C8 n +
        errorEq57 dExp (ε52 * M.L2) (12 * M.L2) s x (η * M.L2) ≤ (Pa.Cc + 1) * W := by
      linarith only [hrest]
    calc _ ≤ _ := h63
      _ ≤ (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * ((Pa.Cc + 1) * W) :=
          mul_le_mul_of_nonneg_left hin hC11
      _ = Cv' * W := by rw [hCv']; ring
  have hbd := Choices.hbd_L61 (treeInput M σ) Pa (ks Pa κx) Jt n hδK0 hR hCc0 hJt hA 0 (ks_zero Pa
    κx) (nd := Jt) (n := n) le_rfl le_rfl hH
  have hL61 := Lemma61.hL61 hw H (fun ω => hrposS M σ _ rfl) hC12 hch hb0 Jt
    (fun ω l _ g _ => hdep ω (H.hH ω) l g) _ hbd
  let ctK := -Real.logb 2 (1 - σ.lam0) * σ.K
  have hnext : ∀ ω g, ∑ l ∈ range n, (if (fam M σ Pa n ω).selected l g ∧
      (fam M σ Pa n ω).model.al (l + 1) g < ctK / 3 then (1 : ℝ) else 0) ≤ 1 :=
    sum_selected_lt_third_le_one hnextS M σ Pa n hct
  let eNear : (Choices.Draw n Pa.nR Pa.J) → ℝ := fun ω => ∑ g, (fam M σ Pa n ω).μ g * ∑ l ∈ range
    n, (if Proc.Over (H.hH ω) l g ∧ ¬ Lemma63.farLab ((fam M σ Pa n ω).recOf l g).lab then
        (fam M σ Pa n ω).Dsc l g else 0)
  have hEq6_3' := Lemma63.h_eq6_3_family' hw H Rd hRr c2 c3 c5 αE ctK hc5 hc3.le hαE hc2p.le hct
    hthr (fun ω => hL62 ω (hH ω)) (fun ω => hDisp ω (H.hH ω)) hnext eNear (fun _ => 4 * n)
    (fun ω => le_rfl) (fun ω => Lemma63.small_classes_le (H.hH ω) hδK0.le n)
  have hnearAvg : avg w eNear ≤ (3 * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) *
      (Cs * W) := by
    have hCc' : 1 < Pa.Cc := lt_of_lt_of_le (by norm_num) hC
    have h1 := hnearS (treeInput M σ) Pa (ks Pa κx) Jt n hδK0 hR hCc' hJt 1 (ks_one Pa κx)
      hκ0 hκ1 (n := n) le_rfl hH (fun ω l g => hdep ω (hH ω) l g)
    have hK0 : 0 ≤ 3 * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1) := by
      have := Choices.Kgrid_nonneg hκ0 hκ1 hCc0 Jt Pa.J
      have : 0 < Pa.Cc - 1 := sub_pos.mpr hCc'
      positivity
    calc avg w eNear ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left hDselCs hK0
  have he6_3 := average_segment_error_bound hw1 n hW0.le hc3.le hCc0 hδK0.le hαE hct eNear (fun ω
    => Ev (fam M σ Pa n ω) n) (fun ω => Ez (fam M σ Pa n ω) n) hnearAvg hEvz he4a he4b he4c he4d
  have herr : errorEq57 dExp (ε52 * M.L2) (12 * M.L2) s x (η * M.L2) + dExp * errorEq56 Pa.b0 n +
      (((3 : ℕ) : ℝ) * Choices.Kgrid (ks Pa κx 0) Pa.Cc Jt Pa.J * avg w (fun ω => Dsel (fam M σ Pa
      n ω) n) + (2 + 2 * Real.logb 2 C12) * avg w (fun ω => Nsel (fam M σ Pa n ω) n)) + avg w (fun
      ω => Lemma63.errorEq63 q (max Cq 1) c3 c5 αE ctK Pa.Cc Pa.δK n (eNear ω) (4 * n) (Ev (fam M
      σ Pa n ω) n + Ez (fam M σ Pa n ω) n + n / Real.log 2)) + n * Real.logb 2 Cv ≤ η2 * W := by
    refine error_sum_le (Cs := Cs) he1 he2 (err_eq5_6_nonneg Pa.b0 n) hd.le ?_ hDselCs
      (by rwa [ks_zero]) ?_ hNselAvg he3b he6_3 he5 hW0.le hτη
    · rw [ks_zero]
      have hp : 0 < Pa.A := zero_lt_one.trans_le hA1
      exact Choices.Kgrid_nonneg (div_pos (by norm_num) hp)
        ((div_le_iff₀ hp).2 (by linarith only [hA])) hCc0 Jt Pa.J
    · have hlog := Real.logb_nonneg (b := 2) (by norm_num) hC12
      linarith only [hlog]
  have hpt : ∀ ω p, (∑ g' ∈ univ.filter (fun g' => (fam M σ Pa n ω).P g' = p),
      (fam M σ Pa n ω).μ g') * 2 ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2) ≤ 2 ^ (-Pa.δK) := by
    intro ω p
    have h1 := pt_mass_le M (fam M σ Pa n ω) (hμ ω) (hPpt ω) p
    have h2 := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2)
    exact (mul_le_mul_of_nonneg_right h1 h2).trans hpt0
  have hlow := prop3_6 hw hw1 H Rd hRr (c3 / 2) (D * Sel) W _ _ η1 η2 hL61 hEq6_3' hsel hpt hCbig
    hq' herr
  have hup := Prop37.prop3_7_final M σ Pa (ks Pa κx) Jt n hA1 hδK0 hR hCc1 (n := n) (J := Jt)
    le_rfl le_rfl hJt (fun ω l g => hdep ω _ l g) 2 hκx0 hκx1 hoK hα0 hα1 hg10 hLam hδν hΛ₀Λ hΛ hP
    hCB H Rd hRr hCs hDselCs hrest (W := W) (Ncal := M.L2 / σ.K) rfl hNcal0 hnCs (by rw [ks_two];
    push_cast; exact hu1) hu2 hu3 hu4 hu5 hu6
  exact ⟨hW0, ((sub_le_sub_left hsmall _).trans hlow).trans hup⟩

end Prop38
end Halving
