/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Critical
public import LeanPool.PlanarHalvingLines.BoundaryDiscrete
public import LeanPool.PlanarHalvingLines.SlopeTree.Config
public import LeanPool.PlanarHalvingLines.Forks

/-! # The slope-tree model and its stopping times -/

@[expose] public section

noncomputable section

open Finset Real Filter

namespace Halving.SlopeTree

open Segments Flags Forks

open scoped Classical in
/-- The tree model data used by `SlopeTree`, carrying `N`, `F`, `hm`, `θ`, `hθ`. -/
structure TreeModel where
  /-- The `N` component of `TreeModel`, of type `ℕ`. -/
  N : ℕ
  /-- The `F` component of `TreeModel`, of type `FlagSetup N`. -/
  F : FlagSetup N
  hm : 0 < F.m
  /-- The threshold parameter. -/
  θ : ℝ
  hθ : RootOK F θ
  gen : PairGeneric F.x F.y
  hx : ∀ i, 0 < F.x i ∧ F.x i < 1
  hσ : ∀ j ≤ F.T, 0 < F.σ j ∧ F.σ j < 1

namespace TreeModel

variable (M : TreeModel)

open scoped Classical in
/-- The φ given by `Fl M.F`. -/
abbrev Φ : Type := Fl M.F

open scoped Classical in
/-- The point given by `ptF M.F`. -/
def pt : M.Φ → Fin M.N := ptF M.F

open scoped Classical in
/-- The l2 given by `Real.logb 2 M.F.m`. -/
def L2 : ℝ := Real.logb 2 M.F.m

open scoped Classical in
/-- The threshold given by `Real.exp (-((1 + dExp) / 2 * Real.log M.F.m))`. -/
def thr : ℝ := Real.exp (-((1 + dExp) / 2 * Real.log M.F.m))

open scoped Classical in
/--
The t given by `fun _ => 1 / (Fintype.card M.Φ : ℝ) key := fun i f => cidx M.θ i
(M.F.flagSlope f.1)`.
-/
def T : FlagLaw M.Φ where
  μ := fun _ => 1 / (Fintype.card M.Φ : ℝ)
  key := fun i f => cidx M.θ i (M.F.flagSlope f.val)

open scoped Classical in
/-- The filtered set `univ.filter fun g => M.T.key i g = M.T.key i f` used by `TreeModel`. -/
def slopeCell (i : ℕ) (f : M.Φ) : Finset M.Φ :=
  univ.filter fun g => M.T.key i g = M.T.key i f

open scoped Classical in
/-- The stop given by `sInf {i | ((M.slopeCell i f).card : ℝ) ≤ M.thr * Fintype.card M.Φ}`. -/
def stop (f : M.Φ) : ℕ :=
  sInf {i | ((M.slopeCell i f).card : ℝ) ≤ M.thr * Fintype.card M.Φ}

open scoped Classical in
/-- The good given by `M.T.GoodAt M.pt lam0 α γ r i f`. -/
def good (lam0 α γ : ℝ) (r : ℕ) (i : ℕ) (f : M.Φ) : Prop := M.T.GoodAt M.pt lam0 α γ r i f

open scoped Classical in
/-- The path given by `M.T.pathOf M.stop lam0 (M.good lam0 α γ r) f`. -/
def path (lam0 α γ : ℝ) (r : ℕ) (f : M.Φ) : PathData :=
  M.T.pathOf M.stop lam0 (M.good lam0 α γ r) f

end TreeModel

open scoped Classical in
/-- The uniform condition on geometric hyp used in the slope tree argument. -/
def GeomHyp (p : ℝ) (CA : ℝ → ℝ) (CI CL : ℝ → ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (F : FlagSetup N) (hm : 0 < F.m) (θ : ℝ) (hθ : RootOK F θ),
    PairGeneric F.x F.y → (∀ i, 0 < F.x i ∧ F.x i < 1) → (∀ j ≤ F.T, 0 < F.σ j ∧ F.σ j < 1) →
    ∃ G : ActData (cfg F hm θ hθ) p CA F.b,
      (cfg F hm θ hθ).Lemma41Itv G.act F.b CL ∧ FlagConfig.Lemma41Int G.act CI

open scoped Classical in
theorem eq3_2DiscHyp_holds : Eq32DiscHyp :=
  fun σ hσm hσ1 _ _ hκ0 hκ1 ω₀ z hzD _ _ hJ hz =>
    eq3_2_untrunc_disc σ hσm hσ1 hκ0 hκ1 ω₀ z hzD hJ hz

namespace TreeModel

variable (M : TreeModel)

open scoped Classical in
/-- The c given by `cfg M.F M.hm M.θ M.hθ`. -/
noncomputable def C : FlagConfig M.Φ := cfg M.F M.hm M.θ M.hθ

open scoped Classical in
/-- The flag tree given by `tree M.C`. -/
noncomputable def flagTree : FlagTree M.Φ := tree M.C

open scoped Classical in
/-- The θ given by `(1 + dExp) / 2 * M.L2`. -/
noncomputable def Θ : ℝ := (1 + dExp) / 2 * M.L2

open scoped Classical in
theorem card_Φ : Fintype.card M.Φ = M.F.m * M.F.c := card_Fl M.F

open scoped Classical in
theorem card_pos : (0 : ℝ) < Fintype.card M.Φ := M.C.card_pos'
open scoped Classical in
theorem m_pos : (0 : ℝ) < M.F.m := by exact_mod_cast M.hm

open scoped Classical in
theorem L2_nonneg : 0 ≤ M.L2 :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast M.hm)

open scoped Classical in
theorem Θ_nonneg : 0 ≤ M.Θ := by
  unfold Θ
  have := M.L2_nonneg
  have h1 := half_le_dExp
  positivity

open scoped Classical in
theorem thr_eq : M.thr = (2 : ℝ) ^ (-M.Θ) := by
  unfold thr Θ L2
  rw [Real.rpow_def_of_pos two_pos, Real.logb]
  congr 1
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

open scoped Classical in
theorem hτ : 1 ≤ M.thr * Fintype.card M.Φ := by
  have hm1 : (1 : ℝ) ≤ M.F.m := by exact_mod_cast M.hm
  have hc1 : (1 : ℝ) ≤ M.F.c := by exact_mod_cast M.F.c_pos
  have hlog : 0 ≤ Real.log M.F.m := Real.log_nonneg hm1
  have ha0 : (1 + dExp) / 2 ≤ 1 := by linarith [dExp_le_one]
  have hm0 : (0 : ℝ) < M.F.m := by linarith
  have h1 : 1 / (M.F.m : ℝ) ≤ M.thr := by
    have e : 1 / (M.F.m : ℝ) = Real.exp (-Real.log M.F.m) := by
      rw [Real.exp_neg, Real.exp_log hm0, one_div]
    rw [e]
    unfold thr
    apply Real.exp_le_exp.2
    nlinarith
  have hthr0 : 0 ≤ M.thr := (Real.exp_pos _).le
  rw [card_Φ]; push_cast
  calc (1 : ℝ) = 1 / M.F.m * M.F.m := by field_simp
    _ ≤ M.thr * M.F.m := mul_le_mul_of_nonneg_right h1 hm0.le
    _ ≤ M.thr * (M.F.m * M.F.c) := by
      apply mul_le_mul_of_nonneg_left _ hthr0
      nlinarith

open scoped Classical in
theorem stop_eq : M.stop = M.C.stopD M.hτ := by
  funext f
  change sInf {i | ((M.C.realTree.node i f).card : ℝ) ≤ M.thr * Fintype.card M.Φ} =
    Nat.find (M.C.stop_exists M.hτ f)
  have nonempty : {i | ((M.C.realTree.node i f).card : ℝ) ≤ M.thr * Fintype.card M.Φ}.Nonempty := by
    obtain ⟨i, hi⟩ := M.C.stop_exists M.hτ f
    exact ⟨i, hi⟩
  exact le_antisymm (Nat.sInf_le (Nat.find_spec (M.C.stop_exists M.hτ f)))
    (Nat.find_min' _ (Nat.sInf_mem nonempty))

open scoped Classical in
theorem isStop : M.flagTree.IsStop M.stop := by
  rw [M.stop_eq]
  exact SlopeTree.isStop M.C M.hτ

open scoped Classical in
theorem hthr (f : M.Φ) (i : ℕ) (h : i < M.stop f) : (2 : ℝ) ^ (-M.Θ) < M.flagTree.cm i f := by
  rw [M.stop_eq] at h
  rw [← M.thr_eq]; exact lt_cmP_of_lt_stopD M.C M.hτ h

open scoped Classical in
theorem key_floor (i : ℕ) (f : M.Φ) : M.flagTree.key i f =
    ⌊xn M.C f * 2 ^ i⌋ := tree_key_floor M.C i f

open scoped Classical in
theorem E_rare (l : ℝ) :
    M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), if M.flagTree.sb i f < l then M.flagTree.J i f
        else 0) =
      M.C.RR l M.thr / (Fintype.card M.Φ * Real.log 2) := by
  rw [M.stop_eq]
  exact SlopeTree.E_rare M.C M.hτ l

open scoped Classical in
theorem E_J : M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), M.flagTree.J i f) =
    M.C.SE M.hτ / (Fintype.card M.Φ * Real.log 2) := by
  rw [M.stop_eq]
  exact SlopeTree.E_J_eq M.C M.hτ

open scoped Classical in
theorem E_infoP : M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), M.flagTree.infoP M.pt i f) =
    M.C.SEP M.hτ M.pt / (Fintype.card M.Φ * Real.log 2) := by
  rw [M.stop_eq]
  exact SlopeTree.E_infoP_eq M.C M.hτ M.pt

open scoped Classical in
theorem b_pos : 0 < M.F.b := by
  unfold FlagSetup.b
  have h1 : (0 : ℝ) < M.F.c := by exact_mod_cast M.F.c_pos
  have h2 : (0 : ℝ) < M.N := by exact_mod_cast (M.F.c_pos.trans_le (c_le_N M.F M.hm))
  positivity

open scoped Classical in
theorem log_card_le (hN : M.N ≤ 2 * M.F.m ^ 10) (hm2 : 2 ≤ M.F.m) :
    Real.log (Fintype.card M.Φ) ≤ 12 * Real.log M.C.m := by
  have hcN := c_le_N M.F M.hm
  have hcard : Fintype.card M.Φ ≤ M.F.m ^ 12 := by
    rw [card_Φ]
    calc M.F.m * M.F.c ≤ M.F.m * (2 * M.F.m ^ 10) := Nat.mul_le_mul_left _ (hcN.trans hN)
      _ = 2 * M.F.m ^ 11 := by ring
      _ ≤ M.F.m * M.F.m ^ 11 := Nat.mul_le_mul_right _ hm2
      _ = M.F.m ^ 12 := by ring
  have h1 : (Fintype.card M.Φ : ℝ) ≤ (M.F.m : ℝ) ^ 12 := by exact_mod_cast hcard
  calc Real.log (Fintype.card M.Φ) ≤ Real.log ((M.F.m : ℝ) ^ 12) :=
        Real.log_le_log M.card_pos h1
    _ = 12 * Real.log M.C.m := by rw [Real.log_pow]; rfl

open scoped Classical in
theorem log_inv_b_le {δ : ℝ} (hb : (M.F.m : ℝ) ^ (-(dExp + δ)) ≤ M.F.b) :
    Real.log (1 / M.F.b) ≤ (dExp + δ) * Real.log M.C.m := by
  have hm0 := M.m_pos
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hm0 _) hb
  rw [Real.log_rpow hm0] at h1
  rw [one_div, Real.log_inv]
  change _ ≤ (dExp + δ) * Real.log M.F.m
  linarith

open scoped Classical in
/-- The nsel given by `((M.path lam0 α γ r f).nsel K B g (nuOf α g) Λ o : ℝ)`. -/
noncomputable def nsel (lam0 α γ : ℝ) (r K B : ℕ) (g Λ : ℝ) (o : ℕ) (f : M.Φ) : ℝ :=
  ((M.path lam0 α γ r f).nsel K B g (nuOf α g) Λ o : ℝ)
end TreeModel

namespace TreeModel

variable (M : TreeModel)

open scoped Classical in
theorem log_m_eq : Real.log M.C.m = M.L2 * Real.log 2 := by
  change Real.log M.F.m = Real.logb 2 M.F.m * Real.log 2
  unfold Real.logb
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

open scoped Classical in
theorem L2_ge_one (hm2 : 2 ≤ M.F.m) : 1 ≤ M.L2 := by
  unfold L2
  rw [Real.le_logb_iff_rpow_le one_lt_two M.m_pos, Real.rpow_one]
  exact_mod_cast hm2

open scoped Classical in
theorem rare_bound {CA : ℝ → ℝ} {CI CL : ℝ → ℕ → ℝ} {l l' δ L0 η : ℝ}
    (h6 : ∀ {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ) (b : ℝ)
      (G : ActData C (1 / dExp) CA b), 0 < b → C.Lemma41Itv G.act b CL →
          FlagConfig.Lemma41Int G.act CI →
      Real.log (1 / b) ≤ (dExp + δ) * Real.log C.m →
      Real.log (Fintype.card Φ) ≤ 12 * Real.log C.m →
      L0 ≤ Real.log C.m →
      C.RR l (Real.exp (-((1 + dExp) / 2 * Real.log C.m))) ≤
        η * (Fintype.card Φ * Real.log C.m))
    (hgeo : ∃ G : ActData M.C (1 / dExp) CA M.F.b,
      M.C.Lemma41Itv G.act M.F.b CL ∧ FlagConfig.Lemma41Int G.act CI)
    (hll : l' ≤ l)
    (hb : Real.log (1 / M.F.b) ≤ (dExp + δ) * Real.log M.C.m)
    (hN : Real.log (Fintype.card M.Φ) ≤ 12 * Real.log M.C.m) (hL0 : L0 ≤ Real.log M.C.m) :
    M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), if M.flagTree.sb i f < l' then M.flagTree.J i
        f else 0) ≤
      η * M.L2 := by
  obtain ⟨G, hW, hI⟩ := hgeo
  have h := h6 M.C M.F.b G M.b_pos hW hI hb hN hL0
  have hmono := M.C.RR_mono (τ := Real.exp (-((1 + dExp) / 2 * Real.log M.C.m))) hll
  rw [M.E_rare]
  have hthr : M.thr = Real.exp (-((1 + dExp) / 2 * Real.log M.C.m)) := rfl
  rw [hthr, div_le_iff₀ (mul_pos M.card_pos (Real.log_pos one_lt_two))]
  have e : η * ((Fintype.card M.Φ : ℝ) * Real.log M.C.m) =
      η * M.L2 * ((Fintype.card M.Φ : ℝ) * Real.log 2) := by rw [M.log_m_eq]; ring
  linarith

open scoped Classical in
theorem cor4_3_bound {CA : ℝ → ℝ} {CI CL : ℝ → ℕ → ℝ} {δ L0 η : ℝ}
    (h17 : ∀ {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ) (b : ℝ)
      (G : ActData C (1 / dExp) CA b) (Np : ℕ) (pt : Φ → Fin Np), 0 < b →
      C.Lemma41Itv G.act b CL → FlagConfig.Lemma41Int G.act CI →
      0 < Np → (∀ f g, C.itv f = C.itv g → pt f = pt g → f = g) → b = C.F / Np →
      Real.log (1 / b) ≤ (dExp + δ) * Real.log C.m →
      Real.log (Fintype.card Φ) ≤ 12 * Real.log C.m →
      L0 ≤ Real.log C.m →
      ∀ hτ : 1 ≤ Real.exp (-((1 + dExp) / 2 * Real.log C.m)) * Fintype.card Φ,
        (1 + dExp) / 2 * Real.log C.m * Fintype.card Φ ≤ C.SE hτ ∧
        C.SE hτ ≤ ((1 + dExp) / 2 + η) * Real.log C.m * Fintype.card Φ ∧
        ((1 + dExp) / 2 - dExp - η) * Real.log C.m * Fintype.card Φ ≤ C.SEP hτ pt)
    (hgeo : ∃ G : ActData M.C (1 / dExp) CA M.F.b,
      M.C.Lemma41Itv G.act M.F.b CL ∧ FlagConfig.Lemma41Int G.act CI)
    (hb : Real.log (1 / M.F.b) ≤ (dExp + δ) * Real.log M.C.m)
    (hN : Real.log (Fintype.card M.Φ) ≤ 12 * Real.log M.C.m) (hL0 : L0 ≤ Real.log M.C.m) :
    M.Θ ≤ M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), M.flagTree.J i f) ∧
      M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), M.flagTree.J i f) ≤ M.Θ + η * M.L2 ∧
      ((1 + dExp) / 2 - dExp - η) * M.L2 ≤
        M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), M.flagTree.infoP M.pt i f) := by
  obtain ⟨G, hW, hI⟩ := hgeo
  have hNp : 0 < M.N := M.F.c_pos.trans_le (c_le_N M.F M.hm)
  have h := h17 M.C M.F.b G M.N M.pt M.b_pos hW hI hNp (ptF_inj M.F M.hm M.θ M.hθ) rfl hb hN hL0
    M.hτ
  have hpos := mul_pos M.card_pos (Real.log_pos one_lt_two)
  obtain ⟨h1, h2, h3⟩ := h
  have hL := M.log_m_eq
  have e1 : (1 + dExp) / 2 * Real.log M.C.m * Fintype.card M.Φ =
      (1 + dExp) / 2 * M.L2 * (Fintype.card M.Φ * Real.log 2) := by rw [hL]; ring
  have e2 : ((1 + dExp) / 2 + η) * Real.log M.C.m * Fintype.card M.Φ =
      ((1 + dExp) / 2 * M.L2 + η * M.L2) * (Fintype.card M.Φ * Real.log 2) := by rw [hL]; ring
  have e3 : ((1 + dExp) / 2 - dExp - η) * Real.log M.C.m * Fintype.card M.Φ =
      ((1 + dExp) / 2 - dExp - η) * M.L2 * (Fintype.card M.Φ * Real.log 2) := by rw [hL]; ring
  have eSE : @FlagConfig.SE _ _ _ M.C M.thr M.hτ =
      @FlagConfig.SE _ _ _ M.C (Real.exp (-((1 + dExp) / 2 * Real.log M.C.m))) M.hτ := rfl
  have eSEP : @FlagConfig.SEP _ _ _ M.C M.thr M.hτ _ M.pt =
      @FlagConfig.SEP _ _ _ M.C (Real.exp (-((1 + dExp) / 2 * Real.log M.C.m))) M.hτ _ M.pt := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [M.E_J, le_div_iff₀ hpos, eSE]; unfold Θ; linarith
  · rw [M.E_J, div_le_iff₀ hpos, eSE]; unfold Θ; linarith
  · rw [M.E_infoP, le_div_iff₀ hpos, eSEP]; linarith

open scoped Classical in
theorem good_count {lam0 α1 κ ε16 c4_3 η : ℝ} {r : ℕ} (hlam0 : 0 < lam0) (hlam0' : lam0 < 1)
    (hα1 : 0 < α1) (hα1' : α1 ≤ 1 / 2) (hκr : 1 ≤ κ * 2 ^ r)
    (h16 : M.flagTree.E (fun f => ∑ i ∈ range (M.stop f),
      if M.flagTree.sb i f < lam0 then M.flagTree.J i f else 0) ≤ ε16)
    (h17 : c4_3 ≤ M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), M.flagTree.infoP M.pt i f))
    (h18 : M.flagTree.E (fun f => ∑ i ∈ range (M.stop f),
      if M.flagTree.Near (xn M.C) κ i f then M.flagTree.infoP M.pt i f else 0) ≤ η) :
    c4_3 - ε16 - binEntropy α1 / Real.log 2 * (M.Θ / (-Real.logb 2 (1 - lam0)) + 1)
        - 2 / (α1 * (-Real.logb 2 (1 - α1))) * η ≤
      M.flagTree.E (fun f => ∑ i ∈ range (M.stop f),
        if M.good lam0 (α1 / 2 ^ (r + 1)) κ r i f then 1 else 0) :=
  M.flagTree.good_positions M.pt (xn M.C) (fun i f => M.key_floor i f) M.stop M.isStop M.Θ
      M.Θ_nonneg
    (fun f i h => M.hthr f i h) lam0 α1 κ ε16 c4_3 η r hlam0 hlam0' hα1 hα1' hκr h16 h17 h18

open scoped Classical in
theorem segments {lam0 α γ : ℝ} {r K B Q : ℕ} {g Λ ε1 H G0 : ℝ}
    (hlam0 : 0 < lam0) (hlam01 : lam0 < 1) (hK : 0 < K) (hB : 1 ≤ B) (hg : 0 ≤ g)
    (hν : 0 < nuOf α g) (hΛ : 0 < Λ) (hQB : (Q : ℝ) ≤ 2 * Real.logb 2 B)
    (hQν : (Q : ℝ) ≤ nuOf α g * K / 2) (hQΛ : (Q : ℝ) ≤ Λ)
    (hT : M.flagTree.E (fun f => ∑ i ∈ range (M.stop f),
      if (M.path lam0 α γ r f).HasNext i ∧ (Q : ℝ) < (M.path lam0 α γ r f).Tn i ∧
        (M.path lam0 α γ r f).Tn i ≤ Λ * K then M.flagTree.J i f else 0) ≤ ε1)
    (hH : M.flagTree.E (fun f => ∑ i ∈ range (M.stop f), M.flagTree.J i f) ≤ H)
    (hG : G0 ≤ M.flagTree.E (fun f => ∑ i ∈ range (M.stop f),
      if M.good lam0 α γ r i f then 1 else 0)) :
    G0 - (K + 1) - (g * K + 1) * ((M.Θ / (-Real.logb 2 (1 - lam0)) + 1) / K + 1)
        - H / Λ - 2 * (ε1 + 2 / (B : ℝ) ^ 2 * (M.Θ / (-Real.logb 2 (1 - lam0)) + 1)) / nuOf α g ≤
      ∑ o ∈ range K, M.flagTree.E (M.nsel lam0 α γ r K B g Λ o) := by
  exact M.flagTree.segments_main M.stop M.isStop M.Θ M.Θ_nonneg (fun f i h => M.hthr f i h)
    lam0 hlam0 hlam01 (M.good lam0 α γ r) (fun i f h => h.1) K B Q g (nuOf α g) Λ ε1 H G0 hK hB hg
    hν hΛ hQB hQν hQΛ hT hH hG

open scoped Classical in
theorem nM_le {lam0 α γ : ℝ} {r : ℕ} (hlam0 : 0 < lam0) (hlam01 : lam0 < 1) (f : M.Φ) :
    ((M.path lam0 α γ r f).nM : ℝ) ≤ M.Θ / (-Real.logb 2 (1 - lam0)) + 1 :=
  M.flagTree.nM_le M.stop M.Θ M.Θ_nonneg (fun f i h => M.hthr f i h) lam0 hlam0 hlam01
    (M.good lam0 α γ r) f

open scoped Classical in
theorem sum_J_le_log (f : M.Φ) :
    ∑ i ∈ range (M.stop f), M.flagTree.J i f ≤ Real.logb 2 (Fintype.card M.Φ) := by
  have h1 := M.flagTree.sum_infoP FlagTree.triv (M.stop f) f
  rw [show M.flagTree.cmP FlagTree.triv 0 f = 1 from M.flagTree.cm_zero f, Real.logb_one,
      zero_sub] at h1
  change ∑ i ∈ range (M.stop f), M.flagTree.infoP FlagTree.triv i f ≤ _
  rw [h1]
  have hpos := M.card_pos
  have hμ : M.flagTree.μ f = 1 / (Fintype.card M.Φ : ℝ) := rfl
  have hle : 1 / (Fintype.card M.Φ : ℝ) ≤ M.flagTree.cmP FlagTree.triv (M.stop f) f := by
    rw [← hμ]
    exact single_le_sum (f := M.flagTree.μ) (fun g _ => (M.flagTree.μ_pos g).le)
      (M.flagTree.self_mem_cellP FlagTree.triv (M.stop f) f)
  have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) hle
  rw [one_div, Real.logb_inv] at h2
  linarith

open scoped Classical in
/-- The info at data in the tree model construction. -/
noncomputable def infoAt (lam0 α γ : ℝ) (r t : ℕ) : ℝ :=
  M.flagTree.E (fun f => ∑ i ∈ range (M.stop f),
    if (M.path lam0 α γ r f).HasNext i ∧ ⌈(M.path lam0 α γ r f).Tn i⌉₊ =
        t then M.flagTree.J i f else 0)

open scoped Classical in
theorem infoAt_nonneg {lam0 α γ : ℝ} {r : ℕ} (t : ℕ) : 0 ≤ M.infoAt lam0 α γ r t :=
  M.flagTree.E_nonneg fun f => sum_nonneg fun i _ => by
    split_ifs
    · exact M.flagTree.infoP_nonneg FlagTree.triv i f
    · exact le_rfl

open scoped Classical in
theorem sum_infoAt_eq {lam0 α γ : ℝ} {r : ℕ} (s : Finset ℕ) :
    ∑ t ∈ s, M.infoAt lam0 α γ r t = M.flagTree.E (fun f => ∑ i ∈ range (M.stop f),
      if (M.path lam0 α γ r f).HasNext i ∧ ⌈(M.path lam0 α γ r f).Tn i⌉₊ ∈ s
        then M.flagTree.J i f else 0) := by
  unfold infoAt
  rw [← M.flagTree.E_sum]
  congr 1
  funext f
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (M.path lam0 α γ r f).HasNext i
  · simp [h]
  · simp [h]

open scoped Classical in
theorem sum_infoAt_le {lam0 α γ : ℝ} {r : ℕ} (hN : M.N ≤ 2 * M.F.m ^ 10) (hm2 : 2 ≤ M.F.m)
    (s : Finset ℕ) : ∑ t ∈ s, M.infoAt lam0 α γ r t ≤ 12 * M.L2 := by
  rw [sum_infoAt_eq]
  have h1 : Real.logb 2 (Fintype.card M.Φ) ≤ 12 * M.L2 := by
    have h := M.log_card_le hN hm2
    rw [M.log_m_eq] at h
    unfold Real.logb
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith
  calc _ ≤ M.flagTree.E (fun _ => 12 * M.L2) := M.flagTree.E_mono fun f => by
        refine le_trans (sum_le_sum fun i _ => ?_) ((M.sum_J_le_log f).trans h1)
        split_ifs
        · exact le_rfl
        · exact M.flagTree.infoP_nonneg FlagTree.triv i f
    _ = _ := M.flagTree.E_const _

open scoped Classical in
theorem tail_le {lam0 α γ : ℝ} {r : ℕ} (Q K' : ℕ) {x : ℝ} (hx : x ≤ K') :
    M.flagTree.E (fun f => ∑ i ∈ range (M.stop f),
      if (M.path lam0 α γ r f).HasNext i ∧ (Q : ℝ) < (M.path lam0 α γ r f).Tn i ∧
        (M.path lam0 α γ r f).Tn i ≤ x then M.flagTree.J i f else 0) ≤
      ∑ t ∈ Ioc Q K', M.infoAt lam0 α γ r t := by
  rw [sum_infoAt_eq]
  refine M.flagTree.E_mono fun f => sum_le_sum fun i _ => ?_
  by_cases h : (M.path lam0 α γ r f).HasNext i ∧ (Q : ℝ) < (M.path lam0 α γ r f).Tn i ∧
      (M.path lam0 α γ r f).Tn i ≤ x
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, mem_Ioc.2 ⟨Nat.lt_ceil.2 h.2.1, Nat.ceil_le.2
      (h.2.2.trans hx)⟩⟩]
  · rw [ite_eq_right h]
    split_ifs
    · exact M.flagTree.infoP_nonneg FlagTree.triv i f
    · exact le_rfl

end TreeModel

open scoped Classical in
theorem exists_nat_div_two_pow_le {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ((n : ℝ) + 1) / 2 ^ n ≤ ε := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
  have h2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := h1.add h2
  rw [zero_add] at h3
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 h3 ε hε
  refine ⟨N0, ?_⟩
  have h := hN0 N0 le_rfl
  rw [Real.dist_eq, sub_zero] at h
  have e : ((N0 : ℝ) + 1) / 2 ^ N0 = (N0 : ℝ) ^ 1 / 2 ^ N0 + (1 / 2) ^ N0 := by
    rw [pow_one, one_div_pow, add_div, one_div]
  rw [e]
  exact (le_abs_self _).trans h.le

open scoped Classical in
theorem exists_binEntropy_small {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ binEntropy a ≤ ε := by
  have hc := Real.binEntropy_continuous.tendsto 0
  rw [Real.binEntropy_zero] at hc
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.1 hc ε hε
  have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  refine ⟨min (δ / 2) (1 / 2), hpos, min_le_right _ _, ?_⟩
  have h1 : dist (min (δ / 2) (1 / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have := hball h1
  rw [Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans this.le

open scoped Classical in
/-- The horizontal slope family data used by `SlopeTree`, carrying `lam0`, `α`, `γ`, `g0`, `g`. -/
structure HorizontalSlopeFamily where
  /-- The lam0 component of `HorizontalSlopeFamily`, of type `ℝ`. -/
  lam0 : ℝ
  /-- The `α` component of `HorizontalSlopeFamily`, of type `ℝ`. -/
  α : ℝ
  /-- The `γ` component of `HorizontalSlopeFamily`, of type `ℝ`. -/
  γ : ℝ
  /-- The g0 component of `HorizontalSlopeFamily`, of type `ℝ`. -/
  g0 : ℝ
  /-- The `g` component of `HorizontalSlopeFamily`, of type `ℝ`. -/
  g : ℝ
  /-- The λ0 component of `HorizontalSlopeFamily`, of type `ℝ`. -/
  Λ0 : ℝ
  /-- The r0 component of `HorizontalSlopeFamily`, of type `ℕ`. -/
  r0 : ℕ
  /-- The models component of `HorizontalSlopeFamily`, of type `ℕ → TreeModel`. -/
  models : ℕ → TreeModel
  g0_pos : 0 < g0
  increasing : StrictMono fun m => (models m).F.m
  lam_pos : 0 < lam0
  lam_lt : lam0 < 1
  alpha_pos : 0 < α
  alpha_le : α ≤ 1 / 2
  gamma_pos : 0 < γ
  gamma_lt : γ < 1
  g_pos : 0 < g
  g_lt : g < 1
  lambda_le : 1 ≤ Λ0
  size : ∀ m, (models m).N = (models m).F.m ^ 10
  activity : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
    ((models m).F.m : ℝ) ^ (-(dExp + ε)) ≤ (models m).F.b
  selection : ∀ᶠ B : ℕ in atTop, ∀ᶠ K : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let M := models m
    g0 * M.L2 ≤ ∑ o ∈ range K, M.flagTree.E (M.nsel lam0 α γ r0 K B g Λ0 o)

open Classical in
private theorem eventually_tree_activity_bound
    (Nf : ℕ → ℕ)
    (F : (m : ℕ) → FlagSetup (Nf m))
    (hFb : ∀ (ε : ℝ), 0 < ε → ∀ᶠ (m : ℕ) in atTop, ↑m ^ (-(dExp + ε)) ≤ (F m).b ∧ (F m).b ≤ ↑m ^
        (-(dExp - ε)))
    (m1 : ℕ)
    (M0 : ℕ → TreeModel)
    (hMm : ∀ (k : ℕ), (M0 k).F.m = k + m1)
    (hMb : ∀ k, (M0 k).F.b = (F (k + m1)).b) :
    ∀ δ > 0, ∀ᶠ (k : ℕ) in atTop, log (1 / (M0 k).F.b) ≤ (dExp + δ) * log ↑(M0 k).C.m := by
  intro δ hδ
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hFb δ hδ)
  refine eventually_atTop.2 ⟨K0, fun k hk => ?_⟩
  have h := (hK0 (k + m1) (le_trans hk (Nat.le_add_right k m1))).1
  apply (M0 k).log_inv_b_le
  rw [hMm k, hMb k]
  exact h

open Classical in
private theorem eventually_tree_log_bound
    (Nf : ℕ → ℕ)
    (_ : (m : ℕ) → FlagSetup (Nf m))
    (m1 : ℕ)
    (M0 : ℕ → TreeModel)
    (hMm : ∀ (k : ℕ), (M0 k).F.m = k + m1) :
    ∀ (L0 : ℝ), ∀ᶠ (k : ℕ) in atTop, L0 ≤ log ↑(M0 k).C.m := by
  intro L0
  have ht : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 (ht.eventually_ge_atTop L0)
  refine eventually_atTop.2 ⟨max K0 1, fun k hk => ?_⟩
  have h1 := hK0 k (le_trans (le_max_left _ _) hk)
  change L0 ≤ Real.log (M0 k).F.m
  rw [hMm k]
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
  exact h1.trans (Real.log_le_log (zero_lt_one.trans_le hk1')
    (Nat.cast_le.2 (Nat.le_add_right k m1)))

open Classical in
private theorem eventually_tree_segment_bound
    (hd : dExp < 1)
    (CA : ℝ → ℝ)
    (CI CL : ℝ → ℕ → ℝ)
    (Nf : ℕ → ℕ)
    (_ : (m : ℕ) → FlagSetup (Nf m))
    (β : ℝ)
    (hβ : β = (1 - dExp) / 2)
    (δ2 : ℝ)
    (hδ2 : 0 < δ2)
    (L02 : ℝ)
    (h17a : ∀ {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ) (b : ℝ)
      (G : ActData C (1 / dExp) CA b) (Np : ℕ) (pt : Φ → Fin Np), 0 < b →
      C.Lemma41Itv G.act b CL → FlagConfig.Lemma41Int G.act CI →
      0 < Np → (∀ f g, C.itv f = C.itv g → pt f = pt g → f = g) → b = C.F / Np →
      Real.log (1 / b) ≤ (dExp + δ2) * Real.log C.m →
      Real.log (Fintype.card Φ) ≤ 12 * Real.log C.m →
      L02 ≤ Real.log C.m →
      ∀ hτ : 1 ≤ Real.exp (-((1 + dExp) / 2 * Real.log C.m)) * Fintype.card Φ,
        (1 + dExp) / 2 * Real.log C.m * Fintype.card Φ ≤ C.SE hτ ∧
        C.SE hτ ≤ ((1 + dExp) / 2 + β / 8) * Real.log C.m * Fintype.card Φ ∧
        ((1 + dExp) / 2 - dExp - β / 8) * Real.log C.m * Fintype.card Φ ≤ C.SEP hτ pt)
    (M0 : ℕ → TreeModel)
    (hMN : ∀ (k : ℕ), (M0 k).N ≤ 2 * (M0 k).F.m ^ 10)
    (hM2 : ∀ (k : ℕ), 2 ≤ (M0 k).F.m)
    (hgeo : ∀ k, ∃ G : ActData (M0 k).C (1 / dExp) CA (M0 k).F.b,
      (M0 k).C.Lemma41Itv G.act (M0 k).F.b CL ∧ FlagConfig.Lemma41Int G.act CI)
    (hbev : ∀ δ > 0, ∀ᶠ (k : ℕ) in atTop, log (1 / (M0 k).F.b) ≤ (dExp + δ) * log ↑(M0 k).C.m)
    (hlogev : ∀ (L0 : ℝ), ∀ᶠ (k : ℕ) in atTop, L0 ≤ log ↑(M0 k).C.m) :
    ∀ᶠ (k : ℕ) in atTop, ((M0 k).flagTree.E fun f ↦ ∑ i ∈ range ((M0 k).stop f),
        (M0 k).flagTree.J i f) ≤ 2 * (M0 k).L2 := by
  filter_upwards [hbev δ2 hδ2, hlogev L02] with k hb hL
  have h := ((M0 k).cor4_3_bound h17a (hgeo k) hb ((M0 k).log_card_le (hMN k) (hM2 k)) hL).2.1
  refine h.trans ?_
  unfold TreeModel.Θ
  have h2 : (1 + dExp) / 2 + β / 8 ≤ 2 := by rw [hβ]; linarith only [hd]
  have h3 := mul_le_mul_of_nonneg_right h2 (M0 k).L2_nonneg
  linarith only [h3]

open Classical in
private theorem tree_segment_budget_bound
    (β : ℝ) (hβ0 : 0 < β)
    (hβ : β = (1 - dExp) / 2)
    (a0 : ℝ) (ha00 : 0 < a0)
    (hlog2 : 0 < log 2)
    (c0 : ℝ) (hc00 : 0 < c0)
    (α1 : ℝ) (hα10 : 0 < α1)
    (hα1h : binEntropy α1 ≤ β / 8 * (c0 / a0) * log 2)
    (c1 : ℝ) (hc10 : 0 < c1)
    (n : ℕ)
    (hn : (↑n + 1) / 2 ^ n ≤ β * α1 * c1 / 576)
    (κ : ℝ)
    (hκlog : κ * (1 + logb 2 (1 / κ)) = (↑n + 1) / 2 ^ n)
    (g1 : ℝ) (_ : 0 < g1)
    (hg1c : g1 ≤ β * c0 / (32 * a0))
    (ν : ℝ) (hν0 : 0 < ν)
    (Λ : ℝ)
    (hΛβ : 64 / β ≤ Λ)
    (hΛ0 : 0 < Λ)
    (B : ℕ)
    (K : ℕ)
    (hB1 : 1 ≤ B)
    (hBR : 128 * a0 / (c0 * ν * β) ≤ ↑B)
    (hK1 : 1 ≤ K)
    (hKR0 : (0 : ℝ) < K)
    (hKR : 32 * a0 / (c0 * β) ≤ ↑K)
    (C2 : ℝ)
    (hC2 : C2 = ↑K + g1 + g1 * ↑K + 4 + 4 / ν + 4 / (α1 * c1))
    (L : ℝ)
    (hLm : 32 * C2 / (7 * β) ≤ L)
    (hL0 : 0 ≤ L) :
    β / 8 * L ≤
      ((1 + dExp) / 2 - dExp - β / 8) * L - β / 8 * L - binEntropy α1 / log 2 * (a0 * L / c0 + 1) -
                2 / (α1 * c1) * (2 + 36 * κ * (1 + logb 2 (1 / κ)) * L) -
              (↑K + 1) -
            (g1 * ↑K + 1) * ((a0 * L / c0 + 1) / ↑K + 1) -
          2 * L / Λ -
        2 * (β * ν / 64 * L + 2 / ↑B ^ 2 * (a0 * L / c0 + 1)) / ν := by
  set hh := binEntropy α1 / Real.log 2 with hhh
  have hh1 : hh ≤ 1 := by
    rw [hhh, div_le_one hlog2]; exact Real.binEntropy_le_log_two
  have hhc : hh * (a0 / c0) ≤ β / 8 := by
    have h1 : hh ≤ β / 8 * (c0 / a0) := by
      rw [hhh, div_le_iff₀ hlog2]; exact hα1h
    calc hh * (a0 / c0) ≤ β / 8 * (c0 / a0) * (a0 / c0) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = β / 8 := by field_simp
  have hT0 : hh * (a0 * L / c0 + 1) ≤ β / 8 * L + 1 := by
    have : hh * (a0 * L / c0) = hh * (a0 / c0) * L := by ring
    have h2 : hh * (a0 / c0) * L ≤ β / 8 * L := mul_le_mul_of_nonneg_right hhc hL0
    have h3 : hh * (a0 * L / c0 + 1) = hh * (a0 * L / c0) + hh := by ring
    linarith only [this, h2, hh1, h3]
  have hT18 : 2 / (α1 * c1) * (2 + 36 * κ * (1 + Real.logb 2 (1 / κ)) * L) ≤
      4 / (α1 * c1) + β / 8 * L := by
    have e1 : 36 * κ * (1 + Real.logb 2 (1 / κ)) * L = 36 * (κ * (1 + Real.logb 2
        (1 / κ))) * L := by ring
    rw [e1, hκlog]
    have h1 : 2 / (α1 * c1) * (36 * (((n : ℝ) + 1) / 2 ^ n) * L) ≤
        2 / (α1 * c1) * (36 * (β * α1 * c1 / 576) * L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hL0
      linarith only [hn]
    have h2 : 2 / (α1 * c1) * (36 * (β * α1 * c1 / 576) * L) = β / 8 * L := by
      field_simp; ring
    have h3 : 2 / (α1 * c1) * (2 + 36 * (((n : ℝ) + 1) / 2 ^ n) * L) =
        4 / (α1 * c1) + 2 / (α1 * c1) * (36 * (((n : ℝ) + 1) / 2 ^ n) * L) := by ring
    linarith only [h1, h2, h3]
  have hT1 : g1 * (a0 * L / c0 + 1) ≤ β / 32 * L + g1 := by
    have h1 : g1 * (a0 * L / c0) ≤ β * c0 / (32 * a0) * (a0 * L / c0) :=
      mul_le_mul_of_nonneg_right hg1c (by positivity)
    have h2 : β * c0 / (32 * a0) * (a0 * L / c0) = β / 32 * L := by field_simp
    linarith only [h1, h2]
  have hT2 : (a0 * L / c0 + 1) / K ≤ β / 32 * L + 1 := by
    have h2 : (a0 * L / c0 + 1) / K = (a0 / (c0 * K)) * L + 1 / K := by field_simp
    have h3 : a0 / (c0 * K) ≤ β / 32 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hKR (show (0 : ℝ) ≤ c0 * β by positivity)
      have e : c0 * β * (32 * a0 / (c0 * β)) = 32 * a0 := by field_simp
      linarith only [this, e]
    have h4 : 1 / (K : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hKR0, one_mul]
      exact_mod_cast hK1
    have h5 : (a0 / (c0 * K)) * L ≤ β / 32 * L := mul_le_mul_of_nonneg_right h3 hL0
    linarith only [h2, h4, h5]
  have hT3 : 2 * L / Λ ≤ β / 32 * L := by
    rw [div_le_iff₀ hΛ0]
    have h1 := mul_le_mul_of_nonneg_left hΛβ (show (0 : ℝ) ≤ β / 32 * L by positivity)
    have h2 : β / 32 * L * (64 / β) = 2 * L := by field_simp; ring
    linarith only [h1, h2]
  have hT5 : 2 * (β * ν / 64 * L + 2 / (B : ℝ) ^ 2 * (a0 * L / c0 + 1)) / ν ≤
      β / 16 * L + 4 / ν := by
    have hBR1 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    have hB4 : (B : ℝ) ≤ (B : ℝ) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_right (by positivity) hBR1
    have hB4' : 128 * a0 / (c0 * ν * β) ≤ (B : ℝ) ^ 2 := hBR.trans hB4
    have hB40 : (0 : ℝ) < (B : ℝ) ^ 2 := by positivity
    have e1 : 2 * (β * ν / 64 * L + 2 / (B : ℝ) ^ 2 * (a0 * L / c0 + 1)) / ν =
        β / 32 * L + (4 * a0 / (c0 * ν * (B : ℝ) ^ 2)) * L + 4 / ν * (1 / (B : ℝ) ^ 2) := by
      field_simp; ring
    have h3 : 4 * a0 / (c0 * ν * (B : ℝ) ^ 2) ≤ β / 32 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hB4' (show (0 : ℝ) ≤ c0 * ν * β by positivity)
      have e : c0 * ν * β * (128 * a0 / (c0 * ν * β)) = 128 * a0 := by field_simp
      linarith only [this, e]
    have h4 : 4 / ν * (1 / (B : ℝ) ^ 2) ≤ 4 / ν := by
      have : 1 / (B : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one hB40]; exact one_le_pow₀ hBR1
      exact mul_le_of_le_one_right (by positivity) this
    have h5 : (4 * a0 / (c0 * ν * (B : ℝ) ^ 2)) * L ≤ β / 32 * L :=
      mul_le_mul_of_nonneg_right h3 hL0
    linarith only [e1, h4, h5]
  have hexp : (g1 * K + 1) * ((a0 * L / c0 + 1) / K + 1) =
      g1 * (a0 * L / c0 + 1) + g1 * K + (a0 * L / c0 + 1) / K + 1 := by
    field_simp; ring
  have hβd : (1 + dExp) / 2 - dExp - β / 8 = 7 * β / 8 := by rw [hβ]; ring
  have hC2L : C2 ≤ 7 * β / 32 * L := by
    have h1 := hLm
    rw [div_le_iff₀ (by positivity)] at h1
    linarith only [h1]
  rw [hexp, hβd]
  linarith only [hT0, hT18, hT1, hT2, hT3, hT5, hC2L, hC2]

private theorem cutoff_log_lower {Q B : ℕ} (hB : 2 ^ Q ≤ B) :
    (Q : ℝ) ≤ 2 * Real.logb 2 B := by
  have h1 : (2 : ℝ) ^ Q ≤ B := by exact_mod_cast hB
  have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
  rw [← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)] at h2
  have h3 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  linarith only [h2, h3]

private theorem real_cutoff_le {x : ℝ} {K : ℕ} (hK : ⌈x⌉₊ + 1 ≤ K) : x ≤ (K : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ ⌈x⌉₊).trans hK)

private theorem eventually_binary_log_lower_bound (M : ℕ → TreeModel)
    (hlogev : ∀ L0 : ℝ, ∀ᶠ k in atTop, L0 ≤ Real.log (M k).C.m) :
    ∀ c : ℝ, ∀ᶠ k in atTop, c ≤ (M k).L2 := by
  intro c
  filter_upwards [hlogev (c * Real.log 2)] with k hk
  rw [(M k).log_m_eq] at hk
  exact le_of_mul_le_mul_right hk (Real.log_pos one_lt_two)

open scoped Classical in
theorem treeModels_of_windows (hd : dExp < 1) {CA : ℝ → ℝ} {CI CL : ℝ → ℕ → ℝ}
    (hCL : ∀ ξ b1, 0 ≤ CL ξ b1) (hG : GeomHyp (1 / dExp) CA CI CL)
    (Nf : ℕ → ℕ) (F : ∀ m, FlagSetup (Nf m))
    (hFev : ∀ᶠ m : ℕ in atTop, (F m).m = m ∧ Nf m = m ^ 10 ∧
      PairGeneric (F m).x (F m).y ∧ (∀ i, 0 < (F m).x i ∧ (F m).x i < 1) ∧
      (∀ j ≤ (F m).T, 0 < (F m).σ j ∧ (F m).σ j < 1))
    (hFb : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ (-(dExp + ε)) ≤ (F m).b ∧ (F m).b ≤ (m : ℝ) ^ (-(dExp - ε))) :
    Nonempty HorizontalSlopeFamily := by
  have hdh := half_le_dExp
  have hd0 : 0 < dExp := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hdh
  have hp : 1 < 1 / dExp := by rwa [lt_div_iff₀ hd0, one_mul]
  obtain ⟨β, hβ⟩ : ∃ x : ℝ, x = (1 - dExp) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; exact div_pos (sub_pos.mpr hd) two_pos
  obtain ⟨a0, ha0⟩ : ∃ x : ℝ, x = (1 + dExp) / 2 := ⟨_, rfl⟩
  have ha00 : 0 < a0 := by rw [ha0]; exact div_pos (add_pos one_pos hd0) two_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨m1, hm1⟩ := eventually_atTop.1 (hFev.and (eventually_ge_atTop 2))
  have hP := fun k => hm1 (k + m1) (Nat.le_add_left m1 k)
  have hmpos : ∀ k, 0 < (F (k + m1)).m := fun k => by
    rw [(hP k).1.1]; have := (hP k).2; omega
  obtain ⟨l1, hl1, δ1, hδ1, L01, h6a⟩ := lemma4_2_geom (1 / dExp) hp CA CI CL hCL
    (show (0 : ℝ) < β / 8 by positivity)
  simp only [one_div_one_div] at h6a
  obtain ⟨δ2, hδ2, L02, h17a⟩ := cor4_3_geom (1 / dExp) hp CA CI CL hCL
    (show (0 : ℝ) < β / 8 by positivity)
  simp only [one_div_one_div] at h17a
  obtain ⟨lam0, hlam0⟩ : ∃ x : ℝ, x = min l1 (1 / 2) := ⟨_, rfl⟩
  have hlam00 : 0 < lam0 := by rw [hlam0]; exact lt_min hl1 (by norm_num)
  have hlam01 : lam0 < 1 := by rw [hlam0]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlam0l1 : lam0 ≤ l1 := by rw [hlam0]; exact min_le_left _ _
  obtain ⟨c0, hc0⟩ : ∃ x : ℝ, x = -Real.logb 2 (1 - lam0) := ⟨_, rfl⟩
  have hc00 : 0 < c0 := by rw [hc0]; exact neg_logb_one_sub_pos hlam00 hlam01
  obtain ⟨α1, hα10, hα11, hα1h⟩ :=
    exists_binEntropy_small (show 0 < β / 8 * (c0 / a0) * Real.log 2 by positivity)
  obtain ⟨c1, hc1⟩ : ∃ x : ℝ, x = -Real.logb 2 (1 - α1) := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1]; exact neg_logb_one_sub_pos hα10 (hα11.trans_lt (by norm_num))
  obtain ⟨n, hn'⟩ := exists_nat_div_two_pow_le
    (show 0 < min (β * α1 * c1 / 576) (1 / 2) from lt_min (by positivity) (by norm_num))
  have hn : ((n : ℝ) + 1) / 2 ^ n ≤ β * α1 * c1 / 576 := hn'.trans (min_le_left _ _)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      have h := hn'.trans (min_le_right _ _)
      rw [h0] at h
      norm_num at h
    · exact h0
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = 1 / 2 ^ n := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hκlt : κ < 1 := by
    rw [hκ, div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hκr : 1 ≤ κ * 2 ^ n := by
    rw [hκ, one_div, inv_mul_cancel₀ (by positivity)]
  have hκlog : κ * (1 + Real.logb 2 (1 / κ)) = ((n : ℝ) + 1) / 2 ^ n := by
    rw [hκ, one_div_one_div, ← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)]
    ring
  obtain ⟨α, hα⟩ : ∃ x : ℝ, x = α1 / 2 ^ (n + 1) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hαh : α ≤ 1 / 2 := by
    have h1 : α ≤ α1 := by
      rw [hα]; exact div_le_self hα10.le (one_le_pow₀ (by norm_num))
    exact h1.trans hα11
  have hgen := fun k => (hP k).1.2.2.1
  have hxm := fun k => (hP k).1.2.2.2.1
  have hσm := fun k => (hP k).1.2.2.2.2
  have hsh := fun k => exists_good_shift (F (k + m1)) (hmpos k) eq3_2DiscHyp_holds (hσm k) hκ0 hκ1
  choose θs hθs hθb using hsh
  let M0 : ℕ → TreeModel := fun k =>
    ⟨Nf (k + m1), F (k + m1), hmpos k, θs k, hθs k, hgen k, hxm k, hσm k⟩
  have hMm : ∀ k, (M0 k).F.m = k + m1 := fun k => (hP k).1.1
  have hMN : ∀ k, (M0 k).N ≤ 2 * (M0 k).F.m ^ 10 := fun k => by
    rw [hMm k]; change Nf (k + m1) ≤ 2 * (k + m1) ^ 10
    rw [(hP k).1.2.1]; omega
  have hM2 : ∀ k, 2 ≤ (M0 k).F.m := fun k => by rw [hMm k]; exact (hP k).2
  have hgeo : ∀ k, ∃ G : ActData (M0 k).C (1 / dExp) CA (M0 k).F.b,
      (M0 k).C.Lemma41Itv G.act (M0 k).F.b CL ∧ FlagConfig.Lemma41Int G.act CI :=
    fun k => hG _ (M0 k).F (M0 k).hm (M0 k).θ (M0 k).hθ (M0 k).gen (M0 k).hx (M0 k).hσ
  have h18M : ∀ k, (M0 k).flagTree.E (fun f => ∑ i ∈ range ((M0 k).stop f),
      if (M0 k).flagTree.Near (xn (M0 k).C) κ i f then (M0 k).flagTree.infoP (M0 k).pt i f else 0) ≤
      2 + 36 * κ * (1 + Real.logb 2 (1 / κ)) * (M0 k).L2 :=
    fun k => by
      rw [(M0 k).stop_eq]
      exact hθb k (M0 k).hτ
  have hbev : ∀ δ > 0, ∀ᶠ k in atTop,
      Real.log (1 / (M0 k).F.b) ≤ (dExp + δ) * Real.log (M0 k).C.m := by
    exact eventually_tree_activity_bound Nf F hFb m1 M0 hMm (fun _ => rfl)
  have hlogev : ∀ L0 : ℝ, ∀ᶠ k in atTop, L0 ≤ Real.log (M0 k).C.m := by
    exact eventually_tree_log_bound Nf F m1 M0 hMm
  have hL2ev := eventually_binary_log_lower_bound M0 hlogev
  have h16ev : ∀ᶠ k in atTop, (M0 k).flagTree.E (fun f => ∑ i ∈ range ((M0 k).stop f),
      if (M0 k).flagTree.sb i f < lam0 then (M0 k).flagTree.J i f else 0) ≤ β / 8 * (M0 k).L2 := by
    filter_upwards [hbev δ1 hδ1, hlogev L01] with k hb hL
    exact (M0 k).rare_bound h6a (hgeo k) hlam0l1 hb ((M0 k).log_card_le (hMN k) (hM2 k)) hL
  have h17ev : ∀ᶠ k in atTop, ((1 + dExp) / 2 - dExp - β / 8) * (M0 k).L2 ≤
      (M0 k).flagTree.E (fun f => ∑ i ∈ range ((M0 k).stop f), (M0 k).flagTree.infoP
          (M0 k).pt i f) := by
    filter_upwards [hbev δ2 hδ2, hlogev L02] with k hb hL
    exact ((M0 k).cor4_3_bound h17a (hgeo k) hb ((M0 k).log_card_le (hMN k) (hM2 k)) hL).2.2
  obtain ⟨g1, hg1⟩ : ∃ x : ℝ, x = min (β * c0 / (32 * a0)) (1 / 2) := ⟨_, rfl⟩
  have hg10 : 0 < g1 := by rw [hg1]; exact lt_min (by positivity) (by norm_num)
  have hg11 : g1 < 1 := by rw [hg1]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hg1c : g1 ≤ β * c0 / (32 * a0) := by rw [hg1]; exact min_le_left _ _
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = nuOf α g1 := ⟨_, rfl⟩
  have hν0 : 0 < ν := by
    rw [hν]; unfold nuOf
    have := neg_logb_one_sub_pos hα0 (hαh.trans_lt (by norm_num))
    positivity
  let nf : ℕ → ℕ → ℝ := fun k t => (M0 k).infoAt lam0 α κ n t / (M0 k).L2
  have hL1 : ∀ k, 1 ≤ (M0 k).L2 := fun k => (M0 k).L2_ge_one (hM2 k)
  have hnf0 : ∀ k t, 0 ≤ nf k t := fun k t =>
    div_nonneg ((M0 k).infoAt_nonneg t) (zero_le_one.trans (hL1 k))
  have hnfsum : ∀ k T, ∑ t ∈ range T, nf k t ≤ 12 := fun k T => by
    change ∑ t ∈ range T, (M0 k).infoAt lam0 α κ n t / (M0 k).L2 ≤ 12
    rw [← Finset.sum_div, div_le_iff₀ (zero_lt_one.trans_le (hL1 k))]
    exact (M0 k).sum_infoAt_le (hMN k) (hM2 k) _
  obtain ⟨φ0, hφ0, hgap⟩ := exists_subseq_tail nf 12 hnf0 hnfsum
  obtain ⟨Q, hQ⟩ := hgap (β * ν / 64) (by positivity)
  obtain ⟨Λ, hΛ⟩ : ∃ x : ℝ, x = max 1 (max (Q : ℝ) (64 / β)) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact le_max_left _ _
  have hΛQ : (Q : ℝ) ≤ Λ := by rw [hΛ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hΛβ : 64 / β ≤ Λ := by rw [hΛ]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ1
  have hindex : StrictMono fun m => φ0 m + m1 := fun _ _ h => Nat.add_lt_add_right (hφ0 h) m1
  refine ⟨⟨lam0, α, κ, β / 8, g1, Λ, n, fun m => M0 (φ0 m), by positivity, ?_,
    hlam00, hlam01, hα0, hαh, hκ0, hκlt, hg10, hg11, hΛ1, ?_, ?_, ?_⟩⟩
  · intro i j h
    change (M0 (φ0 i)).F.m < (M0 (φ0 j)).F.m
    rw [hMm, hMm]
    exact hindex h
  · intro m
    rw [hMm]
    exact (hP (φ0 m)).1.2.1
  · intro ε hε
    filter_upwards [hindex.tendsto_atTop.eventually (hFb ε hε)] with m hm
    rw [hMm]
    exact hm.1
  refine eventually_atTop.2 ⟨max (2 ^ Q) (⌈128 * a0 / (c0 * ν * β)⌉₊ + 1), fun B hB =>
    eventually_atTop.2 ⟨max (⌈2 * Q / ν⌉₊) (⌈32 * a0 / (c0 * β)⌉₊ + 1), fun K hK => ?_⟩⟩
  have hB1 : 1 ≤ B := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hB)
  have hBR : 128 * a0 / (c0 * ν * β) ≤ (B : ℝ) := by
    have h1 : ((⌈128 * a0 / (c0 * ν * β)⌉₊ + 1 : ℕ) : ℝ) ≤ B := by
      exact_mod_cast le_trans (le_max_right _ _) hB
    exact (Nat.le_ceil _).trans (le_trans (by exact_mod_cast Nat.le_succ _) h1)
  have hQB := cutoff_log_lower (le_trans (le_max_left _ _) hB)
  have hK1 : 1 ≤ K := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hK)
  have hKpos : 0 < K := hK1
  have hKR0 : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hKR := real_cutoff_le (le_trans (le_max_right _ _) hK)
  have hQν : (Q : ℝ) ≤ ν * K / 2 := by
    have h1 : 2 * Q / ν ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hK)
    rw [div_le_iff₀ hν0] at h1
    linarith only [h1]
  obtain ⟨m0z, hm0z⟩ := hQ ⌈Λ * K⌉₊
  obtain ⟨C2, hC2⟩ : ∃ x : ℝ, x = K + g1 + g1 * K + 4 + 4 / ν + 4 / (α1 * c1) := ⟨_, rfl⟩
  have hHev : ∀ᶠ k in atTop, (M0 k).flagTree.E (fun f => ∑ i ∈ range ((M0 k).stop f),
      (M0 k).flagTree.J i f) ≤
      2 * (M0 k).L2 := by
    exact eventually_tree_segment_bound hd CA CI CL Nf F β hβ δ2 hδ2 L02 h17a M0 hMN hM2 hgeo hbev
      hlogev
  have hφt := hφ0.tendsto_atTop
  have hev := (hφt.eventually h16ev).and ((hφt.eventually h17ev).and
    ((hφt.eventually hHev).and (hφt.eventually (hL2ev (32 * C2 / (7 * β))))))
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨max m0 m0z, fun m hm => ?_⟩
  obtain ⟨h16m, h17m, hHm, hLm⟩ := hm0 m (le_trans (le_max_left _ _) hm)
  have hzm := hm0z m (le_trans (le_max_right _ _) hm)
  have hL1m := hL1 (φ0 m)
  have hT := (M0 (φ0 m)).tail_le (lam0 := lam0) (α := α) (γ := κ) (r := n) Q ⌈Λ * K⌉₊
    (Nat.le_ceil (Λ * K))
  have hT' : ∑ t ∈ Ioc Q ⌈Λ * K⌉₊, (M0 (φ0 m)).infoAt lam0 α κ n t ≤
      β * ν / 64 * (M0 (φ0 m)).L2 := by
    have h : ∑ t ∈ Ioc Q ⌈Λ * K⌉₊, (M0 (φ0 m)).infoAt lam0 α κ n t / (M0 (φ0 m)).L2 ≤
      β * ν / 64 := hzm
    rwa [← Finset.sum_div, div_le_iff₀ (zero_lt_one.trans_le hL1m)] at h
  set M' := M0 (φ0 m) with hM'
  set L := M'.L2 with hL
  have hL0 : 0 ≤ L := M'.L2_nonneg
  have hΘ : M'.Θ = a0 * L := by rw [ha0]; rfl
  have hG0 := M'.good_count (r := n) (κ := κ) hlam00 hlam01 hα10 hα11 hκr h16m h17m (h18M (φ0 m))
  rw [← hα] at hG0
  have hsel := M'.segments (lam0 := lam0) (α := α) (γ := κ) (r := n) (B := B)
    (Q := Q) (g := g1) (Λ := Λ) hlam00 hlam01 hKpos hB1 hg10.le (hν ▸ hν0) hΛ0 hQB
    (hν ▸ hQν) hΛQ (hT.trans hT') hHm hG0
  refine le_trans ?_ hsel
  rw [← hc0, ← hc1, ← hν, hΘ]
  exact tree_segment_budget_bound β hβ0 hβ a0 ha00 hlog2 c0 hc00 α1 hα10 hα1h c1 hc10 n hn
    κ hκlog g1 hg10 hg1c ν (hν ▸ hν0) Λ hΛβ hΛ0 B K hB1 hBR hK1 hKR0 hKR C2 hC2 L hLm hL0

end Halving.SlopeTree
