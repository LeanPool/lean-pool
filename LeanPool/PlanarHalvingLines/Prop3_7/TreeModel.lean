/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_7.Prop7_1Concl
public import LeanPool.PlanarHalvingLines.Prop3_7.VerticalInfo
public import LeanPool.PlanarHalvingLines.Process.TreeInputLink

/-! # Cover monotonicity in the resampling tree -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process HorizInfo Choices TreeInput SlopeTree

open Classical in
theorem Cover_mono {Ω ρ : Type} [Fintype Ω] {σ : Ω → ℝ} {P : Ω → ρ}
    {S : Ω → ℝ} {n : Ω → ℕ} {balanced : ℕ → ℤ → Prop} {α γ : ℝ} {r0 B : ℕ} {ν Λ₀ Λ : ℝ} {K : ℕ}
    {f : Ω} {a : ℝ} (h : Λ₀ ≤ Λ) (hc : Prop71.Cover σ P S n balanced α γ r0 B ν Λ₀ K f a) :
    Prop71.Cover σ P S n balanced α γ r0 B ν Λ K f a := by
  intro E h1 h2
  have := hc E h1 h2
  have hc0 : (0 : ℝ) ≤ (((Prop71.Gset σ P S n balanced α γ r0 f).filter
      (fun i => ∀ p ∈ E, ¬ (p ≤ i ∧ i < p + B))).card : ℝ) := Nat.cast_nonneg _
  nlinarith

open Classical in
theorem nu_pos {α g : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hg : 0 < g) : 0 < Prop71.nu α g := by
  unfold Prop71.nu Prop71.cstar
  have := Real.logb_neg (b := 2) (by norm_num) (by linarith : (0 : ℝ) < 1 - α)
    (by linarith : 1 - α < 1)
  have : 0 < -Real.logb 2 (1 - α) := by linarith
  positivity

section Final

variable (M : TreeModel) (σp : SegPar) (Pa : Params) {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ)
  [NeZero L]

open Classical in
theorem prop3_7_A (hA : 1 ≤ Pa.A) (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC1 : 1 ≤ Pa.Cc)
    {n J : ℕ} (hn : n ≤ L) (hJJ : J ≤ Jt) (hJt : Jt ≤ Pa.J)
    (hJ : ∀ ω l g, Proc.leafDepth (hyp_A (choiceFam (treeInput M σp) Pa L ω) rfl hA) l g ≤ J)
    (i : Fin m) (hκ0 : 0 < κs i) (hκ1 : κs i ≤ 1 / 2)
    {gg Λ₀ Λ ε CB : ℝ} {B KN : ℕ} (hKN : 0 < KN) (hα0 : 0 < σp.α) (hα1 : σp.α < 1) (hgg : 0 < gg)
    (hδν : Pa.δK ≤ Prop71.nu σp.α gg * KN) (hΛ₀Λ : Λ₀ ≤ Λ)
    (hΛ : Λ₀ * KN + Prop71.nu σp.α gg * KN + (Pa.Cc + 1) * Pa.δK ≤ Λ * KN)
    (hP : P71Concl σp.α σp.γ gg (κs i) Pa.A Λ ε σp.r0 B CB KN) (hCB : 0 ≤ CB)
    (hHy : ∀ ω l g, (sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).Hy
      ((choiceFam (treeInput M σp) Pa L ω).hist l g) KN)
    (h45 : ∀ ω l g, (choiceFam (treeInput M σp) Pa L ω).selected l g →
      gg * KN ≤ ((Prop71.Gset
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).σ
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).Pf
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).Sf
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).nf
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).balanced
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        σp.α σp.γ σp.r0 ⟨g, rfl⟩).card : ℝ) ∧
      0 ≤ aSeg (choiceFam (treeInput M σp) Pa L ω) M.flagTree Prod.fst l g ∧
      aSeg (choiceFam (treeInput M σp) Pa L ω) M.flagTree Prod.fst l g ≤ Λ₀ * KN ∧
      Prop71.Cover
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).σ
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).Pf
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).Sf
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).nf
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        ((sdOf (choiceFam (treeInput M σp) Pa L ω) l M.flagTree Prod.fst σp.lam0).balanced
          ((choiceFam (treeInput M σp) Pa L ω).hist l g))
        σp.α σp.γ σp.r0 B (Prop71.nu σp.α gg) Λ₀ KN ⟨g, rfl⟩
        (aSeg (choiceFam (treeInput M σp) Pa L ω) M.flagTree Prod.fst l g))
    {q Cq Cv C8 d Lc E52 a0 epsC43 ellMax s x : ℝ}
    (H : Packing.HypEq5_7 (choiceFam (treeInput M σp) Pa L) Pa q Cq Cv C8 n d Lc E52 a0 epsC43
      ellMax s x)
    (Rd : ∀ ω, (choiceFam (treeInput M σp) Pa L ω).model.RData q Cq Cv C8)
    (hRd : ∀ ω, (Rd ω).rr = (choiceFam (treeInput M σp) Pa L ω).rr)
    {C7 W Ncal Cs ζ : ℝ} (hC7 : 0 ≤ C7)
    (hDsel : Packing.avg (wθ L Pa.δK) (fun ω => Packing.Dsel (choiceFam
        (treeInput M σp) Pa L ω) n) ≤
      C7 * W)
    (hrest : (d - 1 / q) * (a0 * Lc + epsC43) + Packing.errorEq56 Pa.b0 n +
      Packing.errB q Cq Cv C8 n + Packing.errorEq57 d E52 ellMax s x epsC43 ≤ W)
    (hW : W = Rectangles.Dbar Pa.δK Pa.nR * Ncal) (hN : 0 < Ncal) (hnC : (n : ℝ) ≤ Cs * Ncal)
    (h1 : m * Kgrid (κs i) Pa.Cc Jt Pa.J * Cs ≤ ζ / 6)
    (h2 : 3 * Pa.Cc * Cs * (2 : ℝ) ^ (-(Prop71.nu σp.α gg * KN / 3)) ≤ ζ / 6)
    (h3 : 3 * Pa.Cc * ((1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc + 1)) *
      Rectangles.Dbar Pa.δK Pa.nR / (Prop71.nu σp.α gg * KN) ≤ ζ / 6)
    (h4 : Pa.Cc * Cs * ε ≤ ζ / 6) (h5 : 2 * Pa.Cc * CB * Cs / Pa.nR ≤ ζ / 6)
    (h6 : Cs * (1 + CB) / (Rectangles.Dbar Pa.δK Pa.nR * Real.log 2) ≤ ζ / 6) :
    Packing.avg (wθ L Pa.δK) (fun ω =>
      Packing.Hsum (hyp_A (choiceFam (treeInput M σp) Pa L ω) rfl hA) n) ≤ ζ * W := by
  have hH : ∀ ω, (choiceFam (treeInput M σp) Pa L ω).Hyp := fun ω => hyp_A (choiceFam
      (treeInput M σp) Pa L ω) rfl hA
  have hL : ∀ ω, Link (choiceFam (treeInput M σp) Pa L ω) M.flagTree M.θ Prod.fst Prod.snd := fun
      ω =>
    link_A (choiceFam (treeInput M σp) Pa L ω) rfl
  have hν : 0 < Prop71.nu σp.α gg := nu_pos hα0 hα1 hgg
  have hK : (0 : ℝ) < KN := by exact_mod_cast hKN
  have hW0 : 0 ≤ W := by rw [hW]; exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
    (Rectangles.Zsc_pos hδ hR).le) hN.le
  have hEv := Ev_le (pθ := wθ L Pa.δK) (π := choiceFam (treeInput M σp) Pa L) (wθ_nonneg hδ hR)
      (sum_wθ hδ hR)
    H Rd hRd C7 W hC7 hW0 hDsel hrest
  have hP71 : ∀ ω, Prop71At (choiceFam (treeInput M σp) Pa L ω) M.flagTree Prod.fst
      (Prop71.nu σp.α gg) Λ (κs i)
      (KN : ℝ) (Eset37 hP M.flagTree Prod.fst σp.lam0) (Xset37 hP M.flagTree Prod.fst σp.lam0) := by
    intro ω
    refine prop71At_of (hH ω) (hL ω) hP σp.lam0 (hHy ω) fun l g hs => ?_
    obtain ⟨a1, a2, a3, a4⟩ := h45 ω l g hs
    refine ⟨a1, a2, le_trans a3 ?_, Cover_mono hΛ₀Λ a4⟩
    exact mul_le_mul_of_nonneg_right hΛ₀Λ hK.le
  exact prop3_7_choiceFam (treeInput M σp) Pa κs Jt L hH hδ hR hC1 hn hJJ hJt hJ i hκ0 hκ1 hL hν
      hK hδν
    (fun ω l g hs => (h45 ω l g hs).2.2.1) hΛ (Eset37_ss hP M.flagTree Prod.fst σp.lam0)
    (Xset37_ss hP M.flagTree Prod.fst σp.lam0)
    (fun ω l _ => Eset37_mass hP (choiceFam (treeInput M σp) Pa L ω) M.flagTree Prod.fst σp.lam0
        l (hHy ω l))
    (fun ω l _ => Xset37_mass hP (choiceFam (treeInput M σp) Pa L ω) M.flagTree Prod.fst σp.lam0
        l (hHy ω l))
    hP71 hW hN hnC hEv hCB h1 h2 h3 h4 h5 h6

end Final

end Prop37
end Halving
