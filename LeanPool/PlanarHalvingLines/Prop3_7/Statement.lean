/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_7.TreeModel
public import LeanPool.PlanarHalvingLines.Prop3_7.TreeHyp
public import LeanPool.PlanarHalvingLines.Prop3_7.Prop3_3

/-! # The final resampling estimate -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process HorizInfo Choices TreeInput SlopeTree

section Final

variable (M : TreeModel) (σp : SegPar) (Pa : Params) {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ)
  [NeZero L]

open Classical in
theorem prop3_7_final (hA : 1 ≤ Pa.A) (hδ : 0 < Pa.δK) (hR : 1 ≤ Pa.nR) (hC1 : 1 ≤ Pa.Cc)
    {n J : ℕ} (hn : n ≤ L) (hJJ : J ≤ Jt) (hJt : Jt ≤ Pa.J)
    (hJ : ∀ ω l g, Proc.leafDepth (hyp_A (choiceFam (treeInput M σp) Pa L ω) rfl hA) l g ≤ J)
    (i : Fin m) (hκ0 : 0 < κs i) (hκ1 : κs i ≤ 1 / 2)
    {Λ ε CB : ℝ} (hoK : σp.o < σp.K) (hα0 : 0 < σp.α) (hα1 : σp.α < 1) (hg0 : 0 < σp.g1)
    (hLam : 0 ≤ σp.Lam) (hδν : Pa.δK ≤ Prop71.nu σp.α σp.g1 * σp.K) (hΛ₀Λ : σp.Lam ≤ Λ)
    (hΛ : σp.Lam * σp.K + Prop71.nu σp.α σp.g1 * σp.K + (Pa.Cc + 1) * Pa.δK ≤ Λ * σp.K)
    (hP : P71Concl σp.α σp.γ σp.g1 (κs i) Pa.A Λ ε σp.r0 σp.B CB σp.K) (hCB : 0 ≤ CB)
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
    (h2 : 3 * Pa.Cc * Cs * (2 : ℝ) ^ (-(Prop71.nu σp.α σp.g1 * σp.K / 3)) ≤ ζ / 6)
    (h3 : 3 * Pa.Cc * ((1 + 2 / (1 - d)) * (1 + 2 * C7) * (Pa.Cc + 1)) *
      Rectangles.Dbar Pa.δK Pa.nR / (Prop71.nu σp.α σp.g1 * σp.K) ≤ ζ / 6)
    (h4 : Pa.Cc * Cs * ε ≤ ζ / 6) (h5 : 2 * Pa.Cc * CB * Cs / Pa.nR ≤ ζ / 6)
    (h6 : Cs * (1 + CB) / (Rectangles.Dbar Pa.δK Pa.nR * Real.log 2) ≤ ζ / 6) :
    Packing.avg (wθ L Pa.δK) (fun ω =>
      Packing.Hsum (hyp_A (choiceFam (treeInput M σp) Pa L ω) rfl hA) n) ≤ ζ * W :=
  prop3_7_A M σp Pa κs Jt L hA hδ hR hC1 hn hJJ hJt hJ i hκ0 hκ1 (by omega) hα0 hα1 hg0 hδν hΛ₀Λ hΛ
    hP hCB (fun ω l g => Hy_A (π := choiceFam (treeInput M σp) Pa L ω) rfl hA hoK l g)
    (fun ω l g hs => h33_A33 (choiceFam (treeInput M σp) Pa L ω) rfl hLam l g hs)
    H Rd hRd hC7 hDsel hrest hW hN hnC h1 h2 h3 h4 h5 h6

end Final

end Prop37
end Halving
