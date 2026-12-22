/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Process.TreeInputLink
public import LeanPool.PlanarHalvingLines.Lemma6_1.RandomChoices
public import LeanPool.PlanarHalvingLines.Lemma6_1
public import LeanPool.PlanarHalvingLines.Lemma6_3
public import LeanPool.PlanarHalvingLines.Lemma6_3.OtherLeaves
public import LeanPool.PlanarHalvingLines.Lemma6_3.Dispersed
public import LeanPool.PlanarHalvingLines.Lemma6_3.Lemma6_2
public import LeanPool.PlanarHalvingLines.Prop3_7.RandomChoices

/-! # Hypotheses for the segment contradiction -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop38

open Finset Process SlopeTree TreeInput Filter

open Classical in
/-- The uniform condition on hgood used in the prop3 8 argument. -/
def HGood : Prop :=
  ∀ (lam0 α γ : ℝ) (r0 : ℕ), 0 < lam0 → lam0 < 1 → 0 < α → 0 < γ →
  ∃ αE γE : ℝ, 0 < αE ∧ αE ≤ 1 ∧ 0 < γE ∧
    ∀ (M : TreeModel) (σ : SegPar), σ.lam0 = lam0 → σ.α = α → σ.γ = γ → σ.r0 = r0 →
      Lemma63.HypGoodPos (treeInput M σ) αE γE

open Classical in
/-- The uniform condition on depth stmt used in the prop3 8 argument. -/
def DepthStmt : Prop :=
  ∀ (M : TreeModel) (A : ℝ), 1 ≤ A → ∃ ND : ℕ, ∀ (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)),
    π.toInput = treeInput M σ → π.A = A → 1 ≤ π.b0 → ∀ (hH : π.Hyp) (l : ℕ) (g : M.Φ),
      Proc.leafDepth hH l g ≤ ND

open Classical in
/-- The uniform condition on next seg stmt used in the prop3 8 argument. -/
def NextSegStmt : Prop :=
  ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
    ∀ (n : ℕ) (g : M.Φ),
      ∑ l ∈ range n, (if π.selected l g ∧ π.model.al (l + 1) g < -Real.logb 2 (1 - σ.lam0) * σ.K
        then (1 : ℝ) else 0) ≤ 1

open Classical in
/--
The uniform condition `∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput =
treeInput M σ → π.Rpos`.
-/
def RposStmt : Prop :=
  ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ → π.Rpos

open Classical in
/-- The existence condition on paths stmt used in the prop3 8 argument. -/
def PathsStmt : Prop :=
  ∃ C12 : ℝ, 1 ≤ C12 ∧ ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)),
    π.toInput = treeInput M σ → Lemma61.pathsEq53 π.x π.y π.r C12

open Classical in
/-- The numerical l62 stmt used in the prop3 8 estimate. -/
def L62Stmt : Prop :=
  dExp < 1 → ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧
    ∀ q : ℝ, 1 / dExp < q → q ≤ 1 / dExp + 1 → ∃ c5 : ℝ, 0 ≤ c5 ∧
      ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
        π.Hyp → Lemma63.HypL62 π q c2 c3 c5 α
open Classical in
/-- The uniform condition on near stmt used in the prop3 8 argument. -/
def NearStmt : Prop :=
  ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (I : Input N Φ C) (Pa : Params)
    {m : ℕ} (κs : Fin m → ℝ) (Jt L : ℕ) [NeZero L],
    0 < Pa.δK → 1 ≤ Pa.nR → 1 < Pa.Cc → Jt ≤ Pa.J → ∀ i : Fin m, κs i = Pa.κ → 0 < Pa.κ →
    Pa.κ ≤ 1 / 2 → ∀ {n : ℕ}, n ≤ L → ∀ (hH : ∀ ω, (Choices.choiceFam I Pa L ω).Hyp),
    (∀ ω l g, Proc.leafDepth (hH ω) l g ≤ Jt) →
      Packing.avg (Choices.wθ L Pa.δK) (fun ω => ∑ g, (Choices.choiceFam I Pa L ω).μ g *
        ∑ l ∈ range n, (if Proc.Over (hH ω) l g ∧
          ¬ Lemma63.farLab ((Choices.choiceFam I Pa L ω).recOf l g).lab then
            (Choices.choiceFam I Pa L ω).Dsc l g else 0)) ≤
        (m * Choices.Kgrid Pa.κ Pa.Cc Jt Pa.J / (Pa.Cc - 1)) *
          Packing.avg (Choices.wθ L Pa.δK) (fun ω => Packing.Dsel (Choices.choiceFam I Pa L ω) n)

end Prop38
end Halving
