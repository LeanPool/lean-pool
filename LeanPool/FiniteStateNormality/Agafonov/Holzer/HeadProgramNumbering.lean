/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadProgramCompile

/-!
# Head Program Numbering
-/

@[expose] public section

namespace Agafonov.Holzer

open Relation

noncomputable section

/-- The existing local routing encoding is a bijection of
configurations, not just an injection of finite control labels. -/
def headNumberEquiv (σ : Type) [Fintype σ] (k n : ℕ) :
    BpConfiguration σ k n ≃ HolzerConfig k (Fintype.card σ) n :=
  Equiv.ofBijective (bpConfig (σ := σ) (k := k) (n := n))
    ⟨bpConfig_injective,bpConfig_surjective⟩

theorem headNumber_path {σ : Type} [Fintype σ] {k : ℕ}
    (w : List Bool) (δ : BpTable σ k)
    (x y : BpConfiguration σ k w.length) :
    ReflTransGen (BpStep w δ) x y ↔
      ReflTransGen (HeadLocal (bpInstruction δ) w) (bpConfig x) (bpConfig y) := by
  let e := headNumberEquiv σ k w.length
  have hs (a b : BpConfiguration σ k w.length) :
      BpStep w δ a b ↔ HeadLocal (bpInstruction δ) w (e a) (e b) :=
    bpStep_instruction w δ a b
  exact headPath_equiv e hs x y

/-- Number the disjoint internal and return labels once, preserving
the existing motion and local observation table. -/
def headGraphNumber {k : ℕ} {ρ : Type} [Fintype ρ]
    (G : HeadGraph k ρ) : HeadCompiled k ρ where
  states := Fintype.card (G.Node ⊕ ρ)
  entry := bpCode (G.Node ⊕ ρ) (.inl G.entry)
  exit := {
    toFun := fun r => bpCode (G.Node ⊕ ρ) (.inr r)
    inj' := fun _ _ h => Sum.inr.inj ((bpCode (G.Node ⊕ ρ)).injective h) }
  instr := bpInstruction G.table

theorem headGraphNumber_distinct {k : ℕ} {ρ : Type} [Fintype ρ]
    (G : HeadGraph k ρ) (r : ρ) :
    (headGraphNumber G).entry ≠ (headGraphNumber G).exit r := by
  intro h
  change bpCode (G.Node ⊕ ρ) (.inl G.entry) =
    bpCode (G.Node ⊕ ρ) (.inr r) at h
  have he := (bpCode (G.Node ⊕ ρ)).injective h
  cases he

theorem headGraphNumber_exit {k : ℕ} {ρ : Type} [Fintype ρ]
    (G : HeadGraph k ρ) (r : ρ) (v : HolzerView Bool k) :
    (headGraphNumber G).instr ((headGraphNumber G).exit r) v = ∅ := by
  classical
  change bpInstruction G.table (bpCode (G.Node ⊕ ρ) (.inr r)) v = ∅
  simp [bpInstruction, HeadGraph.table]

theorem headGraphNumber_det {k : ℕ} {ρ : Type} [Fintype ρ]
    (G : HeadGraph k ρ) (h : BpFunctional G.table) :
    HolzerDeterministic (headGraphNumber G).instr :=
  bpInstruction_det G.table h

theorem headGraphNumber_eval {k : ℕ} {ρ : Type} [Fintype ρ]
    (G : HeadGraph k ρ) (w : List Bool)
    (u v : HeadPos k w.length) (r : ρ) :
    ReflTransGen (HeadLocal (headGraphNumber G).instr w)
      (⟨(headGraphNumber G).entry,u⟩ :
        HolzerConfig k (headGraphNumber G).states w.length)
      ⟨(headGraphNumber G).exit r,v⟩ ↔ G.Eval w u r v :=
  (headNumber_path w G.table (.inl G.entry,u) (.inr r,v)).symm

theorem headGraphNumber_correct {k : ℕ} {ρ : Type} [Fintype ρ]
    (p : HeadProg k ρ) :
    HeadCompiledCorrect p (headGraphNumber (headGraph p)) := by
  refine ⟨headGraphNumber_distinct _,headGraphNumber_exit _,?_,?_⟩
  · intro hd
    exact headGraphNumber_det _ (headGraph_functional hd)
  · intro w u v r
    exact (headGraphNumber_eval (headGraph p) w u v r).trans
      (headGraph_eval p w u v r)

/-- Holzer, Theorem 6 (Hartmanis): every finite-result structured
head program admits a uniform numbered instruction table with
distinct blocked exits, correct finite-path semantics, and the
required global determinism. -/
theorem headCompile_holds : HeadCompileStatement := by
  intro k ρ _ p
  exact ⟨headGraphNumber (headGraph p),headGraphNumber_correct p⟩


end

end Agafonov.Holzer
