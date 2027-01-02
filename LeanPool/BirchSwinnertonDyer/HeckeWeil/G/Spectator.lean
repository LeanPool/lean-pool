/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.FactorDef
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Embed
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Setup

/-! # Factorization from height data -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

variable {P : Type} {ν : P → ℝ}

/-- Amplification and its properties independent of stages. -/
class Amplifier where
  /-- The amplified web obtained from a web. -/
  amp : ∀ {F : Frame}, Web F → Web F
  /-- The embedding of a web into its amplification. -/
  inc {F} (W : Web F) : Emb W (amp W)
  curved {F} (W : Web F) [Curved W] : Curved (amp W)
  cat {F} (W : Web F) [CompleteCat W] : CompleteCat (amp W)
  factor {F} (W : Web F) [CompleteCat W] : Factor (amp W)
  extend {F G} {W : Web F} {V : Web G} {r : Recode F G} (j : Emb W (V.pull r)) :
    ∃ k : Emb (amp W) ((amp V).pull r),
      ∀ {A} (x : W A), k.run (inc W x) = inc V (j.run x)
  [lat {F} (W : Web F) [Lat W] : Lat (amp W)]
  law {F} (W : Web F) [Lat W] : (inc W).Law
  blocks {F} [Copies F] (W : Web F) [Lat W] [Blocks W] : Blocks (amp W)

attribute [implicit_reducible] Amplifier.lat Amplifier.blocks
attribute [instance] Amplifier.curved Amplifier.cat Amplifier.lat Amplifier.blocks

namespace Web
export Amplifier (amp inc)
end Web

/-- Quantitative splitting with individual height bounds. -/
def HeightFactor (S : Stage ν) : Prop :=
  ∀ {A B : S.F} (x : S.X (A ▣ B)), Center x →
    ∃ a : S.X A, ∃ b : S.X B, Center a ∧ Center b ∧ dist x (a ⊗ᵍ b) ≤ swapDefect x ∧
      S.h a ≤ S.h x ∧ S.h b ≤ S.h x

lemma HeightFactor.factor {S : Stage ν} (h : HeightFactor S) : Factor S.X := by
  intro A B x hx
  obtain ⟨a, b, ha, hb, e, -⟩ := h x hx
  exact ⟨a, b, ha, hb, e⟩

/-- Amplified stage over S. -/
structure Exhibit [Amplifier] (S : Stage ν) where
  /-- The web of the amplified stage over `S`. -/
  X : Web S.F
  [lat : Lat X]
  [blocks : Blocks X]
  [cone : Conic X]
  [tight : AllTight X]
  [trivialCenter : TrivialCenter X]
  /-- The data completing the web `X` and amplified local webs to a stage. -/
  setup : Setup X (fun v => (S.Y v).amp) ν
  /-- The embedding of the generic web of `S` into `X`. -/
  gen : Emb S.X X
  gen_law : gen.Law
  /-- The embedding of `X` into the amplification of the generic web of `S`. -/
  out : Emb X S.X.amp
  out_law : out.Law
  triangle {A} (x : S.X A) : out (gen x) = S.X.inc x

  R_gen {A} (v : P) (x : S.X A) :
    setup.stage.R v (gen x) = (S.Y v).inc (S.R v x)
  height {A} (x : S.X A) : setup.stage.h (gen x) ≤ S.h x
  factor : HeightFactor setup.stage

attribute [instance] Exhibit.lat Exhibit.blocks Exhibit.cone Exhibit.tight Exhibit.trivialCenter

namespace Exhibit

variable {U : Amplifier} {S : Stage ν} (d : Exhibit S)

/-- The stage given by the setup of the exhibit `d`. -/
abbrev stage : Stage ν := d.setup.stage

lemma solar {A} (v : P) (x : S.X A) :
    d.stage.R v (d.gen x) = (S.Y v).inc (S.R v x) :=
  d.R_gen ..

end Exhibit

/-- Spectator interface. -/
class SpectatorAPI extends Amplifier where
  /-- The exhibit of an amplified stage over any given stage. -/
  exhibit {P : Type} {ν : P → ℝ} (S : Stage ν) : Exhibit S

end OAI.NumberTheory.HeckeWeil.G
