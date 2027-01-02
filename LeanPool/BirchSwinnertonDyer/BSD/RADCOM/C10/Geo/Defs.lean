/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Pins
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Color
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Geometries, sample powers and their extensions -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open MeasureTheory

/-- Compact metric probability for noise quadratures. -/
structure Samples where
  /-- The underlying type of the sample space. -/
  carrier : Type
  [metric : MetricSpace carrier]
  [compact : CompactSpace carrier]
  [measurable : MeasurableSpace carrier]
  [borel : BorelSpace carrier]
  /-- The probability measure on the samples. -/
  μ : Measure carrier
  [prob : IsProbabilityMeasure μ]

attribute [instance] Samples.metric Samples.compact Samples.measurable Samples.borel Samples.prob

instance : CoeSort Samples Type := ⟨Samples.carrier⟩

namespace Samples

/-- A single sample. -/
abbrev point : Samples where
  carrier := Unit
  μ := Measure.dirac ()

/-- Independent samples. -/
abbrev power (Ω : Samples) (C : Type) [Fintype C] : Samples where
  carrier := C → Ω
  μ := Measure.pi (fun _ => Ω.μ)

theorem power_μ (Ω : Samples) (C : Type) [Fintype C] :
    (Ω.power C).μ = Measure.pi (fun _ : C => Ω.μ) := rfl

end Samples

variable {Ω : Samples} {D C : Type} {a : D → C}

/-- Geometry on finitely many anchors, split by color at center.
Use a single color for unsplit arguments.
`D` = probe axes; we only *use* finite probe sets. -/
structure Geo (Ω : Samples) {D C : Type} (a : D → C) where
  /-- The finite index type of the anchors. -/
  I : Type
  [fin : Fintype I]
  /-- The pin system on the anchors. -/
  P : Pins I
  /-- The positions of the pins among the anchors. -/
  pos : P.J ↪ I
  /-- The color of each anchor. -/
  c : I → C
  /-- The matrix `X` of the geometry on the anchors. -/
  X : HMat I
  /-- The noise matrix as a function of the sample. -/
  noise : Ω → HMat I
  /-- The probe matrix from anchors to probe axes. -/
  B : QMat I D
  pins : P.mat = (1/2 : ℝ) • (QMat.select pos).adj
  X_color : X.mat.Colored c c
  B_color : B.Colored c a
  noise_nonneg : ∀ ω, 0 ≤ noise ω
  noise_cont : ∀ i j, Continuous (fun ω => noise ω i j)
  legal : P.Legal X

attribute [instance] Geo.fin

namespace Geo

variable (G : Geo Ω a)

/-- The varied center covariance. -/
def base (Z : HMat D) : HMat G.I := G.X + Z.push G.B

/-- The covariance for a particular sample. -/
def cov (Z : HMat D) (ω : Ω) : HMat G.I := G.base Z + G.noise ω

/-- Domain of the rank function. -/
def dom : Set (HMat D) := {Z | G.P.Legal (G.base Z)}

/-- Explicit covariance floor: 4/3 on pinned axes, 1 on the rest. -/
def floor : HMat G.I := 1 + (1/3 : ℝ) • (QMat.select G.pos).sq

/-- Center margin (positive definite). -/
def margin : HMat G.I := G.X - G.floor

/-- Free extension compatibility, including absence of any extra noise. -/
@[ext] structure Ext (G H : Geo Ω a) where
  /-- The embedding of the pins of `G` into those of `H`. -/
  pe : PinEmb G.P H.P
  free : pe.Free
  color : H.c ∘ pe.anc = G.c
  X_eq : H.X.select pe.anc = G.X
  B_eq : QMat.select pe.anc * H.B = G.B
  noise_eq : ∀ ω, H.noise ω = (G.noise ω).pull (QMat.select pe.anc)

namespace Ext

/-- Identity extension. -/
def refl : Ext G G where
  pe := .refl _
  free := PinEmb.free_refl _
  color := rfl
  X_eq := by
    rw [PinEmb.refl_anc]
    apply HMat.ext
    simp [select_emb_refl]
  B_eq := by rw [PinEmb.refl_anc, select_emb_refl, QMat.one_mul]
  noise_eq ω := by
    rw [PinEmb.refl_anc]
    apply HMat.ext
    simp [select_emb_refl]

@[simp] theorem refl_pe : (refl G).pe = .refl _ := rfl

variable {G} {H I J : Geo Ω a}

/-- Composite extension. -/
def trans (e : Ext G H) (f : Ext H I) : Ext G I where
  pe := e.pe.trans f.pe
  free := e.free.trans f.free
  color := show (I.c ∘ f.pe.anc) ∘ e.pe.anc = _ by rw [f.color, e.color]
  X_eq := by
    rw [← e.X_eq, ← f.X_eq, PinEmb.trans_anc]
    apply HMat.ext
    simp only [HMat.mat_select]
    have hv : QMat.select (e.pe.anc.trans f.pe.anc) =
        QMat.select e.pe.anc * QMat.select f.pe.anc :=
      (QMat.select_mul e.pe.anc f.pe.anc).symm
    rw [hv, QMat.adj_mul]; simp only [QMat.mul_assoc]
  B_eq := by
    change QMat.select (f.pe.anc ∘ e.pe.anc) * I.B = _
    rw [← QMat.select_mul, QMat.mul_assoc, f.B_eq, e.B_eq]
  noise_eq ω := by
    change _ = (G.noise ω).pull (QMat.select (f.pe.anc ∘ e.pe.anc))
    rw [f.noise_eq, e.noise_eq, ← QMat.select_mul]
    apply HMat.ext
    simp only [HMat.mat_pull, QMat.adj_mul, QMat.mul_assoc]

@[simp] theorem trans_pe (e : Ext G H) (f : Ext H I) :
    (e.trans f).pe = e.pe.trans f.pe := rfl
@[simp] theorem trans_refl (e : Ext G H) : e.trans (.refl H) = e := rfl
@[simp] theorem refl_trans (e : Ext G H) : (refl G).trans e = e := rfl
theorem trans_assoc (e : Ext G H) (f : Ext H I) (g : Ext I J) :
    (e.trans f).trans g = e.trans (f.trans g) := rfl

end Ext

end Geo
end OAI.NumberTheory.BSD.RADCOM.C10
