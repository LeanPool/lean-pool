/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Charge

/-! # Rain measures and methods over modes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

/-- The measure on clock vertices given by counting measure with density `F.K.wt`. -/
def rain (F : Frame) : FMeasure F.K.V :=
  (FMeasure.count Finset.univ).density F.K.wt (fun v _ => F.wt_nn v)

@[simp] theorem eval_rain (F : Frame) (f) :
    (rain F).eval f = ∑ v, F.K.wt v * f v := by simp [rain]

/-- Weighted measure on places. -/
@[internal] def cloud (z : Input) : HMeasure z.loc := ★[F := z.f](rain F)

variable {z : Input}

instance : z.G.ModMass (cloud z) := by
  have : 0 ≤ HMeasure.mass (cloud z) ∧ HMeasure.mass (cloud z) ≤ z.l := by
    fqstd; simp only [FMeasure.mass, eval_rain, mul_one];
        exact ⟨Finset.sum_nonneg (fun i _ => F.wt_nn i), F.wt_le⟩
  exact ⟨by trop⟩

instance : Testable (modes z) := by
  have : HFinite (modes z) := by standardize; infer_instance
  apply (testable_iff_card _).mpr
  rw [show (hcard (modes z) : ℝˢ) = (hcard z.loc : ℝˢ) + 1 from by standardize; simp]
  trop [testable_card z.loc]

/-- Single mode (cold or one hot), or integrated hot. -/
inductive Method (z : Input)
  | single (v : Mode z)
  | all

namespace Method

/-- Apply a method to `f`: evaluate at the single mode, or take the `reval` of `f` over the hot
modes. -/
def apply (τ : Method z) (f : Mode z → z.G.R) : z.G.R :=
  match τ with
  | .single v => f v
  | .all => reval (cloud z) fun i => f (hot z i)

variable (τ : Method z)
variable {f g : Mode z → z.G.R}

theorem zero : τ.apply (fun _ => 0) = 0 := by cases τ <;> simp [apply]

theorem mono (hf : Legal f) (hg : Legal g) (l : ∀ v, f v ≤ g v) :
    τ.apply f ≤ τ.apply g := by
  cases τ with
  | single _ => exact l _
  | all => unfold apply; exact reval_mono _ (by legal) (by legal) fun _ => l _

theorem add (hf : Legal f) (hg : Legal g) :
    τ.apply (fun v => f v + g v) = τ.apply f + τ.apply g := by
  cases τ
  · rfl
  · exact reval_add _ (by legal) (by legal)

theorem sub (hf : Legal f) (hg : Legal g) :
    τ.apply (fun v => f v - g v) = τ.apply f - τ.apply g := by
  cases τ
  · rfl
  · exact reval_sub _ (by legal) (by legal)

/-- The map on readers evaluating a reader family at the single mode, or blending it over all hot
modes. -/
def source : (modes z ⟶ᵢ Oracle.Read) ⟶ᵢ Oracle.Read :=
  match τ with
  | .single v => ★(fun r => r v)
  | .all => opack fun r => Oracle.blend (cloud z) (opack fun i => r (hot z i))

theorem reads {ω : Oracle.Eye} (r : modes z ⟶ᵢ Oracle.Read)
    (h : ∀ v, Reads z ω (r v) (f v)) :
    Reads z ω (τ.source r) (τ.apply f) := by
  cases τ with
  | single v =>
    rw [show (single v).source r = r v from by unfold source; standardize; rfl]
    exact h v
  | all =>
    let t := opack fun i => r (hot z i)
    rw [show all.source r = Oracle.blend (cloud z) t from by unfold source; standardize; rfl]
    refine reads_blend _ _ (f := fun i => f (hot z i)) (fun i => ?_)
    rw [show t i = r (hot z i) from by standardize; rfl]
    exact h _

end Method

/-- Oracle and aggregation method. -/
structure Lab (z : Input) where
  /-- The oracle eye of the lab. -/
  ω : Oracle.Eye
  /-- The aggregation method over the input `z`. -/
  τ : Method z

open Firing

namespace Lab

/-- The lab with eye `ω` and the single mode `v`. -/
abbrev single (ω : Oracle.Eye) (v : Mode z) : Lab z := ⟨ω,.single v⟩
/-- The lab with the master eye and the cold press mode. -/
abbrev cold (z : Input) := single Oracle.master (Press.cold z)
/-- The lab with the master eye and the method over all modes. -/
abbrev hot (z : Input) : Lab z := ⟨Oracle.master,.all⟩

variable (L : Lab z)

/-- The cost of the guard `g` in the lab `L`: its method applied to the charges at each mode. -/
def cost (g : Guard (abc z)) := L.τ.apply fun v => charge L.ω v g

end Lab

/-- Guard cost reader (blend for integrated hot). -/
@[internal] def Method.bill (τ : Method z) (g : Guard (abc z)) :=
  τ.source (opack fun v => invoice v g)

namespace Lab

variable (L : Lab z) {g h : Guard (abc z)}

theorem reads (hg : (stock z).Ok g) :
    Reads z L.ω (L.τ.bill g) (L.cost g) := by
  refine L.τ.reads _ (f := fun v => charge L.ω v g) (fun v => ?_)
  rw [show (opack fun v => invoice v g) v = invoice v g from by standardize; rfl]
  exact Firing.reads _ _ hg

theorem legal_cost : Legal (fun g (_ : (stock z).Ok g) => L.cost g) := by
  legal_intro P g hg h hh
  exact plot_reads (r := fun i => L.τ.bill (g i)) (by legal) (fun i => L.reads (h i))

end Lab

theorem legal_charge (ω : Oracle.Eye) {g} (hg : (stock z).Ok g) :
    Legal fun v => charge ω v g := by
  legal_intro P v hv
  exact plot_reads (r := fun i => invoice (v i) g) (by legal) (fun i => Firing.reads ω _ hg)

namespace Lab

variable (L : Lab z) {g h : Guard (abc z)}

theorem mono (hg : (stock z).Ok g) (hh : (stock z).Ok h)
    (l : ∀ v, charge L.ω v g ≤ charge L.ω v h) :
    L.cost g ≤ L.cost h :=
  L.τ.mono (legal_charge _ hg) (legal_charge _ hh) l

theorem compare (hg : (stock z).Ok g) (hh : (stock z).Ok h)
    (e : ∀ v (x : Bed z) (p : Firing x), p.panel v g ≤ p.panel v h) :
    L.cost g ≤ L.cost h :=
  L.mono hg hh fun v => Firing.compare _ _ hg hh (e v)

theorem cost_add (hg : (stock z).Ok g) (hh : (stock z).Ok h) :
    L.cost g + L.cost h = L.τ.apply fun v => charge L.ω v g + charge L.ω v h :=
  (L.τ.add (legal_charge _ hg) (legal_charge _ hh)).symm

end Lab
end OAI.NumberTheory.EllipticRank.Forge
