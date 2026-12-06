/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Coordinates

/-!
# Sampling in complete
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Mix C185Grade C185Square C185Multi C185Fine C185Collar
namespace C185Complete

/-- Number of regular antidiagonal blocks in the square at period `q`. -/
def copies (N q : ℕ) := (R N q-1)*(N-q)

/-- Convert a serial regular-block index to its pair of chart coordinates. -/
def serial (N q : ℕ) : Fin (copies N q) ≃ Chart N q := finProdFinEquiv.symm
variable {N q : ℕ}

/-- Physical site indexed by a serial regular block and a within-block offset. -/
def sites (hq : 21 ≤ q) (z : Fin (copies N q) × Fin (q - 1 + 1)) := point hq (serial N q z.1) z.2
theorem disjoint_sites (hq : 21 ≤ q) : Function.Injective (@sites N q hq) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have ids := congrArg (blockID (Cuts N q hq)) eq
  change blockID _ (point _ _ _)=blockID _ (point _ _ _) at ids
  rw [point_id,point_id] at ids
  obtain rfl : a=b := (serial N q).injective (chart_injective hq ids)
  have key := congrArg (fun v : Site N => v.1.val) eq
  have ij : i=j := Fin.ext (Nat.add_left_cancel (by exact key : base (serial N q a)+i.val=_+j.val))
  subst j; rfl

/-- Extract the raw site heights along each regular block. -/
def heights (hq : 21 ≤ q) (x : Site N → ℝ) (b : Fin (copies N q)) (k : Fin (q - 1 + 1)) :=
  x (sites hq (b,k))
theorem iid_heights (hq : 21 ≤ q) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (@heights N q hq) (grid N μ) (Measure.pi fun _ => oneBlock (q-1) μ) := by
  let E := MeasurableEquiv.curry (Fin (copies N q)) (Fin (q-1+1)) ℝ
  have P : MeasurePreserving E (Measure.pi fun _ => μ) (Measure.pi fun _ => oneBlock (q-1) μ) := by
    refine ⟨E.measurable,?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun (_ : Fin (copies N q)) (_ : Fin (q-1+1)) => μ)
  exact P.comp (sampled_pi μ _ (disjoint_sites hq))

/-- Ordered ternary words on the regular blocks, each with `q - 1` letters. -/
abbrev Data (N q : ℕ) := Fin (copies N q) → C185Fine.Cell (q-1)

/-- Extract the ordered regular-block words from the observed ternary field. -/
def read (hq : 21 ≤ q) (w : Field N) : Data N q :=
  fun b k => w (sampleEdge hq (serial N q b) k)
theorem measured_read (hq : 21 ≤ q) (x : Site N → ℝ) (s : ℝ) :
    read hq (squareField N s x) = fun b => cell (q-1) s (heights hq x b) := by
  funext b k
  change C185Square.code s (x (vLeft _)) (x (vRight _)) = C185Square.code s (x (point _ _ _))
    (x (point _ _ _))
  rw [(edge_ends ..).1,(edge_ends ..).2]

/-- Atom masses of the regular-block readout induced by the square field. -/
def readMass (hq : 21 ≤ q) (μ : Measure ℝ) (s : ℝ) :=
  law (grid N μ) ((@read N q hq) ∘ squareField N s)
theorem iid_words (hq : 21 ≤ q) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    @readMass N q hq μ s = word (copies N q) (cellMass (q-1) μ s) := by
  funext w
  let S := univ.pi fun b => (cell (q-1) s) ⁻¹' {w b}
  have hm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurable_cell _ _
    (measurableSet_singleton _)
  have eq : ((@read N q hq) ∘ squareField N s) ⁻¹' {w} = heights hq ⁻¹' S := by
    ext x; change (read hq (squareField N s x) = w) ↔ _;simp [measured_read,S,funext_iff]
  unfold readMass law
  rw [eq,(iid_heights hq μ).measureReal_preimage hm.nullMeasurableSet]
  simp [S,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,word,cellMass]
theorem observed_product (hq : 21 ≤ q) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    push (@read N q hq) (fullMass N μ s) = word (copies N q) (cellMass (q-1) μ s) := by
  rw [←iid_words hq μ s]; apply push_observe
  exact fun _ => field_measurable N s (measurableSet_singleton _)
end C185Complete
