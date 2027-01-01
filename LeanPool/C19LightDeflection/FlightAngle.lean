/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19LightDeflection.FlightBalance
public import LeanPool.C19LightDeflection.FlightCenter
public import LeanPool.C19LightDeflection.NativeFalloff

/-! # FlightAngle -/

@[expose] public section

/-! Two downstream planes. The measured angle is the secant through
the centers of transmitted work, with each plane normalized separately. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (r : Run) {u v b : ℤ}

/-- The coordinate distance between the two detector planes. -/
def separation (u v : ℤ) : ℝ := (v:ℝ) - u

/-- The arctangent of the secant through the two normalized detector centers. -/
def headingAt (b u v : ℤ) (s : ℝ) :=
  Real.arctan ((center r b v s - center r b u s) / separation u v)

/-- The finite-cutoff secant heading of the two detector scans. -/
def snapshot (b u v : ℤ) (s : ℝ) (N : ℕ) :=
  Real.arctan ((scan r v (offset b) s N / scan r v mass s N -
    scan r u (offset b) s N / scan r u mass s N) / separation u v)

theorem twoPlanes (sym : reflected b r.A = r.A) (hu : Passage r b u) (hv : Passage r b v) :
    (∀ᶠ s : ℝ in 𝓝 0, Tendsto (snapshot r b u v s) atTop (𝓝 (headingAt r b u v s))) ∧
    HasDerivAt (headingAt r b u v) ((shift r b v - shift r b u) / separation u v) 0 := by
  obtain ⟨fu,zu,du⟩ := wholePlane r sym hu
  obtain ⟨fv,zv,dv⟩ := wholePlane r sym hv
  constructor
  · filter_upwards [fu,fv] with s hs ht
    exact (Real.continuousAt_arctan.tendsto.comp ((ht.2.sub hs.2).div_const (separation u v)))
  · have d := (dv.sub du).div_const (separation u v)
    simpa [Function.comp_def,zv,zu,headingAt] using! (Real.hasDerivAt_arctan _).comp 0 d

theorem variationLimit {w : Bond} {t : ℤ} {B : ℕ → ℝ} (h : Tail (scan r t w) B) :
    Tendsto (fun N => deriv (fun s => scan r t w s N) 0) atTop
      (𝓝 (sensitivitySum (scan r t w))) := by
  have d := smoothScan r t w
  have sm := (collect h (scanStart r t w) d).2.2
  apply sm.hasSum.tendsto_sum_nat.congr'
  filter_upwards with N
  have eq (n : ℕ) : deriv (fun s => sample (scan r t w) s n) 0 =
      deriv (fun s => scan r t w s (n + 1)) 0 - deriv (fun s => scan r t w s n) 0 :=
    ((d (n + 1)).hasDerivAt.sub (d n).hasDerivAt).deriv
  change (∑ n ∈ Finset.range N, deriv (fun s => sample (scan r t w) s n) 0) = _
  simp_rw [eq]
  rw [Finset.sum_range_sub (fun n => deriv (fun s => scan r t w s n) 0)]
  simp [scanStart]

/-- The accumulated transverse work correction within the slab. -/
def betweenWork (b u v : ℤ) (N : ℕ) (s : ℝ) :=
  ∑ i ∈ strip (reach r.A (N + 1)) u v, (driftAcross r s N i - arm b i * retained r s N i)

/-- Reference retained work within the slab. -/
def normalizer (u v : ℤ) (N : ℕ) :=
  ∑ i ∈ strip (reach r.A (N + 1)) u v, retained r 0 N i

/-- Compute from the slab itself. The last term corrects for unequal
transmitted totals. Its shift factor uses only the upstream plane. -/
def slabRate (b u v : ℤ) (N : ℕ) :=
  deriv (betweenWork r b u v N) 0 + shift r b u * normalizer r u v N

/-- The collected reference transmission through a given plane. -/
def light (t : ℤ) := collected (scan r t mass) 0

theorem slabLimit (uv : u < v) (hu : Passage r b u) (hv : Passage r b v) :
    Tendsto (slabRate r b u v) atTop (𝓝 ((shift r b v - shift r b u)*light r v)) := by
  obtain ⟨U,hU⟩ := hu.first
  obtain ⟨V,hV⟩ := hv.first
  obtain ⟨A,hA⟩ := hu.energy
  obtain ⟨B,hB⟩ := hv.energy
  have x := (collect hA (scanStart r u mass) (smoothScan r u mass)).1.self_of_nhds
  have y := (collect hB (scanStart r v mass) (smoothScan r v mass)).1.self_of_nhds
  have g := ((variationLimit r hV).sub (variationLimit r hU)).add
    ((x.sub y).const_mul (shift r b u))
  have id : (shift r b v - shift r b u)*light r v =
      sensitivitySum (scan r v (offset b)) - sensitivitySum (scan r u (offset b)) +
      shift r b u * (collected (scan r u mass) 0 - collected (scan r v mass) 0) := by
    have a := hu.positive.ne'
    have c := hv.positive.ne'
    unfold shift light
    field_simp
    ring
  rw [id]
  apply g.congr'
  filter_upwards with N
  have eq : betweenWork r b u v N = fun s =>
      scan r v (offset b) s N - scan r u (offset b) s N :=
    funext fun s => (displacement r uv.le b s N).symm
  rw [slabRate,eq,← ((smoothScan r v (offset b) N).hasDerivAt.sub
    (smoothScan r u (offset b) N).hasDerivAt).deriv,normalizer,← transmission r uv.le]
  rfl

/-- The strength derivative of the two-plane heading in normalized impact units. -/
def coefficientAt (b u v : ℤ) (B : ℝ) :=
  B * deriv (headingAt r b u v) 0 / mu

/-- The finite-cutoff slab response with the same normalization. -/
def normalized (b u v : ℤ) (B : ℝ) (N : ℕ) :=
  B * slabRate r b u v N / (separation u v * light r v * mu)

/-- No prescription for the coefficient. The two-plane angular slope
is the limit of normalized quantities evaluated within the slab. -/
theorem normalizedLimit (uv : u < v) (sym : reflected b r.A = r.A)
    (hu : Passage r b u) (hv : Passage r b v) (B : ℝ) :
    Tendsto (normalized r b u v B) atTop (𝓝 (coefficientAt r b u v B)) := by
  have l := ((slabLimit r uv hu hv).const_mul B).div_const (separation u v * light r v * mu)
  have p : light r v ≠ 0 := hv.positive.ne'
  have d : 0 < separation u v := sub_pos.mpr (by exact_mod_cast uv)
  have m := mu_pos
  rw [coefficientAt,(twoPlanes r sym hu hv).2.deriv]
  convert l using 1 <;> try rfl
  field_simp

end LightDeflection.Dynamic.Flyby
