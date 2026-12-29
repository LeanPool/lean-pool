/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Patch.Exhibit
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Loom
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Woven

/-!
Points of an abstract product of local deformation spaces. Marked chambers.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {a : Anchor p} {S : Finset Primes}

/-- Locals together with arbitrary extra values, lifting the
residual traces, indexed here by the whole group for convenience.
Only a subset of extra indices of uniformly bounded size will be used. -/
structure Site (a : Anchor p) (S : Finset Primes) where
  /-- The local lifting at each prime of `S`. -/
  here (q : S) : Lifting (a.bar.here q.val)
  /-- The extra global function on `GQ`, a trace-like value for each element. -/
  extra : GQ → QL p
  red (g) : Reduces (extra g) (a.bar.tr g)

namespace Site

/-- A site whose local liftings are solid and whose extra values are `p`-adic integers. -/
structure Solid (y : Site a S) : Prop where
  here (q) : (y.here q).Solid
  extra (g) : IsInk (y.extra g)

/-- The site built from a family of local liftings, with extra coordinate the lifted residual trace.
-/
def localize (z : ∀ q : S, Lifting (a.bar.here q.val)) : Site a S where
  here := z
  extra g := ink p (resTr a g)
  red _ := ink_reduces_iff.mpr (resTr_val _ _)

theorem localize_solid {z : ∀ q : S, Lifting (a.bar.here q.val)}
    (h : ∀ q, (z q).Solid) : (localize z).Solid :=
  ⟨h, fun _ => isInk_ink _⟩
end Site

/-- The site of a packet, given by its restrictions at `S` and its trace function. -/
def actual (S : Finset Primes) (Z : Packet a) : Site a S where
  here q := Z.here q.val
  extra := Z.tr
  red := Z.reduces_tr

theorem actual_solid {Z : Packet a} (h : Z.Solid) : (actual S Z).Solid :=
  ⟨fun q => h.here q.val, h.tr⟩

/-- A choice of gauge for the local residual representation at each prime of `S`. -/
abbrev Gauges (a : Anchor p) (S : Finset Primes) := ∀ q : S, Gauge (a.bar.here q.val)
variable {b : Gauges a S}

/-- A chamber with a marker. -/
structure Cot {q : Primes} {r : LRes p q} (gauge : Gauge r) where
  /-- The set of liftings on which the chart is defined. -/
  chamber : Set (Lifting r)
  chartable : Nonempty (Chart gauge chamber)
  /-- The `QL p`-valued marking function on liftings. -/
  mark : Lifting r → QL p
  gen : gauge.Generates mark

/-- A choice of chart datum `Cot` for the gauge at each prime of `S`. -/
abbrev Bed (b : Gauges a S) := ∀ q, Cot (b q)

variable {ι : Type} (s : Finset (Packet a))

theorem pages_packets : EntriesIn (Pages s) (fun Z => Z.val.toLifting) :=
  Loom.trace_gen _ ((Pages_le s).mp le_rfl)

theorem pages_here (q : Primes) :
    EntriesIn (Pages s) (fun Z => Z.val.here q) :=
  fun g => pages_packets s (loc q g)

theorem pages_slice (b : Gauges a S) (q : S) :
    EntriesIn (Pages s) (fun Z => (b q).slice (Z.val.here q.val)) :=
  (b q).entries_slice (pages_here s _)

namespace Bed
variable (d : Bed b)

/-- Each local lifting of the site lies in the corresponding chamber. -/
def Fits (y : Site a S) : Prop := ∀ q, y.here q ∈ (d q).chamber

/-- The product over `q` of the local marks of the site. -/
def mark (y : Site a S) : QL p := ∏ q, (d q).mark (y.here q)

/-- The mark of the site attached to the packet `Z`. -/
def marker (Z : Packet a) : QL p := mark d (actual S Z)

theorem mark_ne {y : Site a S} :
    mark d y ≠ 0 ↔ ∀ q, (d q).mark (y.here q) ≠ 0 := by
  simp [mark, Finset.prod_ne_zero_iff]

theorem ink {y : Site a S} (h : y.Solid) : IsInk (d.mark y) :=
  (⊥ : Subalgebra ℤ_[p] (QL p)).prod_mem (fun q _ => (d q).gen.ink (h.here q))

theorem gen [Finite ι] {D : Subalgebra ℤ_[p] (ι → QL p)} {z : ι → Site a S}
    (h : ∀ q, EntriesIn D (fun i => (b q).slice ((z i).here q))) :
    d.mark ∘ z ∈ D := by
  have hm := D.prod_mem (t := Finset.univ) (fun q _ => (d q).gen (h q))
  convert hm using 1
  funext i
  rw [Finset.prod_apply]; rfl

/-- Interpolation on any finite packet sample. -/
theorem script :
    ∃ f, ∀ Z ∈ s, page Z f = d.marker Z := by
  obtain ⟨f, hf⟩ := d.gen (z := fun Z : s => actual S Z.val) (pages_slice s b)
  exact ⟨f, fun Z hZ => congrFun hf ⟨Z, hZ⟩⟩

end Bed
end
end OAI.NumberTheory.RankCircuits.XL.Patch
