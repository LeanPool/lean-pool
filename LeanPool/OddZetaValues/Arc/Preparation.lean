/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Arc.Defs
public import LeanPool.OddZetaValues.Curves.Continuation.Display
public import LeanPool.OddZetaValues.Curves.Continuation.Tracing
public import LeanPool.OddZetaValues.MatrixApprox.Height

/-!
# Preparing an arc

Intermediate packet. Before invoking the analytic continuation theorem,
we do geometry and arithmetic once for each number of sheets. We prepare
this much data:

* slot alphabet and endpoint gauges (power series), over qbar;
* over ℂ, for the embeddings of interest, a terrain: a finite cover of the
  punctured plane at the level of path actions, with local system, and
  displaying charts in slot coordinates; tags across a fiber on each end;
* match gauges with chart Taylor series and (tag-to-tag) transports with
  simultaneous updates.

Everything is subject to bounds, but the gears of approximation (jet
lengths, localization parameters, tests by possibly large-degree representations)
can wait until **after** this step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (log exp)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ}

/-- A path local system in a wreath product, given with gauges, and
moderate growth. `C` a constant, `H` an intercept for the gauges only. -/
structure Terrain (ι : Type) [DecidableEq ι] [Fintype ι]
    (S : Type) [Fintype S] (A : Finset ℂ) where
  /-- The discrete sheet fiber at each point of the punctured line. -/
  F : U A → Type
  [fin : ∀ x, Fintype (F x)]
  /-- The local analytic data, with one chart for each point and sheet. -/
  chart (x) : Coord S (F x) ℂ
  /-- Transport between the discrete sheet fibers along a path. -/
  act {x y : U A} : πpath x y → F x ≃ F y
  /-- The matrix associated with transport from a specified sheet. -/
  tr {x y : U A} : πpath x y → F x → GL ι ℂ

attribute [instance] Terrain.fin

namespace Terrain

variable {S : Type} [Fintype S] {A : Finset ℂ} (T : Terrain ι S A)

/-- The `Terrain` value assembled from `T.tr (direct x (toU _ z)) u`. -/
def localMat (x) (u : T.F x) (z : ℂ) : GL ι ℂ :=
  T.tr (direct x (toU _ z)) u

/--
The `Terrain` value assembled from `(T.chart (toU _ z)).mat s (T.act (direct x (toU _ z)) u)`.
-/
def localWrite (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).mat s (T.act (direct x (toU _ z)) u)

/--
The `Terrain` value assembled from `(T.chart (toU _ z)).inv (T.act (direct x (toU _ z)) u) s`.
-/
def localRead (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).inv (T.act (direct x (toU _ z)) u) s

/--
The compatibility conditions on the `Terrain` data given by `refl`, `trans`, `refl_tr`, `trans_tr`,
`upper`.
-/
structure Moderate (grade : ι → ℕ) (C H : ℝ) : Prop where
  refl (x) : T.act (.refl x) = .refl _
  trans {x y z} (p : πpath x y) (q : πpath y z) :
    T.act (p.trans q) = (T.act p).trans (T.act q)
  refl_tr (x) (u) : T.tr (.refl x) u = 1
  trans_tr {x y z} (p : πpath x y) (q : πpath y z) (u) :
    T.tr (p.trans q) u = T.tr q (T.act p u) * T.tr p u
  upper {x y} (p : πpath x y) (u) : (T.tr p u).val.BlockUnitriangular grade
  analytic_write (x u s) : AnalyticAt ℂ (T.localWrite x u s) x
  analytic_read (x u s) : AnalyticAt ℂ (T.localRead x u s) x
  analytic (x u i j) : AnalyticAt ℂ (fun z => (T.localMat x u z).val i j) (x : ℂ)
  chart_small {x r} : 1 ≤ r → InCore (exp r) x → (T.chart x).Small (H + C * r)
  tr_small {x y r} (u) : 1 ≤ r → Edge (exp r) x y →
    MatSmall (C * r) (T.tr (direct x y) u).val

variable [NeZero n] {x y : U A}

/-- Tag-to-tag transport. -/
structure Match (a : Sheet ι n → T.F x) (b : Sheet ι n → T.F y)
    (t : Transition ι) (σ : GQ) (p : πpath x y) (g : GL ι ℤ) : Prop where
  matrix (u) : T.tr p (a u) = t.dR σ g
  update (u' u) : b u' = T.act p (a u) ↔ u' = t.step σ n g * u

end Terrain

/-- Arithmetic slot data. -/
structure Slot (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  /-- The common index type for the slot transfer matrix. -/
  S : Type
  [fin : Fintype S]
  /-- The series writing source sheet data into the transfer slot. -/
  write : Matrix S (Sheet ι n) (PowerSeries qbar)
  /-- The series reading destination sheet data out of the transfer slot. -/
  read : Matrix (Sheet ι n) S (PowerSeries qbar)

attribute [instance] Slot.fin

namespace Slot
variable [NeZero n]

/--
The compatibility conditions on the `Slot` data given by `card`, `height_write`, `height_read`,
`invariant`.
-/
structure Controlled (s : Slot ι n) (t : Transition ι) (C H : ℝ) : Prop where
  card : (Fintype.card s.S : ℝ) ≤ C * Fintype.card (Sheet ι n)
  height_write (m : ℕ) : SmallHeight (H + C * m * log n) (jetMat m s.write)
  height_read (m : ℕ) : SmallHeight (H + C * m * log n) (jetMat m s.read)
  invariant (σ : GK t.K) : ∃ e : Equiv.Perm s.S,
    (∀ i u, PowerSeries.map (σ : GQ).toAlgHom.toRingHom (s.write i u) =
      s.write (e i) (t.src.orient σ n * u)) ∧
    (∀ u i, PowerSeries.map (σ : GQ).toAlgHom.toRingHom (s.read u i) =
      s.read (t.dst.orient σ n * u) (e i))

/-- Geometric provenance at a given embedding. -/
structure Scene (s : Slot ι n) (t : Transition ι) (h h' : Hol ι) (σ : GQ)
    (R δ : ℝ) (l : ℕ) (w : ℕ → qbar) (C H : ℝ) where
  /-- The excluded points of the base over which the scene is defined. -/
  A : Finset ℂ
  geom : Geometry A R
  /-- The sheet fibers, local charts and transports used by the scene. -/
  T : Terrain ι s.S A
  moderate : T.Moderate t.grade C H
  /-- The source point of the scene on the punctured line. -/
  x : U A
  /-- The destination point of the scene on the punctured line. -/
  y : U A
  /-- The map sending a source sheet label to its position in the scene fiber. -/
  a : Sheet ι n → T.F x
  /-- The map sending a destination sheet label to its position in the scene fiber. -/
  b : Sheet ι n → T.F y
  /-- The points of the chain approximating the chosen path. -/
  z : ℕ → U A
  chain : Chain R δ l z
  base (i) : emb σ (w i) = z i
  /-- The chosen path from source to destination. -/
  path : πpath x y
  traces : Traces path l z
  target : σ = 1 → T.Match a b t σ path t.target
  moves (p : πpath x y) :
    (∀ u' u, b u' ≠ T.act p (a u)) ∨
      (∃ g ∈ t.moves σ, T.Match a b t σ p g)
  write (i u) :
    taylorSeries x (T.localWrite x (a u) i) =
      PowerSeries.map (emb σ) (s.write i u)
  read (u i) :
    taylorSeries y (T.localRead y (b u) i) =
      PowerSeries.map (emb σ) (s.read u i)
  hol (u v) :
    taylorSeries x (fun z => glEntries (T.localMat x (a u) z) v) =
      PowerSeries.map (emb σ) (glEntries h v)
  hol' (u v) :
    taylorSeries y (fun z => glEntries (T.localMat y (b u) z)⁻¹ v) =
      PowerSeries.map (emb σ) (glEntries h' v)

end Slot

/--
The condition `{g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite ∧ ∃ R : ℝ,
100 ≤ R ∧ ∀ δ : ℝ, 0 …` in the `Arc` construction.
-/
def Prepared (t : Transition ι) (Q : Prop) : Prop :=
  {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite ∧
  ∃ R : ℝ, 100 ≤ R ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (l : ℕ) (w : ℕ → qbar) (C : ℕ) (h h' : Hol ι),
      (∀ i, (w i : ℂ) ∈ t.K) ∧ t.delta = w 0 - w l ∧
      1 ≤ C ∧ Light t C h ∧ Light t C h' ∧
      ∀ n : ℕ, [NeZero n] → 2 ≤ n →
        ∃ (s : Slot ι n) (H : ℝ), 1 ≤ H ∧ (Q → H ≤ (n : ℝ)^C) ∧
          s.Controlled t C H ∧
          ∀ σ, t.valid σ → Nonempty (s.Scene t h h' σ R δ l w C H)

end OAI.NumberTheory.Transcendence.Arc
