/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Build.Modes
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Build.VerticalLimit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Sim
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Cross
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkCut
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Context for horizontal realization at the limit

* `Route`: vertical column limits and horizontal stage information.
* `Pair`: particular word and column link. Gives rise to local
  visibility at the limit. Given modes at limit, we have vertical EI
  data, correction, and horizontal stage data.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Build
open Sheet Diag Filter Topology

variable
  {W T D D' : Coh} [W.Here] [T.Here] [D.Here]
  [D.G.Linear KB] [D'.G.Linear KB] [D'.G.Linear ℂ]
  {ι : Type 1} {U : Ultrafilter ι} {u : Ultrafilter ℕ}

/-- Vertical column limit data at a filter: a net of planes converging to a limit plane, with
horizontal realizations and visibility for each stage. -/
structure Route [D'.Here] (β : Beta) (G : QGroup) (F : W.Strong T)
    (L : Joint U T D) (M : Joint u D D') where
  atTop : (u : Filter ℕ) ≤ Filter.atTop
  /-- The object of `D.G` at each stage. -/
  X : ℕ → D.G.Ob
  /-- The plane over each stage object. -/
  w : ∀ i, Plane β (X i)
  /-- The Euler datum at each stage. -/
  e : ℕ → β.Euler (Fin 2)
  /-- The limit Euler datum. -/
  E : β.Euler (Fin 2)
  net : Plane.Net u w e E
  /-- The uplink of `M` to the limit column. -/
  l : M.g.UPLink
  /-- The limit plane over the target of `l`. -/
  v : Plane β l.tgt
  ver : Plane.Vertical l w v
  /-- The horizontal realization at each stage. -/
  r : ℕ → Realize G F L PProbe
  /-- The visibility data at each stage. -/
  vis : ∀ i, Vis (X i)
  sim (i) : (r i).Sim (w i).words PProbe.translate β (e i).correction (vis i)

variable [D'.Here] {β : Beta} {G : QGroup} {F : W.Strong T}
  {L : Joint U T D} {M : Joint u D D'}
  (b : Route β G F L M)

/-- The Fubini product ultrafilter on pairs, taking `u` on the stage index and `U` on the inner
index. -/
abbrev jointU (u : Ultrafilter ℕ) (U : Ultrafilter ι) :=
  fubiniOn u (fun _ => U) Prod.mk

/-- The `i`-th row of a family of modes indexed by `ℕ × ι`, obtained by composing with `Prod.mk i`.
-/
def row {I P : Type} (m : I → WaveMode G (ℕ × ι) P) (i : ℕ) :
    I → WaveMode G ι P :=
  fun j => (m j).comp (Prod.mk i)

namespace Route

/-- A compatible choice of columns: one in each stage word and one in the limit word, linked through
an uplink `k` of `M`. -/
structure Pair (I : Type) [Fintype I] where
  /-- The column chosen in each stage word. -/
  a (i) : ((b.X i).word I).Col
  /-- The column chosen in the limit word. -/
  A : (b.l.tgt.word I).Col
  /-- The uplink of `M` linking the chosen columns. -/
  k : M.g.UPLink
  link : (b.l.word I).Col k a A

theorem exists_pair {I : Type} [Fintype I] (A : (b.l.tgt.word I).Col) :
    ∃ c : b.Pair I, c.A = A := by
  obtain ⟨k,a,h⟩ := b.ver.exists_col A
  exact ⟨⟨a,A,k,h⟩, rfl⟩

/-- The pair for the one-letter word indexed by `Unit`, using the single canonical column at every
stage and in the limit. -/
def unitPair : b.Pair Unit where
  a i := ((b.X i).word Unit).oneCol
  A := (b.l.tgt.word Unit).oneCol
  k := b.l.word Unit
  link := (b.ver.word_endpoints Unit).col_one

namespace Pair

variable {b} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (c : b.Pair I)

/-- A cut `y` is visible if it is linked by the pair to a family of cuts that eventually along `u`
satisfy the stage visibility predicate. -/
def visible (y : D'.G.Cut) : Prop :=
  ∃ x, c.k.Cut x y ∧ ∀ᶠ i in u, (b.vis i).mem (c.a i) (x i)

/-- The set of lattice elements of the limit column whose underlying cuts are visible. -/
def S : Set c.A.total.Lat := {y | c.visible y.val}

/-- The rank cone of the endpoints of the column link. -/
abbrev cone := c.link.ends.rankCone

variable (m : I → WaveMode G (ℕ × ι) PProbe)

/-- The degree of the stage-`i` effective phase on the column `a i`, valued in forms on `I × Fin 2`.
-/
abbrev matrix (i) : Deg (c.a i).total.Lat (β.Form (I × Fin 2)) :=
  ((b.w i).phase (WaveCfg.phase U (row m i))).lat (c.a i)

/-- The degree of the limit effective phase, taken along the joint ultrafilter, on the limit column
`A`. -/
abbrev mat : Deg c.A.total.Lat (β.Form (I × Fin 2)) :=
  (b.v.phase (WaveCfg.phase (jointU u U) m)).lat c.A

/-- The stage-`i` Euler datum amplified to the word `I` on the column `a i`. -/
abbrev eul (i) := (b.e i).amp I (c.a i)
/-- The limit Euler datum amplified to the word `I` on the column `A`. -/
abbrev ew := b.E.amp I c.A

/-- The real-valued degree of the stage-`i` word chart at the translation probes of row `i`, on the
column `a i`. -/
abbrev d (i) : Deg (c.a i).total.Lat ℝ :=
  ((b.w i).words.chart (WaveCfg.probes U PProbe.translate (row m i))).lat (c.a i)

/-- The real-valued degree of the limit word chart at the translation probes along the joint
ultrafilter, on the column `A`. -/
abbrev dlim : Deg c.A.total.Lat ℝ :=
  (b.v.words.chart (WaveCfg.probes (jointU u U) PProbe.translate m)).lat c.A

/-- The stage-`i` Euler correction evaluated at the probes of row `i` on the column `a i`. -/
abbrev corr (i) :=
  (b.e i).correction.on (WaveCfg.probes U PProbe.translate (row m i)) (c.a i)

/-- The limit Euler correction evaluated at the joint-ultrafilter probes on the column `A`. -/
abbrev corrLim :=
  b.E.correction.on (WaveCfg.probes (jointU u U) PProbe.translate m) c.A

/-- The amplified object of the stage-`i` horizontal realization on the column `a i` at row `i` of
the modes. -/
abbrev obj (i) := (b.r i).ampObj (c.a i) (row m i)
/-- The horizontal lattice data of the stage-`i` realization on the column `a i` at row `i` of the
modes. -/
abbrev hor (i) := (b.r i).horizontalLat (c.a i) (row m i)
/-- The stage-`i` visibility predicate, lifted to the lattice of the column `a i`. -/
abbrev vis (i) := (b.vis i).lat (c.a i)

/-- The effective positive semidefinite test of row `i` of the modes along `U`. -/
abbrev test (_c : b.Pair I) (m : I → WaveMode G (ℕ × ι) PProbe) (i) :=
  WaveCfg.test β U (row m i)
/-- The effective positive semidefinite test of the whole family of modes along the joint
ultrafilter. -/
abbrev testLim (_c : b.Pair I) (m : I → WaveMode G (ℕ × ι) PProbe) :=
  WaveCfg.test β (jointU u U) m

theorem matrix_test (i) : (c.matrix m i).test (c.test m i) = c.d m i :=
  Plane.test_mode ..

theorem mat_test : (c.mat m).test (c.testLim m) = c.dlim m :=
  Plane.test_mode ..

omit [Nonempty I] in
theorem tendsto_test : Tendsto (c.test m) u (𝓝 (c.testLim m)) :=
  WaveCfg.tendsto_test ..

omit [Nonempty I] in
theorem test_nonneg : ∀ᶠ i in u, 0 ≤ c.test m i :=
  .of_forall fun _ => WaveCfg.test_nonneg _ _ _

theorem limit : Deg.EILimit c.cone (c.matrix m) (c.mat m) c.eul c.ew :=
  b.ver.eiLimit b.net c.link (WaveCfg.tendsto_phase ..)

theorem tight : Deg.EITight u (c.matrix m) :=
  b.net.tight _ c.link.card

theorem tendsto_corr : Tendsto (c.corr m) u (𝓝 (c.corrLim m)) := by
  change Tendsto (fun i => c.eul i (c.test m i) (c.test m i)) u
    (𝓝 (c.ew (c.testLim m) (c.testLim m)))
  exact Energy.Euler.tendsto_apply (c.limit m).tendsto (c.tendsto_test m) (c.tendsto_test m)

theorem vis_stage (i) : IsSublattice (c.vis i) ∧ ⊥ ∈ c.vis i ∧ ⊤ ∈ c.vis i := by
  have hv := (b.sim i).vis
  have hl := (b.net.stage i).law.law (0 : I → PProbe)
  exact ⟨⟨fun _ h _ k => hv.sup h k, fun _ h _ k => hv.inf h k⟩,
    hv.reg ((hl.law (A := c.a i) trivial).bot),
    hv.reg (hl.full (A := c.a i) trivial)⟩

theorem vis_lift (y) (hy : y ∈ c.S) :
    ∃ x, c.cone.Rep x y ∧ ∀ᶠ i in u, x i ∈ c.vis i := by
  obtain ⟨_, cut, ev⟩ := hy
  obtain ⟨x, e, hx⟩ := c.link.ends.lift_rep cut
  exact ⟨x, hx, (e.and ev).mono fun i hi => show (b.vis i).mem _ (x i).val from hi.1 ▸ hi.2⟩

theorem vis_lat : IsSublattice c.S := by
  constructor
  · rintro x ⟨_, h, e⟩ y ⟨_, k, f⟩
    exact ⟨_, h.sup k, (e.and f).mono fun i hi => (b.sim i).vis.sup hi.1 hi.2⟩
  · rintro x ⟨_, h, e⟩ y ⟨_, k, f⟩
    exact ⟨_, h.inf k, (e.and f).mono fun i hi => (b.sim i).vis.inf hi.1 hi.2⟩

theorem vis_reg {y} (hy : (c.mat m).Reg y) : y ∈ c.S := by
  obtain ⟨x, hx⟩ := (c.limit m).relax.upper hy
  exact ⟨_, c.link.ends.rep_iff.mp hx.rep, hx.ev.mono fun i hi =>
    (b.sim i).vis.reg (p := 0) hi⟩

theorem cmp_stage (i) : (c.d m i).Compare (c.hor m i) (c.vis i) β (c.corr m i) :=
  (b.sim i).compared.cmp _ _

theorem agree_stage (i) {x} (hx : (c.d m i).Reg x) :
    (c.hor m i).Reg x ∧ (c.d m i).deg x = (c.hor m i).deg x :=
  ⟨(b.sim i).agrees.reg (c.a i) (row m i) hx, (b.sim i).agrees.eq _ _ hx⟩

end Pair
end Route
end OAI.NumberTheory.BSD.RADCOM.C11.Build
