/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum

/-!
# The selected block walks of Section 9 and their nominal clock

Source: Part V, Section 9.1 (the primary crossings), Part V, Section 9.3 (the alternative path),
Part V, Section 9.4 (the selected path
`π_m`), Part V, Section 9.5 (the nominal parameter of the concatenation).

`Core/Block.lean` defines the PRICES of the selected paths. This file defines the WALKS: lattice
walks
`AnyWalk = Σ a b, grid.Walk a b` (a walk with its two endpoints), the segment of a parametrized walk
between two integer
occurrence indices, the (first, in a fixed order) minimizing crossing of a link, the walk of one
primary column, the
concatenation over `[t_m, t_{m+1})`, the walk of the alternative path, the selected block walk
`blockWalk` (the primary chain
if `∑ Z_i ≤ U`, the alternative otherwise: "taking the primary at a tie", Part V, Section 9.4), and
the nominal clock of the paper
(`t + (u' - t - s)(m_*(v) - m_*(0))/(m_*(1) - m_*(0)) + s v`, Part V, Section 9.5).

Null conventions. Every walk is an `Option`: `none` if a canonical node is missing (null event,
`primaryNode_spec`), if two
occurrence indices are out of order (the paper shows the order by the nominal gaps, Part V, Sections
9.1 and 9.3), if there is no minimizing
crossing (null by `crossingMinimizer_spec`), or if two pieces do not match (never, by the types of
the pieces, but the
concatenation of dependently typed walks is only defined when the endpoints agree). There is no junk
walk. The only real-valued
convention is that division by `0` in `walkClock` is `0`; it is used only for walks with positive
net advance (Part V, Section 9.5) and is
excluded by the hypotheses of `walkClock_tracking`.

`longShift` (defined in `Block.lean`): the index offset of `G` between a completion and the primary
one near the
nominal level `e`; it rebases the primary occurrences `c_t`, `c_{u'}` on the walk of `G` in the
alternative completion.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Lattice walks with their endpoints, segments of parametrized walks -/

/-- A lattice walk together with its two endpoints. -/
abbrev AnyWalk : Type := Σ a b : ℤ × ℤ, grid.Walk a b

namespace AnyWalk

/-- The starting vertex. -/
def start (w : AnyWalk) : ℤ × ℤ := w.1

/-- The final vertex. -/
def finish (w : AnyWalk) : ℤ × ℤ := w.2.1

/-- The number of edges. -/
def length (w : AnyWalk) : ℕ := w.2.2.length

/-- Concatenation; `none` if the end of `u` is not the start of `v`. -/
def append? (u v : AnyWalk) : Option AnyWalk :=
  if h : u.2.1 = v.1 then some ⟨u.1, v.2.1, u.2.2.append (v.2.2.copy h.symm rfl)⟩ else none

/-- The translate of a walk by a lattice vector. -/
def translate (z : ℤ × ℤ) (w : AnyWalk) : AnyWalk :=
  ⟨w.1 + z, w.2.1 + z, w.2.2.map (Bridge.shiftIso z).toHom⟩

/-- The `Q_n`-excess of the walk in the configuration `ω` (Part V, (3.2)). -/
noncomputable def excess (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (w : AnyWalk) : ℝ :=
  walkExcess h n ω w.2.2

/-- The microscopic position at the occurrence coordinate `y ≥ 0` (affine on each edge; the vertex
sequence is `getVert`).
-/
noncomputable def pos (w : AnyWalk) (y : ℝ) : Plane :=
  (1 - (y - ⌊y⌋₊)) • toPlane (w.2.2.getVert ⌊y⌋₊) + (y - ⌊y⌋₊) • toPlane (w.2.2.getVert (⌊y⌋₊ + 1))

/-- The edges of the walk. -/
def edges (w : AnyWalk) : List (Sym2 (ℤ × ℤ)) := w.2.2.edges

end AnyWalk

/-- The walk of `p` from the occurrence index `a` along `k` steps. -/
noncomputable def occWalk (p : ParametrizedWalk) (a : ℤ) :
    (k : ℕ) → grid.Walk (p.val.1 a) (p.val.1 (a + (k : ℤ)))
  | 0 => (SimpleGraph.Walk.nil : grid.Walk (p.val.1 a) (p.val.1 a)).copy rfl (by simp)
  | k + 1 => ((occWalk p a k).concat (p.property.1 (a + (k : ℤ)))).copy rfl
      (congrArg p.val.1 (by push_cast; ring))

/-- The segment of the parametrized walk `p` between the integer occurrence indices `a ≤ b`; `none`
if `b < a` (the paper's
forward journeys are in order by the nominal gaps, Part V, Sections 9.1 and 9.3; a null event). -/
noncomputable def occSegment (p : ParametrizedWalk) (a b : ℤ) : Option AnyWalk :=
  if h : a ≤ b then
    some ⟨p.val.1 a, p.val.1 b, (occWalk p a (b - a).toNat).copy rfl (congrArg p.val.1 (by omega))⟩
  else none

/-- Concatenation of the nonempty list obtained by `f t, f (t + 1), …, f (t + k - 1)`; `none` for `k
= 0` or if one is `none`
or the pieces do not match. -/
def chainWalk (f : ℤ → Option AnyWalk) (t : ℤ) : ℕ → Option AnyWalk
  | 0 => none
  | 1 => f t
  | k + 2 => (chainWalk f t (k + 1)).bind fun u => (f (t + ((k + 1 : ℕ) : ℤ))).bind fun v =>
  u.append? v

/-- Concatenation of a list of walks; `none` for the empty list or if two consecutive walks do not
match.
-/
def concatList : List AnyWalk → Option AnyWalk
  | [] => none
  | [w] => some w
  | w :: ws => (concatList ws).bind fun v => w.append? v

/-! ### The minimizing crossing of a link -/

/-- The data of an admissible crossing of the link `(j, k)`: the vertex occurrences `a` on `W_j` and
`a'` on `W_{j+1}` and a walk
between them. -/
abbrev CrossingTriple (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (x : World π.U (Bool × ℤ)) : Type :=
  Σ a a' : ℤ, grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
    ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a')

open Classical in
/-- The first minimizing admissible crossing of the link `X_{j,k}` (Part V, Section 4.3 and (8.2):
"a local minimizer with both
occurrence labels"; "their order, using relative step sequences and occurrence indices,
  gives a measurable translation-covariant
optimizer"): among the triples `(a, a', γ)` with `γ` a SIMPLE admissible crossing, those minimizing
  `linkCost`; the first one in
the fixed order of the code of `(a - ⌊c_{j,k}⌋, a' - ⌊c_{j+1,k}⌋, walkCode γ)` (occurrence indices
  relative to the row centers and
the relative step sequence of `γ`, hence covariant under re-indexation and translation). Loop
  erasure preserves admissibility and does
not increase the cost, so the infimum over simple crossings is the infimum `link`
  (`crossingMinimizer_spec`). `none` if no triple
minimizes (empty list: `link = ⊤`; null by `link_lt_top`). -/
noncomputable def crossingMinimizer (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool ×
ℤ)) :
    Option (CrossingTriple π φ j x) :=
  let S : Set (CrossingTriple π φ j x) :=
    {t | t.2.2.IsPath ∧ IsAdmissibleCrossing g n φ j k t.2.2}
  let key : CrossingTriple π φ j x → ℕ := fun t =>
    Encodable.encode (t.1 - ⌊wallCenter π φ j k x⌋, t.2.1 - ⌊wallCenter π φ (j + 1) k x⌋, walkCode
    t.2.2)
  let cost : CrossingTriple π φ j x → ℝ := fun t => linkCost π φ j k x t.1 t.2.1 t.2.2
  if h : ∃ N, ∃ t ∈ S, (∀ t' ∈ S, cost t ≤ cost t') ∧ key t = N then
    some (Classical.choose (Nat.find_spec h))
  else none

/-! ### The walk of a primary column -/

/-- The forward portion of `G` between the occurrences of `c_j` and `c_{j+1}` (`B_j`, Part V,
Section 9.1); `none` if a node is
missing or the occurrence indices are out of order. -/
noncomputable def longPortionWalk (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U
BlockLabel) :
    Option AnyWalk :=
  match primaryNode π L φ j x, primaryNode π L φ (j + 1) x with
  | some (gj, _), some (gj', _) =>
      occSegment (copyWalk π (longRoad g n) (completionWorld π L .primary x)) gj gj'
  | _, _ => none

/-- The physical path of the row `y = (j + 7/16) s` (`upper = false`) or `(j + 9/16) s` (`upper =
true`) of the column `j`
(Part V, Section 9.1): wall `W_j` from `c_j` to the minimizing crossing, the crossing,
  wall `W_{j+1}` from the crossing to
`c_{j+1}`, in the primary completion; `none` if a node is missing, there is no minimizing crossing,
  or the wall portions are out
of order. -/
noncomputable def rowWalk (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool) (x : World π.U
BlockLabel) :
    Option AnyWalk :=
  match primaryNode π L φ j x, primaryNode π L φ (j + 1) x,
      crossingMinimizer π φ j (primaryRow j upper) (completionWorld π L .primary x) with
  | some (_, wj), some (_, wj'), some t =>
      (occSegment (copyWalk π (wall g n φ j) (completionWorld π L .primary x)) wj t.1).bind fun s₁
      =>
        (occSegment (copyWalk π (wall g n φ (j + 1)) (completionWorld π L .primary x)) t.2.1
        wj').bind fun s₃ =>
          (s₁.append? ⟨_, _, t.2.2⟩).bind fun s => s.append? s₃
  | _, _, _ => none

/-- The path chosen in the column `j` (Part V, Section 9.1: "Set `Z_j = β⁻¹ min(B_j, L_-, L_+)`,
using `G` first, then the lower
row at a tie"): the forward portion of `G` if `B_j ≤ min(L_-, L_+)`, else the lower row if `L_- ≤
  L_+`, else the upper row. -/
noncomputable def columnWalk (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel)
:
    Option AnyWalk :=
  if longPrice π L φ j x ≤ min (rowPrice π L φ j false x) (rowPrice π L φ j true x) then
    longPortionWalk π L φ j x
  else if rowPrice π L φ j false x ≤ rowPrice π L φ j true x then rowWalk π L φ j false x
  else rowWalk π L φ j true x

/-- The primary path between the selected ends: the concatenation of the column walks over `[t_m,
t_{m+1})`
(Part V, Section 9.4: "the primary crossings in succession"). -/
noncomputable def primaryBlockWalk (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U
BlockLabel) :
    Option AnyWalk :=
  chainWalk (fun i => columnWalk π L φ i x) (selectedEnd π L φ m x)
    (selectedEnd π L φ (m + 1) x - selectedEnd π L φ m x).toNat

/-! ### The walk of the alternative path -/

/-- The alternative path for the cut pair `(t, u') = pairEnds L m c` (Part V, Section 9.3): from
`c_t` forward on `G` to `b_l`, on
wall `l` to the minimizing crossing at `y_l`, the successive minimizing crossings joined along
  their common walls, wall `k` to
`b_k`, then `G` to `c_{u'}`; the portions of `G` are read in the alternative completion with the
  primary occurrences `c_t`,
`c_{u'}` rebased by `longShift` (the primary `G`-index of `c_t` is `⌊ . ⌋`-shifted: the shift is an
  integer by
`longRoad_offer_agree`); the walls are read in the alternative completion; `none` in the null cases
  of `rowWalk` or if a node
is missing. `offerPrice` is the corrected cost of this walk. -/
noncomputable def offerBlockWalk (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel) : Option AnyWalk :=
  match primaryNode π L φ (pairEnds L m c).1 x, primaryNode π L φ (pairEnds L m c).2 x,
      offerNode π L φ m c ((pairEnds L m c).1 + 1) x, offerNode π L φ m c ((pairEnds L m c).2 - 1) x
      with
  | some (gt, _), some (gu, _), some (gl, wl), some (gk, wk) =>
      let xO := completionWorld π L (.offer m c) x
      let t := (pairEnds L m c).1
      let l := t + 1
      let k := (pairEnds L m c).2 - 1
      (occSegment (copyWalk π (longRoad g n) xO) (gt + ⌊longShift π L (.offer m c) t x⌋) gl).bind
      fun g₁ =>
      (occSegment (copyWalk π (longRoad g n) xO) gk
          (gu + ⌊longShift π L (.offer m c) (pairEnds L m c).2 x⌋)).bind fun g₂ =>
      ((List.range (k - l).toNat).mapM fun i =>
        (crossingMinimizer π φ (l + i) (offerRowIndex t (l + i)) xO).bind fun tj =>
          (if i = 0 then some wl
            else (crossingMinimizer π φ (l + i - 1) (offerRowIndex t (l + i - 1)) xO).map fun tp =>
            tp.2.1).bind
            fun entry =>
            (occSegment (copyWalk π (wall g n φ (l + i)) xO) entry tj.1).bind fun wp =>
              some [wp, (⟨_, _, tj.2.2⟩ : AnyWalk)]).bind fun mids =>
      (crossingMinimizer π φ (k - 1) (offerRowIndex t (k - 1)) xO).bind fun tlast =>
      (occSegment (copyWalk π (wall g n φ k) xO) tlast.2.1 wk).bind fun wlast =>
      concatList ([g₁] ++ mids.flatten ++ [wlast, g₂])
  | _, _, _, _ => none

/-! ### The selected block walk and its nominal clock -/

/-- The selected path `π_m : c_{t_m} → c_{t_{m+1}}` (Part V, Section 9.4: "Use a path attaining this
minimum, taking the
primary at a tie"): the primary chain if `∑_{i ∈ [t_m, t_{m+1})} Z_i ≤ U(t_m, t_{m+1})`,
  the alternative path of the selected pair
otherwise (same comparison as `blockPrice`). -/
noncomputable def blockWalk (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel)
: Option AnyWalk :=
  if ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x), crossingCost π L φ i x
  ≤
      offerCost π L φ m (selectedPair π L φ m x) x then
    primaryBlockWalk π L φ m x
  else offerBlockWalk π L φ m (selectedPair π L φ m x) x

/-- The nominal clock of a walk `w` between the nominal levels `t < u` (Part V, Section 9.5): with
`ξ₁` the abscissa of the
scaled position and `m_*(y) = max_{0 ≤ z ≤ y} ξ₁(w(z))` the running maximum, the parameter at the
  occurrence coordinate `y`
(`v = y / length` is the proportion of the traversed length) is `t + (u - t - s)(m_*(y) -
  m_*(0))/(m_*(len) - m_*(0)) + s v`.
Division by `0` is `0` (excluded for walks with positive net advance: Part V, Section 9.5,
  `walkClock_tracking`). -/
noncomputable def walkClock (g : RoadGeometry f) (n : ℕ+) (t u : ℝ) (w : AnyWalk) (y : ℝ) : ℝ :=
  t + (u - t - (g.s : ℝ)) *
      ((sSup ((fun z => abCoord g ((1 / (n : ℝ)) • w.pos z) 0) '' Set.Icc 0 y) -
          sSup ((fun z => abCoord g ((1 / (n : ℝ)) • w.pos z) 0) '' Set.Icc 0 0)) /
        (sSup ((fun z => abCoord g ((1 / (n : ℝ)) • w.pos z) 0) '' Set.Icc 0 (w.length : ℝ)) -
          sSup ((fun z => abCoord g ((1 / (n : ℝ)) • w.pos z) 0) '' Set.Icc 0 0))) +
    (g.s : ℝ) * (y / (w.length : ℝ))

/-- The nominal clock of the selected block walk between the selected ends `t_m, t_{m+1}`; `none` if
there is no block walk.
-/
noncomputable def blockClock (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel)
:
    Option (ℝ → ℝ) :=
  (blockWalk π L φ m x).map fun w =>
    walkClock g n (selectedEnd π L φ m x : ℝ) (selectedEnd π L φ (m + 1) x : ℝ) w

/-! ### Basic lemmas -/

/-- A segment out of order is `none`. -/
theorem occSegment_eq_none_of_lt (p : ParametrizedWalk) {a b : ℤ} (h : b < a) : occSegment p a b =
none := by
  simp [occSegment, not_le.mpr h]

/-- A segment in order is a walk between the corresponding vertices. -/
theorem occSegment_eq_some (p : ParametrizedWalk) {a b : ℤ} (h : a ≤ b) :
    ∃ w : grid.Walk (p.val.1 a) (p.val.1 b), occSegment p a b = some ⟨p.val.1 a, p.val.1 b, w⟩ := by
  exact ⟨(occWalk p a (b - a).toNat).copy rfl (congrArg p.val.1 (by omega)),
    by simp [occSegment, h]⟩

/-- The walk of `occWalk` has `k` edges. -/
theorem occWalk_length (p : ParametrizedWalk) (a : ℤ) (k : ℕ) : (occWalk p a k).length = k := by
  induction k with
  | zero => simp [occWalk]
  | succ k ih => simp [occWalk, ih]

/-- A segment has `b - a` edges. -/
theorem occSegment_length (p : ParametrizedWalk) {a b : ℤ} {w : AnyWalk} (h : occSegment p a b =
some w) :
    (w.length : ℤ) = b - a := by
  unfold occSegment at h
  split_ifs at h with hab
  · cases h
    simp [AnyWalk.length, occWalk_length]
    omega

/-- Concatenation adds lengths. -/
theorem AnyWalk.append?_length {u v w : AnyWalk} (h : u.append? v = some w) : w.length = u.length +
v.length := by
  unfold AnyWalk.append? at h
  split_ifs at h with he
  · cases h
    simp [AnyWalk.length]

/-- Concatenation matches the endpoints. -/
theorem AnyWalk.append?_start_finish {u v w : AnyWalk} (h : u.append? v = some w) :
    w.start = u.start ∧ w.finish = v.finish := by
  unfold AnyWalk.append? at h
  split_ifs at h with he
  · cases h
    exact ⟨rfl, rfl⟩

/-- The nominal clock starts at `t` (when the net advance is nonzero: the quotient is `0` at `y =
0`).
-/
theorem walkClock_zero (g : RoadGeometry f) (n : ℕ+) (t u : ℝ) (w : AnyWalk) :
    walkClock g n t u w 0 = t := by
  simp [walkClock]

/-- The block walk is the primary chain or the alternative path. -/
theorem blockWalk_eq_primary_or_offer (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U
BlockLabel) :
    blockWalk π L φ m x = primaryBlockWalk π L φ m x ∨
      blockWalk π L φ m x = offerBlockWalk π L φ m (selectedPair π L φ m x) x := by
  unfold blockWalk
  split_ifs <;> simp

/-! ### Translation of the master world -/

/-- The relabeling of the master labels under a translation through `k` columns and `j` blocks: the
walls `W_i ↦ W_{i + k}`,
the alternative completions `offer m c ↦ offer (m + j) c`; the primary completion, the longitudinal
  road `G` (invariant under
translation along `A`) and the fresh-weight labels `(κ, none)` keep their other components. -/
def blockLabelShift (k j : ℤ) : BlockLabel → BlockLabel := fun ℓ =>
  (match ℓ.1 with
    | .primary => .primary
    | .offer m c => .offer (m + j) c,
   ℓ.2.map fun r => if r.1 then (true, r.2 + k) else r)

/-- The lattice translation of the master world through `z`, composed with the relabeling
`blockLabelShift k j`
(Part V, Section 5: "translations move all locations and road labels together"; Part V,
  Section 9.4: "translating the block, cuts and rows
together"): the physical weights, the private weight copies and the private arrays are read `z`
  further along (as in
`markedGauge_translate`: `(T_z x).1 e = x.1 (e + z)`), and the label `ℓ` reads the inputs of
  `blockLabelShift k j ℓ`.
For `toPlane z = k n A` and `j = 0` the wall `W_i` of `T_z x` is the wall `W_{i+k}` of `x`; for
  `toPlane z = j b n A`, `k = j b` the
completion `offer m c` of `T_z x` is the completion `offer (m + j) c` of `x`. -/
noncomputable def translateBlockWorld (π : RoadPair P g n) (z : ℤ × ℤ) (k j : ℤ) (x : World π.U
BlockLabel) :
    World π.U BlockLabel :=
  (x.1 ∘ Bridge.edgeShift z, fun ℓ =>
    ((x.2 (blockLabelShift k j ℓ)).1 ∘ π.U.shift z, (x.2 (blockLabelShift k j ℓ)).2 ∘
    Bridge.edgeShift z))

end AhlbergHoffman.Strict.Improvement
