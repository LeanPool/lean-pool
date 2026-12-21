/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Defs, DensityDevolution, Elllnyz, NegationMirror
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Text.Local.TameLp.ConvexLocalAssembly
public import LeanPool.Kepler.Text.Packing.CountSpheres.Assembly
public import LeanPool.Kepler.Text.Packing.PackConcl

/-!
# Core Definitions and Top-Level Pillar Interfaces

This module defines the shared mathematical objects and pillar interfaces for
the Flyspeck proof of the Kepler conjecture (`namespace Kepler.Assembly`):

* **Local cluster geometry**: `ESTD`, `ECTC`, `scriptL`, and `Contravening`
  (Flyspeck `tame/tame_defs.hl`).
* **Hypermap isomorphisms and list hypermaps**: `HypermapIso`, `IsHypermapOfList`,
  `FanHypermapIsoList`, `oppositeHypermap`, `GoodListNodes`, `hypermapIsoTrans`.
* **Five-pillar interfaces**: `TheNonlinearInequalities` (NLI),
  `LinearProgrammingResultsOn` / `GoodLinearProgrammingResults` (LP),
  `StaticTameClassification` (Graphs), `TextCapstone` (Text), and the target
  proposition `TheKeplerConjecture`.
-/

@[expose] public section

/-! ### Section: `Defs` -/
section
open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/-! ## 1. Local Packing Definitions (`ESTD`, `ECTC`, `scriptL`, `Contravening`) -/

/-- Standard edge set `ESTD V` (`tame/tame_defs.hl:191-192`):
pairs `{v, w}` of distinct points in `V` at distance `≤ 2 * h0`. -/
def ESTD (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0}

/-- Contact edge set `ECTC V` (`tame/tame_defs.hl:194-195`):
pairs `{v, w}` of distinct points in `V` at distance `= 2`. -/
def ECTC (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w = 2}

/-- Cluster score `scriptL V = ∑ v ∈ V, lmfun (‖v‖ / 2)` (`tame/tame_defs.hl:245-246`),
taking value `0` on infinite sets (matching HOL `sum`). -/
noncomputable def scriptL (V : Set V3) : ℝ :=
  if h : V.Finite then Finset.sum h.toFinset (fun v => lmfun (‖v‖ / 2)) else 0

/-- A contravening packing `V ⊆ ballAnnulus` (`tame/tame_defs.hl:248-253`):
a global maximizer of `scriptL` in the ball annulus with `scriptL V > 12`,
cardinality `13`, `14`, or `15`, every node surrounded in `ESTD V`, and every
node either surrounded in `ECTC V` or on the inner sphere `‖v‖ = 2`. -/
def Contravening (V : Set V3) : Prop :=
  Packing V ∧ V ⊆ ballAnnulus ∧ scriptL V > 12 ∧
    (∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V) ∧
    (V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15) ∧
    (∀ v ∈ V, surroundedNode V (ESTD V) v) ∧
    (∀ v ∈ V, surroundedNode V (ECTC V) v ∨ ‖v‖ = 2)

/-! ## 2. Hypermap Isomorphism and List-Hypermap Specification -/

/-- Hypermap isomorphism (`hypermap/hypermap.hl:9614`): a bijection between
dart sets commuting with `edgeMap`, `nodeMap`, and `faceMap`. -/
def HypermapIso {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Hypermap α) (H' : Hypermap β) : Prop :=
  ∃ f : α → β, Set.BijOn f (↑H.darts) (↑H'.darts) ∧
    ∀ x ∈ H.darts,
      H'.edgeMap (f x) = f (H.edgeMap x) ∧
      H'.nodeMap (f x) = f (H.nodeMap x) ∧
      H'.faceMap (f x) = f (H.faceMap x)

/-- Transitivity of hypermap isomorphism (HOL `ISO_TRANS`). -/
theorem hypermapIsoTrans {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {H : Hypermap α} {G : Hypermap β} {K : Hypermap γ}
    (h1 : HypermapIso H G) (h2 : HypermapIso G K) : HypermapIso H K := by
  obtain ⟨f, hf, hfc⟩ := h1
  obtain ⟨g, hg, hgc⟩ := h2
  refine ⟨g ∘ f, hg.comp hf, ?_⟩
  intro x hx
  have hfx : f x ∈ (G.darts : Set β) := hf.1 hx
  obtain ⟨he1, hn1, hfa1⟩ := hfc x hx
  obtain ⟨he2, hn2, hfa2⟩ := hgc (f x) hfx
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Function.comp_apply, he2, he1, hn2, hn1, hfa2, hfa1]

/-- Specification of the hypermap associated to a face-list graph `L`
(`list_hypermap-compiled.hl:60`). -/
structure IsHypermapOfList (L : fgraph ℕ) (H : Hypermap (ℕ × ℕ)) : Prop where
  /-- `dart (hypermap_of_list L) = darts_of_list L`. -/
  darts_eq : (↑H.darts : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L}
  /-- `edge_map` agrees with `e_list` on darts. -/
  edgeMap_eq : ∀ d ∈ H.darts, H.edgeMap d = eList d
  /-- `node_map` agrees with `n_list` on darts. -/
  nodeMap_eq : ∀ d ∈ H.darts, H.nodeMap d = nList L d
  /-- `face_map` agrees with `f_list` on darts. -/
  faceMap_eq : ∀ d ∈ H.darts, H.faceMap d = fList L d

/-- Existence of a list hypermap for `L` isomorphic to `hypermapOfFan 0 V (ESTD V) hfan`
(`the_kepler_conjecture.hl:25`). -/
def FanHypermapIsoList (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ) : Prop :=
  ∃ H : Hypermap (ℕ × ℕ), IsHypermapOfList L H ∧
    HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) H

/-! ## 3. Pillar Interfaces (Nonlinear Inequalities, LP, Graphs, Text) -/

/-- Truth of a single certified LP inequality by Flyspeck ID (`LpIneqProps`). -/
def CertifiedIneqHolds (id : String) : Prop := lpIneqProp id

/-- Conjunction over a list of certified inequality IDs. -/
def AllCertified (ids : List String) : Prop := ∀ id ∈ ids, CertifiedIneqHolds id

/-- The 127 Flyspeck `lp_ineqs` IDs (`the_main_statement.hl:29-45`). -/
noncomputable def idsLpIneqs : List String := lpIneqsIds

/-- HOL `lp_ineqs` (`the_main_statement.hl:29-45`). -/
def LpIneqs : Prop := AllCertified idsLpIneqs

/-- HOL `pack_ineq_def_a` (`YSSKQOY.hl:30-31`). -/
def PackIneqDefA : Prop := Kepler.Text.packIneqDefAP22

/-- **Interface 1 (NLI)**: four-component conjunction of nonlinear inequalities
(`the_main_statement.hl:55-59`, with the legacy `kcblrqc` component absorbed
into `LpIneqs` and unused `main_nonlinear_terminal_v11` retired via SF-114). -/
def TheNonlinearInequalities : Prop :=
  pack_nonlinear_non_ox3q1h ∧ ox3q1hP25 ∧ LpIneqs ∧ PackIneqDefA

/-- **Interface 2 (LP)**: linear programming infeasibility over an archive `a`. -/
def LinearProgrammingResultsOn (a : List (fgraph ℕ)) : Prop :=
  ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    LpIneqs ∧ lp_main_estimate ∧ (∃ L, L ∈ a ∧ FanHypermapIsoList V hfan L) →
      ¬Contravening V

/-- HOL `linear_programming_results` instantiated at `tameArchiveLists`. -/
def LinearProgrammingResults : Prop := LinearProgrammingResultsOn tameArchiveLists

/-- HOL `good_linear_programming_results` (`the_main_statement.hl:47-53`). -/
def GoodLinearProgrammingResults (a : List (fgraph ℕ)) : Prop :=
  AllGoodList a ∧ LinearProgrammingResultsOn a

/-- HOL `the_kepler_conjecture` (`the_main_statement.hl:19-24`): asymptotic
sphere-packing bound in `ℝ³`. -/
def TheKeplerConjecture : Prop :=
  ∀ V : Set Space3, Packing V →
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      ((V ∩ Metric.ball 0 r).ncard : ℝ) ≤
        Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2

section TameSpine

variable {α : Type*} [DecidableEq α]

/-- HOL `opposite_hypermap` (`tame_defs.hl:185`): reverses node and face
permutations and replaces `edgeMap` by `faceMap * nodeMap`. -/
def oppositeHypermap (H : Hypermap α) : Hypermap α where
  darts := H.darts
  edgeMap := H.faceMap * H.nodeMap
  nodeMap := H.nodeMap.symm
  faceMap := H.faceMap.symm
  edgeMap_permutes := H.faceMap_permutes.mul H.nodeMap_permutes
  nodeMap_permutes := H.nodeMap_permutes.symm
  faceMap_permutes := H.faceMap_permutes.symm
  comp_eq_one := by
    have hnn : H.nodeMap * H.nodeMap.symm = 1 := mul_inv_cancel H.nodeMap
    have hff : H.faceMap * H.faceMap.symm = 1 := mul_inv_cancel H.faceMap
    rw [mul_assoc H.faceMap H.nodeMap H.nodeMap.symm, hnn, mul_one, hff]

/-- HOL `good_list_nodes` (`tame_defs2.hl:33-36`). -/
def GoodListNodes (L : fgraph ℕ) : Prop :=
  ∀ hL : GoodList L,
    (Kepler.Text.TameLp.hypermapOfList L hL).nodeSet =
      Kepler.Text.TameLp.nodesOfListSet L

end TameSpine

/-- **Interface 3 (Graphs)**: every contravening fan hypermap is isomorphic to
the list hypermap of a `GoodList` graph `L` that is isomorphic (up to mirror)
to an archive entry in `a`. -/
def StaticTameClassification (a : List (fgraph ℕ)) : Prop :=
  ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V →
    LpIneqs → lp_main_estimate →
    ∃ (L : fgraph ℕ) (_ : GoodList L) (H' : Hypermap (ℕ × ℕ)),
      IsHypermapOfList L H' ∧
      HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) H' ∧
      inIso L {y | y ∈ a}

/-- **Interface 4 (Text Capstone)**: reduces `TheKeplerConjecture` to
`StaticTameClassification`, `GoodLinearProgrammingResults`, and
`TheNonlinearInequalities`. -/
def TextCapstone : Prop :=
  ∀ a : List (fgraph ℕ),
    StaticTameClassification a ∧ GoodLinearProgrammingResults a ∧ TheNonlinearInequalities →
      TheKeplerConjecture

/-- HOL `CONTRAVENING_FAN` (`tame_general.hl:247-259`): every contravening
packing forms a fan `(0, V, ESTD V)`. -/
theorem contraveningFan (V : Set V3) (hc : Contravening V) : FAN 0 V (ESTD V) := by
  have hne : V ≠ ∅ := by
    have hcard : V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 := hc.2.2.2.2.1
    rintro rfl
    simp at hcard
  exact ContraFan.contraveningFanTl V hc.1 hc.2.1 hne

end Kepler.Assembly
end

/-! ### Section: `DensityDevolution` -/
section
/-!
# Saturation Extension and Density Devolution (`CPNKNXN` & `kcImpTheKc`)

Proves Flyspeck `CPNKNXN` (`flyspeck_devol.hl:135`, Zorn extension of any
packing to a saturated packing), `FLYSPECK_DEVOLUTION` (converting the
saturated volume-density formulation `keplerConjecture` into the ball-counting
bound), and `kcImpTheKc : keplerConjecture → TheKeplerConjecture`
(`the_main_statement.hl:82-107`).
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/--
**CPNKNXN** (flyspeck_devol.hl:135, 2026-10-12A4 certificate lane):
Packing can be extended to Saturned Packing Superset (Zorn: `zorn_subset_nonempty`, chaining)
It is still packing; saturation is exaggerated by a single point, HOL:135-167 step-by-step mirror).
-/
private theorem cpnknxn {V : Set V3} (hV : Packing V) :
    ∃ V' : Set V3, Packing V' ∧ saturated V' ∧ V ⊆ V' := by
  classical
  have hchain : ∀ c ⊆ {W : Set V3 | Packing W ∧ V ⊆ W}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ ({W : Set V3 | Packing W ∧ V ⊆ W} : Set (Set V3)), ∀ s ∈ c, s ⊆ ub := by
    intro c hcsub hchain hcne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · -- Packing (<unk>0c): Two points falling within the same (larger) dollar of the chain
      intro u hu v hv hd
      obtain ⟨W₁, hW₁c, hu₁⟩ := hu
      obtain ⟨W₂, hW₂c, hv₁⟩ := hv
      by_cases hWeq : W₁ = W₂
      · subst hWeq
        exact (hcsub hW₂c).1 u hu₁ v hv₁ hd
      · rcases hchain hW₁c hW₂c hWeq with hsub | hsub
        · exact (hcsub hW₂c).1 u (hsub hu₁) v hv₁ hd
        · exact (hcsub hW₁c).1 u hu₁ v (hsub hv₁) hd
    · -- V ⊆ ⋃₀ c
      intro x hx
      obtain ⟨W₀, hW₀c⟩ := hcne
      exact ⟨W₀, hW₀c, (hcsub hW₀c).2 hx⟩
  obtain ⟨V', hxin, hmax⟩ :=
    zorn_subset_nonempty ({W : Set V3 | Packing W ∧ V ⊆ W} : Set (Set V3)) hchain V
      ⟨hV, Subset.rfl⟩
  refine ⟨V', hmax.1.1, ?_, hmax.1.2⟩
  -- Saturated: Unique exculpatory argument for single point expansion
  intro x
  by_contra hx0
  have hx0 : ∀ y ∈ V', 2 ≤ dist x y := by
    intro y hy
    by_contra hlt
    exact hx0 ⟨y, hy, not_le.mp hlt⟩
  have hins : insert x V' ∈ ({W : Set V3 | Packing W ∧ V ⊆ W} : Set (Set V3)) := by
    refine ⟨?_, Subset.trans hmax.1.2 (Set.subset_insert x V')⟩
    intro u hu v hv hd
    rcases Set.mem_insert_iff.mp hu with rfl | hu' <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · rfl
    · exact absurd hd (not_lt.2 (hx0 v hv'))
    · exact absurd hd (not_lt.2 (by rw [dist_comm]; exact hx0 u hu'))
    · exact hmax.1.1 u hu' v hv' hd
  have heq : insert x V' = V' :=
    (hmax.eq_of_subset hins (Set.subset_insert x V')).symm
  have hxin' : x ∈ insert x V' := Set.mem_insert x V'
  rw [heq] at hxin'
  have hxx := hx0 x hxin'
  rw [dist_self] at hxx
  linarith

/--
Unit volume (real measure; toreal for `EuclideanSpace.volume_ball_fin_three`)
Conversion, 2026-10-12 A4 certificate lane).
-/
private theorem kcUnitBallVol (v : V3) :
    MeasureTheory.volume.real (Metric.ball v 1) = Real.pi * 4 / 3 := by
  rw [MeasureTheory.Measure.real_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 by norm_num),
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ Real.pi * 4 / 3 by linarith [Real.pi_pos])]
  norm_num

/--
**FLYSPECK_DEVOLUTION** (flyspeck_devol.hl:25, 2026-10-12A4 certificate lan):
Volume scale <unk> Count range. Measurement: V<unk>ball (0,r) has a unit ball each other and is
contained in
Flyspeck references: `card · vol(ball 1) = vol(⋃ unit balls) ≤ vol(bounding set)`.
Conversion c <unk>/<unk>18.7 +<unk>c<unk>4; limited-use `Packing.finite_inter_ball`
(HOL FINITE_PACK_LEMMA corresponding). Note: HOL original premised on Saturad V but certified
Only packing (limited/crowding) is consumed and saturation is not used at this stage.
-/
private theorem flyspeckDevolution {V : Set V3} (hV : Packing V)
    (hvol : ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      MeasureTheory.volume.real ((⋃ v ∈ V, Metric.ball v 1) ∩ Metric.ball 0 r) /
        MeasureTheory.volume.real (Metric.ball (0 : V3) r) ≤
          Real.pi / Real.sqrt 18 + c / r) :
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r → ((V ∩ Metric.ball 0 r).ncard : ℝ) ≤
      Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := hvol
  refine ⟨Real.pi / Real.sqrt 18 * 7 + |c₀| * 4, fun r hr => ?_⟩
  have hfF : (V ∩ Metric.ball 0 r).Finite := hV.finite_inter_ball r
  set T : Finset V3 := hfF.toFinset with hTeq
  have hmem : ∀ v ∈ T, v ∈ V := fun v hv => (hfF.mem_toFinset.mp hv).1
  have hballr : ∀ v ∈ T, dist v 0 < r := fun v hv => Metric.mem_ball.mp
    ((hfF.mem_toFinset.mp hv).2)
  -- Unit ball crowd repulsion (packing distance 2)
  have hdisj : ((T : Set V3)).PairwiseDisjoint (fun v => Metric.ball v 1) := by
    intro u hu v hv hne
    simp only [Function.onFun]
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    have hdist := hV.dist_ge_two (hmem u hu) (hmem v hv) hne
    have htri : dist u v ≤ dist u w + dist w v := dist_triangle u w v
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_comm u w ▸ hwu]
  -- Count = Measure
  have htopEach : ∀ v ∈ T, MeasureTheory.volume (Metric.ball v 1) ≠ (⊤:ENNReal) := by
    intro v _
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hcount : MeasureTheory.volume.real (⋃ v ∈ T, Metric.ball v 1)
      = (T.card : ℝ) * (Real.pi * 4 / 3) := by
    rw [MeasureTheory.Measure.real_def,
      MeasureTheory.measure_biUnion_finset hdisj
        (fun v _ => measurableSet_ball),
      ENNReal.toReal_sum htopEach]
    have hsumreal : ∀ v ∈ T,
        (MeasureTheory.volume (Metric.ball v 1)).toReal = Real.pi * 4 / 3 :=
      fun v _ => kcUnitBallVol v
    rw [Finset.sum_congr rfl hsumreal, Finset.sum_const, nsmul_eq_mul]
  --  Organisation
  have hsub : (⋃ v ∈ T, Metric.ball v 1) ⊆
      ((⋃ v ∈ V, Metric.ball v 1) ∩ Metric.ball 0 (r + 1) : Set V3) := by
    intro w hw
    refine ⟨?_, ?_⟩
    · simp only [mem_iUnion, exists_prop] at hw ⊢
      obtain ⟨v, hvT, hwv⟩ := hw
      exact ⟨v, hmem v hvT, hwv⟩
    · simp only [mem_iUnion, exists_prop] at hw
      obtain ⟨v, hvT, hwv⟩ := hw
      rw [Metric.mem_ball] at hwv ⊢
      have hvr := hballr v hvT
      calc dist w 0 ≤ dist w v + dist v 0 := dist_triangle w v 0
        _ < 1 + r := by linarith
        _ = r + 1 := by ring
  -- Size in r+1
  have hm : (0:ℝ) < Real.pi * 4 / 3 := by linarith [Real.pi_pos]
  have hr1 : 1 ≤ r + 1 := by linarith
  have hvkc := hc₀ (r + 1) hr1
  have hbig : MeasureTheory.volume.real (Metric.ball (0 : V3) (r + 1))
      = (r + 1) ^ 3 * (Real.pi * 4 / 3) := by
    rw [MeasureTheory.Measure.real_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ r + 1),
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ Real.pi * 4 / 3 by linarith [Real.pi_pos])]
  have hbpos : (0:ℝ) < MeasureTheory.volume.real (Metric.ball (0 : V3) (r + 1)) := by
    rw [hbig]
    exact mul_pos (pow_pos (by linarith : (0:ℝ) < r + 1) 3)
      (by linarith [Real.pi_pos] : (0:ℝ) < Real.pi * 4 / 3)
  have hballtop : MeasureTheory.volume (Metric.ball (0 : V3) (r + 1)) ≠ (⊤:ENNReal) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hBIGsub : ((⋃ v ∈ V, Metric.ball v 1) ∩ Metric.ball 0 (r + 1) : Set V3) ⊆
      Metric.ball (0 : V3) (r + 1) := Set.inter_subset_right
  have hmonoENN := MeasureTheory.measure_mono hBIGsub (μ := MeasureTheory.volume)
  have hBIGtop : MeasureTheory.volume
      ((⋃ v ∈ V, Metric.ball v 1) ∩ Metric.ball 0 (r + 1) : Set V3) ≠ (⊤:ENNReal) := by
    intro h
    rw [h] at hmonoENN
    exact hballtop (top_le_iff.mp hmonoENN)
  have hmono : MeasureTheory.volume.real (⋃ v ∈ T, Metric.ball v 1) ≤
      MeasureTheory.volume.real ((⋃ v ∈ V, Metric.ball v 1) ∩ Metric.ball 0 (r + 1) : Set V3) := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def]
    refine (ENNReal.toReal_le_toReal ?_ hBIGtop).mpr
      (MeasureTheory.measure_mono hsub (μ := MeasureTheory.volume))
    intro h
    have h1 := MeasureTheory.measure_mono hsub (μ := MeasureTheory.volume)
    rw [h] at h1
    exact hballtop (top_le_iff.mp (le_trans h1 hmonoENN))
  --  Translation chain
  have h2 := (div_le_iff₀ hbpos).mp hvkc
  rw [hbig] at h2
  have hchain : (T.card : ℝ) * (Real.pi * 4 / 3) ≤
      (Real.pi / Real.sqrt 18 * (r + 1) ^ 3 + c₀ * (r + 1) ^ 2) * (Real.pi * 4 / 3) := by
    have hsplit : (Real.pi / Real.sqrt 18 + c₀ / (r + 1)) *
        ((r + 1) ^ 3 * (Real.pi * 4 / 3))
        = (Real.pi / Real.sqrt 18 * (r + 1) ^ 3 + c₀ * (r + 1) ^ 2) *
            (Real.pi * 4 / 3) := by
      have hrne : (r + 1 : ℝ) ≠ 0 := by linarith
      field_simp
    rw [hsplit] at h2
    have h1 : (T.card : ℝ) * (Real.pi * 4 / 3) ≤
        MeasureTheory.volume.real
          ((⋃ v ∈ V, Metric.ball v 1) ∩ Metric.ball 0 (r + 1) : Set V3) := by
      rw [← hcount]
      exact hmono
    linarith
  have hstep : (T.card : ℝ) ≤
      Real.pi / Real.sqrt 18 * (r + 1) ^ 3 + c₀ * (r + 1) ^ 2 :=
    le_of_mul_le_mul_right hchain hm
  -- (r+1) 3 r3 + 7 r2, (r+1) 2 4 r2, r 1)
  have hsq1 : (0:ℝ) ≤ 4 * r ^ 2 - 3 * r - 1 := by nlinarith
  have h41 : (r + 1) ^ 3 ≤ r ^ 3 + 7 * r ^ 2 := by
    have e : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
    rw [e]
    linarith [sq_nonneg r, hsq1]
  have hsq2 : (0:ℝ) ≤ 3 * r ^ 2 - 2 * r - 1 := by nlinarith
  have h42 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
    have e : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    rw [e]
    linarith
  have hK : (0:ℝ) ≤ Real.pi / Real.sqrt 18 :=
    div_nonneg Real.pi_nonneg (le_of_lt (by positivity))
  have hfin1 : Real.pi / Real.sqrt 18 * (r + 1) ^ 3
      ≤ Real.pi / Real.sqrt 18 * r ^ 3 + Real.pi / Real.sqrt 18 * (7 * r ^ 2) :=
    (mul_le_mul_of_nonneg_left h41 hK).trans (by rw [mul_add])
  have hfin2 : c₀ * (r + 1) ^ 2 ≤ |c₀| * (r + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self c₀) (sq_nonneg _)
  have hfin3 : |c₀| * (r + 1) ^ 2 ≤ |c₀| * (4 * r ^ 2) :=
    mul_le_mul_of_nonneg_left h42 (abs_nonneg _)
  rw [Set.ncard_eq_toFinset_card _ hfF]
  rw [hTeq] at hstep
  have hnorm : Real.pi * r ^ 3 / Real.sqrt 18 = Real.pi / Real.sqrt 18 * r ^ 3 := by ring
  rw [hnorm]
  have hdistr : (Real.pi / Real.sqrt 18 * 7 + |c₀| * 4) * r ^ 2
      = Real.pi / Real.sqrt 18 * (7 * r ^ 2) + |c₀| * (4 * r ^ 2) := by ring
  rw [hdistr]
  linarith [hstep, hfin1, hfin2, hfin3]

/--
Interface <unk> True Proof (2026-10-12 A4 Filling lane): HOL `kc_imp_the_kc`
(the_main_statement.hl:82-107 step-by-step mirror) - CPNKNXN extended superset
hkc for volume boundary <unk> FLYSPECK_DEVOLUTION folding range <unk>KIUMVTC (ncard unlatch)
Back to V.
-/
theorem kcImpTheKc (hkc : keplerConjecture) : TheKeplerConjecture := by
  intro V hpackV
  obtain ⟨V', hpackV', hsatV', hsub⟩ := cpnknxn hpackV
  obtain ⟨cv, hcv⟩ := hkc V' ⟨hpackV', hsatV'⟩
  obtain ⟨c, hc⟩ := flyspeckDevolution hpackV' ⟨cv, hcv⟩
  exact ⟨c, fun r hr => by
    have hsubr : V ∩ Metric.ball 0 r ⊆ V' ∩ Metric.ball 0 r := by
      intro z hz
      exact ⟨hsub hz.1, hz.2⟩
    have hnc : ((V ∩ Metric.ball 0 r).ncard : ℝ) ≤
        ((V' ∩ Metric.ball 0 r).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsubr (hpackV'.finite_inter_ball r)
    linarith [hnc, hc r hr]⟩


end Kepler.Assembly
end

/-! ### Section: `Elllnyz` -/
section
/-!
# Opposite Hypermaps and Archive Isomorphism Disjunction (`ELLLNYZ`)

Proves Flyspeck `Asfutbf.iso_opposite_eq` (`isoOppositeEq`) and
`Elllnyz.ELLLNYZ` (`elllnyz`, `ELLLNYZ.hl:548-587`): a graph isomorphism
`inIso x y` between two `GoodList` face-list graphs induces either a direct
hypermap isomorphism `HypermapIso Hx Hy` (proper branch) or an opposite
hypermap isomorphism `HypermapIso (oppositeHypermap Hx) Hy` (mirror branch).
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/--
Personal: `oppositeHypermap` matching (HOL `Tame_opposite.opposite_opposite_hypermap_eq_hypermap`).
Data field: `edgeMap = faceMap.symm * nodeMap.symm` by `comp_eq_one` (E.N.F = 1 <unk>)
Flyspeck references: `rfl`.
-/
private theorem oppositeHypermapOpposite {α : Type*} [DecidableEq α] (H : Hypermap α) :
    oppositeHypermap (oppositeHypermap H) = H := by
  have hE : H.edgeMap = H.faceMap.symm * H.nodeMap.symm := by
    have h1 : H.edgeMap * (H.nodeMap * H.faceMap) = 1 := by
      rw [← mul_assoc]; exact H.comp_eq_one
    calc H.edgeMap = (H.edgeMap⁻¹)⁻¹ := (inv_inv H.edgeMap).symm
      _ = (H.nodeMap * H.faceMap)⁻¹ := by rw [eq_inv_of_mul_eq_one_right h1]
      _ = H.faceMap⁻¹ * H.nodeMap⁻¹ := mul_inv_rev _ _
      _ = H.faceMap.symm * H.nodeMap.symm := by simp [Equiv.Perm.inv_def]
  simp only [oppositeHypermap]
  congr 1
  exact hE.symm

/--
Private: Same as `oppositeHypermap` (same dart double-shot `f`, three map swaps)
E=F.N / N=N-1 / F=F-1 Article by article; N−1/F-1
`Equiv.symm_apply_eq` + dart closed package `PermutesOn.symm_apply_mem`.
-/
private theorem hypermapIsoOpposite {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {H' : Hypermap β} (h : HypermapIso H H') :
    HypermapIso (oppositeHypermap H) (oppositeHypermap H') := by
  obtain ⟨f, hf, hfc⟩ := h
  refine ⟨f, hf, ?_⟩
  intro x hx
  obtain ⟨he, hn, hfa⟩ := hfc x hx
  have hxN : H.nodeMap x ∈ H.darts := H.nodeMap_permutes.apply_mem hx
  obtain ⟨_, _, hfaN⟩ := hfc (H.nodeMap x) hxN
  have hx' : H.nodeMap.symm x ∈ H.darts := H.nodeMap_permutes.symm_apply_mem hx
  have hx'' : H.faceMap.symm x ∈ H.darts := H.faceMap_permutes.symm_apply_mem hx
  obtain ⟨_, hn2, _⟩ := hfc (H.nodeMap.symm x) hx'
  obtain ⟨_, _, hfa2⟩ := hfc (H.faceMap.symm x) hx''
  refine ⟨?_, ?_, ?_⟩
  · show (H'.faceMap * H'.nodeMap) (f x) = f ((H.faceMap * H.nodeMap) x)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hn, hfaN]
  · show H'.nodeMap.symm (f x) = f (H.nodeMap.symm x)
    have h1 : f x = H'.nodeMap (f (H.nodeMap.symm x)) := by
      rw [hn2]; simp
    exact (Equiv.symm_apply_eq H'.nodeMap).mpr h1
  · show H'.faceMap.symm (f x) = f (H.faceMap.symm x)
    have h1 : f x = H'.faceMap (f (H.faceMap.symm x)) := by
      rw [hfa2]; simp
    exact (Equiv.symm_apply_eq H'.faceMap).mpr h1

/--
Interface location: HOL `Asfutbf.iso_opposite_eq` (ASFUTBF.hl).
-/
theorem isoOppositeEq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Hypermap α) (H' : Hypermap β) :
    HypermapIso H H' ↔ HypermapIso (oppositeHypermap H) (oppositeHypermap H') := by
  constructor
  · exact hypermapIsoOpposite
  · intro h
    have h2 : HypermapIso (oppositeHypermap (oppositeHypermap H))
        (oppositeHypermap (oppositeHypermap H')) := hypermapIsoOpposite h
    rw [oppositeHypermapOpposite, oppositeHypermapOpposite] at h2
    exact h2


/-! ## List-Graph Homomorphism and Reverse Conjugation (`ELLLNYZ`) -/

/--
Flyspeck references: `List.rotate 1`.
-/
private theorem ell_rotateOne (l : List ℕ) : l.rotate 1 = l.drop 1 ++ l.take 1 := by
  cases l with
  | nil => simp [List.rotate]
  | cons a t =>
    cases t with
    | nil => simp [List.rotate]
    | cons b s =>
      have hmod : 1 % (s.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [List.rotate, hmod]

/--
Both weights of the dart fall in `L.flatten` (lift single-fired fuel).
-/
private theorem ell_mem_flatten_of_dart {L : fgraph ℕ} {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : d.1 ∈ L.flatten ∧ d.2 ∈ L.flatten := by
  unfold listOfDarts at hd
  obtain ⟨s, hs, hds⟩ := List.mem_flatten.mp hd
  obtain ⟨F, hF, hsF⟩ := List.mem_map.mp hs
  rw [← hsF] at hds
  have hdF : (d.1, d.2) ∈ listPairs F := hds
  obtain ⟨h1, h2⟩ := List.of_mem_zip hdF
  rw [← ell_rotateOne] at h2
  exact ⟨List.mem_flatten.mpr ⟨F, hF, h1⟩, List.mem_flatten.mpr ⟨F, hF, List.mem_rotate.mp h2⟩⟩

/--
The pair-lift is single-shot on the dart set (when single-shot is on the `L.flatten`).
-/
private theorem ell_lift_inj {φ : ℕ → ℕ} {L : fgraph ℕ}
    (hinj : ∀ u ∈ L.flatten, ∀ v ∈ L.flatten, φ u = φ v → u = v)
    {a b : ℕ × ℕ} (ha : a ∈ listOfDarts L) (hb : b ∈ listOfDarts L)
    (h : (φ a.1, φ a.2) = (φ b.1, φ b.2)) : a = b := by
  obtain ⟨ha1, ha2⟩ := ell_mem_flatten_of_dart ha
  obtain ⟨hb1, hb2⟩ := ell_mem_flatten_of_dart hb
  rw [Prod.mk.injEq] at h
  exact Prod.ext (hinj a.1 ha1 b.1 hb1 h.1) (hinj a.2 ha2 b.2 hb2 h.2)

/--
All the pairs in front of you are dart.
-/
private theorem ell_listPairs_sub_darts {L : fgraph ℕ} {F : List ℕ} (hF : F ∈ L) :
    ∀ d ∈ listPairs F, d ∈ listOfDarts L := by
  intro d hd
  exact List.mem_flatten.mpr ⟨listPairs F, List.mem_map.mpr ⟨F, hF, rfl⟩, hd⟩

/--
The rotational unchanged for `prevEl` (general n; summary version of `la7_prevEl_rotOne`).
-/
private theorem ell_prevEl_rotate {l : List (ℕ × ℕ)} (hn : l.Nodup) (n : ℕ) {x : ℕ × ℕ}
    (hx : x ∈ l) : prevEl (l.rotate n) x = prevEl l x := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc prevEl (l.rotate (k + 1)) x
        = prevEl ((l.rotate k).rotate 1) x := by rw [List.rotate_rotate]
      _ = prevEl (l.rotate k) x :=
          TameLp.la7_prevEl_rotOne (List.nodup_rotate.mpr hn) (List.mem_rotate.mpr hx)
      _ = prevEl l x := ih

/--
The rotational unchanged for `nextEl` (general n; summary version of `la7_nextEl_rotOne`).
-/
private theorem ell_nextEl_rotate {l : List (ℕ × ℕ)} (hn : l.Nodup) (n : ℕ) (x : ℕ × ℕ) :
    nextEl (l.rotate n) x = nextEl l x := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc nextEl (l.rotate (k + 1)) x
        = nextEl ((l.rotate k).rotate 1) x := by rw [List.rotate_rotate]
      _ = nextEl (l.rotate k) x :=
          TameLp.la7_nextEl_rotOne (List.nodup_rotate.mpr hn) x
      _ = nextEl l x := ih

/--
`listPairs` and `map` swap (HOL `list_pairs2` map form).
-/
private theorem ell_listPairs_map (g : ℕ → ℕ) (l : List ℕ) :
    listPairs (l.map g) = (listPairs l).map (fun p : ℕ × ℕ => (g p.1, g p.2)) := by
  unfold listPairs
  rw [← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]
  rfl

/--
`listPairs` and `rotate` swapped (keys for cong moving face).
-/
private theorem ell_listPairs_rotate (l : List ℕ) (n : ℕ) :
    listPairs (l.rotate n) = (listPairs l).rotate n := by
  have hlen : l.length = (l.drop 1 ++ l.take 1).length := by simp; omega
  have hfold : listPairs l = List.zipWith Prod.mk l (l.drop 1 ++ l.take 1) :=
    List.zip_eq_zipWith
  calc listPairs (l.rotate n)
      = List.zipWith Prod.mk (l.rotate n) ((l.rotate n).drop 1 ++ (l.rotate n).take 1) :=
        List.zip_eq_zipWith
    _ = List.zipWith Prod.mk (l.rotate n) ((l.rotate n).rotate 1) := by
        rw [ell_rotateOne]
    _ = List.zipWith Prod.mk (l.rotate n) (l.rotate (n + 1)) := by rw [List.rotate_rotate]
    _ = List.zipWith Prod.mk (l.rotate n) ((l.rotate 1).rotate n) := by
        rw [List.rotate_rotate, Nat.add_comm]
    _ = (List.zipWith Prod.mk l (l.rotate 1)).rotate n :=
        (List.zipWith_rotate_distrib Prod.mk l (l.rotate 1) n
          (List.length_rotate l 1).symm).symm
    _ = (List.zipWith Prod.mk l (l.drop 1 ++ l.take 1)).rotate n := by rw [ell_rotateOne l]
    _ = (listPairs l).rotate n := by rw [hfold]

/--
Flyspeck references: `hypermapOfList`.
-/
private theorem ell_edgeMulSelf (L : fgraph ℕ) (hL : GoodList L) :
    (TameLp.hypermapOfList L hL).edgeMap * (TameLp.hypermapOfList L hL).edgeMap = 1 := by
  refine Equiv.Perm.ext fun d => ?_
  by_cases hd : d ∈ (TameLp.hypermapOfList L hL).darts
  · have hmem : eList d ∈ ((TameLp.hypermapOfList L hL).darts : Set (ℕ × ℕ)) := by
      rw [TameLp.darts_hypermapOfList]
      have hd' : d ∈ (↑(TameLp.hypermapOfList L hL).darts : Set (ℕ × ℕ)) := hd
      rw [TameLp.darts_hypermapOfList] at hd'
      exact hL.2.2 d hd'
    rw [Equiv.Perm.mul_apply, TameLp.edgeMap_hypermapOfList L hL hd,
      TameLp.edgeMap_hypermapOfList L hL hmem]
    rfl
  · rw [Equiv.Perm.mul_apply]
    rw [(TameLp.hypermapOfList L hL).edgeMap_permutes d hd]
    rw [(TameLp.hypermapOfList L hL).edgeMap_permutes d hd]
    rfl

/--
Edge for group one of the combined ultramap: `N·F = E`.
-/
private theorem ell_nf_eq_e {α : Type*} [DecidableEq α] (K : Hypermap α)
    (hE : K.edgeMap * K.edgeMap = 1) : K.nodeMap * K.faceMap = K.edgeMap := by
  have h1 : K.edgeMap * (K.nodeMap * K.faceMap) = 1 := by
    rw [← mul_assoc]; exact K.comp_eq_one
  rw [eq_inv_of_mul_eq_one_right h1]
  exact (eq_inv_of_mul_eq_one_right hE).symm

/--
Edge against the combined ultramap 2th class: `F·E = N⁻¹`.
-/
private theorem ell_fe_eq_nsymm {α : Type*} [DecidableEq α] (K : Hypermap α)
    (hE : K.edgeMap * K.edgeMap = 1) : K.faceMap * K.edgeMap = K.nodeMap.symm := by
  have hNF := ell_nf_eq_e K hE
  have hF : K.faceMap = K.nodeMap⁻¹ * K.edgeMap := by
    calc K.faceMap = K.nodeMap⁻¹ * (K.nodeMap * K.faceMap) := (inv_mul_cancel_left _ _).symm
      _ = K.nodeMap⁻¹ * K.edgeMap := by rw [hNF]
  rw [hF, mul_assoc, hE, mul_one]
  rfl

/--
Edge against the combined ultramap class III: `E·N = F⁻¹`.
-/
private theorem ell_en_eq_fsymm {α : Type*} [DecidableEq α] (K : Hypermap α)
    (hE : K.edgeMap * K.edgeMap = 1) : K.edgeMap * K.nodeMap = K.faceMap.symm := by
  have hNF := ell_nf_eq_e K hE
  have hN : K.nodeMap = K.edgeMap * K.faceMap⁻¹ := by
    calc K.nodeMap = K.nodeMap * K.faceMap * K.faceMap⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = K.edgeMap * K.faceMap⁻¹ := by rw [hNF]
  rw [hN, ← mul_assoc, hE, one_mul]
  rfl

/--
Main: Proper Consistency (cross-graph findFace)
Altitude cong matching (`hForw` / `hBack`) + Zoom on `x.flatten`
`Hx ≅ hypermapOfList y`, same function = pair-lift `d ↦ (φ d.1, φ d.2)`.
The core of the node/face exchange: y-side contains the `findFaceDarts_ex_of_self` + `hBack`
Rotation of `(listPairs F).map lift`, followed by `ell_prevEl_rotate` + `la7_prevEl_map`
Two-stage handling back to x (the Lean alternative form for HOL `CONG_hypermap_of_list`).
-/
private theorem ell_isoOfHom (x y : fgraph ℕ) (φ : ℕ → ℕ)
    (hx : GoodList x) (hy : GoodList y)
    (hinj : ∀ u ∈ x.flatten, ∀ v ∈ x.flatten, φ u = φ v → u = v)
    (hForw : ∀ F ∈ x, ∃ F' ∈ y, cong (F.map φ) F')
    (hBack : ∀ F' ∈ y, ∃ F ∈ x, cong (F.map φ) F')
    (Hx : Hypermap (ℕ × ℕ)) (hHx : TameLp.IsHypermapOfListTl x Hx) :
    HypermapIso Hx (TameLp.hypermapOfList y hy) := by
  have hxMem : ∀ d ∈ Hx.darts, d ∈ listOfDarts x := by
    intro d hd
    have h : d ∈ (↑Hx.darts : Set (ℕ × ℕ)) := hd
    rw [hHx.darts_eq] at h
    exact h
  have hyMem : ∀ d ∈ listOfDarts y, d ∈ (TameLp.hypermapOfList y hy).darts := by
    intro d hd
    have h : d ∈ (↑(TameLp.hypermapOfList y hy).darts : Set (ℕ × ℕ)) := by
      rw [TameLp.darts_hypermapOfList]; exact hd
    exact h
  -- Paste Rotation Transport: cong (F. Map <unk>) F' Gives rotation equations to the pair list
  have faceRot : ∀ F ∈ x, ∀ F' ∈ y, cong (F.map φ) F' →
      ∃ n, listPairs F' =
        ((listPairs F).map (fun d : ℕ × ℕ => (φ d.1, φ d.2))).rotate n := by
    intro F hF F' hF' hc
    obtain ⟨n, hn⟩ := hc
    refine ⟨n, ?_⟩
    rw [hn, ell_listPairs_rotate, ell_listPairs_map]
  -- x-dart features in y-dart collections
  have fwdMem : ∀ d ∈ listOfDarts x,
      (φ d.1, φ d.2) ∈ listOfDarts y := by
    intro d hd
    obtain ⟨F, hF, hdF⟩ : ∃ F ∈ x, d ∈ listPairs F := by
      obtain ⟨s, hs, hds⟩ := List.mem_flatten.mp hd
      obtain ⟨F, hF, hsF⟩ := List.mem_map.mp hs
      rw [← hsF] at hds
      exact ⟨F, hF, hds⟩
    obtain ⟨F', hF'y, hc⟩ := hForw F hF
    obtain ⟨n, hn⟩ := faceRot F hF F' hF'y hc
    have hm : (φ d.1, φ d.2) ∈ (listPairs F).map (fun d : ℕ × ℕ => (φ d.1, φ d.2)) :=
      List.mem_map.mpr ⟨d, hdF, rfl⟩
    have h2 : (φ d.1, φ d.2) ∈
        ((listPairs F).map (fun e : ℕ × ℕ => (φ e.1, φ e.2))).rotate n :=
      List.mem_rotate.mpr hm
    rw [← hn] at h2
    exact ell_listPairs_sub_darts hF'y _ h2
  -- The original of y-dart exists
  have bwdMem : ∀ d' ∈ listOfDarts y, ∃ d ∈ listOfDarts x, (φ d.1, φ d.2) = d' := by
    intro d' hd'
    obtain ⟨F', hF'y, hdF'⟩ : ∃ F' ∈ y, d' ∈ listPairs F' := by
      obtain ⟨s, hs, hds⟩ := List.mem_flatten.mp hd'
      obtain ⟨F, hF, hsF⟩ := List.mem_map.mp hs
      rw [← hsF] at hds
      exact ⟨F, hF, hds⟩
    obtain ⟨F, hFx, hc⟩ := hBack F' hF'y
    obtain ⟨n, hn⟩ := faceRot F hFx F' hF'y hc
    rw [hn] at hdF'
    have hm : d' ∈ (listPairs F).map (fun d : ℕ × ℕ => (φ d.1, φ d.2)) :=
      List.mem_rotate.mp hdF'
    obtain ⟨p, hpf, hpl⟩ := List.mem_map.mp hm
    exact ⟨p, ell_listPairs_sub_darts hFx p hpf, hpl⟩
  refine ⟨(fun d => (φ d.1, φ d.2)), ?_, ?_⟩
  · rw [hHx.darts_eq, TameLp.darts_hypermapOfList]
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      exact fwdMem d hd
    · intro a ha b hb heq
      exact ell_lift_inj hinj ha hb heq
    · intro d' hd'
      obtain ⟨d, hd, hEq⟩ := bwdMem d' hd'
      exact ⟨d, hd, hEq⟩
  · intro d hd
    have hdL : d ∈ listOfDarts x := hxMem d hd
    have hdlift : (φ d.1, φ d.2) ∈ listOfDarts y := fwdMem d hdL
    have hself : (φ d.1, φ d.2) ∈ findFaceDarts y (φ d.1, φ d.2) :=
      (TameLp.dart_in_face y (φ d.1, φ d.2)).mpr hdlift
    obtain ⟨F', hF'y, heqF', hmemF'⟩ := TameLp.findFaceDarts_ex_of_self hself
    obtain ⟨F, hFx, hc⟩ := hBack F' hF'y
    obtain ⟨n, hn⟩ := faceRot F hFx F' hF'y hc
    rw [hn] at hmemF'
    have hliftmem : (φ d.1, φ d.2) ∈ (listPairs F).map (fun e : ℕ × ℕ => (φ e.1, φ e.2)) :=
      List.mem_rotate.mp hmemF'
    obtain ⟨p, hpf, hpl⟩ := List.mem_map.mp hliftmem
    have hpd : p = d := ell_lift_inj hinj (ell_listPairs_sub_darts hFx p hpf) hdL hpl
    have hdF : d ∈ listPairs F := by rw [← hpd]; exact hpf
    have hfdx : findFaceDarts x d = listPairs F := by
      have h0 := TameLp.findFaceDarts_eq_of_mem hx.1 hFx hpf
      rw [hpd] at h0
      exact h0
    have hinjF : ∀ u ∈ listPairs F, ∀ v ∈ listPairs F,
        (φ u.1, φ u.2) = (φ v.1, φ v.2) → u = v := fun u hu v hv huv =>
      ell_lift_inj hinj (ell_listPairs_sub_darts hFx u hu) (ell_listPairs_sub_darts hFx v hv) huv
    have hndFF : (listPairs F).Nodup :=
      TameLp.flatten_nodup_mem hx.1 (List.mem_map.mpr ⟨F, hFx, rfl⟩)
    have hnodM : ((listPairs F).map (fun e : ℕ × ℕ => (φ e.1, φ e.2))).Nodup :=
      TameLp.la7_nodup_map_on (l := listPairs F)
        (f := fun e : ℕ × ℕ => (φ e.1, φ e.2)) hinjF hndFF
    refine ⟨?_, ?_, ?_⟩
    · -- edge
      rw [TameLp.edgeMap_hypermapOfList y hy (hyMem _ hdlift), hHx.edgeMap_eq d hd]
      rfl
    · -- node
      rw [TameLp.nodeMap_hypermapOfList y hy (hyMem _ hdlift), hHx.nodeMap_eq d hd]
      show nList y (φ d.1, φ d.2) = (fun e : ℕ × ℕ => (φ e.1, φ e.2)) (nList x d)
      unfold nList
      rw [heqF', hn, ell_prevEl_rotate hnodM n hliftmem,
        TameLp.la7_prevEl_map (f := fun e : ℕ × ℕ => (φ e.1, φ e.2)) hinjF hdF, hfdx]
      rfl
    · -- face
      rw [TameLp.faceMap_hypermapOfList y hy (hyMem _ hdlift), hHx.faceMap_eq d hd]
      show fList y (φ d.1, φ d.2) = (fun e : ℕ × ℕ => (φ e.1, φ e.2)) (fList x d)
      unfold fList
      rw [heqF', hn, ell_nextEl_rotate hnodM n (φ d.1, φ d.2),
        TameLp.la7_nextEl_map (f := fun e : ℕ × ℕ => (φ e.1, φ e.2)) hinjF hdF, hfdx]

/--
Personal: `HypermapIso` (composed of two components, witness of `g ∘ f`).
-/
private theorem ell_isoTrans {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A : Hypermap α} {B : Hypermap β} {C : Hypermap γ}
    (h1 : HypermapIso A B) (h2 : HypermapIso B C) : HypermapIso A C := by
  obtain ⟨f, hbij, hcom⟩ := h1
  obtain ⟨g, hbij', hcom'⟩ := h2
  refine ⟨g ∘ f, Set.BijOn.comp hbij' hbij, ?_⟩
  intro x hx
  obtain ⟨he, hn, hfa⟩ := hcom x hx
  have hfx : f x ∈ B.darts := hbij.1 hx
  obtain ⟨he', hn', hfa'⟩ := hcom' (f x) hfx
  refine ⟨?_, ?_, ?_⟩
  · show C.edgeMap (g (f x)) = g (f (A.edgeMap x))
    rw [he', he]
  · show C.nodeMap (g (f x)) = g (f (A.nodeMap x))
    rw [hn', hn]
  · show C.faceMap (g (f x)) = g (f (A.faceMap x))
    rw [hfa', hfa]

/--
Private: REVERSE Co-eds - `H_y' ≅ opposite H_y`, witness to `nodeMap.symm`.
Flyspeck references: `N·F = E`, `F·E = N⁻¹`, `F⁻¹·N⁻¹ = E`.
-/
private theorem ell_reverseIso (y : fgraph ℕ) (hy : GoodList y) :
    HypermapIso (TameLp.hypermapOfList (y.map List.reverse) (TameLp.la7_goodList_reverse y hy))
      (oppositeHypermap (TameLp.hypermapOfList y hy)) := by
  have hgood' : GoodList (y.map List.reverse) := TameLp.la7_goodList_reverse y hy
  have hE := ell_edgeMulSelf y hy
  have hNF : ∀ z : ℕ × ℕ, (TameLp.hypermapOfList y hy).nodeMap ((TameLp.hypermapOfList y hy).faceMap
    z)
      = (TameLp.hypermapOfList y hy).edgeMap z := by
    intro z
    have := congrArg (fun q : Equiv.Perm (ℕ × ℕ) => q z) (ell_nf_eq_e _ hE)
    rw [Equiv.Perm.mul_apply] at this
    exact this
  have hFE : ∀ z : ℕ × ℕ, (TameLp.hypermapOfList y hy).faceMap ((TameLp.hypermapOfList y hy).edgeMap
    z)
      = (TameLp.hypermapOfList y hy).nodeMap.symm z := by
    intro z
    have := congrArg (fun q : Equiv.Perm (ℕ × ℕ) => q z) (ell_fe_eq_nsymm _ hE)
    rw [Equiv.Perm.mul_apply] at this
    exact this
  have hFsN : ∀ z : ℕ × ℕ,
      (TameLp.hypermapOfList y hy).faceMap.symm ((TameLp.hypermapOfList y hy).nodeMap.symm z)
      = (TameLp.hypermapOfList y hy).edgeMap z := by
    intro z
    have h1 := ell_nf_eq_e (TameLp.hypermapOfList y hy) hE
    have hEE : (TameLp.hypermapOfList y hy).edgeMap = (TameLp.hypermapOfList y hy).edgeMap.symm :=
      eq_inv_of_mul_eq_one_right hE
    have h2 : (TameLp.hypermapOfList y hy).faceMap⁻¹ * (TameLp.hypermapOfList y hy).nodeMap⁻¹
        = (TameLp.hypermapOfList y hy).edgeMap := by
      calc (TameLp.hypermapOfList y hy).faceMap⁻¹ * (TameLp.hypermapOfList y hy).nodeMap⁻¹
          = ((TameLp.hypermapOfList y hy).nodeMap * (TameLp.hypermapOfList y hy).faceMap)⁻¹ :=
            (mul_inv_rev _ _).symm
        _ = (TameLp.hypermapOfList y hy).edgeMap⁻¹ := by rw [h1]
        _ = (TameLp.hypermapOfList y hy).edgeMap := hEE.symm
    have := congrArg (fun q : Equiv.Perm (ℕ × ℕ) => q z) h2
    rw [Equiv.Perm.mul_apply] at this
    exact this
  refine ⟨(TameLp.hypermapOfList y hy).nodeMap.symm, ?_, ?_⟩
  · rw [TameLp.darts_hypermapOfList_reverse y hy]
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      exact (TameLp.hypermapOfList y hy).nodeMap_permutes.symm_apply_mem hd
    · intro a _ b _ heq
      exact Equiv.injective _ heq
    · intro y' hy'
      exact ⟨(TameLp.hypermapOfList y hy).nodeMap y',
        (TameLp.hypermapOfList y hy).nodeMap_permutes.apply_mem hy',
        Equiv.symm_apply_apply _ _⟩
  · intro u hu
    have huD : u ∈ (↑(TameLp.hypermapOfList y hy).darts : Set (ℕ × ℕ)) := by
      rw [← TameLp.darts_hypermapOfList_reverse y hy]; exact hu
    have huL : u ∈ listOfDarts y := by
      rw [TameLp.darts_hypermapOfList] at huD; exact huD
    have hEu : eList u ∈ (↑(TameLp.hypermapOfList y hy).darts : Set (ℕ × ℕ)) := by
      rw [TameLp.darts_hypermapOfList]; exact hy.2.2 u huL
    have hspecE : (TameLp.hypermapOfList y hy).edgeMap u = eList u :=
      TameLp.edgeMap_hypermapOfList y hy huD
    have hspecEu : (TameLp.hypermapOfList y hy).edgeMap (eList u) = eList (eList u) :=
      TameLp.edgeMap_hypermapOfList y hy hEu
    have hspecNu : (TameLp.hypermapOfList y hy).nodeMap (eList u) = nList y (eList u) :=
      TameLp.nodeMap_hypermapOfList y hy hEu
    have hspecF : (TameLp.hypermapOfList y hy).faceMap u = fList y u :=
      TameLp.faceMap_hypermapOfList y hy huD
    have hspecE' : (TameLp.hypermapOfList (y.map List.reverse) hgood').edgeMap u = eList u :=
      TameLp.edgeMap_hypermapOfList (y.map List.reverse) hgood' hu
    have hspecN' : (TameLp.hypermapOfList (y.map List.reverse) hgood').nodeMap u
        = nList (y.map List.reverse) u :=
      TameLp.nodeMap_hypermapOfList (y.map List.reverse) hgood' hu
    have hspecF' : (TameLp.hypermapOfList (y.map List.reverse) hgood').faceMap u
        = fList (y.map List.reverse) u :=
      TameLp.faceMap_hypermapOfList (y.map List.reverse) hgood' hu
    have hFEu : (TameLp.hypermapOfList y hy).faceMap (eList u)
        = (TameLp.hypermapOfList y hy).nodeMap.symm u := by
      have h1 := hFE u
      rw [hspecE] at h1
      exact h1
    have hN'u : (TameLp.hypermapOfList (y.map List.reverse) hgood').nodeMap u
        = (TameLp.hypermapOfList y hy).nodeMap.symm u := by
      rw [show (TameLp.hypermapOfList (y.map List.reverse) hgood').nodeMap u
          = (TameLp.hypermapOfList (y.map List.reverse) hgood').nodeMap (eList (eList u)) from rfl,
        TameLp.nodeMap_hypermapOfList_reverse y hy (d := eList u) hEu]
      exact hFEu
    have hF'u : (TameLp.hypermapOfList (y.map List.reverse) hgood').faceMap u
        = (TameLp.hypermapOfList y hy).nodeMap (eList u) := by
      rw [show (TameLp.hypermapOfList (y.map List.reverse) hgood').faceMap u
          = (TameLp.hypermapOfList (y.map List.reverse) hgood').faceMap (eList (eList u)) from rfl,
        TameLp.faceMap_hypermapOfList_reverse y hy (d := eList u) hEu]
    have hF'u' : fList (y.map List.reverse) u = (TameLp.hypermapOfList y hy).nodeMap (eList u) :=
      hspecF'.symm.trans hF'u
    refine ⟨?_, ?_, ?_⟩
    · -- edge
      rw [show (oppositeHypermap (TameLp.hypermapOfList y hy)).edgeMap
          = (TameLp.hypermapOfList y hy).faceMap * (TameLp.hypermapOfList y hy).nodeMap from rfl,
        Equiv.Perm.mul_apply, Equiv.apply_symm_apply, hspecF, hspecE']
      rw [← hFE (eList u), hspecEu, ← hspecF]
      rfl
    · -- node
      rw [show (oppositeHypermap (TameLp.hypermapOfList y hy)).nodeMap
          = (TameLp.hypermapOfList y hy).nodeMap.symm from rfl, hN'u]
    · -- face
      rw [show (oppositeHypermap (TameLp.hypermapOfList y hy)).faceMap
          = (TameLp.hypermapOfList y hy).faceMap.symm from rfl, hspecF', hF'u',
        Equiv.symm_apply_apply, ← hspecE]
      exact hFsN u

/--
** Interface <unk> Truth certificate (2026-10-12 A7 certificate lane)**: HOL `Elllnyz.ELLLNYZ`
(ELLLNYZ.hl:548-587) — Mirror resolution, which must be maintained on the spinal bridge
(case6-spine.md §5).
`hypermap_of_list y` side is the active output. Two: proper =
Flyspeck references: `good_list_iso_fgraph_proper`, `n_list`, `f_list`.
This document `ell_isoOfHom`; a `CONG_hypermap_of_list` font equation on the Lean side that does not
require HOL -
Consisting witness pair-lift direct construction; improper = iso switch to `MAP REVERSE y`
(`ell_isoOfHom` for y') + `hypermap_of_list_reverse`'s eList-cosmetic
(This document `ell_reverseIso`: REVERSE beam + three dots group) +
`iso_opposite_adjoint`(= `hypermapIsoOpposite` + `oppositeHypermapOpposite`,
§ 2c.4 of this document).
-/
theorem elllnyz (x y : fgraph ℕ) (hx : GoodList x) (hy : GoodList y)
    (hiso : iso_fgraph x y) (Hx : Hypermap (ℕ × ℕ)) (hHx : IsHypermapOfList x Hx) :
    ∃ Hy : Hypermap (ℕ × ℕ), IsHypermapOfList y Hy ∧
      (HypermapIso Hx Hy ∨ HypermapIso (oppositeHypermap Hx) Hy) := by
  obtain ⟨φ, hφ⟩ := hiso
  unfold is_iso is_Iso at hφ
  rcases hφ with hpr | himp
  · -- Proper Expenditure
    obtain ⟨hhom, hinjOn⟩ := hpr
    have hflat : (⋃ F ∈ {F | F ∈ x}, {v | v ∈ F}) = {u | u ∈ x.flatten} := by
      ext u
      constructor
      · intro hu
        obtain ⟨F, hFx, huF⟩ := Set.mem_iUnion₂.mp hu
        exact List.mem_flatten.mpr ⟨F, hFx, huF⟩
      · intro hu
        obtain ⟨F, hFx, huF⟩ := List.mem_flatten.mp hu
        exact Set.mem_iUnion₂.mpr ⟨F, hFx, huF⟩
    have hinj : ∀ u ∈ x.flatten, ∀ v ∈ x.flatten, φ u = φ v → u = v := by
      intro u hu v hv huv
      exact hinjOn (by rw [hflat]; exact hu) (by rw [hflat]; exact hv) huv
    refine ⟨TameLp.hypermapOfList y hy,
      ⟨(TameLp.hypermapOfList_isHypermapOfListTl y hy).darts_eq,
        (TameLp.hypermapOfList_isHypermapOfListTl y hy).edgeMap_eq,
        (TameLp.hypermapOfList_isHypermapOfListTl y hy).nodeMap_eq,
        (TameLp.hypermapOfList_isHypermapOfListTl y hy).faceMap_eq⟩,
      Or.inl (ell_isoOfHom x y φ hx hy hinj hhom.1 hhom.2 Hx
        ⟨hHx.darts_eq, hHx.edgeMap_eq, hHx.nodeMap_eq, hHx.faceMap_eq⟩)⟩
  · -- improper expenditure
    obtain ⟨hhom, hinjOn⟩ := himp
    rw [← set_map_reverse y] at hhom
    have hy' : GoodList (y.map List.reverse) := TameLp.la7_goodList_reverse y hy
    have hflat : (⋃ F ∈ {F | F ∈ x}, {v | v ∈ F}) = {u | u ∈ x.flatten} := by
      ext u
      constructor
      · intro hu
        obtain ⟨F, hFx, huF⟩ := Set.mem_iUnion₂.mp hu
        exact List.mem_flatten.mpr ⟨F, hFx, huF⟩
      · intro hu
        obtain ⟨F, hFx, huF⟩ := List.mem_flatten.mp hu
        exact Set.mem_iUnion₂.mpr ⟨F, hFx, huF⟩
    have hinj : ∀ u ∈ x.flatten, ∀ v ∈ x.flatten, φ u = φ v → u = v := by
      intro u hu v hv huv
      exact hinjOn (by rw [hflat]; exact hu) (by rw [hflat]; exact hv) huv
    have hHxTl : TameLp.IsHypermapOfListTl x Hx :=
      ⟨hHx.darts_eq, hHx.edgeMap_eq, hHx.nodeMap_eq, hHx.faceMap_eq⟩
    have comp := ell_isoTrans
      (ell_isoOfHom x (y.map List.reverse) φ hx hy' hinj hhom.1 hhom.2 Hx hHxTl)
      (ell_reverseIso y hy)
    have conv := hypermapIsoOpposite comp
    refine ⟨TameLp.hypermapOfList y hy,
      ⟨(TameLp.hypermapOfList_isHypermapOfListTl y hy).darts_eq,
        (TameLp.hypermapOfList_isHypermapOfListTl y hy).edgeMap_eq,
        (TameLp.hypermapOfList_isHypermapOfListTl y hy).nodeMap_eq,
        (TameLp.hypermapOfList_isHypermapOfListTl y hy).faceMap_eq⟩,
      Or.inr ?_⟩
    rw [oppositeHypermapOpposite] at conv
    exact conv


end Kepler.Assembly
end

/-! ### Section: `NegationMirror` -/
section
/-!
# Spatial Negation Symmetry (`hypermapOfFanNeg` & `contraveningNegative`)

Proves Flyspeck `ASFUTBF` (`ASFUTBF.hl:182-1007`): spatial reflection
`v ↦ -v` in `ℝ³` preserves `Contravening` (`contraveningNegative`) and
conjugates `hypermapOfFan` to `oppositeHypermap` (`hypermapOfFanNeg`).
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

private abbrev negV (V : Set V3) : Set V3 := (fun v : V3 => -v) '' V
private abbrev negE (E : Set (Set V3)) : Set (Set V3) :=
  (fun e : Set V3 => (fun u : V3 => -u) '' e) '' E

private theorem negInj3 {a b : V3} (h : -a = -b) : a = b := neg_injective h

private theorem image_neg_eq_iff {s t : Set V3} :
    negV s = t ↔ s = negV t := by
  constructor <;> rintro rfl <;> ext x <;> simp [negV]

private theorem mem_negE_pair_iff {v w : V3} {E : Set (Set V3)} :
    ({-v, -w} : Set V3) ∈ negE E ↔ ({v, w} : Set V3) ∈ E := by
  constructor
  · rintro ⟨e, he, hEq⟩
    have : e = {v, w} := by rw [image_neg_eq_iff.mp hEq]; simp [negV]
    rwa [← this]
  · exact fun he => ⟨{v, w}, he, by simp⟩

private theorem packingNegative {V : Set V3} (h : Packing V) : Packing (negV V) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hlt
  rw [h v hv u hu (by simpa [dist_comm] using hlt)]

private theorem ballAnnulusNegative {V : Set V3} (h : V ⊆ ballAnnulus) :
    negV V ⊆ ballAnnulus := by
  rintro _ ⟨v, hv, rfl⟩
  have := h hv
  simpa only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right, norm_neg] using this

private theorem edgeSetNegative {V : Set V3} {P : ℝ → Prop} :
    {e : Set V3 | ∃ u w, e = {u, w} ∧ u ∈ negV V ∧ w ∈ negV V ∧ u ≠ w ∧ P (dist u w)} =
      negE {e : Set V3 | ∃ u w, e = {u, w} ∧ u ∈ V ∧ w ∈ V ∧ u ≠ w ∧ P (dist u w)} := by
  ext e; constructor
  · rintro ⟨_, _, rfl, ⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩, hne, hp⟩
    exact ⟨{u, w}, ⟨u, w, rfl, hu, hw, by simpa using hne, by simpa using hp⟩, by simp⟩
  · rintro ⟨_, ⟨u, w, rfl, hu, hw, hne, hp⟩, rfl⟩
    exact ⟨-u, -w, by simp, ⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩, by simpa using hne, by simpa using hp⟩

private theorem estdNegative (V : Set V3) : ESTD (negV V) = negE (ESTD V) :=
  edgeSetNegative (P := fun r => r ≤ 2 * h0)

private theorem ectcNegative (V : Set V3) : ECTC (negV V) = negE (ECTC V) :=
  edgeSetNegative (P := fun r => r = 2)

private theorem scriptLNegative (V : Set V3) : scriptL (negV V) = scriptL V := by
  by_cases hV : V.Finite
  · have him : (negV V).Finite := hV.image _
    simp only [scriptL, him, hV, ↓reduceDIte]
    rw [Set.Finite.toFinset_image _ hV him,
      Finset.sum_image (f := fun v : V3 => lmfun (‖v‖ / 2)) (fun _ _ _ _ h => neg_injective h)]
    exact Finset.sum_congr rfl fun _ _ => by simp only [norm_neg]
  · have hnot : ¬ (negV V).Finite := fun him =>
      hV ((him.preimage fun _ _ _ _ h => neg_injective h).subset (Set.subset_preimage_image _ V))
    simp only [scriptL, hnot, hV, ↓reduceDIte]

private theorem on3Mirror {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3) :
    Orthonormal3 (-e1) e2 (-e3) := by
  obtain ⟨h11, h22, h33, h12, h13, h23, hc⟩ := he
  refine ⟨by simpa [neg_dotProduct, dotProduct_neg] using h11, h22,
    by simpa [neg_dotProduct, dotProduct_neg] using h33,
    by simpa [neg_dotProduct] using h12,
    by simpa [neg_dotProduct, dotProduct_neg] using h13,
    by simpa [dotProduct_neg] using h23, ?_⟩
  have hcr : crossProduct ((-e1 : V3) : Fin 3 → ℝ) (e2 : Fin 3 → ℝ) =
      -(crossProduct (e1 : Fin 3 → ℝ) (e2 : Fin 3 → ℝ)) := by
    funext i; fin_cases i <;> simp [cross_apply]
  rw [hcr, show ((-e3 : V3) : Fin 3 → ℝ) = -(e3 : Fin 3 → ℝ) from rfl,
    neg_dotProduct, dotProduct_neg, neg_neg]
  exact hc

private theorem collinear3_zero_neg {a b : V3} :
    Collinear3 0 a b ↔ Collinear3 0 (-a) (-b) := by
  by_cases ha : a = 0
  · subst ha; simp only [neg_zero]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq
    rfl⟩
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (neg_ne_zero.mpr ha)]
    exact exists_congr fun c => by simp [smul_neg]

private theorem mirrorRep (e1 e2 u t : V3) (α β h : ℝ)
    (hrep : u - 0 = (α * Real.cos β) • (-e1) + (α * Real.sin β) • e2 + h • (t - 0)) :
    -u - 0 = (α * Real.cos (-β)) • e1 + (α * Real.sin (-β)) • e2 + h • (-t - 0) := by
  have key : (-u : V3) - 0 = -((α * Real.cos β) • (-e1) + (α * Real.sin β) • e2 + h • (t - 0)) := by
    simpa using congrArg Neg.neg hrep
  rw [Real.cos_neg, Real.sin_neg, key]; simp [neg_smul, smul_neg, mul_neg]; abel

private theorem azimSpecNeg {v w1 w2 : V3} {θ : ℝ}
    (hsp : AzimSpec 0 v w2 w1 θ) : AzimSpec 0 (-v) (-w1) (-w2) θ := by
  obtain ⟨hb1, hb2, hh1, hh2, hbody⟩ := hsp
  refine ⟨hb1, hb2, hh2, hh1, fun e1 e2 e3 he hax hvn => ?_⟩
  have haxv : (v - 0 : V3) = dist v 0 • (-e3) := by
    have := congrArg Neg.neg hax
    simpa [dist_eq_norm, smul_neg] using this
  obtain ⟨ψ, rA, rB, hw2rep, hw1rep, hposA', hposB'⟩ :=
    hbody (-e1) e2 (-e3) (on3Mirror he) haxv (fun h => hvn (by simp [h]))
  refine ⟨-(ψ + θ), rB, rA, mirrorRep e1 e2 w1 v rB (ψ + θ) hh2 hw1rep, ?_, hposB', hposA'⟩
  have hring : -(ψ + θ) + θ = -ψ := by ring
  rw [hring]; exact mirrorRep e1 e2 w2 v rA ψ hh1 hw2rep

private theorem azimMirror {v w1 w2 : V3} (h1 : ¬ Collinear3 0 v w1) (h2 : ¬ Collinear3 0 v w2) :
    azim 0 (-v) (-w1) (-w2) = azim 0 v w2 w1 := by
  have hn1 : ¬ Collinear3 0 (-v) (-w1) := fun hc => h1 (collinear3_zero_neg.mpr hc)
  have hn2 : ¬ Collinear3 0 (-v) (-w2) := fun hc => h2 (collinear3_zero_neg.mpr hc)
  obtain ⟨θ₀, hθ₀spec⟩ := azimSpec_exists h2 h1
  rw [azim_eq_of_spec h2 h1 hθ₀spec]
  exact azim_eq_of_spec hn1 hn2 (azimSpecNeg hθ₀spec)

private theorem setOfEdgeNegEq (v : V3) (V : Set V3) (E : Set (Set V3)) :
    setOfEdge (-v) (negV V) (negE E) = negV (setOfEdge v V E) := by
  ext u; constructor
  · rintro ⟨hE, ⟨z, hzV, rfl⟩⟩
    exact ⟨z, ⟨mem_negE_pair_iff.mp hE, hzV⟩, rfl⟩
  · rintro ⟨z, ⟨hzE, hzV⟩, rfl⟩
    exact ⟨mem_negE_pair_iff.mpr hzE, ⟨z, hzV, rfl⟩⟩

private theorem dartOfFanNegMem {V : Set V3} {E : Set (Set V3)}
    {d : V3 × V3} (hd : d ∈ dartOfFan (negV V) (negE E)) :
    ∃ a b : V3, d = (-a, -b) ∧ (a, b) ∈ dartOfFan V E := by
  simp only [dartOfFan, dart1OfFan, Set.mem_union, Set.mem_ofPred_eq] at hd
  rcases hd with ⟨hab, ⟨v₀, hv₀V, hv₀d⟩, hsoe⟩ | hd1
  · refine ⟨v₀, v₀, Prod.ext hv₀d.symm (hab.symm.trans hv₀d.symm), Or.inl ⟨rfl, hv₀V, ?_⟩⟩
    rw [← hv₀d, setOfEdgeNegEq] at hsoe
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have : -x ∈ (∅ : Set V3) := hsoe ▸ ⟨x, hx, rfl⟩; exact this
  · refine ⟨-d.1, -d.2, by simp, Or.inr ?_⟩
    exact mem_negE_pair_iff.mp (by simpa only [neg_neg] using hd1)

private theorem azimDartNegLt {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E) (hfan' : FAN 0 (negV V) (negE E))
    (hsur : surroundedNode V E v) (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart (negV V) (negE E) (-v, -w) < Real.pi := by
  have he : {v, w} ∈ E := hd
  have hwv : v ≠ w := edge_ne_of_fan hfan he
  have hwE : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp he
  have hbound : azimDart V E (v, w) < Real.pi := hsur (v, w) (Or.inr hd) rfl
  simp only [azimDart, Fan.azimFan, hwv, ↓reduceIte] at hbound
  by_cases hnc : 1 < (setOfEdge v V E).ncard
  · have hivs := INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan
    set z₀ := inverse1SigmaFan 0 V E v w
    have hz₀edge : {v, z₀} ∈ E := hivs.1 w he
    have hz₀mem : z₀ ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v _ hfan).mp hz₀edge
    have hz₀sig : sigmaFan 0 V E v z₀ = w := hivs.2.1 w he
    have hz₀w : z₀ ≠ w := fun hz => (SIGMA_FAN (by intro h; simp [h] at hnc) hfan hwE).2.1 (hz ▸
      hz₀sig)
    have hboundz : azimDart V E (v, z₀) < Real.pi := hsur _ (Or.inr hz₀edge) rfl
    simp only [azimDart, Fan.azimFan, edge_ne_of_fan hfan hz₀edge, hnc, ↓reduceIte, hz₀sig] at
      hboundz
    have hnc' : 1 < (setOfEdge (-v) (negV V) (negE E)).ncard := by
      rw [setOfEdgeNegEq, Set.InjOn.ncard_image (fun _ _ _ _ h => negInj3 h)]; exact hnc
    have hW' : -w ∈ setOfEdge (-v) (negV V) (negE E) := setOfEdgeNegEq v V E ▸ ⟨w, hwE, rfl⟩
    have hZ' : -z₀ ∈ setOfEdge (-v) (negV V) (negE E) := setOfEdgeNegEq v V E ▸ ⟨z₀, hz₀mem, rfl⟩
    obtain ⟨-, -, hψ₃⟩ := SIGMA_FAN (by intro h; rw [h] at hnc'; simp at hnc') hfan' hW'
    have hne' : (-v : V3) ≠ -w := fun h => hwv (negInj3 h)
    simp only [azimDart, Fan.azimFan, hne', hnc', gt_iff_lt, ↓reduceIte]
    have hmin := hψ₃ (-z₀) hZ' (fun h => hz₀w (negInj3 h))
    rw [azimMirror (fan_not_collinear hfan he) (fan_not_collinear hfan hz₀edge)] at hmin
    exact lt_of_le_of_lt hmin hboundz
  · simp only [hnc, ↓reduceIte] at hbound; linarith [Real.pi_pos]

private theorem surroundedNodeImageNeg {V : Set V3} {E : Set (Set V3)} {v : V3}
    (hfan : FAN 0 V E) (hfan' : FAN 0 (negV V) (negE E)) (hsur : surroundedNode V E v) :
    surroundedNode (negV V) (negE E) (-v) := by
  intro d hd hdu
  obtain ⟨a, b, rfl, hd₀⟩ := dartOfFanNegMem hd
  obtain rfl : v = a := (negInj3 hdu).symm
  rcases hd₀ with ⟨hab, hvb, hsoe⟩ | hd1
  · obtain rfl : b = v := hab.symm
    have hcontra : azimDart V E (b, b) < Real.pi := hsur (b, b) (Or.inl ⟨rfl, hvb, hsoe⟩) rfl
    simp only [azimDart, ↓reduceIte] at hcontra; linarith [Real.pi_pos]
  · exact azimDartNegLt hfan hfan' hsur hd1

private theorem memDartsHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    d ∈ (hypermapOfFan x V E hfan).darts ↔ d ∈ dart1OfFan V E := by
  rw [← Finset.mem_coe, show (↑(hypermapOfFan x V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E
    from
    (finite_dart1_fan hfan).coe_toFinset]

private theorem evalEdgeHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).edgeMap d = (d.2, d.1) := by
  have hmem : d ∈ (↑(finite_dart1_fan hfan).toFinset : Set (V3 × V3)) := by
    rwa [(finite_dart1_fan hfan).coe_toFinset]
  unfold hypermapOfFan; dsimp only; rw [apply_extendPerm_of_mem hmem]; rfl

private theorem evalNodeHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).nodeMap d = (d.1, sigmaFan x V E d.1 d.2) := by
  have hmem : d ∈ (↑(finite_dart1_fan hfan).toFinset : Set (V3 × V3)) := by
    rwa [(finite_dart1_fan hfan).coe_toFinset]
  unfold hypermapOfFan; dsimp only; rw [apply_extendPerm_of_mem hmem]; rfl

private theorem evalFaceHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap d = (d.2, inverse1SigmaFan x V E d.2 d.1) := by
  have hmem : d ∈ (↑(finite_dart1_fan hfan).toFinset : Set (V3 × V3)) := by
    rwa [(finite_dart1_fan hfan).coe_toFinset]
  unfold hypermapOfFan; dsimp only; rw [apply_extendPerm_of_mem hmem]
  show (d.2, inverseSigmaFan x V E d.2 d.1) = _
  rw [inverse_sigma_fan_eq_inverse1 hfan (Set.pair_comm d.1 d.2 ▸ hd)]

private theorem evalNodeSymmHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).nodeMap.symm d = (d.1, inverse1SigmaFan x V E d.1 d.2) := by
  rw [Equiv.symm_apply_eq,
    evalNodeHypermapOfFan hfan ((INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := d.1) hfan).1
      d.2 hd)]
  exact Prod.ext rfl ((INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := d.1) hfan).2.1 d.2
    hd).symm

private theorem evalFaceSymmHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap.symm d = (sigmaFan x V E d.1 d.2, d.1) := by
  rw [Equiv.symm_apply_eq]
  have hsoe2 := sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan x V E d.1 d.2 hfan).mp hd)
  have hmem : (sigmaFan x V E d.1 d.2, d.1) ∈ dart1OfFan V E := by
    show ({sigmaFan x V E d.1 d.2, d.1} : Set V3) ∈ E
    rw [Set.pair_comm]
    exact (properties_of_setOfEdge_fan x V E d.1 _ hfan).mpr hsoe2
  rw [evalFaceHypermapOfFan hfan hmem]
  exact Prod.ext rfl ((INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := d.1) hfan).2.2 d.2
    hd).symm

private theorem azimPredLe {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hw : ({v, w} : Set V3) ∈ E) :
    ∀ z ∈ setOfEdge v V E, z ≠ w →
      azim 0 v (inverse1SigmaFan 0 V E v w) w ≤ azim 0 v z w := by
  set p := inverse1SigmaFan 0 V E v w
  have hSw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hw
  have hinv := INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan
  have hpE : {v, p} ∈ E := hinv.1 w hw
  have hSp : p ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v _ hfan).mp hpE
  have hσp : sigmaFan 0 V E v p = w := hinv.2.1 w hw
  by_cases hpw : p = w
  · intro z _ _; rw [hpw, azim_self]; exact azim_nonneg 0 v z w
  · have hSne : ∀ y : V3, setOfEdge v V E ≠ {y} := fun y hEq =>
      hpw ((Set.mem_singleton_iff.mp (hEq ▸ hSp)).trans (Set.mem_singleton_iff.mp (hEq ▸ hSw)).symm)
    have hδ : ∀ y ∈ setOfEdge v V E, 0 < azim 0 v y (sigmaFan 0 V E v y) := fun y hy => by
      have hyE := (properties_of_setOfEdge_fan 0 V E v y hfan).mpr hy
      have hσyE := (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr (sigma_fan_in_setOfEdge hfan hy)
      exact lt_of_le_of_ne (azim_nonneg _ _ _ _) fun h0 =>
        (SIGMA_FAN (hSne y) hfan hy).2.1 (unique_azim0_point_fan hfan hyE hσyE h0.symm).symm
    have hstep : ∀ y ∈ setOfEdge v V E, y ≠ w →
        azim 0 v y w = azim 0 v y (sigmaFan 0 V E v y) + azim 0 v (sigmaFan 0 V E v y) w :=
      fun y hy hyw => sum2_azim_fan hfan
        ((properties_of_setOfEdge_fan 0 V E v y hfan).mpr hy)
        ((properties_of_setOfEdge_fan 0 V E v _ hfan).mpr (sigma_fan_in_setOfEdge hfan hy))
        hw ((SIGMA_FAN (hSne y) hfan hy).2.2 w hSw hyw.symm)
    intro z₀ hz₀S hz₀w; by_contra hcon; rw [not_le] at hcon
    set T : Set V3 := {z | z ∈ setOfEdge v V E ∧ z ≠ w ∧ azim 0 v z w < azim 0 v p w}
    have hσT : ∀ z ∈ T, sigmaFan 0 V E v z ∈ T := fun z hz => by
      refine ⟨sigma_fan_in_setOfEdge hfan hz.1, fun he => ?_, ?_⟩
      · have hzp : z = p := mono_sigma_fan hfan hz.1 hSp (he.trans hσp.symm)
        exact lt_irrefl _ (hzp ▸ hz.2.2)
      · linarith [hstep z hz.1 hz.2.1, hδ z hz.1, hz.2.2]
    have hchainT : ∀ k : ℕ, (sigmaFan 0 V E v)^[k] z₀ ∈ T := fun k => by
      induction k with
      | zero => exact ⟨hz₀S, hz₀w, hcon⟩
      | succ m ih => rw [Function.iterate_succ_apply']; exact hσT _ ih
    have hanti : StrictAnti (fun k : ℕ => azim 0 v ((sigmaFan 0 V E v)^[k] z₀) w) :=
      strictAnti_nat_of_succ_lt fun k => by
        rw [Function.iterate_succ_apply']
        linarith [hstep _ (hchainT k).1 (hchainT k).2.1, hδ _ (hchainT k).1]
    have hinj : Function.Injective (fun k : ℕ => (sigmaFan 0 V E v)^[k] z₀) :=
      fun _ _ h => hanti.injective (congrArg (fun x => azim 0 v x w) h)
    have hTsub : T ⊆ setOfEdge v V E := fun _ hz => hz.1
    exact (Set.infinite_range_of_injective hinj)
      (((remark_finite_fan1 v V E hfan.2.2.1.1).subset hTsub).subset
        (Set.range_subset_iff.mpr hchainT))

private theorem sigmaFanNeg {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E) (hfan' : FAN 0 (negV V) (negE E)) (hw : ({v, w} : Set V3) ∈ E) :
    sigmaFan 0 (negV V) (negE E) (-v) (-w) = -(inverse1SigmaFan 0 V E v w) := by
  set σ' := sigmaFan 0 (negV V) (negE E) (-v) (-w) with hσ'def
  have hSw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hw
  have hinv := INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan
  have hpE : {v, inverse1SigmaFan 0 V E v w} ∈ E := hinv.1 w hw
  have hSp : inverse1SigmaFan 0 V E v w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v _ hfan).mp hpE
  have hS'mem : ∀ z ∈ setOfEdge v V E, -z ∈ setOfEdge (-v) (negV V) (negE E) :=
    fun z hz => setOfEdgeNegEq v V E ▸ ⟨z, hz, rfl⟩
  by_cases hSing : setOfEdge v V E = {w}
  · have hpw : inverse1SigmaFan 0 V E v w = w := Set.mem_singleton_iff.mp (hSing ▸ hSp)
    have hS'eq : setOfEdge (-v) (negV V) (negE E) = {-w} := by
      rw [setOfEdgeNegEq, hSing]; simp [negV]
    rw [hpw, show σ' = -w by simp only [hσ'def, sigmaFan, hS'eq, ↓reduceIte]]
  · have hwp : w ≠ inverse1SigmaFan 0 V E v w := fun he =>
      (SIGMA_FAN hSing hfan hSw).2.1 (by rw [he, hinv.2.1 w hw]; exact he)
    have hne' : setOfEdge (-v) (negV V) (negE E) ≠ {-w} := fun heq =>
      hSing (Set.eq_singleton_iff_unique_mem.mpr ⟨hSw, fun u hu =>
        negInj3 (Set.mem_singleton_iff.mp (heq ▸ hS'mem u hu))⟩)
    obtain ⟨h₁, h₂, h₃⟩ := SIGMA_FAN hne' hfan' (hS'mem w hSw)
    have hz'S : -σ' ∈ setOfEdge v V E := by
      rw [setOfEdgeNegEq] at h₁
      obtain ⟨z, hz, hzq⟩ := h₁
      have : -σ' = z := by rw [hσ'def, ← hzq, neg_neg]
      rwa [this]
    have hz'w : -σ' ≠ w := fun he => h₂ (by rw [← hσ'def]; simpa using congrArg Neg.neg he)
    have hz'E : {v, -σ'} ∈ E := (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hz'S
    have hncw := fan_not_collinear hfan hw
    have hncz' := fan_not_collinear hfan hz'E
    have hncp := fan_not_collinear hfan hpE
    have hminz' : azim 0 v (-σ') w ≤ azim 0 v (inverse1SigmaFan 0 V E v w) w := by
      have hmin := h₃ (-(inverse1SigmaFan 0 V E v w)) (hS'mem _ hSp) (fun h => hwp (negInj3 h).symm)
      rw [← hσ'def, show σ' = -(-σ') from (neg_neg σ').symm, azimMirror hncw hncz', azimMirror hncw
        hncp] at hmin
      exact hmin
    have hEq : azim 0 v (-σ') w = azim 0 v (inverse1SigmaFan 0 V E v w) w :=
      le_antisymm hminz' (azimPredLe hfan hw _ hz'S hz'w)
    have hnp : azim 0 v (inverse1SigmaFan 0 V E v w) w ≠ 0 :=
      fun h0 => hwp (unique_azim0_point_fan hfan hpE hw h0).symm
    have hkey : azim 0 v w (-σ') = azim 0 v w (inverse1SigmaFan 0 V E v w) := by
      simp only [azim_compl hncz' hncw, azim_compl hncp hncw, hnp, ↓reduceIte, hEq]
    simpa only [neg_neg] using congrArg Neg.neg (unique_azim_point_fan hfan hw hz'E hpE hkey)

private theorem inv1FanNeg {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E) (hfan' : FAN 0 (negV V) (negE E)) (hw : ({v, w} : Set V3) ∈ E) :
    inverse1SigmaFan 0 (negV V) (negE E) (-v) (-w) = -(sigmaFan 0 V E v w) := by
  have hσS := sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hw)
  have hσE : {v, sigmaFan 0 V E v w} ∈ E := (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hσS
  have hE'vw : ({-v, -w} : Set V3) ∈ negE E := mem_negE_pair_iff.mpr hw
  have hmem : -(sigmaFan 0 V E v w) ∈ setOfEdge (-v) (negV V) (negE E) :=
    setOfEdgeNegEq v V E ▸ ⟨_, hσS, rfl⟩
  have hmem2 : inverse1SigmaFan 0 (negV V) (negE E) (-v) (-w) ∈ setOfEdge (-v) (negV V) (negE E) :=
    (properties_of_setOfEdge_fan 0 _ _ (-v) _ hfan').mp
      ((INVERSE1_SIGMA_FAN (x := 0) (V := _) (E := _) (v := -v) hfan').1 (-w) hE'vw)
  have hB : sigmaFan 0 (negV V) (negE E) (-v) (-(sigmaFan 0 V E v w)) = -w := by
    rw [sigmaFanNeg hfan hfan' hσE,
      (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan).2.2 w hw]
  exact mono_sigma_fan hfan' hmem2 hmem
    (((INVERSE1_SIGMA_FAN (x := 0) (V := negV V) (E := negE E) (v := -v) hfan').2.1 (-w)
      hE'vw).trans
      hB.symm)

noncomputable def isoMapFanNeg (V : Set V3) (E : Set (Set V3)) :
    V3 × V3 → V3 × V3 :=
  fun d => (-d.1, inverse1SigmaFan 0 V E (-d.1) (-d.2))

private theorem isoMapFanNeg_neg {V : Set V3} {E : Set (Set V3)} {v w : V3} :
    isoMapFanNeg V E (-v, -w) = (v, inverse1SigmaFan 0 V E v w) := by
  simp only [isoMapFanNeg, neg_neg]

theorem hypermapOfFanNeg (V : Set V3) (_hc : Contravening V) (hfan : FAN 0 V (ESTD V))
    (hfan' : FAN 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V))) :
    HypermapIso
      (hypermapOfFan 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V)) hfan')
      (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfan)) := by
  have hE'img : ESTD (negV V) = negE (ESTD V) := estdNegative V
  have hfanI : FAN 0 (negV V) (negE (ESTD V)) := hE'img ▸ hfan'
  have hcorr : ∀ d ∈ (hypermapOfFan 0 (negV V) (ESTD (negV V)) hfan').darts,
      ∃ v w : V3, d = (-v, -w) ∧ ({v, w} : Set V3) ∈ ESTD V := fun d hd => by
    have hd1 : ({d.1, d.2} : Set V3) ∈ negE (ESTD V) := hE'img ▸ (memDartsHypermapOfFan hfan' d).mp
      hd
    exact ⟨-d.1, -d.2, by simp, mem_negE_pair_iff.mp (by simpa only [neg_neg] using hd1)⟩
  refine ⟨isoMapFanNeg V (ESTD V), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro d hd
    obtain ⟨v, w, rfl, hwE⟩ := hcorr d hd
    refine (memDartsHypermapOfFan hfan _).mpr ?_
    rw [isoMapFanNeg_neg]
    exact (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v) hfan).1 w hwE
  · intro a ha b hb heq
    obtain ⟨v₁, w₁, rfl, hwE₁⟩ := hcorr a ha
    obtain ⟨v₂, w₂, rfl, hwE₂⟩ := hcorr b hb
    rw [isoMapFanNeg_neg, isoMapFanNeg_neg] at heq
    obtain rfl : v₁ = v₂ := congrArg Prod.fst heq
    have h22 : inverse1SigmaFan 0 V (ESTD V) v₁ w₁ = inverse1SigmaFan 0 V (ESTD V) v₁ w₂ :=
      congrArg Prod.snd heq
    have hw : w₁ = w₂ := by
      rw [← (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v₁) hfan).2.1 w₁ hwE₁, h22,
        (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v₁) hfan).2.1 w₂ hwE₂]
    rw [hw]
  · intro y hy
    have hy1 := (memDartsHypermapOfFan hfan y).mp hy
    refine ⟨(-y.1, -(sigmaFan 0 V (ESTD V) y.1 y.2)), ?_, ?_⟩
    · have hσE : {y.1, sigmaFan 0 V (ESTD V) y.1 y.2} ∈ ESTD V :=
        (properties_of_setOfEdge_fan 0 V (ESTD V) y.1 _ hfan).mpr
          (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan 0 V (ESTD V) y.1 y.2 hfan).mp
            hy1))
      exact (memDartsHypermapOfFan hfan' _).mpr (hE'img.symm ▸ mem_negE_pair_iff.mpr hσE)
    · simp only [isoMapFanNeg, neg_neg]
      exact Prod.ext rfl
        ((INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := y.1) hfan).2.2 y.2 hy1)
  · intro x hx
    have hd1 := (memDartsHypermapOfFan hfan' x).mp hx
    obtain ⟨v, w, rfl, hwE⟩ := hcorr x hx
    have hpE : {v, inverse1SigmaFan 0 V (ESTD V) v w} ∈ ESTD V :=
      (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v) hfan).1 w hwE
    have hσp : sigmaFan 0 V (ESTD V) v (inverse1SigmaFan 0 V (ESTD V) v w) = w :=
      (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v) hfan).2.1 w hwE
    have hwE' : ({w, v} : Set V3) ∈ ESTD V := Set.pair_comm _ _ ▸ hwE
    refine ⟨?_, ?_, ?_⟩
    · rw [evalEdgeHypermapOfFan hfan' hd1, isoMapFanNeg_neg,
        show isoMapFanNeg V (ESTD V) ((-v, -w).2, (-v, -w).1) = (w, inverse1SigmaFan 0 V (ESTD V) w
          v) from
          isoMapFanNeg_neg]
      change (hypermapOfFan 0 V (ESTD V) hfan).faceMap ((hypermapOfFan 0 V (ESTD V) hfan).nodeMap _)
        = _
      rw [evalNodeHypermapOfFan hfan hpE, hσp, evalFaceHypermapOfFan hfan hwE]
    · rw [isoMapFanNeg_neg, evalNodeHypermapOfFan hfan' hd1,
        show sigmaFan 0 (negV V) (ESTD (negV V)) (-v) (-w) = -(inverse1SigmaFan 0 V (ESTD V) v w) by
          rw [hE'img]; exact sigmaFanNeg hfan hfanI hwE, isoMapFanNeg_neg]
      change (hypermapOfFan 0 V (ESTD V) hfan).nodeMap.symm _ = _
      rw [evalNodeSymmHypermapOfFan hfan hpE]
    · rw [isoMapFanNeg_neg, evalFaceHypermapOfFan hfan' hd1,
        show inverse1SigmaFan 0 (negV V) (ESTD (negV V)) (-w) (-v) = -(sigmaFan 0 V (ESTD V) w v) by
          rw [hE'img]; exact inv1FanNeg hfan hfanI hwE', isoMapFanNeg_neg]
      change (hypermapOfFan 0 V (ESTD V) hfan).faceMap.symm _ = _
      rw [evalFaceSymmHypermapOfFan hfan hpE, hσp,
        (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := w) hfan).2.2 v hwE']

theorem contraveningNegative (V : Set V3) (hc : Contravening V) :
    Contravening ((fun v => -v) '' V) := by
  have hfanE : FAN 0 V (ESTD V) := contraveningFan V hc
  have hVne : V ≠ ∅ := by rintro rfl; have := hc.2.2.2.2.1; simp at this
  have hV'ne : negV V ≠ ∅ := fun h => hVne (Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
    have : -x ∈ negV V := ⟨x, hx, rfl⟩; rw [h] at this; exact this)
  have hESTD' : ESTD (negV V) = negE (ESTD V) := estdNegative V
  have hECTC' : ECTC (negV V) = negE (ECTC V) := ectcNegative V
  have hfanE'' : FAN 0 (negV V) (negE (ESTD V)) :=
    hESTD' ▸ ContraFan.contraveningFanTl _ (packingNegative hc.1) (ballAnnulusNegative hc.2.1) hV'ne
  have hECTCsub : ECTC V ⊆ ESTD V := by
    rintro _ ⟨u, w, rfl, hu, hw, hne, hdist⟩
    exact ⟨u, w, rfl, hu, hw, hne, by rw [hdist]; norm_num [ContraFan.two_h0]⟩
  have hfanC : FAN 0 V (ECTC V) := CTVTAQA hfanE hECTCsub
  have hfanC' : FAN 0 (negV V) (negE (ECTC V)) :=
    CTVTAQA hfanE'' (Set.image_mono hECTCsub)
  refine ⟨packingNegative hc.1, ballAnnulusNegative hc.2.1,
    scriptLNegative V ▸ hc.2.2.1,
    fun W hW hsub => scriptLNegative V ▸ hc.2.2.2.1 W hW hsub,
    by rw [Set.InjOn.ncard_image (f := fun v : V3 => -v) (fun _ _ _ _ h => negInj3 h)]; exact
      hc.2.2.2.2.1, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [hESTD']; exact surroundedNodeImageNeg hfanE hfanE'' (hc.2.2.2.2.2.1 v hv)
  · rintro _ ⟨v, hv, rfl⟩
    rcases hc.2.2.2.2.2.2 v hv with hs | hn2
    · exact Or.inl (hECTC' ▸ surroundedNodeImageNeg hfanC hfanC' hs)
    · exact Or.inr (by simpa [norm_neg] using hn2)

end Kepler.Assembly
end
