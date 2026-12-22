/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Text.Hypermap.Quotient
public import Mathlib.Topology.Connected.Basic

/-! # Fans and their hypermaps -/

@[expose] public section

open Complex

namespace Kepler.Text.Fan

open Kepler.Geom

variable {x y v u w : V3} {V : Set V3} {E : Set (Set V3)}

/-! ## Fan Axioms (`fan_defs.hl:36-52`) -/

/-- The edge sets each have exactly two distinct endpoints. -/
def Graph (E : Set (Set V3)) : Prop :=
  ∀ e ∈ E, ∃ h : e.Finite, h.toFinset.card = 2

/-- Finiteness and nonemptiness of the vertex set. -/
def fan1 (_x : V3) (V : Set V3) (_E : Set (Set V3)) : Prop := V.Finite ∧ V ≠ ∅
/-- The apex is not a vertex of the fan. -/
def fan2 (x : V3) (V : Set V3) (_E : Set (Set V3)) : Prop := x ∉ V

/-- The apex and either edge's endpoints form a noncollinear triple. -/
def fan6 (x : V3) (_V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ e ∈ E, ¬ Collinear ℝ (insert x e)

/-- Cones over faces intersect along the cone over their common face. -/
def fan7 (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ e1 ∈ E ∪ {s | ∃ v ∈ V, s = {v}}, ∀ e2 ∈ E ∪ {s | ∃ v ∈ V, s = {v}},
    affGe {x} e1 ∩ affGe {x} e2 = affGe {x} (e1 ∩ e2)

/-- A finite embedded graph whose cones at the apex meet along common faces. -/
def FAN (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  (⋃₀ E) ⊆ V ∧ Graph E ∧ fan1 x V E ∧ fan2 x V E ∧ fan6 x V E ∧ fan7 x V E

/-! ## Incident Edges and the `sigmaFan` Map (`fan_defs.hl:55-85`) -/

/-- Vertices neighboring the chosen vertex along fan edges. -/
def setOfEdge (v : V3) (V : Set V3) (E : Set (Set V3)) : Set V3 :=
  {w | {v, w} ∈ E ∧ w ∈ V}

open Classical in
/-- Next neighbor in the azimuth ordering about the apex–vertex axis. -/
noncomputable def sigmaFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) : V3 :=
  if setOfEdge v V E = {u} then u
  else Classical.epsilon (fun w => w ∈ setOfEdge v V E ∧ w ≠ u ∧
    ∀ w1 ∈ setOfEdge v V E, w1 ≠ u → azim x v u w ≤ azim x v u w1)

open Classical in
/-- Azimuth successor extended by the identity outside the fan neighbors. -/
noncomputable def extensionSigmaFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) : V3 :=
  if u ∉ setOfEdge v V E then u else sigmaFan x V E v u

/-- Inverse of the azimuth successor on its neighbor set. -/
noncomputable def inverseSigmaFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v : V3) : V3 → V3 :=
  Function.invFun (extensionSigmaFan x V E v)

/-! ## Fan Darts and Edge/Node/Face Maps (`fan_defs.hl:88-150`) -/

/-- The oriented versions of the graph edges. -/
def dart1OfFan (_V : Set V3) (E : Set (Set V3)) : Set (V3 × V3) := {d | {d.1, d.2} ∈ E}

/-- All oriented edges together with a self-dart for each isolated vertex. -/
def dartOfFan (V : Set V3) (E : Set (Set V3)) : Set (V3 × V3) :=
  {d | d.1 = d.2 ∧ d.1 ∈ V ∧ setOfEdge d.1 V E = ∅} ∪ dart1OfFan V E

/-- Reverse the endpoints of the oriented edge. -/
def eFanPair (_V : Set V3) (_E : Set (Set V3)) (d : V3 × V3) : V3 × V3 := (d.2, d.1)

/-- Advance the neighbor endpoint around the first vertex of the dart. -/
noncomputable def nFanPair (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : V3 × V3 :=
  (d.1, sigmaFan x V E d.1 d.2)

/-- Advance the dart using the fan's face operation. -/
noncomputable def fFanPair (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : V3 × V3 :=
  (d.2, inverseSigmaFan x V E d.2 d.1)

open Classical in
/-- Extend a function by the identity on the complement of the specified set. -/
noncomputable def res {α : Type*} (f : α → α) (s : Set α) : α → α :=
  fun a => if a ∈ s then f a else a

open Classical in
/-- Edge reversal on the oriented fan edges and the identity everywhere else. -/
noncomputable def eFanPairExt (V : Set V3) (E : Set (Set V3)) : V3 × V3 → V3 × V3 :=
  fun d => if d ∈ dart1OfFan V E then eFanPair V E d else d

open Classical in
/-- Fan node operation on oriented edges and the identity everywhere else. -/
noncomputable def nFanPairExt (x : V3) (V : Set V3) (E : Set (Set V3)) : V3 × V3 → V3 × V3 :=
  fun d => if d ∈ dart1OfFan V E then nFanPair x V E d else d

open Classical in
/-- Fan face operation on oriented edges and the identity everywhere else. -/
noncomputable def fFanPairExt (x : V3) (V : Set V3) (E : Set (Set V3)) : V3 × V3 → V3 × V3 :=
  fun d => if d ∈ dart1OfFan V E then fFanPair x V E d else d

/-! ## `xfan`/`yfan` Regions, Wedges, and Components (`fan_defs.hl:155-275`) -/

/-- Union of all cones with the fan apex and one edge as generators. -/
def xfan (x : V3) (_V : Set V3) (E : Set (Set V3)) : Set V3 := {v | ∃ e ∈ E, v ∈ affGe {x} e}

/-- Complement in space of the edge cones of the fan. -/
def yfan (x : V3) (V : Set V3) (E : Set (Set V3)) : Set V3 := Set.univ \ xfan x V E

open Classical in
/-- Open azimuth sector of the dart, with special cases for low valence. -/
noncomputable def wDartFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (p : V3 × V3 × V3 × V3) : Set V3 :=
  if (setOfEdge p.2.1 V E).ncard > 1 then
    wedge x p.2.1 p.2.2.1 (sigmaFan x V E p.2.1 p.2.2.1)
  else if setOfEdge p.2.1 V E = {p.2.2.1} then
    Set.univ \ affGe {x, p.2.1} {p.2.2.1}
  else if setOfEdge p.2.1 V E = ∅ then
    Set.univ \ (affineSpan ℝ ({x, p.2.1} : Set V3) : Set V3)
  else ∅

/-- Azimuth angle from a neighbor to its successor about the fan axis. -/
noncomputable def azimFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v w : V3) : ℝ :=
  if (setOfEdge v V E).ncard > 1 then azim x v w (sigmaFan x V E v w) else 2 * Real.pi

open Classical in
/-- Azimuth angle associated with a dart in a fan based at the origin. -/
noncomputable def azimDart (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  if d.1 = d.2 then 2 * Real.pi else azimFan 0 V E d.1 d.2

/-- Open circular cone with apex `x`, axial direction `v - x` and cosine cutoff `h`. -/
def rconeFan (x v : V3) (h : ℝ) : Set V3 :=
  {b | ((b - x : V3) : Fin 3 → ℝ) ⬝ᵥ ((v - x : V3) : Fin 3 → ℝ) > dist b x * dist v x * h}

/-- Dart sector intersected with the circular cone about its fan axis. -/
noncomputable def rwDartFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (p : V3 × V3 × V3 × V3) (h : ℝ) : Set V3 := wDartFan x V E p ∩ rconeFan x p.2.1 h

/-- Connected components of the complement of the fan cones. -/
def topologicalComponentYfan (x : V3) (V : Set V3) (E : Set (Set V3)) : Set (Set V3) :=
  {connectedComponentIn (yfan x V E) b | b ∈ yfan x V E}

/-- Condition that the neighboring fan edges surround the vertex. -/
def surroundedNode (V : Set V3) (E : Set (Set V3)) (v : V3) : Prop :=
  ∀ d ∈ dartOfFan V E, d.1 = v → azimDart V E d < Real.pi

/-- Every vertex of the fan is surrounded by its neighbors. -/
def fullySurrounded (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ d ∈ dartOfFan V E, azimDart V E d < Real.pi

/-- All successive neighbor azimuth angles are strictly between zero and π. -/
def fan80 (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v u : V3, {v, u} ∈ E →
    0 < azim x v u (sigmaFan x V E v u) ∧ azim x v u (sigmaFan x V E v u) < Real.pi

/-- Predecessor map for the azimuth ordering at a fan vertex. -/
noncomputable def inverse1SigmaFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v : V3) : V3 → V3 :=
  Classical.epsilon (fun g => (∀ w : V3, {v, w} ∈ E → {v, g w} ∈ E) ∧
    (∀ w : V3, {v, w} ∈ E → sigmaFan x V E v (g w) = w) ∧
    (∀ w : V3, {v, w} ∈ E → g (sigmaFan x V E v w) = w))

/-! ## Standalone Lemmas and `sigmaFan` Specification -/

theorem in_setOfEdge (V : Set V3) (E : Set (Set V3)) (v w : V3)
    (hsub : ⋃₀ E ⊆ V) (hd : (v, w) ∈ dart1OfFan V E) :
    v ∈ V ∧ w ∈ V ∧ w ∈ setOfEdge v V E ∧ v ∈ setOfEdge w V E :=
  let hv : v ∈ V := hsub (Set.mem_sUnion.mpr ⟨{v, w}, hd, by simp⟩)
  let hw : w ∈ V := hsub (Set.mem_sUnion.mpr ⟨{v, w}, hd, by simp⟩)
  ⟨hv, hw, ⟨hd, hw⟩, ⟨Set.pair_comm v w ▸ hd, hv⟩⟩

theorem FAN_in_setOfEdge (x : V3) (V : Set V3) (E : Set (Set V3)) (v w : V3)
    (hfan : FAN x V E) (he : {v, w} ∈ E) :
    v ∈ V ∧ w ∈ V ∧ w ∈ setOfEdge v V E ∧ v ∈ setOfEdge w V E :=
  in_setOfEdge V E v w hfan.1 he

theorem remark_finite_fan1 (v : V3) (V : Set V3) (E : Set (Set V3))
    (hV : V.Finite) : (setOfEdge v V E).Finite :=
  hV.subset fun _ hw => hw.2

theorem properties_of_setOfEdge (v : V3) (V : Set V3) (E : Set (Set V3)) (u : V3)
    (hsub : ⋃₀ E ⊆ V) : ({v, u} ∈ E ↔ u ∈ setOfEdge v V E) :=
  ⟨fun he => ⟨he, hsub (Set.mem_sUnion.mpr ⟨{v, u}, he, by simp⟩)⟩, fun h => h.1⟩

theorem exists_sigmaFan (hne : setOfEdge v V E ≠ {u}) (hfan : FAN x V E)
    (hu : u ∈ setOfEdge v V E) :
    ∃ w : V3, w ∈ setOfEdge v V E ∧ w ≠ u ∧
      ∀ w1 ∈ setOfEdge v V E, w1 ≠ u → azim x v u w ≤ azim x v u w1 := by
  have hne2 : (setOfEdge v V E \ {u}).Nonempty := by
    by_contra h
    exact hne (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun w hw => by
      by_contra hwu; exact h ⟨w, hw, hwu⟩⟩)
  obtain ⟨w, ⟨hw1, hw2⟩, hwmin⟩ :=
    Set.exists_min_image _ (azim x v u) ((remark_finite_fan1 v V E hfan.2.2.1.1).sdiff) hne2
  exact ⟨w, hw1, hw2, fun w1 h1 h2 => hwmin w1 ⟨h1, h2⟩⟩

theorem SIGMA_FAN (hne : setOfEdge v V E ≠ {u}) (hfan : FAN x V E)
    (hu : u ∈ setOfEdge v V E) :
    sigmaFan x V E v u ∈ setOfEdge v V E ∧ sigmaFan x V E v u ≠ u ∧
      ∀ w1 ∈ setOfEdge v V E, w1 ≠ u → azim x v u (sigmaFan x V E v u) ≤ azim x v u w1 := by
  simp only [sigmaFan, hne, ↓reduceIte]
  exact Classical.epsilon_spec (exists_sigmaFan hne hfan hu)

theorem sigma_fan_in_setOfEdge (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E) :
    sigmaFan x V E v u ∈ setOfEdge v V E := by
  by_cases h : setOfEdge v V E = {u}
  · simp [sigmaFan, h]
  · exact (SIGMA_FAN h hfan hu).1

theorem properties_of_setOfEdge_fan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (hfan : FAN x V E) : {v, u} ∈ E ↔ u ∈ setOfEdge v V E :=
  properties_of_setOfEdge v V E u hfan.1

/-! ## Uniqueness and Azimuth Additivity -/

theorem fan_not_collinear (hfan : FAN x V E) (he : {v, u} ∈ E) : ¬ Collinear3 x v u :=
  hfan.2.2.2.2.1 _ he

theorem fan_mem_of_edge (hfan : FAN x V E) (he : {v, u} ∈ E) : v ∈ V ∧ u ∈ V :=
  ⟨hfan.1 (Set.mem_sUnion.mpr ⟨{v, u}, he, by simp⟩),
   hfan.1 (Set.mem_sUnion.mpr ⟨{v, u}, he, by simp⟩)⟩

theorem unique1_point_fan (hfan : FAN x V E) (hu : {v, u} ∈ E) (hw : {v, w} ∈ E)
    (hmem : w ∈ affGt {x, v} {u}) : u = w := by
  obtain ⟨hvV, huV⟩ := fan_mem_of_edge hfan hu
  obtain ⟨-, hwV⟩ := fan_mem_of_edge hfan hw
  have hnc : ¬ Collinear3 x v u := fan_not_collinear hfan hu
  have hncw : ¬ Collinear3 x v w := fan_not_collinear hfan hw
  have hxv : x ≠ v := fun he => hfan.2.2.2.1 (he ▸ hvV)
  have hxu : x ≠ u := fun he => hfan.2.2.2.1 (he ▸ huV)
  have hxw : x ≠ w := fun he => hfan.2.2.2.1 (he ▸ hwV)
  have hvu : v ≠ u := fun he => hnc (he ▸ collinear3_pair_right rfl)
  have hvw : v ≠ w := fun he => hncw (he ▸ collinear3_pair_right rfl)
  obtain ⟨c, hc, h, hcoeff⟩ :=
    (affGt_pair_iff (v0 := x) (v1 := v) (x := u) (y := w) hxv hxu.symm hvu.symm).mp hmem
  by_contra huw
  have hint : ({v, u} ∩ {v, w} : Set V3) = {v} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim id fun hzu => h2.elim id fun hzw => absurd (hzu.symm.trans hzw)
      huw,
      fun h => ⟨Or.inl h, Or.inl h⟩⟩
  have hinter : affGe {x} {v, u} ∩ affGe {x} {v, w} = affGe {x} {v} := by
    rw [hfan.2.2.2.2.2 {v, u} (Or.inl hu) {v, w} (Or.inl hw), hint]
  have hcontra : ∀ t : ℝ, u - x = t • (v - x) → False := fun t ht =>
    hnc ((collinear3_iff_smul (w := v) (v := x) (w1 := u) hxv.symm).mpr ⟨t, ht⟩)
  rcases le_or_gt 0 h with hge | hlt
  · have hw1 : w ∈ affGe {x} {v, u} := Affsign.of_triple h c hge hc.le
      (by rw [show w = (w - x) + x by abel, hcoeff]; module) hxv hxu hvu
    have hw2 : w ∈ affGe {x} {v, w} :=
      Affsign.of_triple 0 1 le_rfl zero_le_one (by module) hxv hxw hvw
    obtain ⟨t, ht⟩ := affGe_ray hxv (hinter ▸ Set.mem_inter hw1 hw2)
    have hkey : c • (u - x) = (t - h) • (v - x) := by
      rw [sub_smul, eq_sub_iff_add_eq, ← hcoeff, ht]
    refine hcontra ((t - h) / c) ?_
    have : u - x = c⁻¹ • (c • (u - x)) := by rw [inv_smul_smul₀ hc.ne']
    rw [this, hkey, smul_smul, div_eq_inv_mul]
  · have hux : u - x = (1 / c) • (w - x) + (-h / c) • (v - x) := by
      have : c • (u - x) = (w - x) - h • (v - x) := eq_sub_iff_add_eq.mpr hcoeff.symm
      calc u - x = c⁻¹ • (c • (u - x)) := (inv_smul_smul₀ hc.ne' _).symm
        _ = c⁻¹ • ((w - x) + (-h) • (v - x)) := by rw [this, sub_eq_add_neg, neg_smul]
        _ = (1 / c) • (w - x) + (-h / c) • (v - x) := by
            rw [smul_add, smul_smul, one_div, div_eq_inv_mul]
    have hu1 : u ∈ affGe {x} {v, u} :=
      Affsign.of_triple 0 1 le_rfl zero_le_one (by module) hxv hxu hvu
    have hu2 : u ∈ affGe {x} {v, w} := Affsign.of_triple (-h / c) (1 / c)
      (div_nonneg (by linarith) hc.le) (by positivity)
      (by rw [show u = (u - x) + x by abel, hux]; module) hxv hxw hvw
    obtain ⟨t, ht⟩ := affGe_ray hxv (hinter ▸ Set.mem_inter hu1 hu2)
    exact hcontra t ht

theorem unique_azim0_point_fan (hfan : FAN x V E) (hu : {v, u} ∈ E)
    (hw : {v, w} ∈ E) (h0 : azim x v u w = 0) : u = w :=
  unique1_point_fan hfan hu hw
    ((azim_eq_zero_iff_alt (fan_not_collinear hfan hu) (fan_not_collinear hfan hw)).mp h0)

theorem unique_azim_point_fan {w1 : V3} (hfan : FAN x V E) (hu : {v, u} ∈ E)
    (hw : {v, w} ∈ E) (hw1 : {v, w1} ∈ E) (heq : azim x v u w = azim x v u w1) : w = w1 :=
  unique1_point_fan hfan hw hw1
    ((azim_eq_azim_iff (fan_not_collinear hfan hu) (fan_not_collinear hfan hw)
      (fan_not_collinear hfan hw1)).mp heq)

theorem UNIQUE_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)} {v u w : V3}
    (hne : setOfEdge v V E ≠ {u}) (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E)
    (hw : w ∈ setOfEdge v V E) (hwu : w ≠ u)
    (hmin : ∀ w1 : V3, w1 ∈ setOfEdge v V E → w1 ≠ u → azim x v u w ≤ azim x v u w1) :
    sigmaFan x V E v u = w := by
  obtain ⟨hσmem, hσne, hσmin⟩ := SIGMA_FAN hne hfan hu
  exact unique_azim_point_fan hfan
    ((properties_of_setOfEdge_fan x V E v u hfan).mpr hu)
    ((properties_of_setOfEdge_fan x V E v _ hfan).mpr hσmem)
    ((properties_of_setOfEdge_fan x V E v _ hfan).mpr hw)
    (le_antisymm (hσmin w hw hwu) (hmin _ hσmem hσne))

theorem sum2_azim_fan {w1 w2 : V3} (hfan : FAN x V E)
    (hu : {v, u} ∈ E) (hw1 : {v, w1} ∈ E) (hw2 : {v, w2} ∈ E)
    (hle : azim x v u w1 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  have hvV : v ∈ V := (fan_mem_of_edge hfan hu).1
  have hxv : v ≠ x := fun he => hfan.2.2.2.1 (he ▸ hvV)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - x) (sub_ne_zero.mpr hxv)
  have hax : (v - x : V3) = dist v x • f3 := dist_eq_norm v x ▸ halign
  obtain ⟨ψ, ru, r1, hru, hr1, hzu, hzw1⟩ :=
    azim_frame_spec (fan_not_collinear hfan hu) (fan_not_collinear hfan hw1) hon hax hxv
  obtain ⟨ψ2, ru2, r2, hru2, hr2, hzu2, hzw2⟩ :=
    azim_frame_spec (fan_not_collinear hfan hu) (fan_not_collinear hfan hw2) hon hax hxv
  obtain ⟨ψ', r1', r2', hr1', hr2', hzw1', hzw2'⟩ :=
    azim_frame_spec (fan_not_collinear hfan hw1) (fan_not_collinear hfan hw2) hon hax hxv
  have hψu := exp_pos_mul_eq hru hru2 (hzu.symm.trans hzu2)
  have hE2 := exp_pos_mul_eq hr1 hr1' (hzw1.symm.trans hzw1')
  have hE1' := exp_pos_mul_eq hr2 hr2' (hzw2.symm.trans hzw2')
  rw [exp_add_I, exp_add_I, ← hψu] at hE1'
  rw [exp_add_I] at hE2
  rw [← hE2] at hE1'
  have hE3 : Complex.exp (((azim x v u w2 : ℝ) : ℂ) * I) =
      Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * I) :=
    mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [hE1', mul_assoc, ← exp_add_I])
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  have hc3 : azim x v u w2 = azim x v u w1 + azim x v w1 w2 + (n : ℝ) * (2 * Real.pi) := by
    have hc2 : ((azim x v u w2 : ℝ) : ℂ) * I =
        (((azim x v u w1 + azim x v w1 w2 + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * I := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have := azim_nonneg x v u w1; have := azim_nonneg x v w1 w2
  have := azim_lt_two_pi x v u w2; have := azim_lt_two_pi x v w1 w2
  rcases Int.lt_trichotomy n 0 with hneg | rfl | hpos
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith
  · simpa using hc3
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith

/-! ## Injectivity and Permutation Property of `sigmaFan` -/

theorem mono_sigma_fan (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E)
    (hw : w ∈ setOfEdge v V E) (heq : sigmaFan x V E v u = sigmaFan x V E v w) : u = w := by
  by_cases hne : setOfEdge v V E = {u}
  · exact (hne ▸ hw : w ∈ ({u} : Set V3)).symm
  · by_contra huw
    have hne2 : setOfEdge v V E ≠ {w} := fun he => huw (Set.mem_singleton_iff.mp (he ▸ hu))
    obtain ⟨hsu, hsne, hsmin⟩ := SIGMA_FAN hne hfan hu
    obtain ⟨_, hsne2, hsmin2⟩ := SIGMA_FAN hne2 hfan hw
    rw [← heq] at hsne2 hsmin2
    set s := sigmaFan x V E v u
    have hsu' : {v, s} ∈ E := (properties_of_setOfEdge_fan x V E v s hfan).mpr hsu
    have hu' : {v, u} ∈ E := (properties_of_setOfEdge_fan x V E v u hfan).mpr hu
    have hw' : {v, w} ∈ E := (properties_of_setOfEdge_fan x V E v w hfan).mpr hw
    have hA := sum2_azim_fan hfan hu' hsu' hw' (hsmin w hw (Ne.symm huw))
    have hB := sum2_azim_fan hfan hw' hsu' hu' (hsmin2 u hu huw)
    have hC1 := azim_compl (fan_not_collinear hfan hw') (fan_not_collinear hfan hsu')
    have hC2 := azim_compl (fan_not_collinear hfan hu') (fan_not_collinear hfan hsu')
    have hC3 := azim_compl (fan_not_collinear hfan hu') (fan_not_collinear hfan hw')
    have hnn1 := azim_nonneg x v u s; have hnn3 := azim_nonneg x v s w
    have hz1 : azim x v u w ≠ 0 := fun h => hsne (unique_azim0_point_fan hfan hu' hsu' (by
      linarith)).symm
    have hz2 : azim x v u s ≠ 0 := fun h => hsne (unique_azim0_point_fan hfan hu' hsu' h).symm
    have hz3 : azim x v w s ≠ 0 := fun h => hsne2 (heq ▸ (unique_azim0_point_fan hfan hw' hsu'
      h).symm)
    simp only [hz1, hz2, hz3, ↓reduceIte] at hC1 hC2 hC3
    have := Real.pi_pos
    linarith

theorem permutes_sigma_fan (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E) :
    (∀ a ∈ setOfEdge v V E, extensionSigmaFan x V E v a ∈ setOfEdge v V E)
      ∧ (∀ a ∈ setOfEdge v V E, ∀ b ∈ setOfEdge v V E,
          extensionSigmaFan x V E v a = extensionSigmaFan x V E v b → a = b)
      ∧ (∀ a ∉ setOfEdge v V E, extensionSigmaFan x V E v a = a) := by
  have _ := hu
  refine ⟨fun a ha => ?_, fun a ha b hb heq => ?_, fun a ha => by simp [extensionSigmaFan, ha]⟩
  · simpa [extensionSigmaFan, ha] using sigma_fan_in_setOfEdge hfan ha
  · simp only [extensionSigmaFan, ha, hb, not_true_eq_false, ↓reduceIte] at heq
    exact mono_sigma_fan hfan ha hb heq

theorem sigma_bijOn (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E) :
    Set.BijOn (sigmaFan x V E v) (setOfEdge v V E) (setOfEdge v V E) := by
  have _ := hu
  have hmaps : Set.MapsTo (sigmaFan x V E v) (setOfEdge v V E) (setOfEdge v V E) :=
    fun _ ha => sigma_fan_in_setOfEdge hfan ha
  have hinj : Set.InjOn (sigmaFan x V E v) (setOfEdge v V E) :=
    fun _ ha _ hb h => mono_sigma_fan hfan ha hb h
  have hfin := remark_finite_fan1 v V E hfan.2.2.1.1
  refine ⟨hmaps, hinj, fun b hb => by_contra fun hnb => ?_⟩
  have hsub : sigmaFan x V E v '' setOfEdge v V E ⊆ setOfEdge v V E \ {b} :=
    fun y ⟨a, ha, hay⟩ => ⟨hay ▸ hmaps ha, fun hyb => hnb ⟨a, ha, hay.trans hyb⟩⟩
  have hlt := Set.ncard_lt_ncard (s := setOfEdge v V E \ {b}) (t := setOfEdge v V E)
    ⟨Set.sdiff_subset, fun h => (h hb).2 rfl⟩ hfin
  have hle := Set.ncard_le_ncard hsub hfin.sdiff
  rw [hinj.ncard_image] at hle
  omega

theorem inverse_sigma_fan_comp (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E) :
    (inverseSigmaFan x V E v) ∘ (extensionSigmaFan x V E v) = id
      ∧ (extensionSigmaFan x V E v) ∘ (inverseSigmaFan x V E v) = id := by
  obtain ⟨hmaps, hinj, hsurj⟩ := sigma_bijOn hfan hu
  have hbij : Function.Bijective (extensionSigmaFan x V E v) := by
    constructor
    · intro a b hab
      by_cases ha : a ∈ setOfEdge v V E <;> by_cases hb : b ∈ setOfEdge v V E <;>
        simp only [extensionSigmaFan, ha, hb, not_true_eq_false, not_false_eq_true,
          ↓reduceIte] at hab
      · exact hinj ha hb hab
      · exact absurd (hab ▸ hmaps ha) hb
      · exact absurd (hab.symm ▸ hmaps hb) ha
      · exact hab
    · intro y
      by_cases hy : y ∈ setOfEdge v V E
      · obtain ⟨a, ha, hay⟩ := hsurj hy
        exact ⟨a, by simpa [extensionSigmaFan, ha] using hay⟩
      · exact ⟨y, by simp [extensionSigmaFan, hy]⟩
  exact ⟨funext (Function.leftInverse_invFun hbij.1), funext (Function.rightInverse_invFun hbij.2)⟩

theorem extension_sigma_fan_injective (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E) :
    ∀ w1 w2, extensionSigmaFan x V E v w1 = extensionSigmaFan x V E v w2 → w1 = w2 := by
  intro w1 w2 heq
  have hinv := congrFun (inverse_sigma_fan_comp hfan hu).1
  calc w1 = inverseSigmaFan x V E v (extensionSigmaFan x V E v w1) := (hinv w1).symm
    _ = inverseSigmaFan x V E v (extensionSigmaFan x V E v w2) := by rw [heq]
    _ = w2 := hinv w2

/-! ## Specification of `inverse1SigmaFan` -/

theorem exists_inverse1_sigma_fan (hfan : FAN x V E) :
    ∃ g : V3 → V3,
      (∀ w : V3, {v, w} ∈ E → {v, g w} ∈ E) ∧
      (∀ w : V3, {v, w} ∈ E → sigmaFan x V E v (g w) = w) ∧
      (∀ w : V3, {v, w} ∈ E → g (sigmaFan x V E v w) = w) := by
  classical
  by_cases hS : (setOfEdge v V E).Nonempty
  · obtain ⟨u, hu⟩ := hS
    obtain ⟨_, hinj, hsurj⟩ := sigma_bijOn hfan hu
    let g : V3 → V3 := fun w =>
      if h : ∃ a ∈ setOfEdge v V E, sigmaFan x V E v a = w then h.choose else w
    refine ⟨g, fun w he => ?_, fun w he => ?_, fun w he => ?_⟩
    · have hsw : ∃ a ∈ setOfEdge v V E, sigmaFan x V E v a = w :=
        hsurj ((properties_of_setOfEdge_fan x V E v w hfan).mp he)
      simpa [g, hsw] using (properties_of_setOfEdge_fan x V E v hsw.choose hfan).mpr
        hsw.choose_spec.1
    · have hsw : ∃ a ∈ setOfEdge v V E, sigmaFan x V E v a = w :=
        hsurj ((properties_of_setOfEdge_fan x V E v w hfan).mp he)
      simpa [g, hsw] using hsw.choose_spec.2
    · have hw := (properties_of_setOfEdge_fan x V E v w hfan).mp he
      have hex : ∃ a ∈ setOfEdge v V E, sigmaFan x V E v a = sigmaFan x V E v w := ⟨w, hw, rfl⟩
      simpa [g, hex] using hinj hex.choose_spec.1 hw hex.choose_spec.2
  · refine ⟨id, ?_, ?_, ?_⟩ <;> intro w he <;>
      exact absurd ⟨w, (properties_of_setOfEdge_fan x V E v w hfan).mp he⟩ hS

theorem INVERSE1_SIGMA_FAN (hfan : FAN x V E) :
    (∀ w : V3, {v, w} ∈ E → {v, inverse1SigmaFan x V E v w} ∈ E) ∧
    (∀ w : V3, {v, w} ∈ E → sigmaFan x V E v (inverse1SigmaFan x V E v w) = w) ∧
    (∀ w : V3, {v, w} ∈ E → inverse1SigmaFan x V E v (sigmaFan x V E v w) = w) :=
  Classical.epsilon_spec (exists_inverse1_sigma_fan hfan)

theorem inverse_sigma_fan_eq_inverse1 (hfan : FAN x V E) (hw : {v, w} ∈ E) :
    inverse1SigmaFan x V E v w = inverseSigmaFan x V E v w := by
  have hwS := (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  have hgs := (properties_of_setOfEdge_fan x V E v _ hfan).mp ((INVERSE1_SIGMA_FAN hfan).1 w hw)
  have hg1 : extensionSigmaFan x V E v (inverse1SigmaFan x V E v w) = w := by
    simpa [extensionSigmaFan, hgs] using (INVERSE1_SIGMA_FAN hfan).2.1 w hw
  exact extension_sigma_fan_injective hfan hwS _ _
    (hg1.trans (congrFun (inverse_sigma_fan_comp hfan hwS).2 w).symm)

/-! ## Hypermap Construction of a Fan -/

theorem setEdgesFiniteFan (hfan : FAN x V E) : E.Finite :=
  hfan.2.2.1.1.powerset.subset fun e he _ hv => hfan.1 (Set.mem_sUnion.mpr ⟨e, he, hv⟩)

theorem finite_dart1_fan (hfan : FAN x V E) : (dart1OfFan V E).Finite :=
  (hfan.2.2.1.1.prod hfan.2.2.1.1).subset fun _ hd => fan_mem_of_edge hfan hd

theorem eFanPair_mem_dart1 {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    eFanPair V E d ∈ dart1OfFan V E := by
  simpa [dart1OfFan, eFanPair, Set.pair_comm] using hd

theorem nFanPair_mem_dart1 (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    nFanPair x V E d ∈ dart1OfFan V E :=
  (properties_of_setOfEdge_fan x V E d.1 _ hfan).mpr
    (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan x V E d.1 d.2 hfan).mp hd))

theorem fFanPair_mem_dart1 (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    fFanPair x V E d ∈ dart1OfFan V E := by
  have hba : {d.2, d.1} ∈ E := Set.pair_comm d.1 d.2 ▸ hd
  simpa [dart1OfFan, fFanPair, ← inverse_sigma_fan_eq_inverse1 hfan hba] using
    (INVERSE1_SIGMA_FAN hfan).1 d.1 hba

theorem mono_eFanPair {a b : V3 × V3} (ha : a ∈ dart1OfFan V E)
    (hb : b ∈ dart1OfFan V E) (heq : eFanPair V E a = eFanPair V E b) : a = b := by
  have _ := ha; have _ := hb; obtain ⟨h2, h1⟩ := Prod.mk.inj heq; exact Prod.ext h1 h2

theorem mono_nFanPair (hfan : FAN x V E) {a b : V3 × V3} (ha : a ∈ dart1OfFan V E)
    (hb : b ∈ dart1OfFan V E) (heq : nFanPair x V E a = nFanPair x V E b) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [nFanPair, Prod.mk.injEq] at heq
  obtain ⟨rfl, h2⟩ := heq
  exact Prod.ext rfl (mono_sigma_fan hfan
    ((properties_of_setOfEdge_fan x V E a1 a2 hfan).mp ha)
    ((properties_of_setOfEdge_fan x V E a1 b2 hfan).mp hb) h2)

theorem mono_fFanPair (hfan : FAN x V E) {a b : V3 × V3} (ha : a ∈ dart1OfFan V E)
    (hb : b ∈ dart1OfFan V E) (heq : fFanPair x V E a = fFanPair x V E b) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [fFanPair, Prod.mk.injEq] at heq
  obtain ⟨rfl, h2⟩ := heq
  have ha1 := (properties_of_setOfEdge_fan x V E a2 a1 hfan).mp (Set.pair_comm a1 a2 ▸ ha)
  have hcomp := congrFun (inverse_sigma_fan_comp hfan ha1).2
  have _ := hb
  exact Prod.ext (by
    change a1 = b1
    calc a1 = extensionSigmaFan x V E a2 (inverseSigmaFan x V E a2 a1) := (hcomp a1).symm
      _ = extensionSigmaFan x V E a2 (inverseSigmaFan x V E a2 b1) := by rw [h2]
      _ = b1 := hcomp b1) rfl

theorem sur_eFanPair {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    ∃ d' ∈ dart1OfFan V E, eFanPair V E d' = d :=
  ⟨(d.2, d.1), eFanPair_mem_dart1 hd, Prod.ext rfl rfl⟩

theorem sur_nFanPair (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    ∃ d' ∈ dart1OfFan V E, nFanPair x V E d' = d := by
  have hb := (properties_of_setOfEdge_fan x V E d.1 d.2 hfan).mp hd
  obtain ⟨u, hu, hσ⟩ := (sigma_bijOn hfan hb).2.2 hb
  exact ⟨(d.1, u), (properties_of_setOfEdge_fan x V E d.1 u hfan).mpr hu, Prod.ext rfl hσ⟩

theorem sur_fFanPair (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    ∃ d' ∈ dart1OfFan V E, fFanPair x V E d' = d := by
  have hb := (properties_of_setOfEdge_fan x V E d.1 d.2 hfan).mp hd
  have hσb := sigma_fan_in_setOfEdge hfan hb
  refine ⟨(sigmaFan x V E d.1 d.2, d.1), ?_, Prod.ext rfl ?_⟩
  · change {sigmaFan x V E d.1 d.2, d.1} ∈ E
    rw [Set.pair_comm]
    exact (properties_of_setOfEdge_fan x V E d.1 _ hfan).mpr hσb
  · have hext : extensionSigmaFan x V E d.1 d.2 = sigmaFan x V E d.1 d.2 := by
      simp [extensionSigmaFan, hb]
    rw [← hext]
    exact congrFun (inverse_sigma_fan_comp hfan hb).1 d.2

theorem condition_hypermap_fan (hfan : FAN x V E) :
    ∀ d ∈ dart1OfFan V E, eFanPair V E (nFanPair x V E (fFanPair x V E d)) = d := by
  intro ⟨a, b⟩ hd
  have hba : {b, a} ∈ E := Set.pair_comm a b ▸ hd
  simp only [eFanPair, nFanPair, fFanPair, ← inverse_sigma_fan_eq_inverse1 hfan hba,
    (INVERSE1_SIGMA_FAN hfan).2.1 a hba]

theorem eFanPair_sq :
    ∀ d ∈ dart1OfFan V E, eFanPair V E (eFanPair V E d) = d := fun _ _ => rfl

theorem e_fan_no_fix (hfan : FAN x V E) :
    ∀ d ∈ dart1OfFan V E, eFanPair V E d ≠ d := by
  intro ⟨a, b⟩ hd heq
  simp only [eFanPair, Prod.mk.injEq] at heq
  obtain ⟨rfl, _⟩ := heq
  exact hfan.2.2.2.2.1 {b} (by simpa [dart1OfFan] using hd) (collinear_pair ℝ x b)

theorem f_fan_no_fix (hfan : FAN x V E) :
    ∀ d ∈ dart1OfFan V E, fFanPair x V E d ≠ d := by
  intro ⟨a, b⟩ hd heq
  simp only [fFanPair, Prod.mk.injEq] at heq
  obtain ⟨rfl, _⟩ := heq
  exact hfan.2.2.2.2.1 {b} (by simpa [dart1OfFan] using hd) (collinear_pair ℝ x b)

/-! ## Node Iteration and Distinct Nodes -/

theorem edge_ne_of_fan (hfan : FAN x V E) (he : {v, w} ∈ E) : v ≠ w := fun h =>
  fan_not_collinear hfan he (by simpa [Collinear3, h] using collinear_pair ℝ x w)

theorem dartOfFan_eq_dart1_of_surrounded (hfan : FAN x V E)
    (hdeg : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    dartOfFan V E = dart1OfFan V E := by
  have _ := hfan
  rw [dartOfFan, Set.union_eq_right]
  rintro ⟨v, w⟩ ⟨-, hv, hsoe⟩
  have h1 := hdeg v hv
  rw [hsoe, Set.ncard_empty] at h1
  omega

theorem bijOn_res {α : Type*} {f : α → α} {s : Set α}
    {fs : Finset α} (hs : ↑fs = s) (hf : Set.BijOn f s s) :
    Set.BijOn (res f ↑fs) ↑fs ↑fs := by
  subst hs
  exact ⟨fun d hd => by simpa [res, hd] using hf.1 hd,
    fun a ha b hb h => by simpa [res, ha, hb] using hf.2.1 ha hb (by simpa [res, ha, hb] using h),
    fun y hy => let ⟨x, hx, hfx⟩ := hf.2.2 hy; ⟨x, hx, by simpa [res, hx] using hfx⟩⟩

/-- Extend a bijection of a finite subset by the identity to make a permutation. -/
noncomputable def extendPerm {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hf : Set.BijOn (res f ↑s) ↑s ↑s) : Equiv.Perm α :=
  Equiv.ofBijective (res f ↑s) (show Function.Bijective (res f ↑s) from ⟨fun a b h => by
    by_cases ha : a ∈ (↑s : Set α) <;> by_cases hb : b ∈ (↑s : Set α)
    · exact hf.2.1 ha hb h
    · have hm := hf.1 ha; rw [h] at hm; simp only [res, hb, ↓reduceIte] at hm
    · have hm := hf.1 hb; rw [← h] at hm; simp only [res, ha, ↓reduceIte] at hm
    · simpa [res, ha, hb] using h,
  fun y => by
    by_cases hy : y ∈ (↑s : Set α)
    · obtain ⟨x, _, hfx⟩ := hf.2.2 hy; exact ⟨x, hfx⟩
    · exact ⟨y, by simp [res, hy]⟩⟩)

theorem apply_extendPerm_of_mem {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → α} {hf : Set.BijOn (res f ↑s) ↑s ↑s} {x : α}
    (hx : x ∈ (↑s : Set α)) : extendPerm s f hf x = f x := by
  change (res f ↑s) x = f x
  simp [res, hx]

theorem apply_extendPerm_of_not_mem {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → α} {hf : Set.BijOn (res f ↑s) ↑s ↑s} {x : α}
    (hx : x ∉ (↑s : Set α)) : extendPerm s f hf x = x := by
  change (res f ↑s) x = x
  simp [res, hx]

theorem extendPerm_permutes {α : Type*} [DecidableEq α] {s : Finset α} {f : α → α}
    {hf : Set.BijOn (res f ↑s) ↑s ↑s} : PermutesOn (extendPerm s f hf) s :=
  fun _ hx => apply_extendPerm_of_not_mem (fun h => hx (Finset.mem_coe.mp h))

open Classical in
/-- The edge, vertex and face permutations on the oriented fan edges. -/
noncomputable def hypermapOfFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Hypermap (V3 × V3) :=
  have hD := finite_dart1_fan hfan
  have hs : ↑hD.toFinset = dart1OfFan V E := hD.coe_toFinset
  have hbij_e := bijOn_res hs ⟨fun _ hd => eFanPair_mem_dart1 hd,
    fun _ ha _ hb h => mono_eFanPair ha hb h, fun _ hy => sur_eFanPair hy⟩
  have hbij_n := bijOn_res hs ⟨fun _ hd => nFanPair_mem_dart1 hfan hd,
    fun _ ha _ hb h => mono_nFanPair hfan ha hb h, fun _ hy => sur_nFanPair hfan hy⟩
  have hbij_f := bijOn_res hs ⟨fun _ hd => fFanPair_mem_dart1 hfan hd,
    fun _ ha _ hb h => mono_fFanPair hfan ha hb h, fun _ hy => sur_fFanPair hfan hy⟩
  { darts := hD.toFinset
    edgeMap := extendPerm hD.toFinset (eFanPair V E) hbij_e
    nodeMap := extendPerm hD.toFinset (nFanPair x V E) hbij_n
    faceMap := extendPerm hD.toFinset (fFanPair x V E) hbij_f
    edgeMap_permutes := extendPerm_permutes
    nodeMap_permutes := extendPerm_permutes
    faceMap_permutes := extendPerm_permutes
    comp_eq_one := Equiv.Perm.ext fun d => by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hd : d ∈ (↑hD.toFinset : Set (V3 × V3))
      · have hd1 : d ∈ dart1OfFan V E := hs ▸ hd
        have hfd : fFanPair x V E d ∈ (↑hD.toFinset : Set (V3 × V3)) :=
          hs.symm ▸ fFanPair_mem_dart1 hfan hd1
        have hnfd : nFanPair x V E (fFanPair x V E d) ∈ (↑hD.toFinset : Set (V3 × V3)) :=
          hs.symm ▸ nFanPair_mem_dart1 hfan (fFanPair_mem_dart1 hfan hd1)
        rw [apply_extendPerm_of_mem hd, apply_extendPerm_of_mem hfd, apply_extendPerm_of_mem hnfd]
        exact condition_hypermap_fan hfan d hd1
      · rw [apply_extendPerm_of_not_mem hd, apply_extendPerm_of_not_mem hd,
          apply_extendPerm_of_not_mem hd] }

end Kepler.Text.Fan
