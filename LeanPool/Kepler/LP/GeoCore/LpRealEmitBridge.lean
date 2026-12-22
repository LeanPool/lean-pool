/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpGeoPoint, LpRealConstBounds, LpRealEmitBridge
module

public import LeanPool.Kepler.LP.GeoCore.LpCond

/-! ### Section: `LpGeoPoint` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.Point

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP.G5

/-! ## §1 The fan-side quantity definitions (`lp_ineqs_defs.hl` mirrors) -/

/--
Flyspeck references: `const1`, sphere.hl:197, `sol_y 2 2 2 2 2 2 / pi`.
`sol0 / pi`(`PackingAuto2.sol0`).
-/
noncomputable def lpConst1 : ℝ := sol0 / Real.pi

/--
HOL `yn_fan` (lp_ineqs_defs.hl:14): Node model.
-/
noncomputable def lpynFan (v : V3) : ℝ := ‖v‖

/-- HOL `ln_fan`(lp_ineqs_defs.hl:15):`lmfun (yn_fan v / 2)`. -/
noncomputable def lplnFan (v : V3) : ℝ := lmfun (lpynFan v / 2)

/--
Hol `rho_fan` (lp_ineqs_defs.hl:13):abs packages (non-negative).
-/
noncomputable def lprhoFan (v : V3) : ℝ :=
  |1 + lpConst1 * (1 - lplnFan v)|

/--
Hol `ye_fan` (lp_ineqs_defs.hl:16): dart binary distance.
-/
noncomputable def lpyeFan (d : V3 × V3) : ℝ := dist d.1 d.2

/--
HOL `rhazim_fan` (lp_ineqs_defs.hl:25): abs coefficient x azim_dart.
ERRATA (CK1d, 2026-12-08): initial error of `lmfun ‖d.1‖`; HOL `h_dart x =
Flyspeck reference: `tame_defs.hl`, line 272.
-/
noncomputable def lprhazimFan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  |1 + lpConst1 * (1 - lmfun (‖d.1‖ / 2))| * azimDart V E d

/-- HOL `azim2_fan`(lp_ineqs_defs.hl:8). -/
noncomputable def lpazim2Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  azimDart V E (fFanPairExt 0 V E d)

/-- HOL `azim3_fan`(lp_ineqs_defs.hl:9). -/
noncomputable def lpazim3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  azimDart V E (Function.invFun (fFanPairExt 0 V E) d)

/-- HOL `rhazim2_fan`(lp_ineqs_defs.hl:26). -/
noncomputable def lprhazim2Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  lprhazimFan V E (fFanPairExt 0 V E d)

/-- HOL `rhazim3_fan`(lp_ineqs_defs.hl:27). -/
noncomputable def lprhazim3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  lprhazimFan V E (Function.invFun (fFanPairExt 0 V E) d)

/--
HOL `sol_fan`(lp_ineqs_defs.hl:30):`abs (sum f (azim − pi) + 2 pi)`.
The conversion of limited face is the same as `scriptL` (infinite support 0).
-/
noncomputable def lpsolFan (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ := by
  classical
  exact if hf : f.Finite then
    |(∑ d ∈ hf.toFinset, azimDart V E d) - (f.ncard : ℝ) * Real.pi + 2 * Real.pi|
  else 0

/--
HOL `tau_fan`(lp_ineqs_defs.hl:31):`abs (tauVEF (V,E,f))`;
The Lean carrier is in `tauVEF_p2` (localization of TameLp).
-/
noncomputable def lptauFan (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  |tauVEF_p2 V E f|

/-! ## §2 The list-side composition — the X point -/

/--
The representative of Graph face `i` dart (first item of the face loop; blank default (0,0)).
-/
def repDart (gdata : GraphData) (i : Nat) : Nat × Nat :=
  (GraphData.listPairs (gdata.faces.getD i [])).getD 0 (0, 0)

/--
Image `i` on the fan side of the supermap: represents the face orbit after transport by `g`
(HOL `tau_list` / `sol_list`'s `IMAGE g` grouping of Lean).
-/
noncomputable def lpFanFace (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (g : ℕ × ℕ → V3 × V3) (gdata : GraphData) (i : Nat) :
    Set (V3 × V3) :=
  (hypermapOfFanTl V E hfan).face (g (repDart gdata i))

/--
HOL `tau_list (g,fan) = tau_fan fan ∘ IMAGE g`
-/
noncomputable def lptauList (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (gdata : GraphData) (i : Nat) : ℝ :=
  lptauFan V E (lpFanFace V E hfan g gdata i)

/--
HOL `sol_list (g,fan) = sol_fan fan ∘ IMAGE g`
-/
noncomputable def lpsolList (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (gdata : GraphData) (i : Nat) : ℝ :=
  lpsolFan V E (lpFanFace V E hfan g gdata i)

/--
** Geometric Witness Point** (HOL `X_list (g,fan) = X_fan ∘ g` / `X_list h = X_fan ∘ h`)
X-point form: dart down in `g d`, node down in `h x`, face down in
`lpFanFace i`. CK2/CK3 has the same level of national supply consumption.
-/
noncomputable def lpGeoPoint (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3) (gdata : GraphData) : LpPointX := fun v =>
  match v with
  | .inl (.azim d) => azimDart V E (g d)
  | .inl (.rhazim d) => lprhazimFan V E (g d)
  | .inl (.rho x) => lprhoFan (h x)
  | .inl (.tau i) => lptauList V E hfan g gdata i
  | .inl (.ln x) => lplnFan (h x)
  | .inl (.yn x) => lpynFan (h x)
  | .inl (.ye d) => lpyeFan (g d)
  | .inl (.sol i) => lpsolList V E hfan g gdata i
  | .inl (.y1 d) => y1Fan (g d)
  | .inl (.y2 d) => y2Fan (g d)
  | .inl (.y3 d) => y3Fan V E (g d)
  | .inl (.y4 d) => y4Fan V E (g d)
  | .inl (.y5 d) => y5Fan V E (g d)
  | .inl (.y6 d) => y6Fan (g d)
  | .azim2 d => lpazim2Fan V E (g d)
  | .azim3 d => lpazim3Fan V E (g d)
  | .rhazim2 d => lprhazim2Fan V E (g d)
  | .rhazim3 d => lprhazim3Fan V E (g d)
  | .y8 d => y8Fan V E (g d)
  | .y9 d => y9Fan V E (g d)

/-! ## §3 Nonnegativity (definitional) -/

/--
`azimDart` is not negative (continuous value `2π`, `azimFan` by `azim_nonneg`).
-/
theorem azimDart_nonneg (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    0 ≤ azimDart V E d := by
  change 0 ≤ (if d.1 = d.2 then (2 : ℝ) * Real.pi
    else (if (setOfEdge d.1 V E).ncard > 1 then azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2)
      else (2 : ℝ) * Real.pi))
  split
  · positivity
  · split
    · exact azim_nonneg _ _ _ _
    · positivity

/--
`lmfun` is not negative (`h0 = 1.26 > 1`).
-/
theorem lmfun_nonneg (t : ℝ) : 0 ≤ lmfun t := by
  unfold lmfun
  split
  · rename_i hle
    have hh0 : (0:ℝ) < h0 - 1 := by
      have : h0 = 1.26 := rfl
      norm_num [this]
    exact div_nonneg (by linarith) (le_of_lt hh0)
  · exact le_refl 0

/--
** CK1c non-negative**: non-negative at the witness point (§ 1 full defined non-negative).
-/
theorem nonnegX_lpGeoPoint (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3) (gdata : GraphData) :
    NonnegX (lpGeoPoint V E hfan g h gdata) := by
  intro v
  match v with
  | .inl (.azim d) =>
      change 0 ≤ azimDart V E (g d)
      exact azimDart_nonneg V E (g d)
  | .inl (.rhazim d) =>
      change 0 ≤ |1 + lpConst1 * (1 - lmfun (‖(g d).1‖ / 2))| * azimDart V E (g d)
      exact mul_nonneg (abs_nonneg _) (azimDart_nonneg V E (g d))
  | .inl (.rho x) =>
      change 0 ≤ |1 + lpConst1 * (1 - lmfun (‖h x‖ / 2))|
      exact abs_nonneg _
  | .inl (.tau i) =>
      change 0 ≤ |tauVEF_p2 V E (lpFanFace V E hfan g gdata i)|
      exact abs_nonneg _
  | .inl (.ln x) =>
      change 0 ≤ lmfun (‖h x‖ / 2)
      exact lmfun_nonneg _
  | .inl (.yn x) =>
      change 0 ≤ ‖h x‖
      exact norm_nonneg _
  | .inl (.ye d) =>
      change 0 ≤ dist (g d).1 (g d).2
      exact dist_nonneg
  | .inl (.sol i) =>
      change 0 ≤ lpsolFan V E (lpFanFace V E hfan g gdata i)
      unfold lpsolFan
      split
      · exact abs_nonneg _
      · exact le_refl 0
  | .inl (.y1 d) =>
      change 0 ≤ ‖(g d).1‖
      exact norm_nonneg _
  | .inl (.y2 d) =>
      change 0 ≤ ‖(g d).2‖
      exact norm_nonneg _
  | .inl (.y3 d) =>
      change 0 ≤ ‖(Function.invFun (fFanPairExt 0 V E) (g d)).1‖
      exact norm_nonneg _
  | .inl (.y4 d) =>
      change 0 ≤ dist (fFanPairExt 0 V E (g d)).1 (fFanPairExt 0 V E (g d)).2
      exact dist_nonneg
  | .inl (.y5 d) =>
      change 0 ≤ dist (Function.invFun (fFanPairExt 0 V E) (g d)).1
        (Function.invFun (fFanPairExt 0 V E) (g d)).2
      exact dist_nonneg
  | .inl (.y6 d) =>
      change 0 ≤ dist (g d).1 (g d).2
      exact dist_nonneg
  | .azim2 d =>
      change 0 ≤ azimDart V E (fFanPairExt 0 V E (g d))
      exact azimDart_nonneg V E _
  | .azim3 d =>
      change 0 ≤ azimDart V E (Function.invFun (fFanPairExt 0 V E) (g d))
      exact azimDart_nonneg V E _
  | .rhazim2 d =>
      change 0 ≤ |1 + lpConst1 * (1 - lmfun (‖(fFanPairExt 0 V E (g d)).1‖ / 2))|
        * azimDart V E (fFanPairExt 0 V E (g d))
      exact mul_nonneg (abs_nonneg _) (azimDart_nonneg V E _)
  | .rhazim3 d =>
      change 0 ≤ |1 + lpConst1 * (1 - lmfun (‖(Function.invFun (fFanPairExt 0 V E) (g d)).1‖ / 2))|
        * azimDart V E (Function.invFun (fFanPairExt 0 V E) (g d))
      exact mul_nonneg (abs_nonneg _) (azimDart_nonneg V E _)
  | .y8 d =>
      change 0 ≤ y5Fan V E (Function.invFun (fFanPairExt 0 V E) (g d))
      exact dist_nonneg
  | .y9 d =>
      change 0 ≤ dist (fFanPairExt 0 V E (g d)).1 (fFanPairExt 0 V E (g d)).2
      exact dist_nonneg

/-! ## §4 Sum-transfer kit for the main row -/

/--
`lsumR` on the non-repeated list of Finsets and shapes.
-/
theorem lsumR_map_toFinset {α : Type} [DecidableEq α] (l : List α) (F : α → ℝ)
    (hl : l.Nodup) : lsumR (l.map F) = ∑ x ∈ l.toFinset, F x := by
  induction l with
  | nil => simp [lsumR]
  | cons a t ih =>
    obtain ⟨hat, hnod⟩ := List.pairwise_cons.mp hl
    have hat2 : a ∉ t.toFinset := fun hmem =>
      hat _ (List.mem_toFinset.mp hmem) rfl
    simp only [lsumR, List.map_cons, List.toFinset_cons, Finset.sum_insert hat2,
      ih (by exact hnod)]

/--
Keep-last heavy member reasoning: `x ∈ elements.go l ↔ x ∈ l`.
-/
theorem mem_elements_go {x : Nat} : ∀ l : List Nat,
    x ∈ GraphData.elements.go l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [GraphData.elements.go]
  | cons a t ih =>
    simp only [GraphData.elements.go]
    split
    · rename_i ha
      constructor
      · intro hmem; exact List.mem_cons_of_mem a (ih.mp hmem)
      · intro h
        rcases List.mem_cons.mp h with rfl | hx
        · exact ih.mpr ha
        · exact ih.mpr hx
    · rename_i ha
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mp hx)
      · intro h
        rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mpr hx)

/--
`elements` member 's reasoning: `x ∈ g.elements ↔ x ∈ g.faces.flatten`.
-/
theorem mem_elements {gdata : GraphData} {x : Nat} :
    x ∈ gdata.elements ↔ x ∈ gdata.faces.flatten := by
  change x ∈ GraphData.elements.go gdata.faces.flatten ↔ _
  exact mem_elements_go _

/--
Keep-last to avoid repetition.
-/
theorem go_nodup : ∀ l : List Nat, (GraphData.elements.go l).Nodup := by
  intro l
  induction l with
  | nil => simp [GraphData.elements.go]
  | cons a t ih =>
    simp only [GraphData.elements.go]
    split
    · exact ih
    · rename_i ha
      refine List.nodup_cons.mpr ⟨fun hmem => ha ((mem_elements_go (l := t)).mp hmem), ih⟩

/--
`elements` No repetition.
-/
theorem nodup_elements (gdata : GraphData) : gdata.elements.Nodup :=
  go_nodup gdata.faces.flatten

/--
Convert the bijection on sets to a bijection on the corresponding finite sets.
-/
theorem bijOn_toFinset_transport {α β : Type} [DecidableEq α] {F : α → β}
    {l : List α} {s₁ : Set α} {s₂ : Set β}
    (hl : ∀ x, x ∈ l ↔ x ∈ s₁) (h : Set.BijOn F s₁ s₂) :
    Set.BijOn F (↑l.toFinset : Set α) s₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact h.mapsTo ((hl _).mp (List.mem_toFinset.mp hx))
  · intro a ha b hb hEq
    exact h.injOn ((hl _).mp (List.mem_toFinset.mp ha))
      ((hl _).mp (List.mem_toFinset.mp hb)) hEq
  · intro y hy
    obtain ⟨x, hx, hfx⟩ := h.surjOn hy
    exact ⟨x, List.mem_toFinset.mpr ((hl _).mpr hx), hfx⟩

/--
Reindex `lsumR` along an injective map on a duplicate-free list.
-/
theorem lsumR_bijOn {α β : Type} [DecidableEq α]
    (F : β → ℝ) (f : α → β) (l : List α) (hl : l.Nodup) (s : Set β)
    (hbij : Set.BijOn f (↑l.toFinset : Set α) s) (hfin : s.Finite) :
    ∑ x ∈ l.toFinset, F (f x) = ∑ v ∈ hfin.toFinset, F v := by
  classical
  let _ := hl
  have hinj : Set.InjOn f (↑l.toFinset : Set α) := fun a ha b hb heq =>
    hbij.injOn ha hb heq
  have himgset : Set.image f (↑l.toFinset : Set α) = s := by
    ext v
    constructor
    · rintro ⟨x, hx, hfx⟩
      exact hfx ▸ hbij.mapsTo hx
    · intro hv
      obtain ⟨x, hx, hfx⟩ := hbij.surjOn hv
      exact ⟨x, hx, hfx⟩
  have hfeq : l.toFinset.image f = hfin.toFinset := by
    ext v
    rw [Finset.mem_image, hfin.mem_toFinset, ← himgset, Set.mem_image]
    exact Iff.rfl
  rw [← Finset.sum_image (s := l.toFinset) (g := f) (f := F) hinj, hfeq]

/-! ## §5 MainSat — the lnsum row (`lnsum_ineq`, `lp_ineqs_proofs.vhl:376`) -/

/--
`lsumR_bijOn` Usage form: Element table (without repetition) double-fired to `V` via a collection of
`h`.
-/
theorem sum_elements_bijOn {V : Set V3} (h : ℕ → V3) {L : fgraph ℕ}
    (hbij : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V)
    (hVfin : V.Finite) :
    ∑ x ∈ (GraphData.elements ⟨L⟩).toFinset, lmfun (‖h x‖ / 2)
      = ∑ v ∈ hVfin.toFinset, lmfun (‖v‖ / 2) := by
  -- Both vertex lists have the same members as the flattened face list.
  have hl : ∀ x : Nat,
      x ∈ GraphData.elements ⟨L⟩ ↔ x ∈ Kepler.Text.TameLp.elementsOfList L := by
    intro x
    change x ∈ GraphData.elements ⟨L⟩ ↔ x ∈ L.flatten.eraseDups
    have h1 : x ∈ GraphData.elements ⟨L⟩ ↔ x ∈ ((⟨L⟩ : GraphData).faces.flatten) :=
      mem_elements
    rw [h1]
    have hfaces : ((⟨L⟩ : GraphData).faces.flatten) = L.flatten := rfl
    rw [hfaces]
    exact (List.mem_eraseDups (a := x) (l := L.flatten)).symm
  have hbij2 : Set.BijOn h
      (↑(GraphData.elements ⟨L⟩).toFinset : Set ℕ) V :=
    bijOn_toFinset_transport (F := h) hl hbij
  exact lsumR_bijOn (F := fun v => lmfun (‖v‖ / 2)) (f := h)
    (GraphData.elements ⟨L⟩) (nodup_elements ⟨L⟩) V hbij2 hVfin

/--
**CK1c Main**: The main and constant line of the witness point equals `scriptL V`
Flyspeck references: `lnsum_ineq`.
`lmfun ∘ (norm / 2)`).
-/
theorem lnSumX_geo_eq_scriptL {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}
    {L : fgraph ℕ} (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3)
    (hbij : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V)
    (hVfin : V.Finite) :
    LnSumX ⟨L⟩ (lpGeoPoint V E hfan g h ⟨L⟩) = scriptL V := by
  have hsum : LnSumX ⟨L⟩ (lpGeoPoint V E hfan g h ⟨L⟩)
      = ∑ x ∈ (GraphData.elements ⟨L⟩).toFinset, lmfun (‖h x‖ / 2) := by
    rw [LnSumX, lsumR_map_toFinset _ _ (nodup_elements ⟨L⟩)]
    refine Finset.sum_congr rfl fun x _ => ?_
    show lpGeoPoint V E hfan g h ⟨L⟩ (.inl (.ln x)) = lmfun (‖h x‖ / 2)
    rfl
  rw [hsum, sum_elements_bijOn h hbij hVfin]
  unfold scriptL
  rw [dite_eq_left hVfin]

/--
Flyspeck references: `lnsum_ineq`, `Contravening`.
The contravening packing supplies `scriptL V > 12` for the graph witness.
-/
theorem mainSatX_of_contravening {V : Set V3} {hfan : FAN 0 V (Kepler.Assembly.ESTD V)}
    {L : fgraph ℕ} (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3)
    (hbij : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V)
    (hVfin : V.Finite) (hc : Kepler.Assembly.Contravening V) :
    MainSatX ⟨L⟩ (lpGeoPoint V (Kepler.Assembly.ESTD V) hfan g h ⟨L⟩) := by
  have hsum := lnSumX_geo_eq_scriptL (V := V) (E := Kepler.Assembly.ESTD V)
    (hfan := hfan) (L := L) g h hbij hVfin
  rw [MainSatX, hsum]
  have h12 : (12 : ℝ) < Kepler.Assembly.scriptL V := hc.2.2.1
  exact le_of_lt h12

/-! ## §6 Axiom probes -/


end Kepler.Text.LP.GeoCore.Point
end

/-! ### Section: `LpRealConstBounds` -/
section
namespace Kepler.Text.LP.GeoCore.RealConst

open Kepler.Text Kepler.Text.LP.G5 Kepler.Text.LP.GeoCore.Point

/-! ## §1 Inductive alternating Taylor brackets for `sin` and `cos` on `[0, ∞)` -/

/-- Partial sum of the cosine Taylor series up to term `n` (degree `2n`). -/
noncomputable def cosPartial : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => cosPartial n t + (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial :
    ℝ)

/-- Partial sum of the sine Taylor series up to term `n` (degree `2n + 1`). -/
noncomputable def sinPartial : ℕ → ℝ → ℝ
  | 0, t => t
  | n + 1, t => sinPartial n t + (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1) + 1) / ((2 * (n + 1) +
    1).factorial : ℝ)

private theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hge : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) :
    f 0 ≤ f t := by
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hD : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
      (fun x hx => by
        rw [(hd x).deriv]
        exact hge x (le_of_lt (by simpa [interior_Ici, Set.mem_Ioi] using hx)))
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private theorem le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hle : ∀ x : ℝ, 0 ≤ x → f' x ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ f 0 := by
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hD : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have ha : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
      (fun x hx => by
        rw [(hd x).deriv]
        exact hle x (le_of_lt (by simpa [interior_Ici, Set.mem_Ioi] using hx)))
  exact ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private theorem hasDerivAt_sinPartial (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => sinPartial n t) (cosPartial n x) x := by
  induction n with
  | zero =>
    exact hasDerivAt_id' x
  | succ n ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * (n + 1) + 1))
        (((2 * (n + 1) + 1 : ℕ) : ℝ) * x ^ (2 * (n + 1))) x :=
      hasDerivAt_pow (2 * (n + 1) + 1) x
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial :
          ℝ))
        ((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) x := by
      have h1 := (hpow.const_mul ((-1 : ℝ) ^ (n + 1))).div_const (((2 * (n + 1) + 1).factorial : ℝ))
      have hfac : ((2 * (n + 1) + 1).factorial : ℝ)
          = ((2 * (n + 1) + 1 : ℕ) : ℝ) * ((2 * (n + 1)).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hnz : (((2 * (n + 1) + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have heq : (-1 : ℝ) ^ (n + 1) * (↑(2 * (n + 1) + 1) * x ^ (2 * (n + 1))) /
            ↑(2 * (n + 1) + 1).factorial
          = (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ↑(2 * (n + 1)).factorial := by
        rw [hfac]; field_simp [hnz]
      rw [heq] at h1
      exact h1
    exact ih.add hterm

private theorem hasDerivAt_cosPartial_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => cosPartial (n + 1) t) (-sinPartial n x) x := by
  induction n with
  | zero =>
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + (-1 : ℝ) ^ 1 * t ^ 2 / ((2 : ℕ).factorial : ℝ))
        (0 + (-1 : ℝ) ^ 1 * (2 * x ^ 1) / ((2 : ℕ).factorial : ℝ)) x :=
      (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_pow 2 x).const_mul _).div_const _)
    have h2 : (0 + (-1 : ℝ) ^ 1 * (2 * x ^ 1) / ((2 : ℕ).factorial : ℝ)) = -x := by
      rw [show (2 : ℕ).factorial = 2 by rfl]; push_cast; ring
    rw [h2] at h1
    exact h1
  | succ n ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * (n + 2)))
        (((2 * (n + 2) : ℕ) : ℝ) * x ^ (2 * (n + 1) + 1)) x := by
      have := hasDerivAt_pow (2 * (n + 2)) x
      simpa [show 2 * (n + 2) - 1 = 2 * (n + 1) + 1 by omega] using this
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (n + 2) * t ^ (2 * (n + 2)) / ((2 * (n + 2)).factorial : ℝ))
        (-((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ))) x := by
      have h1 := (hpow.const_mul ((-1 : ℝ) ^ (n + 2))).div_const (((2 * (n + 2)).factorial : ℝ))
      have hfac : ((2 * (n + 2)).factorial : ℝ)
          = ((2 * (n + 2) : ℕ) : ℝ) * ((2 * (n + 1) + 1).factorial : ℝ) := by
        have : 2 * (n + 2) = (2 * (n + 1) + 1) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hnz : (((2 * (n + 2) : ℕ) : ℝ)) ≠ 0 := by positivity
      have heq : (-1 : ℝ) ^ (n + 2) * (↑(2 * (n + 2)) * x ^ (2 * (n + 1) + 1)) /
            ↑(2 * (n + 2)).factorial
          = -((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ↑(2 * (n + 1) + 1).factorial) := by
        rw [hfac, pow_succ]; field_simp [hnz]
      rw [heq] at h1
      exact h1
    have hsum := ih.add hterm
    have heq2 : -sinPartial n x +
        -((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ↑(2 * (n + 1) + 1).factorial)
        = -sinPartial (n + 1) x := by
      rw [sinPartial]; ring
    rw [heq2] at hsum
    exact hsum

private theorem cosPartial_zero (n : ℕ) : cosPartial n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cosPartial
    rw [ih, zero_pow (by omega : 2 * (n + 1) ≠ 0)]
    ring

private theorem sinPartial_zero (n : ℕ) : sinPartial n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sinPartial
    rw [ih, zero_pow (by omega : 2 * (n + 1) + 1 ≠ 0)]
    ring

/-- Alternating Taylor bounds for `sin` and `cos` for all `k : ℕ` and `t ≥ 0`:
even index `2k` gives upper bounds, odd index `2k + 1` gives lower bounds. -/
theorem trig_taylor_bounds (k : ℕ) :
    ∀ t : ℝ, 0 ≤ t →
      Real.cos t ≤ cosPartial (2 * k) t ∧
      Real.sin t ≤ sinPartial (2 * k) t ∧
      cosPartial (2 * k + 1) t ≤ Real.cos t ∧
      sinPartial (2 * k + 1) t ≤ Real.sin t := by
  induction k with
  | zero =>
    have hc1 : ∀ t : ℝ, 0 ≤ t → cosPartial 1 t ≤ Real.cos t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.cos s - cosPartial 1 s)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPartial_succ 0 x))
        (fun x hx => by have := Real.sin_le hx; simp only [sinPartial]; linarith) ht
      simp only [Real.cos_zero, cosPartial_zero, sub_self] at h0
      linarith
    have hs1 : ∀ t : ℝ, 0 ≤ t → sinPartial 1 t ≤ Real.sin t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.sin s - sinPartial 1 s)
        (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPartial 1 x))
        (fun x hx => by linarith [hc1 x hx]) ht
      simp only [Real.sin_zero, sinPartial_zero, sub_self] at h0
      linarith
    intro t ht
    exact ⟨by simpa [cosPartial] using Real.cos_le_one t,
           by simpa [sinPartial] using Real.sin_le ht,
           hc1 t ht, hs1 t ht⟩
  | succ k ih =>
    have hc_even : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosPartial (2 * (k + 1)) t := fun t ht => by
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx]
      have h0 := le_of_hasDerivAt_nonpos (f := fun s => Real.cos s - cosPartial ((2 * k + 1) + 1) s)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPartial_succ (2 * k + 1) x))
        (fun x hx => by linarith [(ih x hx).2.2.2]) ht
      simp only [Real.cos_zero, cosPartial_zero, sub_self] at h0
      linarith
    have hs_even : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinPartial (2 * (k + 1)) t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonpos (f := fun s => Real.sin s - sinPartial (2 * (k + 1)) s)
        (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPartial (2 * (k + 1)) x))
        (fun x hx => by linarith [hc_even x hx]) ht
      simp only [Real.sin_zero, sinPartial_zero, sub_self] at h0
      linarith
    have hc_odd : ∀ t : ℝ, 0 ≤ t → cosPartial (2 * (k + 1) + 1) t ≤ Real.cos t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.cos s - cosPartial (2 * (k + 1) + 1) s)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPartial_succ (2 * (k + 1)) x))
        (fun x hx => by linarith [hs_even x hx]) ht
      simp only [Real.cos_zero, cosPartial_zero, sub_self] at h0
      linarith
    have hs_odd : ∀ t : ℝ, 0 ≤ t → sinPartial (2 * (k + 1) + 1) t ≤ Real.sin t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.sin s - sinPartial (2 * (k + 1) + 1) s)
        (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPartial (2 * (k + 1) + 1) x))
        (fun x hx => by linarith [hc_odd x hx]) ht
      simp only [Real.sin_zero, sinPartial_zero, sub_self] at h0
      linarith
    intro t ht
    exact ⟨hc_even t ht, hs_even t ht, hc_odd t ht, hs_odd t ht⟩

/-! ## §2 18-digit brackets for `π`, `arcsin(1/3)`, `sol0`, `sol0/π`, `rho218`, `√8` -/

/-- Exact rational endpoints (20-digit `π` from Mathlib, 18-digit derived). -/
def piLoQ : ℚ := 3.14159265358979323846
/-- Rational upper bound on π. -/
def piHiQ : ℚ := 3.14159265358979323847
/-- Rational lower bound on the solid-angle reference value. -/
def sol0LoQ : ℚ := 0.551285598432530805
/-- Rational upper bound on the solid-angle reference value. -/
def sol0HiQ : ℚ := 0.551285598432530811
/-- Rational lower bound on the ratio of the solid-angle reference value to π. -/
def spiLoQ : ℚ := 0.175479656091821808
/-- Rational upper bound on the ratio of the solid-angle reference value to π. -/
def spiHiQ : ℚ := 0.175479656091821813
/-- Rational lower bound on the radial LP weight at edge length 2.18. -/
def r218LoQ : ℚ := 1.060742957877938318
/-- Rational upper bound on the radial LP weight at edge length 2.18. -/
def r218HiQ : ℚ := 1.060742957877938320
/-- Rational lower bound on the square root of eight. -/
def s8LoQ : ℚ := 2.828427124746190097
/-- Rational upper bound on the square root of eight. -/
def s8HiQ : ℚ := 2.828427124746190098

/-- True real `rho(2.18) = 1 + (sol0 / π) * (9 / 26)`. -/
noncomputable def lpRho218 : ℝ := 1 + lpConst1 * (9 / 26 : ℝ)

theorem pi_bounds_d20 : (piLoQ : ℝ) < Real.pi ∧ Real.pi < (piHiQ : ℝ) := by
  have h1 : ((piLoQ : ℚ) : ℝ) = 3.14159265358979323846 := by unfold piLoQ; norm_num
  have h2 : ((piHiQ : ℚ) : ℝ) = 3.14159265358979323847 := by unfold piHiQ; norm_num
  rw [h1, h2]
  exact ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩

/-- 18-digit bracket for `arcsin(1/3)` via degree-17 upper / degree-15 lower
sine Taylor polynomials (`trig_taylor_bounds 4` / `trig_taylor_bounds 3`). -/
theorem arcsin_third_bounds_d18 :
    (0.339836909454121937 : ℝ) < Real.arcsin (1 / 3) ∧
      Real.arcsin (1 / 3) < (0.339836909454121938 : ℝ) := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  set a := Real.arcsin (1 / 3) with ha
  have hamem : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have ht1 : (0.339836909454121937 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have ht2 : (0.339836909454121938 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have hsa : Real.sin a = 1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hup := (trig_taylor_bounds 4 0.339836909454121937 (by norm_num)).2.1
  have hlo := (trig_taylor_bounds 3 0.339836909454121938 (by norm_num)).2.2.2
  have hnum_up : sinPartial (2 * 4) (0.339836909454121937 : ℝ) < 1 / 3 := by
    norm_num [sinPartial, Nat.factorial]
  have hnum_lo : (1 / 3 : ℝ) < sinPartial (2 * 3 + 1) (0.339836909454121938 : ℝ) := by
    norm_num [sinPartial, Nat.factorial]
  have hlt1 : Real.sin 0.339836909454121937 < Real.sin a := by rw [hsa]; linarith
  have hlt2 : Real.sin a < Real.sin 0.339836909454121938 := by rw [hsa]; linarith
  exact ⟨(Real.strictMonoOn_sin.lt_iff_lt ht1 hamem).mp hlt1,
    (Real.strictMonoOn_sin.lt_iff_lt hamem ht2).mp hlt2⟩

/-- 18-digit bracket for `sol0 = 3 * arccos(1/3) - π`. -/
theorem sol0_bounds_d18 : (sol0LoQ : ℝ) < sol0 ∧ sol0 < (sol0HiQ : ℝ) := by
  obtain ⟨ha1, ha2⟩ := arcsin_third_bounds_d18
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  have heq : sol0 = Real.pi / 2 - 3 * Real.arcsin (1 / 3) := by
    unfold sol0
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    ring
  have h1 : ((piLoQ : ℚ) : ℝ) = 3.14159265358979323846 := by unfold piLoQ; norm_num
  have h2 : ((piHiQ : ℚ) : ℝ) = 3.14159265358979323847 := by unfold piHiQ; norm_num
  have h3 : ((sol0LoQ : ℚ) : ℝ) = 0.551285598432530805 := by unfold sol0LoQ; norm_num
  have h4 : ((sol0HiQ : ℚ) : ℝ) = 0.551285598432530811 := by unfold sol0HiQ; norm_num
  rw [heq, h3, h4]
  rw [h1] at hp1; rw [h2] at hp2
  constructor <;> linarith

/-- Closes U1 TODO `SOL0M-LT`: `(sol0M : ℝ) < sol0`. -/
theorem sol0M_lt_sol0 : ((sol0M : ℚ) : ℝ) < sol0 := by
  have h := sol0_bounds_d18.1
  have hcast : ((sol0M : ℚ) : ℝ) < ((sol0LoQ : ℚ) : ℝ) := by
    unfold sol0M sol0LoQ; norm_num
  linarith

/-- Clean proof that `0 < sol0` and `0 ≤ lpConst1`. -/
theorem sol0_pos_clean : (0 : ℝ) < sol0 := by
  have h := sol0_bounds_d18.1
  have h0 : (0 : ℝ) < ((sol0LoQ : ℚ) : ℝ) := by unfold sol0LoQ; norm_num
  linarith

theorem lpConst1_nonneg_clean : (0 : ℝ) ≤ lpConst1 :=
  div_nonneg (le_of_lt sol0_pos_clean) (le_of_lt Real.pi_pos)

/-- 18-digit bracket for `lpConst1 = sol0 / π`. -/
theorem lpConst1_bounds_d18 : (spiLoQ : ℝ) < lpConst1 ∧ lpConst1 < (spiHiQ : ℝ) := by
  obtain ⟨hs1, hs2⟩ := sol0_bounds_d18
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  have hp_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  unfold lpConst1
  constructor
  · rw [lt_div_iff₀ hp_pos]
    have hmul : ((spiLoQ : ℚ) : ℝ) * Real.pi < ((spiLoQ : ℚ) : ℝ) * ((piHiQ : ℚ) : ℝ) :=
      mul_lt_mul_of_pos_left hp2 (by unfold spiLoQ; norm_num)
    have hrat : ((spiLoQ : ℚ) : ℝ) * ((piHiQ : ℚ) : ℝ) ≤ ((sol0LoQ : ℚ) : ℝ) := by
      unfold spiLoQ piHiQ sol0LoQ; norm_num
    linarith
  · rw [div_lt_iff₀ hp_pos]
    have hmul : ((spiHiQ : ℚ) : ℝ) * ((piLoQ : ℚ) : ℝ) < ((spiHiQ : ℚ) : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_left hp1 (by unfold spiHiQ; norm_num)
    have hrat : ((sol0HiQ : ℚ) : ℝ) ≤ ((spiHiQ : ℚ) : ℝ) * ((piLoQ : ℚ) : ℝ) := by
      unfold sol0HiQ spiHiQ piLoQ; norm_num
    linarith

/-- 18-digit bracket for `lpRho218 = 1 + (sol0 / π) * (9 / 26)`. -/
theorem lpRho218_bounds_d18 : (r218LoQ : ℝ) < lpRho218 ∧ lpRho218 < (r218HiQ : ℝ) := by
  obtain ⟨h1, h2⟩ := lpConst1_bounds_d18
  unfold lpRho218
  have hlo : ((r218LoQ : ℚ) : ℝ) ≤ 1 + ((spiLoQ : ℚ) : ℝ) * (9 / 26 : ℝ) := by
    unfold r218LoQ spiLoQ; norm_num
  have hhi : 1 + ((spiHiQ : ℚ) : ℝ) * (9 / 26 : ℝ) ≤ ((r218HiQ : ℚ) : ℝ) := by
    unfold r218HiQ spiHiQ; norm_num
  constructor <;> linarith

/-- 18-digit bracket for `√8`. -/
theorem sqrt8_bounds_d18 : (s8LoQ : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < (s8HiQ : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by unfold s8LoQ; norm_num)]
    unfold s8LoQ; norm_num
  · rw [Real.sqrt_lt' (by unfold s8HiQ; norm_num)]
    unfold s8HiQ; norm_num

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.RealConst
end

/-! ### Section: `LpRealEmitBridge` -/
section
namespace Kepler.Text.LP.GeoCore.RealEmit

open Kepler.Text Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealConst

/-! ## §1 True-real-constant model rows (`modelOfReal`) -/

/-- Exact real-constant model row for all 226 `FamX` families (42 irrational-
constant arms replace `piM`/`sol0M`/`spiM`/`r218M`/`s8M` by true `ℝ` values;
184 exact-rational arms delegate to `modelOfXR`). -/
noncomputable def modelOfReal (g : GraphData) : FamX → Nat → ModelRowXR
  | .inl .azim_sum, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 2 * Real.pi }
  | .inl .azim_sum_neg, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(2 * Real.pi) }
  | .inl .rhazim_sum, i =>
      { lc := (LpVarX.inl (LpVar.rho (el g i)), -(2 * Real.pi)) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 0 }
  | .inl .rhazim_sum_neg, i =>
      { lc := (LpVarX.inl (LpVar.rho (el g i)), 2 * Real.pi) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := 0 }
  | .inl .tau_sum3, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl
        (LpVar.rhazim d), (1 : ℝ))),
        rhs := 1 * (Real.pi + sol0) }
  | .inl .tau_sum3_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl
        (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(1 * (Real.pi + sol0)) }
  | .inl .tau_sum4, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl
        (LpVar.rhazim d), (1 : ℝ))),
        rhs := 2 * (Real.pi + sol0) }
  | .inl .tau_sum4_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl
        (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(2 * (Real.pi + sol0)) }
  | .inl .tau_sum5, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl
        (LpVar.rhazim d), (1 : ℝ))),
        rhs := 3 * (Real.pi + sol0) }
  | .inl .tau_sum5_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl
        (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(3 * (Real.pi + sol0)) }
  | .inl .tau_sum6, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl
        (LpVar.rhazim d), (1 : ℝ))),
        rhs := 4 * (Real.pi + sol0) }
  | .inl .tau_sum6_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl
        (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(4 * (Real.pi + sol0)) }
  | .inl .sol_sum3, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim
        d), (1 : ℝ))),
        rhs := 1 * Real.pi }
  | .inl .sol_sum3_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim
        d), (-1 : ℝ))),
        rhs := -(1 * Real.pi) }
  | .inl .sol_sum4, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim
        d), (1 : ℝ))),
        rhs := 2 * Real.pi }
  | .inl .sol_sum4_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim
        d), (-1 : ℝ))),
        rhs := -(2 * Real.pi) }
  | .inl .sol_sum5, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim
        d), (1 : ℝ))),
        rhs := 3 * Real.pi }
  | .inl .sol_sum5_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim
        d), (-1 : ℝ))),
        rhs := -(3 * Real.pi) }
  | .inl .sol_sum6, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim
        d), (1 : ℝ))),
        rhs := 4 * Real.pi }
  | .inl .sol_sum6_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim
        d), (-1 : ℝ))),
        rhs := -(4 * Real.pi) }
  | .inl .rho_def, i =>
      { lc := [(LpVarX.inl (LpVar.rho (el g i)), 1), (LpVarX.inl (LpVar.ln (el g i)), lpConst1)],
        rhs := 1 + lpConst1 }
  | .inl .azim_hi, i => { lc := [(LpVarX.inl (LpVar.azim (dr g i)), 1)], rhs := Real.pi }
  | .inl .rhazim_hi, i => { lc := [(LpVarX.inl (LpVar.rhazim (dr g i)), 1)], rhs := Real.pi + sol0 }
  | .inl .rho_hi, i => { lc := [(LpVarX.inl (LpVar.rho (el g i)), 1)], rhs := 1 + lpConst1 }
  | .inl .RHB, i =>
      { lc := [(LpVarX.inl (LpVar.rhazim (dr g i)), 1), (LpVarX.inl (LpVar.azim (dr g i)), -(1 +
        lpConst1))],
        rhs := 0 }
  | .RHBHI, i =>
      { lc := [(LpVarX.inl (LpVar.azim (dr g i)), lpRho218), (LpVarX.inl (LpVar.rhazim (dr g i)),
        -1)],
        rhs := 0 }
  | .RHBLO, i =>
      { lc := [(LpVarX.inl (LpVar.rhazim (dr g i)), 1), (LpVarX.inl (LpVar.azim (dr g i)),
        -lpRho218)],
        rhs := 0 }
  | .rho_def_neg, i =>
      { lc := [(LpVarX.inl (LpVar.rho (el g i)), -1), (LpVarX.inl (LpVar.ln (el g i)), -lpConst1)],
        rhs := -(1 + lpConst1) }
  | .sol_hi, i => { lc := [(LpVarX.inl (LpVar.sol i), 1)], rhs := 4 * Real.pi }
  | .crossdiag, i =>
      { lc := (modelOfXR g .crossdiag i).lc
        rhs := (-126951 / 25000 : ℝ) + Real.sqrt 8 }
  | .ineq73, i =>
      { lc := (modelOfXR g .ineq73 i).lc
        rhs := (-5687 / 2500 : ℝ) + (-149 / 200 : ℝ) * Real.sqrt 8 }
  | .ineq74, i =>
      { lc := (modelOfXR g .ineq74 i).lc
        rhs := (-5687 / 2500 : ℝ) + (-149 / 200 : ℝ) * Real.sqrt 8 }
  | .ineq82, i => { lc := (modelOfXR g .ineq82 i).lc, rhs := (-126951 / 25000 : ℝ) + Real.sqrt 8 }
  | .ineq85, i =>
      { lc := (modelOfXR g .ineq85 i).lc
        rhs := (6154 / 3125 : ℝ) + (-583 / 8000 : ℝ) * Real.sqrt 8 }
  | .ineq86, i =>
      { lc := (modelOfXR g .ineq86 i).lc
        rhs := (21 / 250 : ℝ) + (-583 / 8000 : ℝ) * Real.sqrt 8 }
  | f, i => modelOfXR g f i

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.RealEmit
end
