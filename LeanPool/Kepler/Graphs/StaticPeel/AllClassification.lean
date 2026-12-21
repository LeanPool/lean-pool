/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: TameFgraphBridgeAll, TriClassification, QuadClassification,
-- PentClassification, HexClassification, AllClassification
module

public import LeanPool.Kepler.Graphs.StaticCert.HexCertChain
public import LeanPool.Kepler.Graphs.StaticCert.PentCertChain
public import LeanPool.Kepler.Graphs.StaticCert.QuadCertChain
public import LeanPool.Kepler.Graphs.StaticCert.TriCertChain
public import LeanPool.Kepler.Graphs.StaticPeel.TameFgraphBridge

/-! ### Section: `TameFgraphBridgeAll` -/

@[expose] public section

section
namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert

/-- Full `S7`-admissible tame planar hypermap predicate (for ALL 4 families
`Tri`/`Quad`/`Pent`/`Hex`).
For `maxFace ≤ 4` (`Tri`/`Quad`), `StaticTamePlanarHypermap H` automatically implies this via
`admissibleS7Hypermap_of_tamePlanar_le4`; for `Contravening V`, `mqmsmab` + `admissibleS7_hypermap`
directly supplies both components. -/
def StaticTamePlanarS7Hypermap {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  StaticTamePlanarHypermap H ∧ ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH

/-- Transport existence of a face of exact length `k` from `H` to `L` along `H.Iso (HL L hL)`. -/
theorem exists_face_length_of_iso {α : Type*} [DecidableEq α]
    {H : Hypermap α} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hiso : H.Iso (HL L hL)) {k : ℕ}
    (hex : ∃ x ∈ H.darts, (H.face x).ncard = k) :
    ∃ F ∈ L, F.length = k := by
  obtain ⟨x, hx, hxk⟩ := hex
  obtain ⟨f, hbij, hcomm⟩ := hiso
  have hfxD : f x ∈ (HL L hL).darts := hbij.1 hx
  obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp ((mem_darts_HL_iff hL).mp hfxD)
  have hfi : (HL L hL).face (f x) = f '' H.face x :=
    iso_orbit_image H.faceMap_permutes (fun a ha => (hcomm a ha).2.2) hx
  have hfc : (H.face x).ncard = F.length := by
    rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← hfi,
      face_HL_eq_listPairs hL hFL (hUniq F hFL) hdF, listPairs_set_ncard hL hFL]
  exact ⟨F, hFL, hfc.symm.trans hxk⟩

/-- **General `S7` Extraction (`tamePlanarS7_to_staticFgraph`)**:
From ANY `StaticTamePlanarHypermap H` + `∃ wH, AdmissibleS7Hypermap H wH` with
`∀ x ∈ H.darts, (H.face x).ncard ≤ maxFace` (for ANY `maxFace`, in particular `5` or `6`),
extracts `L : fgraph ℕ` with `GoodList L`, `AllUniq L`, `GoodListNodesStatic L hL`,
`H.Iso (HL L hL)`, `StaticIsRestricted (HL L hL)`, `tameTightS7_fgraph L`, and
`∀ F ∈ L, F.length ≤ maxFace`! -/
theorem tamePlanarS7_to_staticFgraph {α : Type*} [DecidableEq α]
    {H : Hypermap α} (htp : StaticTamePlanarHypermap H)
    (hS7 : ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH)
    {maxFace : ℕ} (hmaxF_H : ∀ x ∈ H.darts, (H.face x).ncard ≤ maxFace) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      AllUniq L ∧ GoodListNodesStatic L hL ∧
      H.Iso (HL L hL) ∧
      StaticIsRestricted (HL L hL) ∧
      tameTightS7_fgraph L ∧
      (∀ F ∈ L, F.length ≤ maxFace) := by
  obtain ⟨wH, hadm⟩ := hS7
  have hres := staticTamePlanar_isRestricted htp
  obtain ⟨L, hL, hUniq, hGN, hiso, hresL⟩ := isRestricted_to_staticFgraph H hres
  have htameL := tameTightS7_fgraph_of_hypermap_s7 htp hadm hUniq hGN hiso
  refine ⟨L, hL, hUniq, hGN, hiso, hresL, htameL, fun face hface => ?_⟩
  obtain ⟨f, hbij, hcomm⟩ := hiso
  have hlp_ne : listPairs face ≠ [] :=
    List.length_pos_iff_ne_nil.mp (by rw [listPairs_length]; exact List.length_pos_iff_ne_nil.mpr
      (hL.2.1 face hface))
  obtain ⟨d, hdlp⟩ := List.exists_mem_of_ne_nil _ hlp_ne
  obtain ⟨x, hx, hfx⟩ := hbij.2.2 ((mem_darts_HL_iff hL).mpr (rxMemListDarts.mpr ⟨face, hface,
    hdlp⟩))
  have hfc : (H.face x).ncard = face.length := by
    have hfi : (HL L hL).face (f x) = f '' H.face x :=
      iso_orbit_image H.faceMap_permutes (fun a ha => (hcomm a ha).2.2) hx
    rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← hfi, hfx,
      face_HL_eq_listPairs hL hface (hUniq face hface) hdlp, listPairs_set_ncard hL hface]
  rw [← hfc]; exact hmaxF_H x hx

end Kepler.Text.Tame.Static
end

/-! ### Section: `TriClassification` -/
section
namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert
open Kepler.Graphs.StaticCert.TriCert

/-- Pure `fgraph`-level `Tri S7` classification via `StaticPeel` + pure-kernel `TriCertChain`. -/
theorem static_tame_classification_tri_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L)
    (hmax3 : ∀ F ∈ L, F.length ≤ 3)
    (W : AzimTauWitness L) :
    inIso L {a | a ∈ Kepler.Graphs.StaticCert.TriArchTree.triArchTree.toListAux []} := by
  have hL_ne : L ≠ [] := by
    intro hnil
    have h10 := htame.2.1.1
    simp [vertsF, hnil] at h10
  obtain ⟨F₀, hF₀⟩ := List.exists_mem_of_ne_nil L hL_ne
  have hF₀_len : F₀.length = 3 := by
    have h9 := htame.1 F₀ hF₀
    have hm := hmax3 F₀ hF₀
    omega
  obtain ⟨φ, hemb⟩ := staticPeel_seed hL hUniq hGN hRest hF₀
  rw [hF₀_len] at hemb
  exact certified_tri_seed L hL hUniq hGN hRest htame hmax3 W φ hemb

/-- **End-to-End `Tri S7` Tame Planar Hypermap Classification (`static_tame_classification_tri`)**:
Every `StaticTamePlanarHypermap H` with all faces of size `≤ 3` is hypermap-isomorphic to a
static `fgraph ℕ` `L` that is graph-isomorphic to an entry of `Kepler.Graphs.TriData` — proved in
True Standard Three with ZERO `PlaneGraphs` / `Jcajydu` / `TameList10..65` / `Hypermap.Part02`! -/
theorem static_tame_classification_tri {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hmax3 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 3)
    (hW : ∀ L hL, AllUniq L → GoodListNodesStatic L hL → H.Iso (HL L hL) → Nonempty (AzimTauWitness
      L)) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Graphs.StaticCert.TriArchTree.triArchTree.toListAux
        []} := by
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, hmaxL⟩ :=
    tamePlanar_le4_to_staticFgraph htp (maxFace := 3) (by omega) hmax3
  obtain ⟨W⟩ := hW L hL hUniq hGN hiso
  exact ⟨L, hL, hiso, static_tame_classification_tri_fgraph hUniq hGN hRest htame hmaxL W⟩

end Kepler.Text.Tame.Static
end

/-! ### Section: `QuadClassification` -/
section
namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert
open Kepler.Graphs.StaticCert.QuadCert

/-- Pure `fgraph`-level `Quad S7` classification via `StaticPeel` + pure-kernel `QuadCertChain`. -/
theorem static_tame_classification_quad_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L)
    (hmax4 : ∀ F ∈ L, F.length ≤ 4)
    (hex4 : ∃ F ∈ L, F.length = 4)
    (W : AzimTauWitness L) :
    inIso L {a | a ∈ Kepler.Graphs.StaticCert.QuadArchTree.quadArchTree.toListAux []} := by
  obtain ⟨F₀, hF₀, hF₀_len⟩ := hex4
  obtain ⟨φ, hemb⟩ := staticPeel_seed hL hUniq hGN hRest hF₀
  rw [hF₀_len] at hemb
  exact certified_quad_seed L hL hUniq hGN hRest htame hmax4 W φ hemb

/-- **End-to-End `Quad S7` Tame Planar Hypermap Classification
(`static_tame_classification_quad`)**:
Every `StaticTamePlanarHypermap H` with `maxFace = 4` (`∀ x, |face x| ≤ 4` and `∃ x, |face x| = 4`)
is hypermap-isomorphic to a static `fgraph ℕ` `L` graph-isomorphic to an entry of `QuadData`. -/
theorem static_tame_classification_quad {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hmax4 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 4)
    (hex4 : ∃ x ∈ H.darts, (H.face x).ncard = 4)
    (hW : ∀ L hL, AllUniq L → GoodListNodesStatic L hL → H.Iso (HL L hL) → Nonempty (AzimTauWitness
      L)) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈
        Kepler.Graphs.StaticCert.QuadArchTree.quadArchTree.toListAux []} := by
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, hmaxL⟩ :=
    tamePlanar_le4_to_staticFgraph htp (maxFace := 4) (le_refl 4) hmax4
  have hex4L : ∃ F ∈ L, F.length = 4 := by
    obtain ⟨x, hx, hx4⟩ := hex4
    obtain ⟨f, hbij, hcomm⟩ := hiso
    have hfxD : f x ∈ (HL L hL).darts := hbij.1 hx
    obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp ((mem_darts_HL_iff hL).mp hfxD)
    have hfi : (HL L hL).face (f x) = f '' H.face x :=
      iso_orbit_image H.faceMap_permutes (fun a ha => (hcomm a ha).2.2) hx
    have hlen : F.length = 4 := by
      have hfc : (H.face x).ncard = F.length := by
        rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← hfi,
          face_HL_eq_listPairs hL hFL (hUniq F hFL) hdF, listPairs_set_ncard hL hFL]
      omega
    exact ⟨F, hFL, hlen⟩
  obtain ⟨W⟩ := hW L hL hUniq hGN hiso
  exact ⟨L, hL, hiso, static_tame_classification_quad_fgraph hUniq hGN hRest htame hmaxL hex4L W⟩

/-- **Combined End-to-End `Tri ∪ Quad S7` Classification (`static_tame_classification_tri_quad`)**:
Every `StaticTamePlanarHypermap H` with `maxFace ≤ 4` is hypermap-isomorphic to a static `fgraph ℕ`
`L` that is graph-isomorphic to an entry of `TriData ++ QuadData` — proved in True Standard Three
with ZERO transitive imports of `PlaneGraphs`, `TameSpine`, `Reduction`, `Jcajydu`,
`TameList10..65`, `Hypermap.Part02`, `FaceDivision`, `InvariantsA/B/C`, or `GoodGraphV4`! -/
theorem static_tame_classification_tri_quad {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hmax4 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 4)
    (hW : ∀ L hL, AllUniq L → GoodListNodesStatic L hL → H.Iso (HL L hL) → Nonempty (AzimTauWitness
      L)) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Graphs.StaticCert.TriArchTree.triArchTree.toListAux
        [] ++
                                          Kepler.Graphs.StaticCert.QuadArchTree.quadArchTree.toListAux
                                            []} := by
  by_cases hex4 : ∃ x ∈ H.darts, (H.face x).ncard = 4
  · obtain ⟨L, hL, hiso, a, ha, hLa⟩ := static_tame_classification_quad H htp hmax4 hex4 hW
    exact ⟨L, hL, hiso, a, List.mem_append_right _ ha, hLa⟩
  · have hmax3 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 3 := by
      intro x hx
      have h4 := hmax4 x hx
      have hne4 : (H.face x).ncard ≠ 4 := fun h => hex4 ⟨x, hx, h⟩
      omega
    obtain ⟨L, hL, hiso, a, ha, hLa⟩ := static_tame_classification_tri H htp hmax3 hW
    exact ⟨L, hL, hiso, a, List.mem_append_left _ ha, hLa⟩

end Kepler.Text.Tame.Static
end

/-! ### Section: `PentClassification` -/
section
namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert
open Kepler.Graphs.StaticCert.PentCert

/-- Pure `fgraph`-level `Pent S7` classification via `StaticPeel` + pure-kernel `PentCertChain`. -/
theorem static_tame_classification_pent_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L)
    (hmax5 : ∀ F ∈ L, F.length ≤ 5)
    (hex5 : ∃ F ∈ L, F.length = 5)
    (W : AzimTauWitness L) :
    inIso L {a | a ∈ Kepler.Graphs.StaticCert.PentArchTree.pentArchTree.toListAux []} := by
  obtain ⟨F₀, hF₀, hF₀_len⟩ := hex5
  obtain ⟨φ, hemb⟩ := staticPeel_seed hL hUniq hGN hRest hF₀
  rw [hF₀_len] at hemb
  exact certified_pent_seed L hL hUniq hGN hRest htame hmax5 W φ hemb

/-- **End-to-End `Pent S7` Tame Planar Hypermap Classification
(`static_tame_classification_pent`)**:
Every `S7`-admissible `StaticTamePlanarHypermap H` with `maxFace = 5` (`∀ x, |face x| ≤ 5` and
`∃ x, |face x| = 5`) is hypermap-isomorphic to a static `fgraph ℕ` `L` graph-isomorphic to an entry
of `PentData`. -/
theorem static_tame_classification_pent {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hS7 : ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH)
    (hmax5 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 5)
    (hex5 : ∃ x ∈ H.darts, (H.face x).ncard = 5)
    (hW : ∀ L hL, AllUniq L → GoodListNodesStatic L hL → H.Iso (HL L hL) → Nonempty (AzimTauWitness
      L)) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈
        Kepler.Graphs.StaticCert.PentArchTree.pentArchTree.toListAux []} := by
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, hmaxL⟩ :=
    tamePlanarS7_to_staticFgraph htp hS7 (maxFace := 5) hmax5
  have hex5L : ∃ F ∈ L, F.length = 5 := exists_face_length_of_iso hUniq hiso hex5
  obtain ⟨W⟩ := hW L hL hUniq hGN hiso
  exact ⟨L, hL, hiso, static_tame_classification_pent_fgraph hUniq hGN hRest htame hmaxL hex5L W⟩

end Kepler.Text.Tame.Static
end

/-! ### Section: `HexClassification` -/
section
namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert
open Kepler.Graphs.StaticCert.HexCert

/-- Pure `fgraph`-level `Hex S7` classification via `StaticPeel` + pure-kernel `HexCertChain`. -/
theorem static_tame_classification_hex_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L)
    (hmax6 : ∀ F ∈ L, F.length ≤ 6)
    (hex6 : ∃ F ∈ L, F.length = 6)
    (W : AzimTauWitness L) :
    inIso L {a | a ∈ Kepler.Graphs.StaticCert.HexArchTree.hexArchTree.toListAux []} := by
  obtain ⟨F₀, hF₀, hF₀_len⟩ := hex6
  obtain ⟨φ, hemb⟩ := staticPeel_seed hL hUniq hGN hRest hF₀
  rw [hF₀_len] at hemb
  exact certified_hex_seed L hL hUniq hGN hRest htame hmax6 W φ hemb

/-- **End-to-End `Hex S7` Tame Planar Hypermap Classification (`static_tame_classification_hex`)**:
Every `S7`-admissible `StaticTamePlanarHypermap H` containing a hexagon (`∃ x ∈ H.darts, |face x| =
6`)
is hypermap-isomorphic to a static `fgraph ℕ` `L` graph-isomorphic to an entry of `HexData`. -/
theorem static_tame_classification_hex {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hS7 : ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH)
    (hex6 : ∃ x ∈ H.darts, (H.face x).ncard = 6)
    (hW : ∀ L hL, AllUniq L → GoodListNodesStatic L hL → H.Iso (HL L hL) → Nonempty (AzimTauWitness
      L)) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Graphs.StaticCert.HexArchTree.hexArchTree.toListAux
        []} := by
  have hmax6 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 6 := fun x hx => (htp.2.2.2.2.2.2.1 x hx).2
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, hmaxL⟩ :=
    tamePlanarS7_to_staticFgraph htp hS7 (maxFace := 6) hmax6
  have hex6L : ∃ F ∈ L, F.length = 6 := exists_face_length_of_iso hUniq hiso hex6
  obtain ⟨W⟩ := hW L hL hUniq hGN hiso
  exact ⟨L, hL, hiso, static_tame_classification_hex_fgraph hUniq hGN hRest htame hmaxL hex6L W⟩

end Kepler.Text.Tame.Static
end

/-! ### Section: `AllClassification` -/
section
namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert

/-- Pure `fgraph`-level COMPLETE ALL-4-FAMILIES (`Tri ∪ Quad ∪ Pent ∪ Hex S7`) classification
via `StaticPeel` + pure-kernel `{Tri,Quad,Pent,Hex}CertChain`. -/
theorem static_tame_classification_all_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L)
    (W : AzimTauWitness L) :
    inIso L {a | a ∈ Kepler.Graphs.StaticCert.TriArchTree.triArchTree.toListAux [] ++
                     Kepler.Graphs.StaticCert.QuadArchTree.quadArchTree.toListAux [] ++
                     Kepler.Graphs.StaticCert.PentArchTree.pentArchTree.toListAux [] ++
                     Kepler.Graphs.StaticCert.HexArchTree.hexArchTree.toListAux []} := by
  have hmax6 : ∀ F ∈ L, F.length ≤ 6 := fun F hF => (htame.1 F hF).2
  by_cases hex6 : ∃ F ∈ L, F.length = 6
  · obtain ⟨a, ha, hLa⟩ := static_tame_classification_hex_fgraph hUniq hGN hRest htame hmax6 hex6 W
    exact ⟨a, List.mem_append_right _ ha, hLa⟩
  · have hmax5 : ∀ F ∈ L, F.length ≤ 5 := by
      intro F hF
      have h6 := hmax6 F hF
      have hne6 : F.length ≠ 6 := fun h => hex6 ⟨F, hF, h⟩
      omega
    by_cases hex5 : ∃ F ∈ L, F.length = 5
    · obtain ⟨a, ha, hLa⟩ := static_tame_classification_pent_fgraph hUniq hGN hRest htame hmax5 hex5
      W
      exact ⟨a, List.mem_append_left _ (List.mem_append_right _ ha), hLa⟩
    · have hmax4 : ∀ F ∈ L, F.length ≤ 4 := by
        intro F hF
        have h5 := hmax5 F hF
        have hne5 : F.length ≠ 5 := fun h => hex5 ⟨F, hF, h⟩
        omega
      by_cases hex4 : ∃ F ∈ L, F.length = 4
      · obtain ⟨a, ha, hLa⟩ := static_tame_classification_quad_fgraph hUniq hGN hRest htame hmax4
        hex4 W
        exact ⟨a, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha)), hLa⟩
      · have hmax3 : ∀ F ∈ L, F.length ≤ 3 := by
          intro F hF
          have h4 := hmax4 F hF
          have hne4 : F.length ≠ 4 := fun h => hex4 ⟨F, hF, h⟩
          omega
        obtain ⟨a, ha, hLa⟩ := static_tame_classification_tri_fgraph hUniq hGN hRest htame hmax3 W
        exact ⟨a, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha)), hLa⟩

/-- **COMPLETE ALL-4-FAMILIES (`Tri ∪ Quad ∪ Pent ∪ Hex S7`) Classification
(`static_tame_classification_all`)**:
Every `S7`-admissible `StaticTamePlanarHypermap H` (covering ALL face lengths `3 ≤ |face x| ≤ 6`)
is hypermap-isomorphic to a static `fgraph ℕ` `L` that is graph-isomorphic to an entry of
`TriData ++ QuadData ++ PentData ++ HexData` (= `Kepler.Assembly.tameArchiveLists`) — proved in
True Standard Three with ZERO transitive imports of `PlaneGraphs`, `TameSpine`, `Reduction`,
`Jcajydu`, `TameList10..65`, `Hypermap.Part02`, `FaceDivision`, `InvariantsA/B/C`, or `GoodGraphV4`!
-/
theorem static_tame_classification_all {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hS7 : ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH)
    (hW : ∀ L hL, AllUniq L → GoodListNodesStatic L hL → H.Iso (HL L hL) → Nonempty (AzimTauWitness
      L)) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧
      inIso L {a | a ∈ Kepler.Graphs.StaticCert.TriArchTree.triArchTree.toListAux [] ++
                       Kepler.Graphs.StaticCert.QuadArchTree.quadArchTree.toListAux [] ++
                       Kepler.Graphs.StaticCert.PentArchTree.pentArchTree.toListAux [] ++
                       Kepler.Graphs.StaticCert.HexArchTree.hexArchTree.toListAux []} := by
  have hmax6 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 6 := fun x hx => (htp.2.2.2.2.2.2.1 x hx).2
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, _⟩ :=
    tamePlanarS7_to_staticFgraph htp hS7 (maxFace := 6) hmax6
  obtain ⟨W⟩ := hW L hL hUniq hGN hiso
  exact ⟨L, hL, hiso, static_tame_classification_all_fgraph hUniq hGN hRest htame W⟩

/-- Archive-named alias matching `Kepler.Assembly.tameArchiveLists` verbatim. -/
theorem static_tame_classification_all_archive {α : Type*} [DecidableEq α]
    (H : Hypermap α) (h : StaticTamePlanarS7Hypermap H)
    (hW : ∀ L hL, AllUniq L → GoodListNodesStatic L hL → H.Iso (HL L hL) → Nonempty (AzimTauWitness
      L)) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Assembly.tameArchiveLists} :=
  static_tame_classification_all H h.1 h.2 hW

end Kepler.Text.Tame.Static
end
