/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: PentCut3Way, FloorUnif, StarAtoms
module

public import LeanPool.Kepler.Graphs.StaticPeel.SquanderConsts
public import LeanPool.Kepler.Graphs.StaticPeel.Tight.PentAlgCuts
public import LeanPool.Kepler.LP.GeoCore.LpGeoD1Assembly
public import LeanPool.Kepler.LP.GeoCore.LpGeoYBridge
public import LeanPool.Kepler.LP.GeoCore.LpSplitTauPent
public import LeanPool.Kepler.Nli.Certs.Kc.AzimBridge
public import LeanPool.Kepler.Text.Local.TameLp.ConvexLocalAssembly

/-! ### Section: `PentCut3Way` -/

@[expose] public section

section

namespace Kepler.Text.Tame.Tight

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs idsLpIneqs lpIneqProp)
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitTau
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.GeoCore.SplitTransport (split5_cases)
open Kepler.Text.LP.GeoCore.YBridge (azimDart_eq_dihY_clean)
open Kepler.Text.LP.GeoCore.Body96 (dihY_sym23_local)

/-! ## §1 Standard 5-Face Cycle Structure (`Pent5`) -/

/-- Extracted geometric data of a standard 5-face `(v0, v1, v2, v3, v4)` of `(V, ESTD V)`. -/
structure Pent5 (V : Set V3) (hlpfan : LpFan V (ESTD V)) (v0 v1 v2 v3 v4 : V3) : Prop where
  hface : (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1) =
    {(v0, v1), (v1, v2), (v2, v3), (v3, v4), (v4, v0)}
  hcard : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1)).ncard = 5
  hd0 : (v0, v1) ∈ dart1OfFan V (ESTD V)
  hd1 : (v1, v2) ∈ dart1OfFan V (ESTD V)
  hd2 : (v2, v3) ∈ dart1OfFan V (ESTD V)
  hd3 : (v3, v4) ∈ dart1OfFan V (ESTD V)
  hd4 : (v4, v0) ∈ dart1OfFan V (ESTD V)
  hσ0 : sigmaFan 0 V (ESTD V) v0 v1 = v4
  hσ1 : sigmaFan 0 V (ESTD V) v1 v2 = v0
  hσ2 : sigmaFan 0 V (ESTD V) v2 v3 = v1
  hσ3 : sigmaFan 0 V (ESTD V) v3 v4 = v2
  hσ4 : sigmaFan 0 V (ESTD V) v4 v0 = v3
  hf0 : fFanPair 0 V (ESTD V) (v0, v1) = (v1, v2)
  hf1 : fFanPair 0 V (ESTD V) (v1, v2) = (v2, v3)
  hf2 : fFanPair 0 V (ESTD V) (v2, v3) = (v3, v4)
  hf3 : fFanPair 0 V (ESTD V) (v3, v4) = (v4, v0)
  hf4 : fFanPair 0 V (ESTD V) (v4, v0) = (v0, v1)
  hn0 : 2 ≤ ‖v0‖ ∧ ‖v0‖ ≤ 2.52
  hn1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 2.52
  hn2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 2.52
  hn3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 2.52
  hn4 : 2 ≤ ‖v4‖ ∧ ‖v4‖ ≤ 2.52
  he0 : 2 ≤ dist v0 v1 ∧ dist v0 v1 ≤ 2.52
  he1 : 2 ≤ dist v1 v2 ∧ dist v1 v2 ≤ 2.52
  he2 : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 2.52
  he3 : 2 ≤ dist v3 v4 ∧ dist v3 v4 ≤ 2.52
  he4 : 2 ≤ dist v4 v0 ∧ dist v4 v0 ≤ 2.52
  hdiag0 : 2.52 ≤ dist v4 v1
  hdiag1 : 2.52 ≤ dist v0 v2
  hdiag2 : 2.52 ≤ dist v1 v3
  hdiag3 : 2.52 ≤ dist v2 v4
  hdiag4 : 2.52 ≤ dist v3 v0
  hne : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧
        v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4

private theorem two_mul_h0_eq' : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num

private theorem face_eq_of_mem {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}
    {d1 d2 : V3 × V3} (hm : d2 ∈ (hypermapOfFanTl V E hfan).face d1) :
    (hypermapOfFanTl V E hfan).face d2 = (hypermapOfFanTl V E hfan).face d1 :=
  ((hypermapOfFanTl V E hfan).face_eq_of_mem hm).symm

/-- Cyclic rotation of a `Pent5` witness by 1 step. -/
theorem Pent5.rot {V : Set V3} {hlpfan : LpFan V (ESTD V)} {v0 v1 v2 v3 v4 : V3}
    (P : Pent5 V hlpfan v0 v1 v2 v3 v4) : Pent5 V hlpfan v1 v2 v3 v4 v0 := by
  have hfeq : (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v1, v2) =
      (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1) :=
    face_eq_of_mem (by rw [P.hface]; simp)
  refine ⟨?_, by rw [hfeq]; exact P.hcard, P.hd1, P.hd2, P.hd3, P.hd4, P.hd0,
    P.hσ1, P.hσ2, P.hσ3, P.hσ4, P.hσ0, P.hf1, P.hf2, P.hf3, P.hf4, P.hf0,
    P.hn1, P.hn2, P.hn3, P.hn4, P.hn0, P.he1, P.he2, P.he3, P.he4, P.he0,
    P.hdiag1, P.hdiag2, P.hdiag3, P.hdiag4, P.hdiag0, ?_⟩
  · rw [hfeq, P.hface]; ext x; simp [or_comm, or_left_comm]
  · obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := P.hne
    exact ⟨e, f, g, a.symm, h, i, b.symm, j, c.symm, d.symm⟩

private theorem orbit5_cycle {α : Type*} (f : Equiv.Perm α) (x0 x1 x2 x3 x4 x5 : α)
    (hfin : (orbitMap f x0).Finite) (h5 : (orbitMap f x0).ncard = 5)
    (h0 : f x0 = x1) (h1 : f x1 = x2) (h2 : f x2 = x3) (h3 : f x3 = x4) (h4 : f x4 = x5) :
    orbitMap f x0 = {x0, x1, x2, x3, x4} ∧ x5 = x0 ∧
    x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x0 ≠ x4 ∧
    x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4 := by
  have hf1 : (f^[1]) x0 = x1 := by simp [h0]
  have hf2 : (f^[2]) x0 = x2 := by simp [Function.iterate_succ_apply', h0, h1]
  have hf3 : (f^[3]) x0 = x3 := by simp [Function.iterate_succ_apply', h0, h1, h2]
  have hf4 : (f^[4]) x0 = x4 := by simp [Function.iterate_succ_apply', h0, h1, h2, h3]
  have hf5 : (f^[5]) x0 = x5 := by simp [Function.iterate_succ_apply', h0, h1, h2, h3, h4]
  have hne_iter : ∀ i j : ℕ, i < j → j < 5 → (f^[i]) x0 ≠ (f^[j]) x0 := by
    intro i j hij hj heq
    have hfix : (f^[j - i]) x0 = x0 := by
      have ha : (f^[i]) ((f^[j - i]) x0) = (f^[i]) x0 := by
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
      exact (f.injective.iterate i) ha
    have hle := card_orbit_le f (by omega) hfix
    omega
  have hne01 : x0 ≠ x1 := by simpa [h0] using hne_iter 0 1 (by omega) (by omega)
  have hne02 : x0 ≠ x2 := by simpa [hf2] using hne_iter 0 2 (by omega) (by omega)
  have hne03 : x0 ≠ x3 := by simpa [hf3] using hne_iter 0 3 (by omega) (by omega)
  have hne04 : x0 ≠ x4 := by simpa [hf4] using hne_iter 0 4 (by omega) (by omega)
  have hne12 : x1 ≠ x2 := by simpa [h0, hf2] using hne_iter 1 2 (by omega) (by omega)
  have hne13 : x1 ≠ x3 := by simpa [h0, hf3] using hne_iter 1 3 (by omega) (by omega)
  have hne14 : x1 ≠ x4 := by simpa [h0, hf4] using hne_iter 1 4 (by omega) (by omega)
  have hne23 : x2 ≠ x3 := by simpa [hf2, hf3] using hne_iter 2 3 (by omega) (by omega)
  have hne24 : x2 ≠ x4 := by simpa [hf2, hf4] using hne_iter 2 4 (by omega) (by omega)
  have hne34 : x3 ≠ x4 := by simpa [hf3, hf4] using hne_iter 3 4 (by omega) (by omega)
  have hsub : ({x0, x1, x2, x3, x4} : Set α) ⊆ orbitMap f x0 := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa [Equiv.Perm.coe_pow] using hf1⟩
    · exact ⟨2, by simpa [Equiv.Perm.coe_pow] using hf2⟩
    · exact ⟨3, by simpa [Equiv.Perm.coe_pow] using hf3⟩
    · exact ⟨4, by simpa [Equiv.Perm.coe_pow] using hf4⟩
  have hcard5s : ({x0, x1, x2, x3, x4} : Set α).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02, hne03, hne04]),
        Set.ncard_insert_of_notMem (by simp [hne12, hne13, hne14]),
        Set.ncard_insert_of_notMem (by simp [hne23, hne24]),
        Set.ncard_insert_of_notMem (by simp [hne34]), Set.ncard_singleton]
  have horb : orbitMap f x0 = {x0, x1, x2, x3, x4} :=
    (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin).symm
  have hx5 : x5 = x0 := by
    have hm : x5 ∈ orbitMap f x0 := ⟨5, by simpa [Equiv.Perm.coe_pow] using hf5⟩
    rw [horb] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h | h | h
    · exact h
    · exact absurd (f.injective (by rw [h4, h0]; exact h)) hne04.symm
    · exact absurd (f.injective (by rw [h4, h1]; exact h)) hne14.symm
    · exact absurd (f.injective (by rw [h4, h2]; exact h)) hne24.symm
    · exact absurd (f.injective (by rw [h4, h3]; exact h)) hne34.symm
  exact ⟨horb, hx5, hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩

private theorem pent5_of_dart5 {V : Set V3} (hlpfan : LpFan V (ESTD V))
    {v0 v1 : V3} (hd : (v0, v1) ∈ dart1OfFan V (ESTD V))
    (h5 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1)).ncard = 5) :
    ∃ v2 v3 v4 : V3, Pent5 V hlpfan v0 v1 v2 v3 v4 := by
  let hfan := hlpfan.1; have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1; have hpack := hlpfan.2.2.2.2
  let H := hypermapOfFanTl V (ESTD V) hfan
  obtain ⟨v2, hv2_def⟩ : ∃ x, x = inverse1SigmaFan 0 V (ESTD V) v1 v0 := ⟨_, rfl⟩
  obtain ⟨v3, hv3_def⟩ : ∃ x, x = inverse1SigmaFan 0 V (ESTD V) v2 v1 := ⟨_, rfl⟩
  obtain ⟨v4, hv4_def⟩ : ∃ x, x = inverse1SigmaFan 0 V (ESTD V) v3 v2 := ⟨_, rfl⟩
  obtain ⟨v5, hv5_def⟩ : ∃ x, x = inverse1SigmaFan 0 V (ESTD V) v4 v3 := ⟨_, rfl⟩
  have hd0 : (v0, v1) ∈ dart1OfFan V (ESTD V) := hd
  have h01E : ({v0, v1} : Set V3) ∈ ESTD V := hd0
  have h12E : ({v1, v2} : Set V3) ∈ ESTD V := by
    rw [hv2_def]
    exact (INVERSE1_SIGMA_FAN hfan).1 v0 (by rwa [Set.pair_comm])
  have h23E : ({v2, v3} : Set V3) ∈ ESTD V := by
    rw [hv3_def]
    exact (INVERSE1_SIGMA_FAN hfan).1 v1 (by rwa [Set.pair_comm])
  have h34E : ({v3, v4} : Set V3) ∈ ESTD V := by
    rw [hv4_def]
    exact (INVERSE1_SIGMA_FAN hfan).1 v2 (by rwa [Set.pair_comm])
  have h45E : ({v4, v5} : Set V3) ∈ ESTD V := by
    rw [hv5_def]
    exact (INVERSE1_SIGMA_FAN hfan).1 v3 (by rwa [Set.pair_comm])
  have hd1 : (v1, v2) ∈ dart1OfFan V (ESTD V) := h12E
  have hd2 : (v2, v3) ∈ dart1OfFan V (ESTD V) := h23E
  have hd3 : (v3, v4) ∈ dart1OfFan V (ESTD V) := h34E
  have hd4' : (v4, v5) ∈ dart1OfFan V (ESTD V) := h45E
  obtain ⟨v6, hv6_def⟩ : ∃ x, x = inverse1SigmaFan 0 V (ESTD V) v5 v4 := ⟨_, rfl⟩
  have hx0 : H.faceMap (v0, v1) = (v1, v2) := by
    rw [faceMapTl_apply hd0]
    change (v1, inverseSigmaFan 0 V (ESTD V) v1 v0) = (v1, v2)
    rw [hv2_def, inverse_sigma_fan_eq_inverse1 hfan (by rwa [Set.pair_comm])]
  have hx1 : H.faceMap (v1, v2) = (v2, v3) := by
    rw [faceMapTl_apply hd1]
    change (v2, inverseSigmaFan 0 V (ESTD V) v2 v1) = (v2, v3)
    rw [hv3_def, inverse_sigma_fan_eq_inverse1 hfan (by rwa [Set.pair_comm])]
  have hx2 : H.faceMap (v2, v3) = (v3, v4) := by
    rw [faceMapTl_apply hd2]
    change (v3, inverseSigmaFan 0 V (ESTD V) v3 v2) = (v3, v4)
    rw [hv4_def, inverse_sigma_fan_eq_inverse1 hfan (by rwa [Set.pair_comm])]
  have hx3 : H.faceMap (v3, v4) = (v4, v5) := by
    rw [faceMapTl_apply hd3]
    change (v4, inverseSigmaFan 0 V (ESTD V) v4 v3) = (v4, v5)
    rw [hv5_def, inverse_sigma_fan_eq_inverse1 hfan (by rwa [Set.pair_comm])]
  have hx4 : H.faceMap (v4, v5) = (v5, v6) := by
    rw [faceMapTl_apply hd4']
    change (v5, inverseSigmaFan 0 V (ESTD V) v5 v4) = (v5, v6)
    rw [hv6_def, inverse_sigma_fan_eq_inverse1 hfan (by rwa [Set.pair_comm])]
  obtain ⟨hface5, hx5eq, hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34⟩ :=
    orbit5_cycle H.faceMap (v0, v1) (v1, v2) (v2, v3) (v3, v4) (v4, v5) (v5, v6)
      (H.face_finite _) h5 hx0 hx1 hx2 hx3 hx4
  have hv5_eq : v5 = v0 := congrArg Prod.fst hx5eq
  have hv6_eq : v6 = v1 := congrArg Prod.snd hx5eq
  have hσ4 : sigmaFan 0 V (ESTD V) v4 v0 = v3 := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 v3 (by rwa [Set.pair_comm] : ({v4, v3} : Set V3) ∈ ESTD
      V)
    rw [← hv5_def, hv5_eq] at h; exact h
  change H.face (v0, v1) = _ at hface5
  rw [hv5_eq] at hd4' hface5 hx3 hx4 hne04 hne14 hne24 hne34 hv6_def
  -- Sigma relations from `INVERSE1_SIGMA_FAN`
  have hσ1 : sigmaFan 0 V (ESTD V) v1 v2 = v0 := by
    rw [hv2_def]; exact (INVERSE1_SIGMA_FAN hfan).2.1 v0 (by rwa [Set.pair_comm])
  have hσ2 : sigmaFan 0 V (ESTD V) v2 v3 = v1 := by
    rw [hv3_def]; exact (INVERSE1_SIGMA_FAN hfan).2.1 v1 (by rwa [Set.pair_comm])
  have hσ3 : sigmaFan 0 V (ESTD V) v3 v4 = v2 := by
    rw [hv4_def]; exact (INVERSE1_SIGMA_FAN hfan).2.1 v2 (by rwa [Set.pair_comm])
  have hσ0 : sigmaFan 0 V (ESTD V) v0 v1 = v4 := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 v4 (by rwa [Set.pair_comm])
    rwa [← hv6_def, hv6_eq] at h
  -- fFanPair relations
  have hff : ∀ {a b c : V3}, (a, b) ∈ dart1OfFan V (ESTD V) → H.faceMap (a, b) = (b, c) →
      fFanPair 0 V (ESTD V) (a, b) = (b, c) := fun hab hstep => by
    rw [← faceMapTl_apply hab]; exact hstep
  have hf0' := hff hd0 hx0; have hf1' := hff hd1 hx1; have hf2' := hff hd2 hx2
  have hf3' := hff hd3 hx3; have hf4' := hff hd4' (by rw [hx4, hv6_eq])
  -- Norms & edges in [2, 2.52]
  have hnb : ∀ {a b : V3}, (a, b) ∈ dart1OfFan V (ESTD V) → 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2.52 := fun {a b} hab =>
    by
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 V (ESTD V) a b hfan hab).1
    exact ⟨h.1, h.2.trans_eq two_mul_h0_eq'⟩
  have heb : ∀ {a b : V3}, (a, b) ∈ dart1OfFan V (ESTD V) → 2 ≤ dist a b ∧ dist a b ≤ 2.52 := fun {a
    b} hab => by
    have h6 := (ys_eq_alt hfan hab).2.2.2.2.2
    have hlo := y6_lo hfan hpack hab
    have hhi := (y6_hi_std2 (V := V) (E := ESTD V) rfl hab).trans_eq two_mul_h0_eq'
    rw [h6] at hlo hhi; exact ⟨hlo, hhi⟩
  -- Diagonals ≥ 2.52 via `y4pFan_ge_252_of_lpFan`
  have hdiag : ∀ {a b c : V3}, (a, b) ∈ dart1OfFan V (ESTD V) → (a, b) ∈ H.face (v0, v1) →
      sigmaFan 0 V (ESTD V) a b = c → 2.52 ≤ dist c b := fun {a b c} hab hmem hσ => by
    have hc : (H.face (a, b)).ncard = 5 := by rw [face_eq_of_mem hmem]; exact h5
    have h := y4pFan_ge_252_of_lpFan hlpfan hab (by rw [hc]; decide)
    have hy := (ys_eq_alt hfan hab).2.2.2.1
    rw [hy, hσ, dist_comm] at h; exact h
  -- Pairwise distinctness of the 5 vertices (since `fst` is injective on `face (v0, v1)`!)
  have hinj := fst_injOn_face_gen hfan hfs hd0
  have hm0 : (v0, v1) ∈ H.face (v0, v1) := by rw [hface5]; simp
  have hm1 : (v1, v2) ∈ H.face (v0, v1) := by rw [hface5]; simp
  have hm2 : (v2, v3) ∈ H.face (v0, v1) := by rw [hface5]; simp
  have hm3 : (v3, v4) ∈ H.face (v0, v1) := by rw [hface5]; simp
  have hm4 : (v4, v0) ∈ H.face (v0, v1) := by rw [hface5]; simp
  have hvne : ∀ {x y : V3 × V3}, x ∈ H.face (v0, v1) → y ∈ H.face (v0, v1) → x ≠ y → x.1 ≠ y.1 :=
    fun hx hy hxy h => hxy (hinj hx hy h)
  exact ⟨v2, v3, v4, ⟨hface5, h5, hd0, hd1, hd2, hd3, hd4',
    hσ0, hσ1, hσ2, hσ3, hσ4, hf0', hf1', hf2', hf3', hf4',
    hnb hd0, hnb hd1, hnb hd2, hnb hd3, hnb hd4',
    heb hd0, heb hd1, heb hd2, heb hd3, heb hd4',
    hdiag hd0 hm0 hσ0, hdiag hd1 hm1 hσ1, hdiag hd2 hm2 hσ2, hdiag hd3 hm3 hσ3, hdiag hd4' hm4 hσ4,
    ⟨hvne hm0 hm1 hne01, hvne hm0 hm2 hne02, hvne hm0 hm3 hne03, hvne hm0 hm4 hne04,
     hvne hm1 hm2 hne12, hvne hm1 hm3 hne13, hvne hm1 hm4 hne14,
     hvne hm2 hm3 hne23, hvne hm2 hm4 hne24, hvne hm3 hm4 hne34⟩⟩⟩

/-! ## §2 `flat_free`, 1-Diagonal Split, and 2-Diagonal Split on `Pent5` -/

private theorem deltaY_nonneg_of_4pts (v0 v1 v2 : V3) :
    0 ≤ deltaY ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2) (dist v0 v1) := by
  have h := DELTA_Y_POS_4POINTS (0 : V3) v0 v1 v2
  simpa [dist_zero_left, dist_comm] using h

private theorem pent5_ineq105 {V : Set V3} {hlpfan : LpFan V (ESTD V)} {v0 v1 v2 v3 v4 : V3}
    (P : Pent5 V hlpfan v0 v1 v2 v3 v4) (hlpineq : LpIneqs) (hd0 : sqrt8 ≤ dist v4 v1) :
    (4.890 : ℝ) ≤ azimDart V (ESTD V) (v0, v1) +
      0.458 * (‖v1‖ + ‖v4‖ + dist v0 v1 + dist v4 v0) - 0.342 * ‖v0‖ := by
  have haz := azimDart_eq_dihY_clean hlpfan.1 hlpfan.2.1 P.hd0
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hlpfan.1 P.hd0
  rw [e1, e2, e3, e4, e5, e6, P.hσ0] at haz
  dsimp only at haz
  have h105 := ineq105_of_y4_ge_sqrt8 hlpineq P.hn0 P.hn1 P.hn4 (by rw [dist_comm]; exact hd0)
    (by rw [dist_comm]; exact P.he4) P.he0 (deltaY_nonneg_of_4pts v0 v1 v4)
  rw [haz, dist_comm v4 v0]; linarith

/-- Case 0 (`flat_free`): all 5 diagonals `≥ √8` ⟹ `tau ≥ 0.616 ≥ 0.580`. -/
private theorem pent5_flat_free_tau {V : Set V3} {hlpfan : LpFan V (ESTD V)} {v0 v1 v2 v3 v4 : V3}
    (P : Pent5 V hlpfan v0 v1 v2 v3 v4) (hmain : lp_main_estimate)
    (h0 : sqrt8 ≤ dist v4 v1) (h1 : sqrt8 ≤ dist v0 v2) (h2 : sqrt8 ≤ dist v1 v3)
    (h3 : sqrt8 ≤ dist v2 v4) (h4 : sqrt8 ≤ dist v3 v0) :
    (0.616 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1)) := by
  refine ineq_tau5_diags_tauVEF_gen hlpfan hmain.2.2.1 ⟨mem_dartsTl P.hd0, P.hcard⟩ ?_ ?_
  · intro u w huw
    obtain ⟨a, b, hab, _, hmem⟩ := huw
    rw [P.hface] at hmem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have heq : dist u w = dist a b := by
      rcases Set.pair_eq_pair_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact dist_comm _ _
    rw [heq, two_mul_h0_eq']
    rcases hmem with h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact P.he0
    · exact P.he1
    · exact P.he2
    · exact P.he3
    · exact P.he4
  · intro u w hne hu hw hnotE
    rw [vPrime_eq_fst_image hlpfan.1 P.hd0, P.hface] at hu hw
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
    have hmE : ∀ {a b : V3}, (a, b) ∈ dart1OfFan V (ESTD V) →
        (a, b) ∈ (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1) →
        ({a, b} : Set V3) ∈ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1))
          :=
      fun {a b} h1 h2 => ⟨a, b, rfl, h1, h2⟩
    have he0' : ({v0, v1} : Set V3) ∈ ePrime_p2 (ESTD V) _ := hmE P.hd0 (by rw [P.hface]; simp)
    have he1' : ({v1, v2} : Set V3) ∈ ePrime_p2 (ESTD V) _ := hmE P.hd1 (by rw [P.hface]; simp)
    have he2' : ({v2, v3} : Set V3) ∈ ePrime_p2 (ESTD V) _ := hmE P.hd2 (by rw [P.hface]; simp)
    have he3' : ({v3, v4} : Set V3) ∈ ePrime_p2 (ESTD V) _ := hmE P.hd3 (by rw [P.hface]; simp)
    have he4' : ({v4, v0} : Set V3) ∈ ePrime_p2 (ESTD V) _ := hmE P.hd4 (by rw [P.hface]; simp)
    rcases hu with ⟨_, rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
    rcases hw with ⟨_, rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
    first
    | exact absurd rfl hne
    | exact absurd he0' hnotE
    | exact absurd (by rwa [Set.pair_comm]) hnotE
    | exact absurd he1' hnotE
    | exact absurd he2' hnotE
    | exact absurd he3' hnotE
    | exact absurd he4' hnotE
    | exact h0 | exact (by rw [dist_comm]; exact h0)
    | exact h1 | exact (by rw [dist_comm]; exact h1)
    | exact h2 | exact (by rw [dist_comm]; exact h2)
    | exact h3 | exact (by rw [dist_comm]; exact h3)
    | exact h4 | exact (by rw [dist_comm]; exact h4)

/-- **1-Diagonal Split Lemma**: given `Pent5` with `dist v4 v1 ≤ √8`, `√8 ≤ dist v1 v3`,
and `√8 ≤ dist v2 v4`, splitting along `(v0, v1)` yields:
1. `taum ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) + 0.477 ≤ tau(F)`
2. `azimDart (v0, v1) = dihY ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1)`
3. At `v1`: `azimDart (v1, v2) = dih2Y ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) + ab1`
   with `ab1` satisfying `ineq73` (`y1=‖v1‖, y2=‖v2‖, y3=‖v4‖, y5=dist v4 v1, y6=dist v1 v2`)
4. At `v4`: `azimDart (v4, v0) = dih2Y ‖v0‖ ‖v4‖ ‖v1‖ (dist v4 v1) (dist v0 v1) (dist v4 v0) + ab4`
   with `ab4` satisfying `ineq74` (`y1=‖v4‖, y2=‖v1‖, y3=‖v3‖, y5=dist v3 v4, y6=dist v4 v1`). -/
private theorem pent5_split1 {V : Set V3} {hlpfan : LpFan V (ESTD V)} {v0 v1 v2 v3 v4 : V3}
    (P : Pent5 V hlpfan v0 v1 v2 v3 v4) (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (hd0 : dist v4 v1 ≤ sqrt8) (hd2 : sqrt8 ≤ dist v1 v3) (hd3 : sqrt8 ≤ dist v2 v4) :
    (taum ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) + 0.477 ≤
      tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1))) ∧
    (azimDart V (ESTD V) (v0, v1) = dihY ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1)) ∧
    (∃ ab1 : ℝ, azimDart V (ESTD V) (v1, v2) =
      dih2Y ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) + ab1 ∧
      (0 : ℝ) ≤ ab1 - 1.448 - 0.266 * (‖v1‖ - 2) + 0.295 * (‖v4‖ - 2) + 0.57 * (‖v2‖ - 2) -
        0.745 * (sqrt8 - 2.52) + 0.268 * (dist v1 v2 - 2) + 0.385 * (dist v4 v1 - 2.52)) ∧
    (∃ ab4 : ℝ, azimDart V (ESTD V) (v4, v0) =
      dih2Y ‖v0‖ ‖v4‖ ‖v1‖ (dist v4 v1) (dist v0 v1) (dist v4 v0) + ab4 ∧
      (0 : ℝ) ≤ ab4 - 1.448 - 0.266 * (‖v4‖ - 2) + 0.295 * (‖v1‖ - 2) + 0.57 * (‖v3‖ - 2) -
        0.745 * (sqrt8 - 2.52) + 0.268 * (dist v3 v4 - 2) + 0.385 * (dist v4 v1 - 2.52)) := by
  let hfan := hlpfan.1; have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1; have hpack := hlpfan.2.2.2.2
  have hd0_fan : (v0, v1) ∈ dartOfFan V (ESTD V) := Or.inr P.hd0
  have h3 : 3 < ((hypermapOfFanTl V (ESTD V) hfan).face (v0, v1)).ncard := by rw [P.hcard]; omega
  set E1 := splitFanEdge V (ESTD V) v0 v1 with hE1_def
  have hsplit := fan_split_fan_face hfan hfs hd0_fan
  have hfan1 : FAN 0 V E1 := hsplit.1
  have hfs1 : FullySurrounded V E1 := hsplit.2.2
  have hlpfan1 : LpFan V E1 := ⟨hfan1, hfs1, fun v w hv hw hne hnot =>
    hlpfan.2.2.1 v w hv hw hne (fun h => hnot (Set.mem_insert_of_mem _ h)), hsub, hpack⟩
  have hexpl := face_split_fan_face_explicit hfan hfs hd0_fan hfan1 h3
  dsimp only at hexpl; rw [P.hσ0] at hexpl
  have htau_add := tau_split_fan_face_add hfan hfs hd0_fan hfan1 h3
  dsimp only at htau_add; rw [P.hσ0] at htau_add
  have hd01_1 : (v0, v1) ∈ dart1OfFan V E1 := dart1_subset_splitFanEdge v0 v1 P.hd0
  have hd41_1 : (v4, v1) ∈ dart1OfFan V E1 := by
    change ({v4, v1} : Set V3) ∈ splitFanEdge V (ESTD V) v0 v1
    rw [Set.pair_comm, ← P.hσ0]; exact Set.mem_insert _ _
  have hd14_1 : (v1, v4) ∈ dart1OfFan V E1 := by
    change ({v1, v4} : Set V3) ∈ splitFanEdge V (ESTD V) v0 v1
    rw [← P.hσ0]; exact Set.mem_insert _ _
  have hd12_1 : (v1, v2) ∈ dart1OfFan V E1 := dart1_subset_splitFanEdge v0 v1 P.hd1
  have hd40_1 : (v4, v0) ∈ dart1OfFan V E1 := dart1_subset_splitFanEdge v0 v1 P.hd4
  -- 1. Triangle tau = taum
  have hT_tau : tauVEF_p2 V E1 ((hypermapOfFanTl V E1 hfan1).face (v0, v1)) =
      taum ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) := by
    rw [dart3_tauVEF_eq_taum hfan1 hfs1 hsub ⟨mem_dartsTl hd01_1, hexpl.2.2.1⟩]
    have hσ0' : sigmaFan 0 V E1 v0 v1 = v4 := (sigmaFan_split_vw hfan hfs P.hd0 h3).trans P.hσ0
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan1 hd01_1
    rw [e1, e2, e3, e4, e5, e6, hσ0', dist_comm v1 v4, dist_comm v0 v4]
  -- 2. Quad tau ≥ 0.477 via `ineq_tau4_pro_tauVEF_gen`
  have hQ_card : ((hypermapOfFanTl V E1 hfan1).face (v4, v1)).ncard = 4 := by
    rw [hexpl.2.2.2.1, P.hcard]
  have hf_sp := f_split_fan_face hfan hfs hd0_fan h3
  dsimp only at hf_sp; rw [P.hσ0, P.hf0] at hf_sp
  have hσ41_1 : sigmaFan 0 V E1 v4 v1 = v3 := by
    have h := sigmaFan_split_w1w hfan hfs P.hd0 h3; dsimp only at h; rw [P.hσ0, P.hσ4] at h; exact h
  have hn_sp := n_split_fan_face hfan hfs hd0_fan h3
  dsimp only at hn_sp; rw [P.hσ0, P.hf0] at hn_sp
  have hσ12_1 : sigmaFan 0 V E1 v1 v2 = v4 := congrArg Prod.snd hn_sp.2.2.1
  have hσ14_1 : sigmaFan 0 V E1 v1 v4 = v0 := congrArg Prod.snd hn_sp.2.2.2.1
  have hσ40_1 : sigmaFan 0 V E1 v4 v0 = v1 := congrArg Prod.snd hn_sp.2.1
  have hQ_tau : (0.477 : ℝ) ≤ tauVEF_p2 V E1 ((hypermapOfFanTl V E1 hfan1).face (v4, v1)) := by
    have hf41_e : fFanPairExt 0 V E1 (v4, v1) = (v1, v2) := by
      unfold fFanPairExt; simp only [hd41_1, ↓reduceIte]; exact hf_sp.2.2.1
    have hu_eq : inverse1SigmaFan 0 V E1 v1 v4 = v2 := by
      have h1 : inverseSigmaFan 0 V E1 v1 v4 = v2 := congrArg Prod.snd hf_sp.2.2.1
      have h2 := inverse_sigma_fan_eq_inverse1 hfan1 hd14_1
      dsimp only at h2; rw [h2]; exact h1
    have hd21_1 : ({v2, v1} : Set V3) ∈ E1 := by rw [Set.pair_comm]; exact hd12_1
    have hw'_eq : inverse1SigmaFan 0 V E1 v2 v1 = v3 := by
      have hf12 : fFanPair 0 V E1 (v1, v2) = (v2, v3) := by
        have hne1 : (v1, v2) ≠ (v0, v1) := fun h => P.hne.1 (congrArg Prod.fst h).symm
        have hne2 : (v1, v2) ≠ (v1, v4) := fun h => P.hne.2.2.2.2.2.2.2.2.1 (congrArg Prod.snd h)
        have hne3 : (v1, v2) ≠ (v4, v1) := fun h => P.hne.2.2.2.2.2.2.1 (congrArg Prod.fst h)
        have hne4 : (v1, v2) ≠ (sigmaFan 0 V (ESTD V) v4 v0, v4) := fun h => P.hne.2.2.2.2.2.2.2.2.1
          (congrArg Prod.snd h)
        rw [hf_sp.2.2.2.2 (v1, v2) (Or.inr hd12_1) hne1 hne2 hne3 hne4, P.hf1]
      have h1 : inverseSigmaFan 0 V E1 v2 v1 = v3 := congrArg Prod.snd hf12
      have h2 := inverse_sigma_fan_eq_inverse1 hfan1 hd21_1
      rw [h2]; exact h1
    refine ineq_tau4_pro_tauVEF_gen hlpfan1 hmain.2.2.2.2.1 ⟨mem_dartsTl hd41_1, hQ_card⟩
      ⟨by rw [two_mul_h0_eq']; exact P.hdiag0, hd0⟩
      (ePrime_std_of_quad_edges hlpfan1 hd41_1 hQ_card
        (by rw [hu_eq]; exact P.he1.2)
        (by rw [hu_eq, hw'_eq]; exact P.he2.2)
        (by rw [hu_eq, hw'_eq]; exact P.he3.2))
      (quad_nonedge_ge_sqrt8 hfan1 hd41_1 hQ_card
        (by
          have h := (ys_eq_alt hfan1 hd41_1).2.2.2.1
          rw [h, hσ41_1]; exact hd2)
        (by
          rw [hf41_e]
          have h := (ys_eq_alt hfan1 hd12_1).2.2.2.1
          rw [h, hσ12_1]; exact hd3))
  -- 3. Azim at v0
  have haz0 : azimDart V (ESTD V) (v0, v1) =
      dihY ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) := by
    have haz := azimDart_eq_dihY_clean hfan hfs P.hd0
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan P.hd0
    rw [e1, e2, e3, e4, e5, e6, P.hσ0, dist_comm v1 v4, dist_comm v0 v4] at haz; exact haz
  -- 4. Azim splits at v1 and v4
  have haz_add := azim_split_fan_face_add hfan hfs hd0_fan h3
  dsimp only at haz_add; rw [P.hσ0, P.hf0] at haz_add
  have haz_14 : azimDart V E1 (v1, v4) =
      dih2Y ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) := by
    have haz := azimDart_eq_dihY_clean hfan1 hfs1 hd14_1
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan1 hd14_1
    rw [e1, e2, e3, e4, e5, e6, hσ14_1] at haz; dsimp only at haz
    rw [dist_comm v1 v4, dist_comm v1 v0] at haz
    rw [haz]
    change dihY ‖v1‖ ‖v4‖ ‖v0‖ (dist v4 v0) (dist v0 v1) (dist v4 v1) =
      dihY ‖v1‖ ‖v0‖ ‖v4‖ (dist v4 v0) (dist v4 v1) (dist v0 v1)
    exact dihY_sym23_local _ _ _ _ _ _
  have haz_12_ineq : (0 : ℝ) ≤ azimDart V E1 (v1, v2) - 1.448 - 0.266 * (‖v1‖ - 2) +
      0.295 * (‖v4‖ - 2) + 0.57 * (‖v2‖ - 2) - 0.745 * (sqrt8 - 2.52) +
      0.268 * (dist v1 v2 - 2) + 0.385 * (dist v4 v1 - 2.52) := by
    have haz := azimDart_eq_dihY_clean hfan1 hfs1 hd12_1
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan1 hd12_1
    rw [e1, e2, e3, e4, e5, e6, hσ12_1, dist_comm v1 v4] at haz
    rw [haz]
    exact ineq73_of_y4_ge_sqrt8 hlpineq P.hn1 P.hn2 P.hn4 hd3 ⟨P.hdiag0, hd0⟩ P.he1
      (by simpa [dist_comm] using deltaY_nonneg_of_4pts v1 v2 v4)
  have haz_40 : azimDart V E1 (v4, v0) =
      dih2Y ‖v0‖ ‖v4‖ ‖v1‖ (dist v4 v1) (dist v0 v1) (dist v4 v0) := by
    have haz := azimDart_eq_dihY_clean hfan1 hfs1 hd40_1
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan1 hd40_1
    rw [e1, e2, e3, e4, e5, e6, hσ40_1] at haz
    exact haz
  have haz_41_ineq : (0 : ℝ) ≤ azimDart V E1 (v4, v1) - 1.448 - 0.266 * (‖v4‖ - 2) +
      0.295 * (‖v1‖ - 2) + 0.57 * (‖v3‖ - 2) - 0.745 * (sqrt8 - 2.52) +
      0.268 * (dist v3 v4 - 2) + 0.385 * (dist v4 v1 - 2.52) := by
    have haz := azimDart_eq_dihY_clean hfan1 hfs1 hd41_1
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan1 hd41_1
    rw [e1, e2, e3, e4, e5, e6, hσ41_1, dist_comm v4 v3] at haz
    rw [haz]
    exact ineq74_of_y4_ge_sqrt8 hlpineq P.hn4 P.hn1 P.hn3 hd2 P.he3 ⟨P.hdiag0, hd0⟩
      (by simpa [dist_comm] using deltaY_nonneg_of_4pts v4 v1 v3)
  refine ⟨by linarith, haz0,
    ⟨azimDart V E1 (v1, v2), by rw [← haz_14]; exact haz_add.1, haz_12_ineq⟩,
    ⟨azimDart V E1 (v4, v1), by rw [← haz_40, add_comm]; exact haz_add.2, haz_41_ineq⟩⟩

/-- **2-Diagonal Split Lemma**: given `Pent5` with `dist v4 v1 ≤ √8` AND `dist v1 v3 ≤ √8`,
splitting sequentially along `(v0, v1)` then `(v2, v3)` yields the exact 3-triangle decomposition:
`T1 = (v0, v1, v4)`, `T2 = (v2, v3, v1)`, `TA = (v1, v3, v4)`, together with:
1. `tau(F) = taum(T1) + taum(T2) + taum(TA)`
2. Exact `azimDart` formulas at ALL 5 vertices `v0, v1, v2, v3, v4`! -/
private theorem pent5_split2 {V : Set V3} {hlpfan : LpFan V (ESTD V)} {v0 v1 v2 v3 v4 : V3}
    (P : Pent5 V hlpfan v0 v1 v2 v3 v4)
    (_hd0 : dist v4 v1 ≤ sqrt8) (_hd2 : dist v1 v3 ≤ sqrt8) :
    (tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1)) =
      taum ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) +
      taum ‖v2‖ ‖v3‖ ‖v1‖ (dist v1 v3) (dist v1 v2) (dist v2 v3) +
      taum ‖v1‖ ‖v3‖ ‖v4‖ (dist v3 v4) (dist v4 v1) (dist v1 v3)) ∧
    (azimDart V (ESTD V) (v0, v1) = dihY ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1)) ∧
    (azimDart V (ESTD V) (v2, v3) = dihY ‖v2‖ ‖v3‖ ‖v1‖ (dist v1 v3) (dist v1 v2) (dist v2 v3)) ∧
    (azimDart V (ESTD V) (v4, v0) =
      dih2Y ‖v0‖ ‖v4‖ ‖v1‖ (dist v4 v1) (dist v0 v1) (dist v4 v0) +
      dihY ‖v4‖ ‖v1‖ ‖v3‖ (dist v1 v3) (dist v3 v4) (dist v4 v1)) ∧
    (azimDart V (ESTD V) (v3, v4) =
      dih2Y ‖v2‖ ‖v3‖ ‖v1‖ (dist v1 v3) (dist v1 v2) (dist v2 v3) +
      dihY ‖v3‖ ‖v4‖ ‖v1‖ (dist v4 v1) (dist v1 v3) (dist v3 v4)) ∧
    (azimDart V (ESTD V) (v1, v2) =
      dih2Y ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) +
      dihY ‖v1‖ ‖v3‖ ‖v4‖ (dist v3 v4) (dist v4 v1) (dist v1 v3) +
      dih2Y ‖v2‖ ‖v1‖ ‖v3‖ (dist v1 v3) (dist v2 v3) (dist v1 v2)) := by
  let hfan := hlpfan.1; have hfs := hlpfan.2.1; have hsub := hlpfan.2.2.2.1
  -- Cut 1 along `(v0, v1)`
  have hd0_fan : (v0, v1) ∈ dartOfFan V (ESTD V) := Or.inr P.hd0
  have h3_1 : 3 < ((hypermapOfFanTl V (ESTD V) hfan).face (v0, v1)).ncard := by rw [P.hcard]; omega
  set E1 := splitFanEdge V (ESTD V) v0 v1
  have hsp1 := fan_split_fan_face hfan hfs hd0_fan
  have hfan1 : FAN 0 V E1 := hsp1.1; have hfs1 : FullySurrounded V E1 := hsp1.2.2
  have hexpl1 := face_split_fan_face_explicit hfan hfs hd0_fan hfan1 h3_1
  dsimp only at hexpl1; rw [P.hσ0] at hexpl1
  have htau1 := tau_split_fan_face_add hfan hfs hd0_fan hfan1 h3_1
  dsimp only at htau1; rw [P.hσ0] at htau1
  have hn1 := n_split_fan_face hfan hfs hd0_fan h3_1
  dsimp only at hn1; rw [P.hσ0, P.hf0] at hn1
  have hf1 := f_split_fan_face hfan hfs hd0_fan h3_1
  dsimp only at hf1; rw [P.hσ0, P.hf0] at hf1
  have hd01_1 : (v0, v1) ∈ dart1OfFan V E1 := dart1_subset_splitFanEdge v0 v1 P.hd0
  have hd12_1 : (v1, v2) ∈ dart1OfFan V E1 := dart1_subset_splitFanEdge v0 v1 P.hd1
  have hd23_1 : (v2, v3) ∈ dart1OfFan V E1 := dart1_subset_splitFanEdge v0 v1 P.hd2
  have hd34_1 : (v3, v4) ∈ dart1OfFan V E1 := dart1_subset_splitFanEdge v0 v1 P.hd3
  have hd40_1 : (v4, v0) ∈ dart1OfFan V E1 := dart1_subset_splitFanEdge v0 v1 P.hd4
  have hd41_1 : (v4, v1) ∈ dart1OfFan V E1 := by
    change ({v4, v1} : Set V3) ∈ E1; rw [Set.pair_comm, ← P.hσ0]; exact Set.mem_insert _ _
  have hd14_1 : (v1, v4) ∈ dart1OfFan V E1 := by
    change ({v1, v4} : Set V3) ∈ E1; rw [← P.hσ0]; exact Set.mem_insert _ _
  -- Check `face (v2, v3)` in `E1` equals `face (v4, v1)` (ncard = 4)
  have h23_in_Q : (v2, v3) ∈ (hypermapOfFanTl V E1 hfan1).face (v4, v1) := by
    rw [hexpl1.2.1, P.hface]
    right; refine ⟨by simp, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => P.hne.2.1 (congrArg Prod.fst h).symm, fun h => P.hne.2.2.2.2.2.2.2.2.1 (congrArg
      Prod.fst h)⟩
  have hQ_eq : (hypermapOfFanTl V E1 hfan1).face (v2, v3) = (hypermapOfFanTl V E1 hfan1).face (v4,
    v1) :=
    face_eq_of_mem h23_in_Q
  have hQ_card : ((hypermapOfFanTl V E1 hfan1).face (v2, v3)).ncard = 4 := by
    rw [hQ_eq, hexpl1.2.2.2.1, P.hcard]
  have h3_2 : 3 < ((hypermapOfFanTl V E1 hfan1).face (v2, v3)).ncard := by rw [hQ_card]; omega
  -- `sigmaFan` & `fFanPair` in `E1`
  have hσ01_1 : sigmaFan 0 V E1 v0 v1 = v4 := (sigmaFan_split_vw hfan hfs P.hd0 h3_1).trans P.hσ0
  have hσ41_1 : sigmaFan 0 V E1 v4 v1 = v3 := by
    have h := sigmaFan_split_w1w hfan hfs P.hd0 h3_1; dsimp only at h; rw [P.hσ0, P.hσ4] at h; exact
      h
  have hσ40_1 : sigmaFan 0 V E1 v4 v0 = v1 := congrArg Prod.snd hn1.2.1
  have hσ12_1 : sigmaFan 0 V E1 v1 v2 = v4 := congrArg Prod.snd hn1.2.2.1
  have hσ14_1 : sigmaFan 0 V E1 v1 v4 = v0 := congrArg Prod.snd hn1.2.2.2.1
  have hσ23_1 : sigmaFan 0 V E1 v2 v3 = v1 := by
    have h := hn1.2.2.2.2 (v2, v3) (Or.inr hd23_1)
      (fun h => P.hne.2.2.2.2.2.2.2.2.1 (congrArg Prod.fst h))
      (fun h => P.hne.2.2.2.2.2.2.2.2.1 (congrArg Prod.fst h))
      (fun h => P.hne.2.2.2.2.1 (congrArg Prod.fst h).symm)
      (fun h => P.hne.2.2.2.2.1 (congrArg Prod.fst h).symm)
    exact (congrArg Prod.snd h).trans P.hσ2
  have hf23_1 : fFanPair 0 V E1 (v2, v3) = (v3, v4) := by
    have h := hf1.2.2.2.2 (v2, v3) (Or.inr hd23_1)
      (fun h => P.hne.2.1 (congrArg Prod.fst h).symm)
      (fun h => P.hne.2.2.2.2.1 (congrArg Prod.fst h).symm)
      (fun h => P.hne.2.2.2.2.2.2.2.2.1 (congrArg Prod.fst h))
      (fun h => P.hne.2.2.2.2.2.2.2.1 (by rw [P.hσ4] at h; exact congrArg Prod.fst h))
    exact h.trans P.hf2
  -- Cut 2 along `(v2, v3)` in `E1`
  have hd23_fan1 : (v2, v3) ∈ dartOfFan V E1 := Or.inr hd23_1
  set E2 := splitFanEdge V E1 v2 v3
  have hsp2 := fan_split_fan_face hfan1 hfs1 hd23_fan1
  have hfan2 : FAN 0 V E2 := hsp2.1; have hfs2 : FullySurrounded V E2 := hsp2.2.2
  have hexpl2 := face_split_fan_face_explicit hfan1 hfs1 hd23_fan1 hfan2 h3_2
  dsimp only at hexpl2; rw [hσ23_1] at hexpl2
  have htau2 := tau_split_fan_face_add hfan1 hfs1 hd23_fan1 hfan2 h3_2
  dsimp only at htau2; rw [hσ23_1] at htau2
  have hn2 := n_split_fan_face hfan1 hfs1 hd23_fan1 h3_2
  dsimp only at hn2; rw [hσ23_1, hf23_1] at hn2
  have hd23_2 : (v2, v3) ∈ dart1OfFan V E2 := dart1_subset_splitFanEdge v2 v3 hd23_1
  have hd13_2 : (v1, v3) ∈ dart1OfFan V E2 := by
    change ({v1, v3} : Set V3) ∈ E2; rw [Set.pair_comm, ← hσ23_1]; exact Set.mem_insert _ _
  have hd31_2 : (v3, v1) ∈ dart1OfFan V E2 := by
    change ({v3, v1} : Set V3) ∈ E2; rw [← hσ23_1]; exact Set.mem_insert _ _
  have hd34_2 : (v3, v4) ∈ dart1OfFan V E2 := dart1_subset_splitFanEdge v2 v3 hd34_1
  have hd12_2 : (v1, v2) ∈ dart1OfFan V E2 := dart1_subset_splitFanEdge v2 v3 hd12_1
  have hd41_2 : (v4, v1) ∈ dart1OfFan V E2 := dart1_subset_splitFanEdge v2 v3 hd41_1
  have hσ23_2 : sigmaFan 0 V E2 v2 v3 = v1 := (sigmaFan_split_vw hfan1 hfs1 hd23_1 h3_2).trans
    hσ23_1
  have hσ13_2 : sigmaFan 0 V E2 v1 v3 = v4 := by
    have h := sigmaFan_split_w1w hfan1 hfs1 hd23_1 h3_2; dsimp only at h; rw [hσ23_1, hσ12_1] at h;
      exact h
  have hσ12_2 : sigmaFan 0 V E2 v1 v2 = v3 := congrArg Prod.snd hn2.2.1
  have hσ34_2 : sigmaFan 0 V E2 v3 v4 = v1 := congrArg Prod.snd hn2.2.2.1
  have hσ31_2 : sigmaFan 0 V E2 v3 v1 = v2 := congrArg Prod.snd hn2.2.2.2.1
  have hσ41_2 : sigmaFan 0 V E2 v4 v1 = v3 := by
    have h := hn2.2.2.2.2 (v4, v1) (Or.inr hd41_2)
      (fun h => P.hne.2.2.2.2.2.2.1 (congrArg Prod.fst h).symm)
      (fun h => P.hne.2.2.2.2.2.2.1 (congrArg Prod.fst h).symm)
      (fun h => P.hne.2.2.2.2.2.2.2.2.2 (congrArg Prod.fst h).symm)
      (fun h => P.hne.2.2.2.2.2.2.2.2.2 (congrArg Prod.fst h).symm)
    exact (congrArg Prod.snd h).trans hσ41_1
  -- Tau of all 3 triangles!
  have hT1_tau : tauVEF_p2 V E1 ((hypermapOfFanTl V E1 hfan1).face (v0, v1)) =
      taum ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) := by
    rw [dart3_tauVEF_eq_taum hfan1 hfs1 hsub ⟨mem_dartsTl hd01_1, hexpl1.2.2.1⟩]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan1 hd01_1
    rw [e1, e2, e3, e4, e5, e6, hσ01_1, dist_comm v1 v4, dist_comm v0 v4]
  have hT2_tau : tauVEF_p2 V E2 ((hypermapOfFanTl V E2 hfan2).face (v2, v3)) =
      taum ‖v2‖ ‖v3‖ ‖v1‖ (dist v1 v3) (dist v1 v2) (dist v2 v3) := by
    rw [dart3_tauVEF_eq_taum hfan2 hfs2 hsub ⟨mem_dartsTl hd23_2, hexpl2.2.2.1⟩]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hd23_2
    rw [e1, e2, e3, e4, e5, e6, hσ23_2, dist_comm v3 v1, dist_comm v2 v1]
  have hTA_card : ((hypermapOfFanTl V E2 hfan2).face (v1, v3)).ncard = 3 := by
    rw [hexpl2.2.2.2.1, hQ_card]
  have hTA_tau : tauVEF_p2 V E2 ((hypermapOfFanTl V E2 hfan2).face (v1, v3)) =
      taum ‖v1‖ ‖v3‖ ‖v4‖ (dist v3 v4) (dist v4 v1) (dist v1 v3) := by
    rw [dart3_tauVEF_eq_taum hfan2 hfs2 hsub ⟨mem_dartsTl hd13_2, hTA_card⟩]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hd13_2
    rw [e1, e2, e3, e4, e5, e6, hσ13_2, dist_comm v1 v4]
  have htau_tot : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face (v0, v1)) =
      taum ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) +
      taum ‖v2‖ ‖v3‖ ‖v1‖ (dist v1 v3) (dist v1 v2) (dist v2 v3) +
      taum ‖v1‖ ‖v3‖ ‖v4‖ (dist v3 v4) (dist v4 v1) (dist v1 v3) := by
    rw [htau1, hT1_tau, ← hQ_eq, htau2, hT2_tau, hTA_tau]; ring
  -- Azim at v0, v2 (direct from `azimDart_eq_dihY_clean`)
  have haz0 : azimDart V (ESTD V) (v0, v1) = dihY ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0
    v1) := by
    have h := azimDart_eq_dihY_clean hfan hfs P.hd0
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan P.hd0
    rw [e1, e2, e3, e4, e5, e6, P.hσ0, dist_comm v1 v4, dist_comm v0 v4] at h; exact h
  have haz2 : azimDart V (ESTD V) (v2, v3) = dihY ‖v2‖ ‖v3‖ ‖v1‖ (dist v1 v3) (dist v1 v2) (dist v2
    v3) := by
    have h := azimDart_eq_dihY_clean hfan hfs P.hd2
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan P.hd2
    rw [e1, e2, e3, e4, e5, e6, P.hσ2, dist_comm v3 v1, dist_comm v2 v1] at h; exact h
  -- Azim splits at v1, v4 (Cut 1) and v3, v1 (Cut 2)
  have haz_add1 := azim_split_fan_face_add hfan hfs hd0_fan h3_1
  dsimp only at haz_add1; rw [P.hσ0, P.hf0] at haz_add1
  have haz_add2 := azim_split_fan_face_add hfan1 hfs1 hd23_fan1 h3_2
  dsimp only at haz_add2; rw [hσ23_1, hf23_1] at haz_add2
  -- v4: azim_E (v4, v0) = azim_E1 (v4, v1) + azim_E1 (v4, v0), and azim_E1 (v4, v1) = azim_E2 (v4,
  -- v1)
  have haz4_eq : azimDart V E2 (v4, v1) = azimDart V E1 (v4, v1) :=
    azim_split_fan_face_eq hfan1 hfs1 hd23_fan1 (Or.inr hd41_1)
      (by rw [hσ23_1]; intro h; exact P.hne.2.2.2.2.2.2.1 (congrArg Prod.fst h).symm)
      (by rw [hf23_1]; intro h; exact P.hne.2.2.2.2.2.2.2.2.2 (congrArg Prod.fst h).symm)
  have haz_40_1 : azimDart V E1 (v4, v0) = dih2Y ‖v0‖ ‖v4‖ ‖v1‖ (dist v4 v1) (dist v0 v1) (dist v4
    v0) := by
    have h := azimDart_eq_dihY_clean hfan1 hfs1 hd40_1
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan1 hd40_1
    rw [e1, e2, e3, e4, e5, e6, hσ40_1] at h; exact h
  have haz_41_2 : azimDart V E2 (v4, v1) = dihY ‖v4‖ ‖v1‖ ‖v3‖ (dist v1 v3) (dist v3 v4) (dist v4
    v1) := by
    have h := azimDart_eq_dihY_clean hfan2 hfs2 hd41_2
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hd41_2
    rw [e1, e2, e3, e4, e5, e6, hσ41_2, dist_comm v4 v3] at h; exact h
  have haz4 : azimDart V (ESTD V) (v4, v0) =
      dih2Y ‖v0‖ ‖v4‖ ‖v1‖ (dist v4 v1) (dist v0 v1) (dist v4 v0) +
      dihY ‖v4‖ ‖v1‖ ‖v3‖ (dist v1 v3) (dist v3 v4) (dist v4 v1) := by
    rw [haz_add1.2, ← haz4_eq, haz_40_1, haz_41_2, add_comm]
  -- v3: azim_E (v3, v4) = azim_E1 (v3, v4) = azim_E2 (v3, v1) + azim_E2 (v3, v4)
  have haz3_eq : azimDart V E1 (v3, v4) = azimDart V (ESTD V) (v3, v4) :=
    azim_split_fan_face_eq hfan hfs hd0_fan (Or.inr P.hd3)
      (by rw [P.hσ0]; intro h; exact P.hne.2.2.2.2.2.2.2.2.2 (congrArg Prod.fst h))
      (by rw [P.hf0]; intro h; exact P.hne.2.2.2.2.2.1 (congrArg Prod.fst h).symm)
  have haz_31_2 : azimDart V E2 (v3, v1) = dih2Y ‖v2‖ ‖v3‖ ‖v1‖ (dist v1 v3) (dist v1 v2) (dist v2
    v3) := by
    have h := azimDart_eq_dihY_clean hfan2 hfs2 hd31_2
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hd31_2
    rw [e1, e2, e3, e4, e5, e6, hσ31_2, dist_comm v3 v2, dist_comm v3 v1] at h
    rw [h]; exact dihY_sym23_local _ _ _ _ _ _
  have haz_34_2 : azimDart V E2 (v3, v4) = dihY ‖v3‖ ‖v4‖ ‖v1‖ (dist v4 v1) (dist v1 v3) (dist v3
    v4) := by
    have h := azimDart_eq_dihY_clean hfan2 hfs2 hd34_2
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hd34_2
    rw [e1, e2, e3, e4, e5, e6, hσ34_2, dist_comm v3 v1] at h; exact h
  have haz3 : azimDart V (ESTD V) (v3, v4) =
      dih2Y ‖v2‖ ‖v3‖ ‖v1‖ (dist v1 v3) (dist v1 v2) (dist v2 v3) +
      dihY ‖v3‖ ‖v4‖ ‖v1‖ (dist v4 v1) (dist v1 v3) (dist v3 v4) := by
    rw [← haz3_eq, haz_add2.1, haz_31_2, haz_34_2]
  -- v1: azim_E (v1, v2) = azim_E1 (v1, v4) + azim_E1 (v1, v2)
  --   and azim_E1 (v1, v2) = azim_E2 (v1, v3) + azim_E2 (v1, v2)!
  have haz_14_1 : azimDart V E1 (v1, v4) = dih2Y ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0
    v1) := by
    have h := azimDart_eq_dihY_clean hfan1 hfs1 hd14_1
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan1 hd14_1
    rw [e1, e2, e3, e4, e5, e6, hσ14_1] at h; dsimp only at h
    rw [dist_comm v1 v4, dist_comm v1 v0] at h
    rw [h]; exact dihY_sym23_local _ _ _ _ _ _
  have haz_13_2 : azimDart V E2 (v1, v3) = dihY ‖v1‖ ‖v3‖ ‖v4‖ (dist v3 v4) (dist v4 v1) (dist v1
    v3) := by
    have h := azimDart_eq_dihY_clean hfan2 hfs2 hd13_2
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hd13_2
    rw [e1, e2, e3, e4, e5, e6, hσ13_2, dist_comm v1 v4] at h; exact h
  have haz_12_2 : azimDart V E2 (v1, v2) = dih2Y ‖v2‖ ‖v1‖ ‖v3‖ (dist v1 v3) (dist v2 v3) (dist v1
    v2) := by
    have h := azimDart_eq_dihY_clean hfan2 hfs2 hd12_2
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt hfan2 hd12_2
    rw [e1, e2, e3, e4, e5, e6, hσ12_2] at h; exact h
  have haz1 : azimDart V (ESTD V) (v1, v2) =
      dih2Y ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) +
      dihY ‖v1‖ ‖v3‖ ‖v4‖ (dist v3 v4) (dist v4 v1) (dist v1 v3) +
      dih2Y ‖v2‖ ‖v1‖ ‖v3‖ (dist v1 v3) (dist v2 v3) (dist v1 v2) := by
    rw [haz_add1.1, haz_add2.2, haz_14_1, haz_13_2, haz_12_2]; ring
  exact ⟨htau_tot, haz0, haz2, haz4, haz3, haz1⟩

/-! ## §3 Master 3-Way Pentagon Cut Theorem (`pent_cut_3way`) -/

private theorem lpIneq_get' (hlpineq : LpIneqs) (id : String) (hid : id ∈ idsLpIneqs) :
    lpIneqProp id := hlpineq id hid

private theorem taum_flat_gt_0103 (hlpineq : LpIneqs) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    (0.103 : ℝ) < taum y1 y2 y3 y4 y5 y6 :=
  (lpIneq_get' hlpineq "6988401556" (by decide) : Kepler.Assembly.lpIneqStatement_076)
    y1 y2 y3 y4 y5 y6 ⟨by linarith [h1.1], h1.2⟩ ⟨by linarith [h2.1], h2.2⟩
    ⟨by linarith [h3.1], h3.2⟩ h4 ⟨by linarith [h5.1], h5.2⟩ ⟨by linarith [h6.1], h6.2⟩

private theorem taum_apexA_gt_02759 (hlpineq : LpIneqs) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 2.52) (h5 : 2.52 ≤ y5 ∧ y5 ≤ sqrt8) (h6 : 2.52 ≤ y6 ∧ y6 ≤ sqrt8) :
    (0.2759 : ℝ) < taum y1 y2 y3 y4 y5 y6 :=
  (lpIneq_get' hlpineq "8082208587" (by decide) : Kepler.Assembly.lpIneqStatement_069)
    y1 y2 y3 y4 y5 y6 ⟨by linarith [h1.1], h1.2⟩ ⟨by linarith [h2.1], h2.2⟩
    ⟨by linarith [h3.1], h3.2⟩ ⟨by linarith [h4.1], h4.2⟩ h5 h6

/-- **Main 3-Way Pentagon Cut Theorem (`pent_cut_3way`)**:
For any dart `d = (v, w) ∈ dart1OfFan V (ESTD V)` of a 5-face of a contravening fan
`(V, ESTD V)`, `PentCut3WayProp` (`Opp ∨ Apex ∨ Base`) holds with ZERO new NLI. -/
theorem pent_cut_3way {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V (ESTD V))
    (h5 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 5) :
    PentCut3WayProp (y1Fan d) (y2Fan d) (y3Fan V (ESTD V) d)
      (y6Fan d) (y5Fan V (ESTD V) d) (azimDart V (ESTD V) d)
      (tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d)) := by
  rcases d with ⟨v0, v1⟩
  obtain ⟨v2, v3, v4, P⟩ := pent5_of_dart5 hlpfan hd h5
  obtain ⟨e1, e2, e3, _, e5, e6⟩ := ys_eq_alt hlpfan.1 hd
  rw [e1, e2, e3, e5, e6]; dsimp only; rw [P.hσ0, dist_comm v0 v4]
  set F := (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v0, v1) with hF_def
  -- Rotated `Pent5` witnesses (all share the SAME face `F`!)
  have P1 := P.rot
  have P2 := P1.rot
  have P3 := P2.rot
  have P4 := P3.rot
  have hF1 : (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v1, v2) = F :=
    face_eq_of_mem (by rw [P.hface]; simp)
  have hF2 : (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v2, v3) = F :=
    face_eq_of_mem (by rw [P.hface]; simp)
  have hF3 : (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v3, v4) = F :=
    face_eq_of_mem (by rw [P.hface]; simp)
  have hF4 : (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v4, v0) = F :=
    face_eq_of_mem (by rw [P.hface]; simp)
  -- Exhaustive 11-way split on the 5 diagonals `(d0, d1, d2, d3, d4)`!
  rcases split5_cases (dist v4 v1) (dist v0 v2) (dist v1 v3) (dist v2 v4) (dist v3 v0) with
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h2, h3⟩ | ⟨h1, h3, h4⟩ | ⟨h2, h4, h0⟩ | ⟨h3, h0, h1⟩ | ⟨h4, h1, h2⟩
      |
    ⟨h0, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h0⟩ | ⟨h4, h1⟩
  · -- Case 0: `flat_free` → `Opp`
    left
    have htau := pent5_flat_free_tau P hmain h0 h1 h2 h3 h4
    exact ⟨by linarith, pent5_ineq105 P hlpineq h0⟩
  · -- Case 1: `a0 ≤ √8, √8 ≤ a2, √8 ≤ a3` (`1A_apex`) → `Apex`
    obtain ⟨htau, haz, -, -⟩ := pent5_split1 P hlpineq hmain h0 h2 h3
    exact pent_apex_of_flat1 hlpineq P.hn0 P.hn1 P.hn4 P.he0 P.he4 ⟨P.hdiag0, h0⟩ haz (by linarith)
  · -- Case 2: `a1 ≤ √8, √8 ≤ a3, √8 ≤ a4` (`1B_base` mirror at `P1`) → `Base`
    obtain ⟨htau, -, -, ⟨ab4, haz, hab4⟩⟩ := pent5_split1 P1 hlpineq hmain h1 h3 h4
    rw [hF1] at htau
    have hbase := pent_base_of_1B (t := tauVEF_p2 V (ESTD V) F) hlpineq
      P.hn0 P.hn4 P.hn1 P.hn2 P.he4 P.he0 P.he1 ⟨P.hdiag1, h1⟩
      haz rfl (by simpa [dist_comm] using hab4)
      (by
        have hts : taum ‖v1‖ ‖v0‖ ‖v2‖ (dist v0 v2) (dist v1 v2) (dist v0 v1) =
            taum ‖v1‖ ‖v2‖ ‖v0‖ (dist v0 v2) (dist v0 v1) (dist v1 v2) :=
          (taum_sym2 ‖v1‖ ‖v0‖ ‖v2‖ (dist v0 v2) (dist v1 v2) (dist v0 v1)).2
        rw [hts]; simpa [dist_comm] using htau)
    exact pentCut3Way_sym hbase
  · -- Case 3: `a2 ≤ √8, √8 ≤ a4, √8 ≤ a0` (`1C_opp` at `P2`) → `Opp`
    obtain ⟨htau, -, -, -⟩ := pent5_split1 P2 hlpineq hmain h2 h4 h0
    rw [hF2] at htau
    have ht1 := taum_flat_gt_0103 hlpineq P2.hn0 P2.hn1 P2.hn4 ⟨P2.hdiag0, h2⟩ P2.he4 P2.he0
    left; exact ⟨by linarith, pent5_ineq105 P hlpineq h0⟩
  · -- Case 4: `a3 ≤ √8, √8 ≤ a0, √8 ≤ a1` (`1C_opp` at `P3`) → `Opp`
    obtain ⟨htau, -, -, -⟩ := pent5_split1 P3 hlpineq hmain h3 h0 h1
    rw [hF3] at htau
    have ht1 := taum_flat_gt_0103 hlpineq P3.hn0 P3.hn1 P3.hn4 ⟨P3.hdiag0, h3⟩ P3.he4 P3.he0
    left; exact ⟨by linarith, pent5_ineq105 P hlpineq h0⟩
  · -- Case 5: `a4 ≤ √8, √8 ≤ a1, √8 ≤ a2` (`1B_base` direct at `P4`) → `Base`
    obtain ⟨htau, -, ⟨ab1, haz, hab1⟩, -⟩ := pent5_split1 P4 hlpineq hmain h4 h1 h2
    rw [hF4] at htau
    exact pent_base_of_1B hlpineq P.hn0 P.hn1 P.hn4 P.hn3 P.he0 P.he4 P.he3 ⟨P.hdiag4, h4⟩
      haz rfl (by simpa [dist_comm] using hab1) (by simpa [dist_comm] using htau)
  · -- Case 6: `a0 ≤ √8, a2 ≤ √8` (`2A_apex` at `P`) → `Apex`
    obtain ⟨htau, haz, -, -, -, -⟩ := pent5_split2 P h0 h2
    have ht2 := taum_flat_gt_0103 hlpineq P.hn2 P.hn3 P.hn1 ⟨P.hdiag2, h2⟩ P.he1 P.he2
    have htA := taum_apexA_gt_02759 hlpineq P.hn1 P.hn3 P.hn4 P.he3 ⟨P.hdiag0, h0⟩ ⟨P.hdiag2, h2⟩
    exact pent_apex_of_flat1 hlpineq P.hn0 P.hn1 P.hn4 P.he0 P.he4 ⟨P.hdiag0, h0⟩ haz (by linarith)
  · -- Case 7: `a1 ≤ √8, a3 ≤ √8` (`2B_base` mirror at `P1`: `v0` is `P1`'s `v4`!) → `Base`
    obtain ⟨htau, -, -, haz, -, -⟩ := pent5_split2 P1 h1 h3
    rw [hF1] at htau
    have ht2 := taum_flat_gt_0103 hlpineq P1.hn2 P1.hn3 P1.hn1 ⟨P1.hdiag2, h3⟩ P1.he1 P1.he2
    have hbase := pent_base_of_2B (t := tauVEF_p2 V (ESTD V) F) hlpineq
      P.hn0 P.hn4 P.hn1 P.hn2 P.he4 P.he0 P.he1 ⟨P.hdiag1, h1⟩ ⟨P.hdiag3, h3⟩
      haz rfl (by rw [dihY_sym23_local])
      (by
        have hts1 : taum ‖v1‖ ‖v0‖ ‖v2‖ (dist v0 v2) (dist v1 v2) (dist v0 v1) =
            taum ‖v1‖ ‖v2‖ ‖v0‖ (dist v0 v2) (dist v0 v1) (dist v1 v2) :=
          (taum_sym2 _ _ _ _ _ _).2
        have htsA : taum ‖v2‖ ‖v0‖ ‖v4‖ (dist v4 v0) (dist v2 v4) (dist v0 v2) =
            taum ‖v2‖ ‖v4‖ ‖v0‖ (dist v4 v0) (dist v0 v2) (dist v2 v4) :=
          (taum_sym2 _ _ _ _ _ _).2
        rw [hts1, htsA]
        have hge : taum ‖v1‖ ‖v2‖ ‖v0‖ (dist v0 v2) (dist v0 v1) (dist v1 v2) +
            taum ‖v2‖ ‖v4‖ ‖v0‖ (dist v4 v0) (dist v0 v2) (dist v2 v4) + 0.103 ≤
            tauVEF_p2 V (ESTD V) F := by linarith
        simpa [dist_comm] using hge)
    exact pentCut3Way_sym hbase
  · -- Case 8: `a2 ≤ √8, a4 ≤ √8` (`2B_base` direct at `P2`: `v0` is `P2`'s `v3`!) → `Base`
    obtain ⟨htau, -, -, -, haz, -⟩ := pent5_split2 P2 h2 h4
    rw [hF2] at htau
    have ht1 := taum_flat_gt_0103 hlpineq P2.hn0 P2.hn1 P2.hn4 ⟨P2.hdiag0, h2⟩ P2.he4 P2.he0
    exact pent_base_of_2B (t := tauVEF_p2 V (ESTD V) F) hlpineq
      P.hn0 P.hn1 P.hn4 P.hn3 P.he0 P.he4 P.he3 ⟨P.hdiag4, h4⟩ ⟨P.hdiag2, h2⟩
      haz rfl (by simp [dist_comm])
      (by
        have hge : taum ‖v4‖ ‖v0‖ ‖v3‖ (dist v3 v0) (dist v3 v4) (dist v4 v0) +
            taum ‖v3‖ ‖v0‖ ‖v1‖ (dist v0 v1) (dist v1 v3) (dist v3 v0) + 0.103 ≤
            tauVEF_p2 V (ESTD V) F := by linarith
        simpa [dist_comm] using hge)
  · -- Case 9: `a3 ≤ √8, a0 ≤ √8` (`2A_apex` at `P3`: `v0` is `P3`'s `v2`!) → `Apex`
    obtain ⟨htau, -, haz, -, -, -⟩ := pent5_split2 P3 h3 h0
    rw [hF3] at htau
    have ht1 := taum_flat_gt_0103 hlpineq P3.hn0 P3.hn1 P3.hn4 ⟨P3.hdiag0, h3⟩ P3.he4 P3.he0
    have htA := taum_apexA_gt_02759 hlpineq P3.hn1 P3.hn3 P3.hn4 P3.he3 ⟨P3.hdiag0, h3⟩ ⟨P3.hdiag2,
      h0⟩
    exact pent_apex_of_flat1 (t := tauVEF_p2 V (ESTD V) F) hlpineq
      P.hn0 P.hn1 P.hn4 P.he0 P.he4 ⟨P.hdiag0, h0⟩
      (by simpa [dist_comm] using haz)
      (by
        have hge : taum ‖v0‖ ‖v1‖ ‖v4‖ (dist v4 v1) (dist v4 v0) (dist v0 v1) + 0.3789 ≤
            tauVEF_p2 V (ESTD V) F := by linarith
        simpa [dist_comm] using hge)
  · -- Case 10: `a4 ≤ √8, a1 ≤ √8` (`2C_pivot` at `P4`: `v0` is `P4`'s `v1`!) → `Base`
    obtain ⟨htau, -, -, -, -, haz⟩ := pent5_split2 P4 h4 h1
    rw [hF4] at htau
    exact pent_base_of_2C (t := tauVEF_p2 V (ESTD V) F)
      (af1 := dih2Y ‖v1‖ ‖v0‖ ‖v2‖ (dist v0 v2) (dist v1 v2) (dist v0 v1))
      (aA := dihY ‖v0‖ ‖v2‖ ‖v3‖ (dist v2 v3) (dist v3 v0) (dist v0 v2))
      (af2 := dih2Y ‖v4‖ ‖v0‖ ‖v3‖ (dist v3 v0) (dist v3 v4) (dist v4 v0))
      hlpineq P.hn0 P.hn1 P.hn4 P.hn2 P.hn3 P.he0 P.he4 P.he1 P.he2 P.he3
      ⟨P.hdiag1, h1⟩ ⟨P.hdiag4, h4⟩
      (by rw [haz]; ring)
      rfl
      (by simp [dist_comm])
      (by simp [dist_comm])
      (by
        have hts1 : taum ‖v1‖ ‖v0‖ ‖v2‖ (dist v0 v2) (dist v1 v2) (dist v0 v1) =
            taum ‖v1‖ ‖v2‖ ‖v0‖ (dist v0 v2) (dist v0 v1) (dist v1 v2) :=
          (taum_sym2 _ _ _ _ _ _).2
        have hge : taum ‖v1‖ ‖v0‖ ‖v2‖ (dist v0 v2) (dist v1 v2) (dist v0 v1) +
            taum ‖v0‖ ‖v2‖ ‖v3‖ (dist v2 v3) (dist v3 v0) (dist v0 v2) +
            taum ‖v4‖ ‖v0‖ ‖v3‖ (dist v3 v0) (dist v3 v4) (dist v4 v0) ≤
            tauVEF_p2 V (ESTD V) F := by rw [hts1, htau]; linarith
        simpa [dist_comm] using hge)

end Kepler.Text.Tame.Tight
end

/-! ### Section: `FloorUnif` -/
section

namespace Kepler.Text.Tame.Tight

open Kepler.Text (Hypermap setSum dTame tgt)
open Kepler.Text.TameLp
open Kepler.Graphs (squanderFace squanderVertex squanderTarget excessTCount)

/-! ## §1 Basic Integer Sum, Floor, and Meeting-Node Finiteness -/

/-- Finite-support natural set sum (matches `StaticPeel.staticNsum` verbatim). -/
noncomputable def nsum {α : Type*} (s : Set α) (f : α → ℕ) : ℕ := by
  classical
  exact if h : s.Finite then ∑ x ∈ h.toFinset, f x else 0

/-- Scaled natural floor `⌊x * d⌋₊`. -/
noncomputable def nfloor (d : ℕ) (x : ℝ) : ℕ := ⌊x * (d : ℝ)⌋₊

/-- Uniform `10000`-scaled floor weight: keeps full `tauVEF` surplus on ALL faces. -/
noncomputable def wtFloorUnif {α : Type*} (w : Set α → ℝ) (f : Set α) : ℕ :=
  nfloor 10000 (w f)

/-- Integer face-weight lower bound (`Adm1Floor`). -/
def Adm1Floor {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℕ) : Prop :=
  ∀ x ∈ H.darts, squanderFace (H.face x).ncard ≤ w (H.face x)

theorem wtFloorNN {α : Type*} [DecidableEq α] {H : Hypermap α} {w : Set α → ℝ} {x : α}
    (hx : x ∈ H.darts) (hw : Adm1 H w) : 0 ≤ w (H.face x) := by
  have hd : 0 ≤ dTame (H.face x).ncard := by
    unfold dTame
    split_ifs <;> norm_num [tgt]
  linarith [hw x hx]

theorem finiteSetOfFaceMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    (setOfFaceMeetingNode H x).Finite :=
  (Kepler.Text.Hypermap.faceSet_finite H).subset fun _ ⟨y, hy, hF, _⟩ =>
    hF ▸ (Kepler.Text.Hypermap.mem_darts_iff_face_mem H y).mp hy

theorem finiteSetOfNMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    (setOfTrianglesMeetingNode H x).Finite ∧
      (setOfQuadrilateralsMeetingNode H x).Finite ∧
        (setOfExceptionalMeetingNode H x).Finite := by
  have hF := finiteSetOfFaceMeetingNode H x
  refine ⟨hF.subset ?_, hF.subset ?_, hF.subset ?_⟩
  · rintro F ⟨y, hy, rfl, _, hyx⟩; exact ⟨y, hy, rfl, hyx⟩
  · rintro F ⟨y, hy, rfl, _, hyx⟩; exact ⟨y, hy, rfl, hyx⟩
  · rintro F ⟨y, hy, rfl, _, hyx⟩; exact ⟨y, hy, rfl, hyx⟩

/-! ## §2 Face-Class Sets & Filter Bridges -/

/-- Faces of length ≤ 4 (triangles and quadrilaterals) meeting node `d`. -/
def setOfTQMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set (Set α) :=
  {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard ≤ 4}

/-- Pentagons (length = 5) meeting node `d`. -/
def setOfPentMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set (Set α) :=
  {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 5}

/-- Hexagons (length = 6) meeting node `d`. -/
def setOfHexMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set (Set α) :=
  {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 6}

theorem setOfTriangles_eq_filter {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    setOfTrianglesMeetingNode H d = {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 3} := by
  ext f
  simp only [setOfTrianglesMeetingNode, setOfFaceMeetingNode, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hF, h3, hny⟩ => ⟨⟨y, hy, hF, hny⟩, hF ▸ h3⟩,
    fun ⟨⟨y, hy, hF, hny⟩, h3⟩ => ⟨y, hy, hF, hF ▸ h3, hny⟩⟩

theorem setOfQuads_eq_filter {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    setOfQuadrilateralsMeetingNode H d = {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 4} := by
  ext f
  simp only [setOfQuadrilateralsMeetingNode, setOfFaceMeetingNode, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hF, h4, hny⟩ => ⟨⟨y, hy, hF, hny⟩, hF ▸ h4⟩,
    fun ⟨⟨y, hy, hF, hny⟩, h4⟩ => ⟨y, hy, hF, hF ▸ h4, hny⟩⟩

theorem setOfExcept_eq_filter {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    setOfExceptionalMeetingNode H d = {f | f ∈ setOfFaceMeetingNode H d ∧ 5 ≤ f.ncard} := by
  ext f
  simp only [setOfExceptionalMeetingNode, setOfFaceMeetingNode, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hF, h4, hny⟩ => ⟨⟨y, hy, hF, hny⟩, by rw [hF]; omega⟩,
    fun ⟨⟨y, hy, hF, hny⟩, h5⟩ => ⟨y, hy, hF, by rw [← hF]; omega, hny⟩⟩

theorem finite_setOfTQMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfTQMeetingNode H d).Finite :=
  (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1

theorem finite_setOfPentMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfPentMeetingNode H d).Finite :=
  (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1

theorem finite_setOfHexMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfHexMeetingNode H d).Finite :=
  (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1

theorem setOfTQ_eq_union {α : Type*} [DecidableEq α] (H : Hypermap α) (h9 : Tame9a H) (d : α) :
    setOfTQMeetingNode H d =
      setOfTrianglesMeetingNode H d ∪ setOfQuadrilateralsMeetingNode H d := by
  ext f
  rw [setOfTriangles_eq_filter, setOfQuads_eq_filter]
  simp only [setOfTQMeetingNode, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hf, hle4⟩
    obtain ⟨y, hy, rfl, hny⟩ := hf
    have hge3 : 3 ≤ (H.face y).ncard := (h9 y hy).1
    rcases (by omega : (H.face y).ncard = 3 ∨ (H.face y).ncard = 4) with h3 | h4
    · exact Or.inl ⟨⟨y, hy, rfl, hny⟩, h3⟩
    · exact Or.inr ⟨⟨y, hy, rfl, hny⟩, h4⟩
  · rintro (⟨hf, h3⟩ | ⟨hf, h4⟩)
    · exact ⟨hf, by omega⟩
    · exact ⟨hf, by omega⟩

theorem setOfTQ_ncard_eq {α : Type*} [DecidableEq α] (H : Hypermap α) (h9 : Tame9a H) (d : α) :
    (setOfTQMeetingNode H d).ncard =
      (setOfTrianglesMeetingNode H d).ncard + (setOfQuadrilateralsMeetingNode H d).ncard := by
  rw [setOfTQ_eq_union H h9 d]
  have hdisj : Disjoint (setOfTrianglesMeetingNode H d) (setOfQuadrilateralsMeetingNode H d) := by
    rw [Set.disjoint_left, setOfTriangles_eq_filter, setOfQuads_eq_filter]
    intro f h3 h4; simp only [Set.mem_ofPred_eq] at h3 h4; omega
  have hfin := finiteSetOfNMeetingNode H d
  exact Set.ncard_union_eq hdisj hfin.1 hfin.2.1

/-! ## §3 Floor Transfer & Zero-Floor-Loss Combiners -/

theorem wtFloorUnif_le_wt {α : Type*} {w : Set α → ℝ} {f : Set α} (hnn : 0 ≤ w f) :
    (wtFloorUnif w f : ℝ) ≤ w f * 10000 := by
  unfold wtFloorUnif nfloor
  have h : (0 : ℝ) ≤ w f * ((10000 : ℕ) : ℝ) := by push_cast; linarith
  exact by simpa using Nat.floor_le h

theorem wt_lt_wtFloorUnif_add_one {α : Type*} (w : Set α → ℝ) (f : Set α) :
    w f * 10000 < (wtFloorUnif w f : ℝ) + 1 := by
  unfold wtFloorUnif nfloor
  simpa using Nat.lt_floor_add_one (w f * ((10000 : ℕ) : ℝ))

private theorem nsum_cast_real' {α : Type*} {s : Set α} (f : α → ℕ) :
    (nsum s f : ℝ) = setSum s (fun x => (f x : ℝ)) := by
  by_cases hs : s.Finite
  · simp only [nsum, setSum, hs, ↓reduceDIte, Nat.cast_sum]
  · simp only [nsum, setSum, hs, ↓reduceDIte]; norm_num

private theorem setSum_le' {α : Type*} {s : Set α} (hs : s.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : setSum s f ≤ setSum s g := by
  simp only [setSum, hs, ↓reduceDIte]
  exact Finset.sum_le_sum fun x hx => h x (hs.mem_toFinset.1 hx)

private theorem setSum_mul_const' {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → ℝ) (c : ℝ) : setSum s (fun x => f x * c) = setSum s f * c := by
  simp only [setSum, hs, ↓reduceDIte, Finset.sum_mul]

private theorem setSum_add_one' {α : Type*} {s : Set α} (hs : s.Finite) (g : α → ℕ) :
    setSum s (fun f => (g f : ℝ) + 1) = (nsum s g : ℝ) + (s.ncard : ℝ) := by
  have h1 : setSum s (fun f => (g f : ℝ) + 1) =
      setSum s (fun f => (g f : ℝ)) + setSum s (fun _ => (1 : ℝ)) := by
    simp only [setSum, hs, ↓reduceDIte, Finset.sum_add_distrib]
  have hc : setSum s (fun _ => (1 : ℝ)) = (s.ncard : ℝ) := by
    have hcard : hs.toFinset.card = s.ncard := (Set.ncard_eq_toFinset_card s hs).symm
    simp only [setSum, hs, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  rw [h1, ← nsum_cast_real', hc]

/-- Generic floor-safe transfer from real `setSum S w` to integer `nsum S (wtFloorUnif w)`:
if `(B : ℝ) + S.ncard ≤ setSum S w * 10000`, then `B ≤ nsum S (wtFloorUnif w)`. -/
theorem floor_sum_transfer {α : Type*} {S : Set (Set α)} (hS : S.Finite) (w : Set α → ℝ) {B : ℕ}
    (hB : (B : ℝ) + (S.ncard : ℝ) ≤ setSum S w * 10000) :
    B ≤ nsum S (wtFloorUnif w) := by
  by_cases hne : S.Nonempty
  · have hlt : setSum S (fun f => w f * 10000) < setSum S (fun f => (wtFloorUnif w f : ℝ) + 1) := by
      simp only [setSum, hS, ↓reduceDIte]
      refine Finset.sum_lt_sum (fun f _ => le_of_lt (wt_lt_wtFloorUnif_add_one w f)) ?_
      obtain ⟨f0, hf0⟩ := hne
      exact ⟨f0, hS.mem_toFinset.mpr hf0, wt_lt_wtFloorUnif_add_one w f0⟩
    rw [setSum_mul_const' hS w 10000, setSum_add_one' hS (wtFloorUnif w)] at hlt
    have hltNat : (B : ℝ) < (nsum S (wtFloorUnif w) : ℝ) + 1 := by linarith
    have hltNat' : B < nsum S (wtFloorUnif w) + 1 := by exact_mod_cast hltNat
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hsum0 : setSum (∅ : Set (Set α)) w = 0 := by simp [setSum]
    have hcard0 : (∅ : Set (Set α)).ncard = 0 := by simp
    rw [hsum0, hcard0] at hB
    have hB0 : B = 0 := by
      have : (B : ℝ) ≤ 0 := by linarith
      have : B ≤ 0 := by exact_mod_cast this
      omega
    rw [hB0]; exact Nat.zero_le _

/-- `Adm1Floor` holds for `wtFloorUnif w`. -/
theorem adm1FloorUnif_of_adm1 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h1 : Adm1 H w) (h9 : Tame9a H) : Adm1Floor H (wtFloorUnif w) := by
  intro x hx
  have hle := h1 x hx
  have h3 : 3 ≤ (H.face x).ncard := (h9 x hx).1
  have htab : (squanderFace (H.face x).ncard : ℝ) ≤ dTame (H.face x).ncard * 10000 := by
    generalize (H.face x).ncard = n
    rcases eq_or_ne n 3 with rfl | hn3
    · norm_num [squanderFace, dTame]
    rcases eq_or_ne n 4 with rfl | hn4
    · norm_num [squanderFace, dTame]
    rcases eq_or_ne n 5 with rfl | hn5
    · norm_num [squanderFace, dTame]
    rcases eq_or_ne n 6 with rfl | hn6
    · norm_num [squanderFace, dTame]
    · simp only [squanderFace, dTame, hn3, hn4, hn5, hn6, ↓reduceIte, squanderTarget]
      norm_num [tgt]
  unfold wtFloorUnif nfloor
  exact Nat.le_floor (by push_cast; linarith)

/-- Total weight bound: `nsum H.faceSet (wtFloorUnif w) < squanderTarget`. -/
theorem totalWeightFloorUnif {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h1 : Adm1 H w) (htw : setSum H.faceSet w < tgt) :
    nsum H.faceSet (wtFloorUnif w) < squanderTarget := by
  have hfin := Kepler.Text.Hypermap.faceSet_finite H
  have hpoint : ∀ f ∈ H.faceSet, (wtFloorUnif w f : ℝ) ≤ w f * 10000 := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := by
      simpa [Kepler.Text.Hypermap.faceSet, Kepler.Text.setOfOrbits, Kepler.Text.Hypermap.face] using
        hf
    exact wtFloorUnif_le_wt (wtFloorNN hx h1)
  have hle : (nsum H.faceSet (wtFloorUnif w) : ℝ) ≤ setSum H.faceSet w * 10000 := by
    rw [nsum_cast_real']
    calc setSum H.faceSet (fun f => (wtFloorUnif w f : ℝ))
        ≤ setSum H.faceSet (fun f => w f * 10000) := setSum_le' hfin hpoint
      _ = setSum H.faceSet w * 10000 := setSum_mul_const' hfin w 10000
  have hlt : (nsum H.faceSet (wtFloorUnif w) : ℝ) < (squanderTarget : ℝ) := by
    have h2' : tgt * 10000 = (squanderTarget : ℝ) := by unfold squanderTarget tgt; norm_num
    linarith
  exact Nat.cast_lt.mp hlt

private theorem sum_ge_const_of_adm1Floor {α : Type*} [DecidableEq α] {H : Hypermap α}
    {w : Set α → ℕ} (hadm1 : Adm1Floor H w) {d : α} {k : ℕ}
    {S : Set (Set α)} (hS : S.Finite)
    (hsub : ∀ f ∈ S, f ∈ setOfFaceMeetingNode H d ∧ f.ncard = k) :
    squanderFace k * S.ncard ≤ ∑ f ∈ hS.toFinset, w f := by
  have hcard : hS.toFinset.card = S.ncard := (Set.ncard_eq_toFinset_card _ hS).symm
  calc squanderFace k * S.ncard
      = ∑ _f ∈ hS.toFinset, squanderFace k := by rw [Finset.sum_const, smul_eq_mul, hcard,
        Nat.mul_comm]
    _ ≤ ∑ f ∈ hS.toFinset, w f := by
      refine Finset.sum_le_sum fun f hf => ?_
      obtain ⟨⟨y, hy, rfl, _⟩, hk⟩ := hsub f (hS.mem_toFinset.mp hf)
      simpa [hk] using hadm1 y hy

/-- Zero-floor-loss combiner: if `B_tq ≤ nsum (setOfTQMeetingNode H d) w`
and `Adm1Floor H w`, then adding `r5` pentagons and `r6` hexagons gives
`B_tq + 4819 * r5 + 7120 * r6 ≤ nsum (setOfFaceMeetingNode H d) w`. -/
theorem nsum_faceMeeting_ge_tq_add_pent_hex {α : Type*} [DecidableEq α] (H : Hypermap α)
    (w : Set α → ℕ) (hadm1 : Adm1Floor H w) (d : α) {B_tq : ℕ}
    (hB : B_tq ≤ nsum (setOfTQMeetingNode H d) w) :
    B_tq + 4819 * (setOfPentMeetingNode H d).ncard + 7120 * (setOfHexMeetingNode H d).ncard ≤
      nsum (setOfFaceMeetingNode H d) w := by
  have hfinF := finiteSetOfFaceMeetingNode H d
  have hfinTQ := finite_setOfTQMeetingNode H d
  have hfinP := finite_setOfPentMeetingNode H d
  have hfinH := finite_setOfHexMeetingNode H d
  have hdisj_TQ_P : Disjoint hfinTQ.toFinset hfinP.toFinset := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have a := (hfinTQ.mem_toFinset.mp h1).2
    have b := (hfinP.mem_toFinset.mp h2).2
    omega
  have hdisj_TQP_H : Disjoint (hfinTQ.toFinset ∪ hfinP.toFinset) hfinH.toFinset := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have c := (hfinH.mem_toFinset.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have a := (hfinTQ.mem_toFinset.mp h1).2; omega
    · have b := (hfinP.mem_toFinset.mp h1).2; omega
  have hsub : (hfinTQ.toFinset ∪ hfinP.toFinset) ∪ hfinH.toFinset ⊆ hfinF.toFinset := by
    intro f hf
    rw [hfinF.mem_toFinset]
    rcases Finset.mem_union.mp hf with hf | hf
    · rcases Finset.mem_union.mp hf with hf | hf
      · exact (hfinTQ.mem_toFinset.mp hf).1
      · exact (hfinP.mem_toFinset.mp hf).1
    · exact (hfinH.mem_toFinset.mp hf).1
  have hsum_le := Finset.sum_le_sum_of_subset (f := w) hsub
  rw [Finset.sum_union hdisj_TQP_H, Finset.sum_union hdisj_TQ_P] at hsum_le
  have hP_ge : 4819 * (setOfPentMeetingNode H d).ncard ≤ ∑ f ∈ hfinP.toFinset, w f := by
    simpa [squanderFace] using sum_ge_const_of_adm1Floor hadm1 hfinP (fun _ h => h)
  have hH_ge : 7120 * (setOfHexMeetingNode H d).ncard ≤ ∑ f ∈ hfinH.toFinset, w f := by
    simpa [squanderFace] using sum_ge_const_of_adm1Floor hadm1 hfinH (fun _ h => h)
  simp only [nsum, hfinTQ, ↓reduceDIte] at hB
  simp only [nsum, hfinF, ↓reduceDIte]
  omega

/-- Zero-floor-loss combiner starting from triangles only. -/
theorem nsum_faceMeeting_ge_tri_add_pent_hex {α : Type*} [DecidableEq α] (H : Hypermap α)
    (w : Set α → ℕ) (hadm1 : Adm1Floor H w) (d : α) {B_tri : ℕ}
    (hB : B_tri ≤ nsum (setOfTrianglesMeetingNode H d) w) :
    B_tri + 4819 * (setOfPentMeetingNode H d).ncard + 7120 * (setOfHexMeetingNode H d).ncard ≤
      nsum (setOfFaceMeetingNode H d) w := by
  have hle_tq : nsum (setOfTrianglesMeetingNode H d) w ≤ nsum (setOfTQMeetingNode H d) w := by
    have hfinT := (finiteSetOfNMeetingNode H d).1
    have hfinTQ := finite_setOfTQMeetingNode H d
    simp only [nsum, hfinT, hfinTQ, ↓reduceDIte]
    refine Finset.sum_le_sum_of_subset fun f hf => ?_
    rw [hfinTQ.mem_toFinset]
    have hmem := hfinT.mem_toFinset.mp hf
    rw [setOfTriangles_eq_filter] at hmem
    have h3 : f.ncard = 3 := hmem.2
    exact ⟨hmem.1, by omega⟩
  exact nsum_faceMeeting_ge_tq_add_pent_hex H w hadm1 d (le_trans hB hle_tq)

end Kepler.Text.Tame.Tight
end

/-! ### Section: `StarAtoms` -/
section

namespace Kepler.Text.Tame.Tight

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs idsLpIneqs lpIneqProp)
open Kepler.Text.LP.GeoCore.HeadSupply (contravening_tame9a)
open Kepler.Text.LP.GeoCore.Quad (ineq119TauVEF ineq120TauVEF)
open Kepler.Text.LP.GeoCore.SplitFan (dart4_tauVEF_eq_tauq dart4_azim_cross_split)
open Kepler.Text.LP.GeoCore.YBridge (azimDart_eq_dihY_clean dart3_tauFan_eq_taum)
open Kepler.Text.LP.GeoCore.OrbitSums (lp_tau_estd)

noncomputable section

/-- Shorthand for the `hypermapOfFanTl` of a contravening ESTD fan. -/
abbrev kcH (V : Set V3) (hfan : FAN 0 V (ESTD V)) : Hypermap (V3 × V3) :=
  hypermapOfFanTl V (ESTD V) hfan

/-- Every dart of `dartOfFan V (ESTD V)` lies in `(kcH V hfan).darts`. -/
theorem dartOfFan_mem_darts (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V)) : d ∈ (kcH V hfan).darts := by
  have hfs : FullySurrounded V (ESTD V) := (contravening_lp_fan_of_fan V hfan hc).2.1
  have hd1 : d ∈ dart1OfFan V (ESTD V) := (yk_dart1_eq hfan hfs).symm ▸ hd
  exact mem_dartsTl hd1

/-- Node orbit closure inside `H.darts`. -/
theorem node_mem_darts {α : Type*} [DecidableEq α] (H : Hypermap α) {d y : α}
    (hd : d ∈ H.darts) (hy : y ∈ H.node d) : y ∈ H.darts :=
  H.node_subset_darts hd hy

/-- Unconditional `Tame9a (kcH V hfan)` (direct from `PolarPerimeter` + `FullySurroundedSlice`). -/
theorem kcTame9a (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) :
    Tame9a (kcH V hfan) :=
  contravening_tame9a V hfan hc

/-- Direct `LpIneqs` lookup helper. -/
theorem lpIneq_get_sa (hlpineq : LpIneqs) (id : String) (hid : id ∈ idsLpIneqs) :
    lpIneqProp id := hlpineq id hid

/-! ## §1 Azimuth Bounds (Direct from `AzimBridge` + `LpIneqs`, Zero `KcblrqcIneqDef`) -/

theorem kcAzimTriLo (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) {y : V3 × V3} (hy : y ∈ dartOfFan V (ESTD V))
    (h3 : ((kcH V hfan).face y).ncard = 3) :
    (0.852 : ℝ) < azimDart V (ESTD V) y := by
  have h573 : Kepler.Assembly.lpIneqStatement_090 := lpIneq_get_sa hlpineq "5735387903" (by decide)
  exact Kepler.Nli.Kc.kcAzimTriLo_of_lp573 h573 V hfan y hc hy h3

theorem kcAzimTriHi (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {y : V3 × V3} (hy : y ∈ dartOfFan V (ESTD V))
    (h3 : ((kcH V hfan).face y).ncard = 3) :
    azimDart V (ESTD V) y < (1.893 : ℝ) :=
  Kepler.Nli.Kc.kcAzimTriHi V hfan y hc hy h3

theorem kcAzimNontri (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {y : V3 × V3} (hy : y ∈ dartOfFan V (ESTD V))
    (hgt3 : 3 < ((kcH V hfan).face y).ncard) :
    (1.15 : ℝ) < azimDart V (ESTD V) y :=
  Kepler.Nli.Kc.kcAzimNontri V hfan y hc hy hgt3

/-! ## §2 Total Node Tau Upper Bound (`≤ 1.541`) -/

theorem kcTausumHi (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hmain : lp_main_estimate) (d : V3 × V3) :
    setSum (setOfFaceMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) ≤ 1.541 := by
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  have hfinF : (kcH V hfan).faceSet.Finite := (kcH V hfan).faceSet_finite
  have hfinN : (setOfFaceMeetingNode (kcH V hfan) d).Finite :=
    finiteSetOfFaceMeetingNode (kcH V hfan) d
  have hsub : setOfFaceMeetingNode (kcH V hfan) d ⊆ (kcH V hfan).faceSet := by
    rintro f ⟨y, hy, rfl, _⟩
    exact ((kcH V hfan).mem_darts_iff_face_mem y).mp hy
  have hnn : ∀ f ∈ (kcH V hfan).faceSet, 0 ≤ tauVEF_p2 V (ESTD V) f :=
    lp_tau_estd hlpfan hc hmain
  have hle : setSum (setOfFaceMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) ≤
      setSum (kcH V hfan).faceSet (fun f => tauVEF_p2 V (ESTD V) f) := by
    simp only [setSum, hfinN, hfinF, ↓reduceDIte]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => hfinF.mem_toFinset.mpr (hsub (hfinN.mem_toFinset.mp hx)))
      (fun x hx _ => hnn x (hfinF.mem_toFinset.mp hx))
  have hsum := sum_tauVEF_upper_bound V (ESTD V) hlpfan.1 hlpfan.2.1 (le_of_lt hc.2.2.1)
  have htgt := four_pi_sub_20_sol0_lt_tgt
  have htgt_val : tgt = (1.541 : ℝ) := rfl
  linarith

/-! ## §3 Quad Per-Dart Atoms (`Q3` = `ineq120`, `Q4` = `ineq119`) via `hlpineq` -/

private theorem dart4Box252_sa {V : Set V3} (hfan : FAN 0 V (ESTD V))
    {y : V3 × V3} (hyd : y ∈ dart1OfFan V (ESTD V)) :
    y5Fan V (ESTD V) y ≤ 2.52 ∧ y6Fan y ≤ 2.52 ∧
      y8Fan V (ESTD V) y ≤ 2.52 ∧ y9Fan V (ESTD V) y ≤ 2.52 := by
  have hh0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  exact ⟨by linarith [y5_hi_std2 hfan rfl hyd],
    by linarith [y6_hi_std2 rfl hyd],
    by linarith [y8_hi_std hfan rfl hyd],
    by linarith [y9_hi_std hfan rfl hyd]⟩

/-- Per-dart `Q3` (`1.433 ≤ tauVEF + 0.7573 * azimDart`) directly from `ineq120TauVEF`. -/
theorem kcQ3_per_dart (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {y : V3 × V3} (hyd : y ∈ dart1OfFan V (ESTD V))
    (h4 : ((kcH V hfan).face y).ncard = 4) :
    (1.433 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y) +
      0.7573 * azimDart V (ESTD V) y := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  obtain ⟨hb5, hb6, hb8, hb9⟩ := dart4Box252_sa hfan hyd
  have h := ineq120TauVEF (V := V) hlpfan hlpineq hmain
    (v := y.1) (w := y.2) hyd h4 hb5 hb6 hb8 hb9
    (dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hyd h4)
  linarith

/-- Per-dart `Q4` (`-0.777 ≤ tauVEF - 0.453 * azimDart`) directly from `ineq119TauVEF`. -/
theorem kcQ4_per_dart (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {y : V3 × V3} (hyd : y ∈ dart1OfFan V (ESTD V))
    (h4 : ((kcH V hfan).face y).ncard = 4) :
    (-0.777 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y) -
      0.453 * azimDart V (ESTD V) y := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  obtain ⟨hb5, hb6, hb8, hb9⟩ := dart4Box252_sa hfan hyd
  have hfd : fFanPairExt 0 V (ESTD V) y ∈ dart1OfFan V (ESTD V) := yk_fd_in hlpfan.1 hyd
  have hface_eq : (kcH V hfan).face (fFanPairExt 0 V (ESTD V) y) = (kcH V hfan).face y := by
    have hmem1 : fFanPairExt 0 V (ESTD V) y ∈ orbitMap (kcH V hfan).faceMap y := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hyd]
      simp only [fFanPairExt, hyd, ↓reduceIte]
    exact orbitMap_eq_of_mem (kcH V hfan).faceMap_permutes hmem1
  have h4f : ((kcH V hfan).face (fFanPairExt 0 V (ESTD V) y)).ncard = 4 := by
    rw [hface_eq]; exact h4
  have htauq_f := dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hfd h4f
  rw [hface_eq] at htauq_f
  have h := ineq119TauVEF (V := V) hlpfan hlpineq hmain
    (v := y.1) (w := y.2) hyd h4 hb5 hb6 hb8 hb9
    (dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hyd h4)
    htauq_f
    (dart4_azim_cross_split hlpfan.1 hlpfan.2.1 hyd h4)
  linarith

/-! ## §4 The `(5, 0, 0)` Bisection Atom (`0.04 ≤ ∑_{face meeting d} tauVEF`) -/

private theorem ybox6_sa {V : Set V3} (hlpfan : LpFan V (ESTD V)) {y : V3 × V3}
    (hy1 : y ∈ dart1OfFan V (ESTD V)) :
    ((2 : ℝ) ≤ y1Fan y ∧ y1Fan y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y2Fan y ∧ y2Fan y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y3Fan V (ESTD V) y ∧ y3Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y4Fan V (ESTD V) y ∧ y4Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y5Fan V (ESTD V) y ∧ y5Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y6Fan y ∧ y6Fan y ≤ 2.52) := by
  have hfan := hlpfan.1; have hsub := hlpfan.2.2.2.1; have hpack := hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  exact ⟨⟨by linarith [y1_lo hfan hsub hy1], by linarith [y1_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y2_lo hfan hsub hy1], by linarith [y2_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y3_lo hfan hsub hy1], by linarith [y3_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y4_lo hfan hpack hy1], by linarith [y4_hi_std2 hfan rfl hy1, hh0]⟩,
    ⟨by linarith [y5_lo hfan hpack hy1], by linarith [y5_hi_std2 hfan rfl hy1, hh0]⟩,
    ⟨by linarith [y6_lo hfan hpack hy1], by linarith [y6_hi_std2 rfl hy1, hh0]⟩⟩

/-- Direct `(5, 0, 0)` node tau lower bound (`0.04 ≤ setSum (setOfFaceMeetingNode H d) tauVEF`)
via `2.1771` bisection on LP #125 (`4652969746 1`) and LP #124 (`4652969746 2`). -/
theorem kcCase50_sum (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {d : V3 × V3} (hd : d ∈ (kcH V hfan).darts)
    (h5 : ((kcH V hfan).node d).ncard = 5)
    (hall3 : ∀ y ∈ (kcH V hfan).node d, ((kcH V hfan).face y).ncard = 3) :
    (0.04 : ℝ) ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) :=
      by
  set H := kcH V hfan
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1
  have hsimple : H.Simple := JGTDEBU4 V hc hfan
  have hfinN : (H.node d).Finite := orbitMap_finite H.nodeMap_permutes d
  have hfinF : (setOfFaceMeetingNode H d).Finite := finiteSetOfFaceMeetingNode H d
  have hsum_eq : setSum (setOfFaceMeetingNode H d) (fun f => tauVEF_p2 V (ESTD V) f) =
      ∑ y ∈ hfinN.toFinset, tauVEF_p2 V (ESTD V) (H.face y) := by
    simp only [setSum, hfinF, ↓reduceDIte]
    symm
    refine Finset.sum_bij (fun y _ => H.face y) ?_ ?_ ?_ ?_
    · intro y hy
      have hyn := hfinN.mem_toFinset.mp hy
      exact hfinF.mem_toFinset.mpr ⟨y, node_mem_darts H hd hyn, rfl, hyn⟩
    · intro a ha b hb hab
      have han := hfinN.mem_toFinset.mp ha
      have hbn := hfinN.mem_toFinset.mp hb
      exact faceInjOn_of_node hsimple d hd han hbn hab
    · intro f hf
      obtain ⟨y, _, rfl, hyn⟩ := hfinF.mem_toFinset.mp hf
      exact ⟨y, hfinN.mem_toFinset.mpr hyn, rfl⟩
    · intro _ _; rfl
  have htau_eq : ∀ y ∈ H.node d, tauVEF_p2 V (ESTD V) (H.face y) =
      taum (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
        (y5Fan V (ESTD V) y) (y6Fan y) := by
    intro y hyn
    have hyk : y ∈ dartsK 3 H := ⟨node_mem_darts H hd hyn, hall3 y hyn⟩
    have hnn := ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y hyk
    have h1 := dart3_tauFan_eq_taum hfan hfs hsub hyk hnn
    have h2 : tauVEF_p2 V (ESTD V) (H.face y) =
        Kepler.Text.LP.GeoCore.Point.lptauFan V (ESTD V) (H.face y) := by
      unfold Kepler.Text.LP.GeoCore.Point.lptauFan; rw [abs_of_nonneg hnn]
    rw [h2]; exact h1
  have haz_eq : ∀ y ∈ H.node d, azimDart V (ESTD V) y =
      dihY (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
        (y5Fan V (ESTD V) y) (y6Fan y) := by
    intro y hyn
    have hyd1 : y ∈ dart1OfFan V (ESTD V) := dartsTl_mem (node_mem_darts H hd hyn)
    have hyk : y ∈ dartsK 3 H := ⟨node_mem_darts H hd hyn, hall3 y hyn⟩
    rw [azimDart_eq_dihY_clean hfan hfs hyd1, y4p_eq_y4 hfan hyk]
  rw [hsum_eq]
  by_cases hex : ∃ y ∈ H.node d, (2.1771 : ℝ) < y4Fan V (ESTD V) y
  · obtain ⟨y0, hy0n, hy0gt⟩ := hex
    have hy0d1 : y0 ∈ dart1OfFan V (ESTD V) := dartsTl_mem (node_mem_darts H hd hy0n)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6_sa hlpfan hy0d1
    have h125 : Kepler.Assembly.lpIneqStatement_125 := lpIneq_get_sa hlpineq "4652969746 1" (by
      decide)
    have hlp := h125 _ _ _ _ _ _ b1 b2 b3 ⟨le_of_lt hy0gt, b4.2⟩ b5 b6
    rw [← htau_eq y0 hy0n] at hlp
    have hnn : ∀ y ∈ hfinN.toFinset, 0 ≤ tauVEF_p2 V (ESTD V) (H.face y) := fun y hy => by
      have hyn := hfinN.mem_toFinset.mp hy
      exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y ⟨node_mem_darts H hd hyn, hall3 y hyn⟩
    have hge : tauVEF_p2 V (ESTD V) (H.face y0) ≤
        ∑ y ∈ hfinN.toFinset, tauVEF_p2 V (ESTD V) (H.face y) :=
      Finset.single_le_sum hnn (hfinN.mem_toFinset.mpr hy0n)
    linarith
  · push Not at hex
    have h124 : Kepler.Assembly.lpIneqStatement_124 := lpIneq_get_sa hlpineq "4652969746 2" (by
      decide)
    have hpt : ∀ y ∈ hfinN.toFinset,
        (0.04 : ℝ) / 5 + 0.312 * (azimDart V (ESTD V) y - 2 * Real.pi / 5) ≤
          tauVEF_p2 V (ESTD V) (H.face y) := by
      intro y hy
      have hyn := hfinN.mem_toFinset.mp hy
      have hyd1 : y ∈ dart1OfFan V (ESTD V) := dartsTl_mem (node_mem_darts H hd hyn)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6_sa hlpfan hyd1
      have hlp := h124 _ _ _ _ _ _ b1 b2 b3 ⟨b4.1, hex y hyn⟩ b5 b6
      rw [htau_eq y hyn, haz_eq y hyn]; linarith
    have hsum_le := Finset.sum_le_sum hpt
    have hsum_az : ∑ y ∈ hfinN.toFinset, azimDart V (ESTD V) y = 2 * Real.pi := by
      classical
      have h1 := SUM_AZIM_DART_NODE_TL hfan (dartsTl_mem hd) (fun y hy _ => hfs y hy)
      rw [setSum] at h1
      change (if h : (H.node d).Finite then ∑ w ∈ h.toFinset, azimDart V (ESTD V) w else 0) = 2 *
        Real.pi at h1
      simp only [hfinN, ↓reduceDIte] at h1
      exact h1
    have hcard : hfinN.toFinset.card = 5 := by
      rw [← Set.ncard_eq_toFinset_card _ hfinN]; exact h5
    have hlhs : ∑ y ∈ hfinN.toFinset,
        ((0.04 : ℝ) / 5 + 0.312 * (azimDart V (ESTD V) y - 2 * Real.pi / 5)) = 0.04 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hsum_az, Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast; ring
    linarith

end

end Kepler.Text.Tame.Tight
end
