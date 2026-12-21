/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpGeoSplitFanTau, LpGeoSplitFanAddDiag
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoSplitFanAzim

/-! ### Section: `LpGeoSplitFanTau` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Set-sum decomposition -/

private theorem setSum_pair_insert {α : Type*} {s : Set α} {a b : α} (hab : a ≠ b)
    (ha : a ∉ s) (hb : b ∉ s) (hs : s.Finite) (f : α → ℝ) :
    setSum (insert a (insert b s)) f = f a + f b + setSum s f := by
  rw [setSum_insert (by simp [hab, ha]) (hs.insert b), setSum_insert hb hs]
  ring

private theorem insert_pair_sdiff_of_mem {α : Type*} {s : Set α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    insert a (insert b (s \ {a, b})) = s := by
  ext x
  constructor
  · rintro (rfl | rfl | ⟨hx, -⟩)
    · exact ha
    · exact hb
    · exact hx
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    · exact Or.inr (Or.inr ⟨hx, by simp [hxa, hxb]⟩)

private theorem setSum_pair_sdiff {α : Type*} {s : Set α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hs : s.Finite) (f : α → ℝ) :
    setSum s f = f a + f b + setSum (s \ {a, b}) f := by
  conv_lhs => rw [← insert_pair_sdiff_of_mem ha hb hab]
  rw [setSum_pair_insert hab (by simp) (by simp)
    (hs.subset Set.sdiff_subset) f]

private theorem setSum_sdiff_singleton_of_mem {α : Type*} {s : Set α} {a : α}
    (ha : a ∈ s) (hs : s.Finite) (f : α → ℝ) :
    setSum s f = f a + setSum (s \ {a}) f := by
  conv_lhs => rw [← insert_sdiff_singleton_of_mem ha]
  rw [setSum_insert (by simp) (hs.subset Set.sdiff_subset) f]

/-! ## §1 `tau_split_fan_face_eq` (HOL add_triangle:1250 / vhl:1270) -/

/-- HOL `tau_split_fan_face_eq`: `tauVEF` is unchanged on every old face other
than the split face. -/
theorem tau_split_fan_face_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {f : Set (V3 × V3)} (hfmem : f ∈ (hypermapOfFanTl V E hfan).faceSet)
    (hfne : f ≠ (hypermapOfFanTl V E hfan).face (v, w)) :
    tauVEF_p2 V (splitFanEdge V E v w) f = tauVEF_p2 V E f := by
  obtain ⟨y, hy, hfy⟩ := hfmem
  rw [← hfy]
  have hy' : y ∈ (hypermapOfFanTl V E hfan).darts := by simpa using hy
  have hF_subset : (hypermapOfFanTl V E hfan).face y ⊆ dart1OfFan V E := by
    have h := Kepler.Text.Hypermap.face_subset_darts (hypermapOfFanTl V E hfan) hy'
    rwa [dartsTl_coe] at h
  have hF_ne : (hypermapOfFanTl V E hfan).face y
      ≠ (hypermapOfFanTl V E hfan).face (v, w) := by
    intro h
    exact hfne (by rw [← hfy]; exact h)
  let wgt : V3 × V3 → ℝ := fun x => 1 + (sol0 / Real.pi) * (1 - lmfun (hDart_p2 x))
  have htau : ∀ (E' : Set (Set V3)) (g : Set (V3 × V3)),
      tauVEF_p2 V E' g =
        setSum g (fun x => azimDart V E' x * wgt x)
          + (Real.pi + sol0) * (2 - (g.ncard : ℝ)) := by
    intro E' g
    rfl
  have hcongr : setSum (orbitMap (hypermapOfFanTl V E hfan).faceMap y)
      (fun x => azimDart V (splitFanEdge V E v w) x * wgt x) =
      setSum (orbitMap (hypermapOfFanTl V E hfan).faceMap y)
        (fun x => azimDart V E x * wgt x) := by
    apply setSum_congr
    intro x hx
    have hx_dart : x ∈ dartOfFan V E := Or.inr (hF_subset hx)
    have hx_notface : x ∉ (hypermapOfFanTl V E hfan).face (v, w) := by
      intro hx'
      apply hF_ne
      calc (hypermapOfFanTl V E hfan).face y
          = (hypermapOfFanTl V E hfan).face x :=
            Kepler.Text.Hypermap.face_eq_of_mem _ hx
        _ = (hypermapOfFanTl V E hfan).face (v, w) :=
            (Kepler.Text.Hypermap.face_eq_of_mem _ hx').symm
    rw [azim_split_fan_face_not_in_face hfan hfs hd hx_dart hx_notface]
  rw [htau (splitFanEdge V E v w) (orbitMap (hypermapOfFanTl V E hfan).faceMap y),
    htau E (orbitMap (hypermapOfFanTl V E hfan).faceMap y), hcongr]


/-! ## §2 `tau_split_fan_face_add` (HOL add_triangle:1290 / compiled :1404) -/

/-- HOL `tau_split_fan_face_add`: the old face `tauVEF` splits into the two new
faces' `tauVEF`s. -/
theorem tau_split_fan_face_add {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (hfan2 : FAN 0 V (splitFanEdge V E v w))
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face (v, w)) =
      tauVEF_p2 V (splitFanEdge V E v w)
          ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w)) +
        tauVEF_p2 V (splitFanEdge V E v w)
          ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w)) := by
  intro w1
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hsplit := fan_split_fan_face hfan hfs hd0
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hw1_ne : w1 ≠ w := by
    have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
      p22a_fs_ncard_gt1 hfan hfs
    have hne : setOfEdge v V E ≠ {w} := by
      intro he
      have h1 := hcard1 v (FAN_in_setOfEdge 0 V E v w hfan hd1).1
      rw [he, Set.ncard_singleton] at h1
      omega
    exact (SIGMA_FAN hne hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)).2.1
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
  have hv_ne_w1 : v ≠ w1 := by
    intro h
    have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
    have hθ : 0 < azim 0 v w w1 := (h80 v w hd1).1
    rw [← h] at hθ
    have hz : azim 0 v w v = 0 := by
      unfold azim
      rw [ite_eq_left]
      right
      exact collinear3_pair_right (v0 := (0 : V3)) (v1 := v) (x := v) rfl
    rw [hz] at hθ
    linarith
  have hface := face_split_fan_face_explicit hfan hfs hd0 hfan2 h3
  have haz := azim_split_fan_face_add hfan hfs hd0 h3
  dsimp only at hface haz
  -- abbreviations
  set H := hypermapOfFanTl V E hfan with hH
  set H2 := hypermapOfFanTl V (splitFanEdge V E v w) hfan2 with hH2
  set F : Set (V3 × V3) := H.face (v, w) with hF
  set F2a : Set (V3 × V3) := H2.face (v, w) with hF2a
  set F2b : Set (V3 × V3) := H2.face (w1, w) with hF2b
  obtain ⟨hF2a_eq, hF2b_eq, hcard_a, hcard_b, hd0_in, hlast_in, hw1w_notF,
    hw1_ne', hvw_ne', hv_ne_w1'⟩ := hface
  obtain ⟨haz1, haz2⟩ := haz
  let wgt : V3 × V3 → ℝ := fun x => 1 + (sol0 / Real.pi) * (1 - lmfun (hDart_p2 x))
  have htau : ∀ (E' : Set (Set V3)) (g : Set (V3 × V3)),
      tauVEF_p2 V E' g =
        setSum g (fun x => azimDart V E' x * wgt x)
          + (Real.pi + sol0) * (2 - (g.ncard : ℝ)) := by
    intro E' g
    rfl
  rw [htau E F, htau (splitFanEdge V E v w) F2a, htau (splitFanEdge V E v w) F2b]
  set W : V3 × V3 → ℝ := fun x => azimDart V E x * wgt x with hW
  set W2 : V3 × V3 → ℝ := fun x => azimDart V (splitFanEdge V E v w) x * wgt x with hW2
  -- membership/inequality facts for the decomposition
  have hfinF : F.Finite := by
    rw [hF]
    exact Kepler.Text.Hypermap.face_finite H (v, w)
  have hF_subset : F ⊆ dart1OfFan V E := by
    intro x hx
    have h := Kepler.Text.Hypermap.face_subset_darts H (mem_dartsTl hd1) hx
    rwa [dartsTl_coe] at h
  have hd0_ne_last : (v, w) ≠ (w1, v) := by
    intro h
    exact hv_ne_w1 (congrArg Prod.fst h)
  have hd2_inF : fFanPair 0 V E (v, w) ∈ F := by
    have hmem := apply_mem_orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)
    rw [faceMapTl_apply hd1] at hmem
    exact hmem
  have hd2_ne_d0 : fFanPair 0 V E (v, w) ≠ (v, w) := by
    intro h
    exact hvw_ne (congrArg Prod.fst h).symm
  have hd2_ne_last : fFanPair 0 V E (v, w) ≠ (w1, v) := by
    intro h
    exact hw1_ne (congrArg Prod.fst h).symm
  have hF0fin : (F \ ({(v, w), (w1, v)} : Set (V3 × V3))).Finite :=
    hfinF.subset (fun x hx => hx.1)
  have hd2_inF0 : fFanPair 0 V E (v, w)
      ∈ F \ ({(v, w), (w1, v)} : Set (V3 × V3)) := by
    refine ⟨hd2_inF, ?_⟩
    intro h
    rcases Set.mem_insert_iff.mp h with h | h
    · exact hd2_ne_d0 h
    · rw [Set.mem_singleton_iff] at h
      exact hd2_ne_last h
  have hw1w_notF0 : (w1, w) ∉ F \ ({(v, w), (w1, v)} : Set (V3 × V3)) := by
    intro h
    exact hw1w_notF h.1
  -- left decomposition
  have hL1 : setSum F W = W (v, w) + W (w1, v)
      + setSum (F \ ({(v, w), (w1, v)} : Set (V3 × V3))) W :=
    setSum_pair_sdiff hd0_in hlast_in hd0_ne_last hfinF W
  have hL2 : setSum (F \ ({(v, w), (w1, v)} : Set (V3 × V3))) W =
      W (fFanPair 0 V E (v, w))
        + setSum ((F \ ({(v, w), (w1, v)} : Set (V3 × V3))) \
            ({fFanPair 0 V E (v, w)} : Set (V3 × V3))) W :=
    setSum_sdiff_singleton_of_mem hd2_inF0 hF0fin W
  -- right decompositions
  have hRa : setSum F2a W2 = W2 (v, w) + W2 (w, w1) + W2 (w1, v) := by
    rw [hF2a_eq]
    have h := setSum_pair_insert (s := ({(w1, v)} : Set (V3 × V3))) (a := (v, w))
      (b := (w, w1)) (by intro h; exact hvw_ne (congrArg Prod.fst h))
      (by intro h
          rw [Set.mem_singleton_iff] at h
          exact hv_ne_w1 (congrArg Prod.fst h))
      (by intro h
          rw [Set.mem_singleton_iff] at h
          exact hw1_ne (congrArg Prod.fst h).symm)
      (Set.finite_singleton (w1, v)) W2
    rw [setSum_singleton] at h
    simpa using h
  have hRb : setSum F2b W2 = W2 (w1, w)
      + setSum (F \ ({(v, w), (w1, v)} : Set (V3 × V3))) W2 := by
    rw [hF2b_eq]
    exact setSum_insert hw1w_notF0 hF0fin W2
  have hRb2 : setSum (F \ ({(v, w), (w1, v)} : Set (V3 × V3))) W2 =
      W2 (fFanPair 0 V E (v, w))
        + setSum ((F \ ({(v, w), (w1, v)} : Set (V3 × V3))) \
            ({fFanPair 0 V E (v, w)} : Set (V3 × V3))) W2 :=
    setSum_sdiff_singleton_of_mem hd2_inF0 hF0fin W2
  -- weights and middle agreement
  have hW0 : W (v, w) = W2 (v, w) := by
    change azimDart V E (v, w) * wgt (v, w)
      = azimDart V (splitFanEdge V E v w) (v, w) * wgt (v, w)
    rw [azim_split_fan_face_eq hfan hfs hd0 (Or.inr hd1)
      (by intro h; exact hv_ne_w1 (congrArg Prod.fst h))
      (by intro h; exact hvw_ne (congrArg Prod.fst h))]
  have hWlast : W (w1, v) = W2 (w1, w) + W2 (w1, v) := by
    change azimDart V E (w1, v) * wgt (w1, v)
      = azimDart V (splitFanEdge V E v w) (w1, w) * wgt (w1, w)
        + azimDart V (splitFanEdge V E v w) (w1, v) * wgt (w1, v)
    calc azimDart V E (w1, v) * wgt (w1, v)
        = (azimDart V (splitFanEdge V E v w) (w1, w)
            + azimDart V (splitFanEdge V E v w) (w1, v)) * wgt (w1, v) := by
          rw [haz2]
      _ = azimDart V (splitFanEdge V E v w) (w1, w) * wgt (w1, v)
            + azimDart V (splitFanEdge V E v w) (w1, v) * wgt (w1, v) := by ring
      _ = azimDart V (splitFanEdge V E v w) (w1, w) * wgt (w1, w)
            + azimDart V (splitFanEdge V E v w) (w1, v) * wgt (w1, v) := by
          rw [show wgt (w1, v) = wgt (w1, w) from rfl]
  have hWd2 : W (fFanPair 0 V E (v, w)) = W2 (w, w1) + W2 (fFanPair 0 V E (v, w)) := by
    change azimDart V E (fFanPair 0 V E (v, w)) * wgt (fFanPair 0 V E (v, w))
      = azimDart V (splitFanEdge V E v w) (w, w1) * wgt (w, w1)
        + azimDart V (splitFanEdge V E v w) (fFanPair 0 V E (v, w))
          * wgt (fFanPair 0 V E (v, w))
    calc azimDart V E (fFanPair 0 V E (v, w)) * wgt (fFanPair 0 V E (v, w))
        = (azimDart V (splitFanEdge V E v w) (w, w1)
            + azimDart V (splitFanEdge V E v w) (fFanPair 0 V E (v, w)))
            * wgt (fFanPair 0 V E (v, w)) := by
          rw [haz1]
      _ = azimDart V (splitFanEdge V E v w) (w, w1) * wgt (fFanPair 0 V E (v, w))
            + azimDart V (splitFanEdge V E v w) (fFanPair 0 V E (v, w))
              * wgt (fFanPair 0 V E (v, w)) := by ring
      _ = azimDart V (splitFanEdge V E v w) (w, w1) * wgt (w, w1)
            + azimDart V (splitFanEdge V E v w) (fFanPair 0 V E (v, w))
              * wgt (fFanPair 0 V E (v, w)) := by
          rw [show wgt (fFanPair 0 V E (v, w)) = wgt (w, w1) from rfl]
  have hM : setSum ((F \ ({(v, w), (w1, v)} : Set (V3 × V3))) \
        ({fFanPair 0 V E (v, w)} : Set (V3 × V3))) W2 =
      setSum ((F \ ({(v, w), (w1, v)} : Set (V3 × V3))) \
        ({fFanPair 0 V E (v, w)} : Set (V3 × V3))) W := by
    apply setSum_congr
    intro x hx
    have hx' : x ∈ F \ ({(v, w), (w1, v)} : Set (V3 × V3)) := hx.1
    have hxd2 : x ≠ fFanPair 0 V E (v, w) := by
      intro h
      exact hx.2 (Set.mem_singleton_iff.mpr h)
    have hx_dart : x ∈ dartOfFan V E := Or.inr (hF_subset hx'.1)
    have hx_ne_last : x ≠ (w1, v) := by
      have hnot : x ∉ ({(v, w), (w1, v)} : Set (V3 × V3)) := hx'.2
      intro h
      exact hnot (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h)))
    change azimDart V (splitFanEdge V E v w) x * wgt x = azimDart V E x * wgt x
    rw [azim_split_fan_face_eq hfan hfs hd0 hx_dart hx_ne_last hxd2]
  -- the set-sum identity
  have hS : setSum F W = setSum F2a W2 + setSum F2b W2 := by
    rw [hL1, hL2, hRa, hRb, hRb2, hW0, hWlast, hWd2, hM]
    ring
  -- card arithmetic
  have hK1 : 1 ≤ F.ncard := by omega
  have hcast : (((F.ncard - 1 : ℕ)) : ℝ) = (F.ncard : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hK1
  rw [hS, hcard_a, hcard_b, hcast]
  ring


end Kepler.Text.LP.GeoCore.SplitFan
end

/-! ### Section: `LpGeoSplitFanAddDiag` -/
section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 `fFanPairExt` plumbing -/

private theorem fFanPairExt_apply_of_mem {x : V3} {V : Set V3} {E : Set (Set V3)}
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    fFanPairExt x V E d = fFanPair x V E d := by
  unfold fFanPairExt
  rw [ite_eq_left hd]

private theorem fFanPairExt_apply_of_not_mem {x : V3} {V : Set V3} {E : Set (Set V3)}
    {d : V3 × V3} (hd : d ∉ dart1OfFan V E) :
    fFanPairExt x V E d = d := by
  unfold fFanPairExt
  rw [ite_eq_right hd]

private theorem fFanPairExt_injective {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : Function.Injective (fFanPairExt x V E) := by
  intro a b hab
  by_cases ha : a ∈ dart1OfFan V E
  · by_cases hb : b ∈ dart1OfFan V E
    · rw [fFanPairExt_apply_of_mem ha, fFanPairExt_apply_of_mem hb] at hab
      exact mono_fFanPair hfan ha hb hab
    · rw [fFanPairExt_apply_of_mem ha, fFanPairExt_apply_of_not_mem hb] at hab
      exact absurd (hab ▸ fFanPair_mem_dart1 hfan ha) hb
  · by_cases hb : b ∈ dart1OfFan V E
    · rw [fFanPairExt_apply_of_not_mem ha, fFanPairExt_apply_of_mem hb] at hab
      exact absurd (hab.symm ▸ fFanPair_mem_dart1 hfan hb) ha
    · rwa [fFanPairExt_apply_of_not_mem ha, fFanPairExt_apply_of_not_mem hb] at hab

/-- `f_fan_pair_ext` iterates agree with the hypermap `faceMap` iterates on
`dart1OfFan`. -/
private theorem fFanPairExt_iterate_eq_faceMap {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (n : ℕ) :
    (fFanPairExt 0 V E)^[n] d = ((hypermapOfFanTl V E hfan).faceMap)^[n] d := by
  have hstep : ∀ x ∈ dart1OfFan V E,
      fFanPairExt 0 V E x = (hypermapOfFanTl V E hfan).faceMap x := by
    intro x hx
    rw [fFanPairExt_apply_of_mem hx, ← faceMapTl_apply hx]
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep d hd]
    apply ih
    have h := Kepler.Text.Hypermap.dart_invariant_power_face (hypermapOfFanTl V E hfan)
      (mem_dartsTl hd) 1
    have h' : ((hypermapOfFanTl V E hfan).faceMap) d ∈
        (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) := by
      simpa using h
    rwa [dartsTl_coe] at h'

/-! ## §1 `split_fan_face_eq_add_diag` (HOL lp_ineqs_proofs:821) -/

/-- HOL `split_fan_face_eq_add_diag` (`lp_ineqs_proofs-compiled.hl:821`). -/
theorem splitFanFace_eq_addDiag {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) :
    splitFanFace V E d.1 d.2 = (V, addDiag V E d) := by
  change (V, splitFanEdge V E d.1 d.2) = (V, addDiag V E d)
  rw [addDiag_of_mem hd]
  rfl


/-! ## §2 Orbit facts for the power/inverse lemmas -/

section OrbitFacts

variable {V : Set V3} {E : Set (Set V3)} {v w : V3}

/-- The second-to-last dart of the old orbit: `f^(K-2) (v,w) = (σ_{w1} v, w1)`. -/
private theorem faceMap_pow_prev (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let K := ((hypermapOfFanTl V E hfan).face (v, w)).ncard
    ((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w) =
      (sigmaFan 0 V E w1 v, w1) := by
  intro w1 K
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hw2_dartE : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V E := by
    change ({sigmaFan 0 V E w1 v, w1} : Set V3) ∈ E
    rw [Set.pair_comm (sigmaFan 0 V E w1 v) w1]
    exact (properties_of_setOfEdge_fan 0 V E w1 (sigmaFan 0 V E w1 v) hfan).mpr
      (sigma_fan_in_setOfEdge hfan
        ((properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hvuE))
  have hfw2 : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E w1 v, w1) = (w1, v) := by
    have hinv_w1w2 : inverseSigmaFan 0 V E w1 (sigmaFan 0 V E w1 v) = v := by
      have hw1w2E : ({w1, sigmaFan 0 V E w1 v} : Set V3) ∈ E :=
        (properties_of_setOfEdge_fan 0 V E w1 (sigmaFan 0 V E w1 v) hfan).mpr
          (sigma_fan_in_setOfEdge hfan
            ((properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hvuE))
      rw [← inverse_sigma_fan_eq_inverse1 (v := w1) (w := sigmaFan 0 V E w1 v) hfan hw1w2E]
      exact (INVERSE1_SIGMA_FAN (v := w1) hfan).2.2 v hvuE
    rw [faceMapTl_apply hw2_dartE]
    unfold fFanPair
    rw [hinv_w1w2]
  have hfw1v : (hypermapOfFanTl V E hfan).faceMap (w1, v) = (v, w) := by
    have hinv_vw1 : inverseSigmaFan 0 V E v w1 = w := by
      rw [← inverse_sigma_fan_eq_inverse1 (v := v) (w := w1) hfan
        (by rw [Set.pair_comm v w1]; exact hvuE)]
      exact (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd1
    rw [faceMapTl_apply hvuE]
    unfold fFanPair
    rw [hinv_vw1]
  have hlast : ((hypermapOfFanTl V E hfan).faceMap ^ (K - 1)) (v, w) = (w1, v) := by
    have hfk : ((hypermapOfFanTl V E hfan).faceMap ^ K) (v, w) = (v, w) :=
      (hypermapOfFanTl V E hfan).faceMap_permutes.pow_ncard_orbitMap_apply_self (v, w)
    have hfk' : (hypermapOfFanTl V E hfan).faceMap
        (((hypermapOfFanTl V E hfan).faceMap ^ (K - 1)) (v, w)) = (v, w) := by
      have h := hfk
      rw [show K = (K - 1) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply] at h
      exact h
    have hsym : (hypermapOfFanTl V E hfan).faceMap.symm (v, w) = (w1, v) :=
      (Equiv.symm_apply_eq _).mpr hfw1v.symm
    rw [← hsym]
    exact (hypermapOfFanTl V E hfan).faceMap.injective
      (by rw [hfk', Equiv.apply_symm_apply])
  have hfk2 : (hypermapOfFanTl V E hfan).faceMap
      (((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w)) = (w1, v) := by
    have h := hlast
    rw [show K - 1 = (K - 2) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply] at h
    exact h
  exact (hypermapOfFanTl V E hfan).faceMap.injective
    (by rw [hfk2, hfw2])

/-- The split-fan face map on `(w1,w)` stays on the old orbit, in step:
`f2^i` at `(w1,w)` equals `f^i` at `(v,w)` for `1 ≤ i ≤ K-2`. -/
private theorem faceMap_pow_w1w (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let K := ((hypermapOfFanTl V E hfan).face (v, w)).ncard
    ∀ i : ℕ, 1 ≤ i → i ≤ K - 2 →
      ((hypermapOfFanTl V (splitFanEdge V E v w)
          (fan_split_fan_face hfan hfs hd).1).faceMap ^ i) (w1, w) =
        ((hypermapOfFanTl V E hfan).faceMap ^ i) (v, w) := by
  intro w1 K
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hwv_notin : ({w, w1} : Set V3) ∉ E := by
    intro hmem
    exact fs_diag_not_in_dart hfan hfs hd0 h3 (by
      rw [p22b_fs_dartOfFan_eq hfan hfs]; exact hmem)
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := (fan_split_fan_face hfan hfs hd0).1
  have hw1w_dartE1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    change ({w1, w} : Set V3) ∈ splitFanEdge V E v w
    rw [Set.pair_comm w1 w]
    unfold splitFanEdge
    exact Set.mem_insert _ _
  have hf := f_split_fan_face hfan hfs hd0 h3
  dsimp only at hf
  have hprev : ((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w) =
      (sigmaFan 0 V E w1 v, w1) := faceMap_pow_prev hfan hfs hd0 h3
  have hinj_idx : ∀ i j : ℕ, i < K → j < K →
      ((hypermapOfFanTl V E hfan).faceMap ^ i) (v, w) =
        ((hypermapOfFanTl V E hfan).faceMap ^ j) (v, w) → i = j := by
    intro i j hi hj heq
    have hK_eq : (orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)).ncard = K := rfl
    have hpair := (injOrbit_iff_pairwise (hypermapOfFanTl V E hfan).faceMap (v, w)
      (K - 1)).mp ((hypermapOfFanTl V E hfan).faceMap_permutes.injOrbit_of_lt_ncard
        (m := K - 1) (by rw [hK_eq]; omega))
    exact hpair i j (by omega) (by omega) heq
  have hfp : ∀ (n : ℕ) (d0 : V3 × V3), d0 ∈ dart1OfFan V E →
      (hypermapOfFanTl V E hfan).faceMap^[n] d0 ∈ dart1OfFan V E := by
    intro n d0 hd0'
    have h := Kepler.Text.Hypermap.dart_invariant_power_face (hypermapOfFanTl V E hfan)
      (mem_dartsTl hd0') n
    have h' : ((hypermapOfFanTl V E hfan).faceMap ^ n) d0 ∈
        (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) := h
    rwa [dartsTl_coe] at h'
  have hg : ∀ n : ℕ, n < K - 1 →
      (n = 0 ∧ ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).faceMap ^ n) (w1, w)
          = (w1, w)) ∨
      (1 ≤ n ∧ ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).faceMap ^ n) (w1, w)
          = ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w)) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact Or.inl ⟨rfl, by simp only [pow_zero, Equiv.Perm.one_apply]⟩
    | succ n ih =>
      intro hn
      have hnlt : n < K - 1 := by omega
      rcases ih hnlt with ⟨hn0, -⟩ | ⟨hn1, hgn⟩
      · subst hn0
        refine Or.inr ⟨by norm_num, ?_⟩
        rw [pow_one, pow_one, faceMapTl_apply (hfan := hFAN2) hw1w_dartE1, hf.2.2.1,
          faceMapTl_apply hd1]
      · refine Or.inr ⟨by omega, ?_⟩
        have hmemE : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ∈ dart1OfFan V E :=
          hfp n (v, w) hd1
        have hmemE1 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ∈
            dartOfFan V (splitFanEdge V E v w) :=
          Or.inr (dart1_subset_splitFanEdge v w hmemE)
        have hne0 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠ (v, w) := by
          intro h
          have := hinj_idx n 0 (by omega) (by omega) h
          omega
        have hne_ww1 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠ (w, w1) := by
          intro h
          have hd : ({w, w1} : Set V3) ∈ E := by
            have hh := hmemE
            rw [h] at hh
            simpa only [dart1OfFan, Set.mem_ofPred_eq] using hh
          exact hwv_notin hd
        have hne_w1w : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠ (w1, w) := by
          intro h
          have hd : ({w1, w} : Set V3) ∈ E := by
            have hh := hmemE
            rw [h] at hh
            simpa only [dart1OfFan, Set.mem_ofPred_eq] using hh
          exact hwv_notin (by rwa [← Set.pair_comm w w1] at hd)
        have hne_w2 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠
            (sigmaFan 0 V E w1 v, w1) := by
          intro h
          have := hinj_idx n (K - 2) (by omega) (by omega) (h.trans hprev.symm)
          omega
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgn,
          faceMapTl_apply (hfan := hFAN2) (dart1_subset_splitFanEdge v w hmemE),
          hf.2.2.2.2 _ hmemE1 hne0 hne_ww1 hne_w1w hne_w2, faceMapTl_apply hmemE]
  intro i hi1 hi2
  rcases hg i (by omega) with ⟨h0, -⟩ | ⟨-, hgi⟩
  · omega
  · exact hgi

/-- The split-fan face map on `(w1,w)` closes its cycle after `K-1` steps. -/
private theorem faceMap_pow_w1w_close (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let K := ((hypermapOfFanTl V E hfan).face (v, w)).ncard
    ((hypermapOfFanTl V (splitFanEdge V E v w)
        (fan_split_fan_face hfan hfs hd).1).faceMap ^ (K - 1)) (w1, w) = (w1, w) := by
  intro w1 K
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := (fan_split_fan_face hfan hfs hd0).1
  have hw2_dartE : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V E := by
    change ({sigmaFan 0 V E w1 v, w1} : Set V3) ∈ E
    rw [Set.pair_comm (sigmaFan 0 V E w1 v) w1]
    exact (properties_of_setOfEdge_fan 0 V E w1 (sigmaFan 0 V E w1 v) hfan).mpr
      (sigma_fan_in_setOfEdge hfan
        ((properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hvuE))
  have hw2_dartE1 : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hw2_dartE
  have hf := f_split_fan_face hfan hfs hd0 h3
  dsimp only at hf
  have hprev : ((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w) =
      (sigmaFan 0 V E w1 v, w1) := faceMap_pow_prev hfan hfs hd0 h3
  calc ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).faceMap ^ (K - 1)) (w1, w)
      = (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).faceMap
          (((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).faceMap ^ (K - 2))
            (w1, w)) := by
        rw [show K - 1 = (K - 2) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply]
    _ = (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).faceMap
          (((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w)) := by
        rw [faceMap_pow_w1w hfan hfs hd h3 (K - 2) (by omega) (by omega)]
    _ = (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).faceMap
          (sigmaFan 0 V E w1 v, w1) := by rw [hprev]
    _ = (w1, w) := by
        rw [faceMapTl_apply (hfan := hFAN2) hw2_dartE1]
        exact hf.2.2.2.1

end OrbitFacts

/-- HOL `f_fan_pair_ext_power_add_diag` (`lp_ineqs_proofs-compiled.hl:868`). -/
theorem fFanPairExt_power_addDiag {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ ((hypermapOfFanTl V E hfan).face (v, w)).ncard - 2) :
    (fFanPairExt 0 V (addDiag V E (v, w)))^[k] (sigmaFan 0 V E v w, w)
      = (fFanPairExt 0 V E)^[k] (v, w) := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hadd : addDiag V E (v, w) = splitFanEdge V E v w := by
    rw [addDiag_of_mem hd1]
    rfl
  rw [hadd]
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := (fan_split_fan_face hfan hfs hd).1
  have hw1w_dartE1 : (sigmaFan 0 V E v w, w) ∈
      dart1OfFan V (splitFanEdge V E v w) := by
    change ({sigmaFan 0 V E v w, w} : Set V3) ∈ splitFanEdge V E v w
    rw [Set.pair_comm (sigmaFan 0 V E v w) w]
    unfold splitFanEdge
    exact Set.mem_insert _ _
  rw [fFanPairExt_iterate_eq_faceMap (hfan := hFAN2) hw1w_dartE1 k,
    fFanPairExt_iterate_eq_faceMap (hfan := hfan) hd1 k]
  exact faceMap_pow_w1w hfan hfs hd h3 k hk1 hk2


/-- HOL `inverse_f_fan_pair_ext_add_diag` (`lp_ineqs_proofs-compiled.hl:911`). -/
theorem inverse_fFanPairExt_addDiag {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    Function.invFun (fFanPairExt 0 V (addDiag V E (v, w)))
        (sigmaFan 0 V E v w, w)
      = Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w)) := by
  set w1 := sigmaFan 0 V E v w with hw1
  set K := ((hypermapOfFanTl V E hfan).face (v, w)).ncard with hK
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hadd : addDiag V E (v, w) = splitFanEdge V E v w := by
    rw [addDiag_of_mem hd1]
    rfl
  rw [hadd]
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := (fan_split_fan_face hfan hfs hd).1
  have hfw1v : fFanPair 0 V E (w1, v) = (v, w) := by
    have hinv_vw1 : inverseSigmaFan 0 V E v w1 = w := by
      rw [← inverse_sigma_fan_eq_inverse1 (v := v) (w := w1) hfan
        (by rw [Set.pair_comm v w1]; exact hvuE)]
      exact (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd1
    unfold fFanPair
    rw [hinv_vw1]
  have hτ0_w1v : fFanPairExt 0 V E (w1, v) = (v, w) := by
    rw [fFanPairExt_apply_of_mem hvuE]
    exact hfw1v
  have hinv0_vw : Function.invFun (fFanPairExt 0 V E) (v, w) = (w1, v) := by
    rw [← hτ0_w1v]
    exact Function.leftInverse_invFun (fFanPairExt_injective hfan) (w1, v)
  -- `inverse f (w1,v) = f^(K-2) (v,w)`
  have hmem_prev : ((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w) ∈ dart1OfFan V E := by
    have h := Kepler.Text.Hypermap.dart_invariant_power_face (hypermapOfFanTl V E hfan)
      (mem_dartsTl hd1) (K - 2)
    have h' : ((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w) ∈
        (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) := h
    rwa [dartsTl_coe] at h'
  have hprev : ((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w) =
      (sigmaFan 0 V E w1 v, w1) :=
    faceMap_pow_prev hfan hfs hd h3
  have hfw2 : fFanPair 0 V E (sigmaFan 0 V E w1 v, w1) = (w1, v) := by
    have hinv_w1w2 : inverseSigmaFan 0 V E w1 (sigmaFan 0 V E w1 v) = v := by
      have hw1w2E : ({w1, sigmaFan 0 V E w1 v} : Set V3) ∈ E :=
        (properties_of_setOfEdge_fan 0 V E w1 (sigmaFan 0 V E w1 v) hfan).mpr
          (sigma_fan_in_setOfEdge hfan
            ((properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hvuE))
      rw [← inverse_sigma_fan_eq_inverse1 (v := w1) (w := sigmaFan 0 V E w1 v) hfan hw1w2E]
      exact (INVERSE1_SIGMA_FAN (v := w1) hfan).2.2 v hvuE
    unfold fFanPair
    rw [hinv_w1w2]
  have hτ0_prev : fFanPairExt 0 V E
      (((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w)) = (w1, v) := by
    rw [fFanPairExt_apply_of_mem hmem_prev, hprev]
    exact hfw2
  have hinv0_w1v : Function.invFun (fFanPairExt 0 V E) (w1, v) =
      ((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w) := by
    rw [← hτ0_prev]
    exact Function.leftInverse_invFun (fFanPairExt_injective hfan) _
  -- `inverse f2 (w1,w) = f^(K-2) (v,w)`
  have hτ1_prev : fFanPairExt 0 V (splitFanEdge V E v w)
      (((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w)) = (w1, w) := by
    have hmem1 : ((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w) ∈
        dart1OfFan V (splitFanEdge V E v w) :=
      dart1_subset_splitFanEdge v w hmem_prev
    rw [fFanPairExt_apply_of_mem hmem1, ← faceMapTl_apply (hfan := hFAN2) hmem1]
    have hstep2 : (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).faceMap
        (((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w)) = (w1, w) := by
      rw [hprev]
      have hw2_dartE : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V E := by
        change ({sigmaFan 0 V E w1 v, w1} : Set V3) ∈ E
        rw [Set.pair_comm (sigmaFan 0 V E w1 v) w1]
        exact (properties_of_setOfEdge_fan 0 V E w1 (sigmaFan 0 V E w1 v) hfan).mpr
          (sigma_fan_in_setOfEdge hfan
            ((properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hvuE))
      have hw2_dartE1 : (sigmaFan 0 V E w1 v, w1) ∈
          dart1OfFan V (splitFanEdge V E v w) :=
        dart1_subset_splitFanEdge v w hw2_dartE
      rw [faceMapTl_apply (hfan := hFAN2) hw2_dartE1]
      have hf := f_split_fan_face hfan hfs hd h3
      dsimp only at hf
      exact hf.2.2.2.1
    exact hstep2
  have hinv1 : Function.invFun (fFanPairExt 0 V (splitFanEdge V E v w)) (w1, w) =
      ((hypermapOfFanTl V E hfan).faceMap ^ (K - 2)) (v, w) := by
    rw [← hτ1_prev]
    exact Function.leftInverse_invFun (fFanPairExt_injective hFAN2) _
  rw [hinv0_vw, hinv0_w1v]
  exact hinv1


end Kepler.Text.LP.GeoCore.SplitFan
end
