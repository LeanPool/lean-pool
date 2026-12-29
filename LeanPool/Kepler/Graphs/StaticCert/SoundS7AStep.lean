/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundS7
public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AKernelFarkas
public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AzimTau

/-!
# Sound S7AStep

Complete Pure-Kernel Soundness of the Extended `StaticPeel` S7A Iso-DAG Checker (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.SoundS7AStep`).

  Split from `SoundS7A.lean` to stay under the 2,000 LOC module limit.

  Proves `checkPackedStaticDagS7A_sound`, `checkPackedStaticDagS7A_sound_arch`, and
  `certifiedS7_to_certified` for ALL `maxFace ≤ 6` (`Tri`, `Quad`, `Pent`, `Hex`) in
  True Standard Three (`[propext, Classical.choice, Quot.sound]`).
  Reuses `SoundPrePrune`, `SoundFastEq`, `SoundS7Base`, `SoundS7`, and `SoundS7AKernel`
  with ZERO new planar topology lemmas.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

/-! ## §1 Scan, Adjacency, & Disjointness Lemmas -/

private theorem noListContainsBoth_sound {u v : ℕ} {ls : List (List ℕ)}
    (h : noListContainsBoth u v ls = true) :
    ∀ l ∈ ls, ¬(u ∈ l ∧ v ∈ l) := by
  induction ls with
  | nil => intro _ hm; cases hm
  | cons l ls ih =>
    simp only [noListContainsBoth] at h
    by_cases hboth : (natContains u l && natContains v l) = true
    · rw [ite_eq_left hboth] at h; cases h
    · rw [ite_eq_right hboth] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · rintro ⟨hu, hv⟩
        exact hboth (Bool.and_eq_true_iff.mpr ⟨(natContains_eq u x).mpr hu, (natContains_eq v x).mpr
          hv⟩)
      · exact ih h x hxr

private theorem adjBitZero_iff_testBit_false (adj v : ℕ) :
    adjBitZero adj v = true ↔ Nat.testBit adj v = false := by
  unfold adjBitZero
  rw [Nat.beq_eq, Nat.testBit]
  have h1 : Nat.land (Nat.shiftRight adj v) 1 = (adj >>> v) &&& 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  have hmod : (adj >>> v) % 2 = 0 ∨ (adj >>> v) % 2 = 1 := by
    have := Nat.mod_lt (adj >>> v) (by decide : 0 < 2); omega
  rcases hmod with h | h <;> simp [h]

private theorem testBit_pow2_16 (a v : ℕ) :
    Nat.testBit (vertexMaskBit a) v = decide (a = v) := by
  rw [pow2_16_eq, Nat.testBit_two_pow]

private theorem scanFinalsGmpAdjAux_eq_12 (vcl : ℕ) (fs : List (List ℕ)) (fsq acc adj : ℕ) :
    (scanFinalsGmpAdjAux vcl fs fsq acc adj).1 = (scanFinalsGmp fs fsq acc).1 ∧
    (scanFinalsGmpAdjAux vcl fs fsq acc adj).2.1 = (scanFinalsGmp fs fsq acc).2 := by
  induction fs generalizing fsq acc adj with
  | nil => exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    match f with
    | [a, b, c] => exact ih _ _ _
    | [a, b, c, d] => exact ih _ _ _
    | [a, b, c, d, e] => exact ih _ _ _
    | [a, b, c, d, e, g] => exact ih _ _ _
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => exact ih _ _ _

private theorem scanFinalsGmpAdjAux_adj_mono (vcl v : ℕ) (fs : List (List ℕ)) (fsq acc adj : ℕ)
    (h : Nat.testBit adj v = true) :
    Nat.testBit (scanFinalsGmpAdjAux vcl fs fsq acc adj).2.2 v = true := by
  induction fs generalizing fsq acc adj with
  | nil => exact h
  | cons f fs ih =>
    match f with
    | [a, b, c] =>
      apply ih; split
      · simp [Nat.lor_eq, Nat.testBit_or, h]
      · exact h
    | [a, b, c, d] =>
      apply ih; split
      · simp [Nat.lor_eq, Nat.testBit_or, h]
      · exact h
    | [a, b, c, d, e] =>
      apply ih; split
      · simp [Nat.lor_eq, Nat.testBit_or, h]
      · exact h
    | [a, b, c, d, e, g] =>
      apply ih; split
      · simp [Nat.lor_eq, Nat.testBit_or, h]
      · exact h
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      exact ih _ _ _ h

private theorem scanFinalsGmpAdjAux_adj_sound {vcl v : ℕ} {fs : List (List ℕ)} {fsq acc adj : ℕ}
    (h : Nat.testBit (scanFinalsGmpAdjAux vcl fs fsq acc adj).2.2 v = false) :
    ∀ f ∈ fs, 3 ≤ f.length → f.length ≤ 6 → ¬(vcl ∈ f ∧ v ∈ f) := by
  induction fs generalizing fsq acc adj with
  | nil => intro _ hm; cases hm
  | cons f fs ih =>
    intro g hg hlo hhi
    rcases List.mem_cons.mp hg with rfl | hgr
    · rintro ⟨hu, hv⟩
      match g with
      | [a, b, c] =>
        have hcond : (Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c) = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl <;> simp
        simp only [scanFinalsGmpAdjAux, hcond, ↓reduceIte] at h
        have hbit : Nat.testBit (Nat.lor adj (Nat.lor (vertexMaskBit a)
          (Nat.lor (vertexMaskBit b) (vertexMaskBit
          c)))) v = true := by
          simp only [Nat.lor_eq, Nat.testBit_or, testBit_pow2_16]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> simp
        rw [scanFinalsGmpAdjAux_adj_mono vcl v fs _ _ _ hbit] at h; cases h
      | [a, b, c, d] =>
        have hcond : (Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c || Nat.beq vcl d) = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> simp
        simp only [scanFinalsGmpAdjAux, hcond, ↓reduceIte] at h
        have hbit : Nat.testBit (Nat.lor adj (Nat.lor (vertexMaskBit a)
          (Nat.lor (vertexMaskBit b) (Nat.lor
          (vertexMaskBit c) (vertexMaskBit d))))) v = true := by
          simp only [Nat.lor_eq, Nat.testBit_or, testBit_pow2_16]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> simp
        rw [scanFinalsGmpAdjAux_adj_mono vcl v fs _ _ _ hbit] at h; cases h
      | [a, b, c, d, e] =>
        have hcond : (Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c || Nat.beq vcl d || Nat.beq
          vcl e) = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp
        simp only [scanFinalsGmpAdjAux, hcond, ↓reduceIte] at h
        have hbit : Nat.testBit (Nat.lor adj (Nat.lor (vertexMaskBit a)
          (Nat.lor (vertexMaskBit b) (Nat.lor
          (vertexMaskBit c) (Nat.lor (vertexMaskBit d) (vertexMaskBit e)))))) v = true := by
          simp only [Nat.lor_eq, Nat.testBit_or, testBit_pow2_16]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
        rw [scanFinalsGmpAdjAux_adj_mono vcl v fs _ _ _ hbit] at h; cases h
      | [a, b, c, d, e, g'] =>
        have hcond : (Nat.beq vcl a || Nat.beq vcl b || Nat.beq vcl c || Nat.beq vcl d || Nat.beq
          vcl e || Nat.beq vcl g') = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        simp only [scanFinalsGmpAdjAux, hcond, ↓reduceIte] at h
        have hbit : Nat.testBit (Nat.lor adj (Nat.lor (vertexMaskBit a)
          (Nat.lor (vertexMaskBit b) (Nat.lor
          (vertexMaskBit c) (Nat.lor (vertexMaskBit d)
            (Nat.lor (vertexMaskBit e) (vertexMaskBit g'))))))) v = true := by
          simp only [Nat.lor_eq, Nat.testBit_or, testBit_pow2_16]; simp only [List.mem_cons,
          List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp
        rw [scanFinalsGmpAdjAux_adj_mono vcl v fs _ _ _ hbit] at h; cases h
      | [] | [_] | [_, _] => simp at hlo
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hhi; omega
    · match f with
      | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [] | [_] | [_, _] | _ :: _
        :: _ :: _ :: _ :: _ :: _ :: _ => exact ih h g hgr hlo hhi

private theorem scanFinalsGmpAdj_props {vcl : ℕ} {fs : List (List ℕ)}
    (hfs : ∀ f ∈ fs, 3 ≤ f.length ∧ f.length ≤ 6 ∧ f.Nodup ∧ ∀ x ∈ f, x < 16)
    (hbnd : ∀ v < 16,
      (vCountFinalsAux v fs 0 0 0 0).t < 16 ∧
      (vCountFinalsAux v fs 0 0 0 0).q < 16 ∧
      (vCountFinalsAux v fs 0 0 0 0).r5 < 16 ∧
      (vCountFinalsAux v fs 0 0 0 0).r6 < 16) :
    (scanFinalsGmpAdj vcl fs).1 = faceSqSum fs ∧
    (∀ v < 16, getVCGmp (scanFinalsGmpAdj vcl fs).2.1 v = vCountFinalsAux v fs 0 0 0 0) ∧
    (vcl < 16 → ∀ v, adjBitZero (scanFinalsGmpAdj vcl fs).2.2 v = true →
      ∀ f ∈ fs, ¬(vcl ∈ f ∧ v ∈ f)) := by
  have hsc := scanFinalsGmp_eq hfs hbnd
  unfold scanFinalsGmpAdj
  by_cases h16 : Nat.ble 16 vcl = true
  · rw [ite_eq_left h16]
    have hge : 16 ≤ vcl := Nat.ble_eq.mp h16
    refine ⟨hsc.1, hsc.2, fun hlt => by omega⟩
  · rw [ite_eq_right h16]
    have h12 := scanFinalsGmpAdjAux_eq_12 vcl fs 0 0 0
    refine ⟨h12.1.trans hsc.1, fun v hv => by rw [h12.2]; exact hsc.2 v hv, ?_⟩
    intro _ v hbit f hf
    have htb : Nat.testBit (scanFinalsGmpAdjAux vcl fs 0 0 0).2.2 v = false :=
      (adjBitZero_iff_testBit_false _ _).mp hbit
    exact scanFinalsGmpAdjAux_adj_sound htb f hf (hfs f hf).1 (hfs f hf).2.1

/-! ### Radix-16 Hole Occurrence Packing (`scanHolesGmp`) -/

private theorem scanHole1Gmp_eq_sum (vs : List ℕ) (acc : ℕ) :
    scanHole1Gmp vs acc = acc + (vs.map fun x => 16 ^ x).sum := by
  induction vs generalizing acc with
  | nil => simp [scanHole1Gmp]
  | cons v rest ih =>
    simp only [scanHole1Gmp, List.map_cons, List.sum_cons, pow4v_eq]
    rw [ih]; omega

theorem scanHolesGmp_eq_pack {hs : List (List ℕ)} {acc : ℕ}
    (hhs : ∀ h ∈ hs, h.Nodup ∧ ∀ x ∈ h, x < 16) :
    scanHolesGmp hs acc = acc + pack4Val (fun v => vCountHolesAux v hs 0) 16 := by
  have hadd_h : ∀ (h : List ℕ), (∀ x ∈ h, x < 16) → h.Nodup → ∀ (base : ℕ → ℕ),
      pack4Val (fun v => base v + if v ∈ h then 1 else 0) 16 =
        pack4Val base 16 + (h.map fun x => 16 ^ x).sum := by
    intro h hlt hnod base
    induction h generalizing base with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnod
      have hx16 : x < 16 := hlt x List.mem_cons_self
      have hxs16 : ∀ y ∈ xs, y < 16 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
      have hfn : (fun v => base v + if v ∈ x :: xs then 1 else 0) =
          (fun v => (if v = x then base v + 1 else base v) + if v ∈ xs then 1 else 0) := by
        funext v
        by_cases hvx : v = x
        · subst hvx; simp [hnod.1]
        · simp [hvx]
      rw [hfn, ih hxs16 hnod.2, pack4Val_add_single hx16]
      simp only [List.map_cons, List.sum_cons]; ring
  induction hs generalizing acc with
  | nil =>
    have hp0 : pack4Val (fun _ => 0) 16 = 0 := by decide
    simp [scanHolesGmp, vCountHolesAux, hp0]
  | cons h rest ih =>
    have ⟨hnod, hlt⟩ := hhs h List.mem_cons_self
    have hrest := fun x hx => hhs x (List.mem_cons_of_mem _ hx)
    have hstep : pack4Val (fun v => vCountHolesAux v (h :: rest) 0) 16 =
        pack4Val (fun v => vCountHolesAux v rest 0) 16 + (h.map fun x => 16 ^ x).sum := by
      have hfn : (fun v => vCountHolesAux v (h :: rest) 0) =
          (fun v => vCountHolesAux v rest 0 + if v ∈ h then 1 else 0) := by
        funext v
        rw [vCountHolesAux_eq, vCountHolesAux_eq]
        simp only [Nat.zero_add, List.filter_cons]
        by_cases hv : v ∈ h <;> simp [hv]
      rw [hfn]; exact hadd_h h hlt hnod _
    match h with
    | [a, b, c] => simp only [scanHolesGmp]; rw [ih hrest, hstep]; simp only [pow4v_eq,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    | [a, b, c, d] => simp only [scanHolesGmp]; rw [ih hrest, hstep]; simp only [pow4v_eq,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    | [a, b, c, d, e] => simp only [scanHolesGmp]; rw [ih hrest, hstep]; simp only [pow4v_eq,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    | [a, b, c, d, e, g] => simp only [scanHolesGmp]; rw [ih hrest, hstep]; simp only [pow4v_eq,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [scanHolesGmp]
      rw [ih hrest, hstep, scanHole1Gmp_eq_sum]
      ring

theorem scanHolesGmp_eq {hs : List (List ℕ)}
    (hhs : ∀ h ∈ hs, h.Nodup ∧ ∀ x ∈ h, x < 16)
    (hbnd : ∀ v < 16, vCountHolesAux v hs 0 < 16) :
    ∀ v < 16, permBitsGet (scanHolesGmp hs 0) v = vCountHolesAux v hs 0 := by
  intro v hv
  rw [scanHolesGmp_eq_pack hhs, Nat.zero_add]
  unfold permBitsGet
  rw [pow4v_eq]
  change (pack4Val (fun i => vCountHolesAux i hs 0) 16 / 16 ^ v) % 16 = vCountHolesAux v hs 0
  exact pack4Val_div_mod hv hbnd

theorem embeds_vCountHoles_lt_16 {maxFace : ℕ} {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) (v : ℕ) :
    vCountHoles P v < 16 := by
  by_cases hv : v < P.nv
  · have hdeg := ht.2.2.2.1 (φ v) (mem_vertsF_of_lt_nv hemb hv)
    have hsplit := facesAtF_perm_split hUniq hemb hv
    have hunp := (vCountHoles_le_unplaced hUniq hGN hRest ht.2.1 hmaxF hemb hv).1
    have hlen := hsplit.length_eq
    rw [List.length_append] at hlen
    unfold degF at hdeg
    omega
  · have hzero : (P.holes.filter fun h => decide (v ∈ h)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro h hh hmem
      exact hv (hemb.holes_verts h hh v (of_decide_eq_true hmem))
    unfold vCountHoles; rw [vCountHolesAux_eq, Nat.zero_add, hzero]; omega

/-! ## §2 `pairVScan` Completeness & `applyPeelSpecFastC` Vertex/Contact Invariants -/

private theorem pairVScanHoles_some_of_disj {u v : ℕ} {hs : List (List ℕ)}
    (hdisj : ∀ h ∈ hs, ¬(u ∈ h ∧ v ∈ h)) (hu hv : ℕ) :
    pairVScanHoles u v hs hu hv = some (vCountHolesAux u hs hu, vCountHolesAux v hs hv) := by
  have his : (pairVScanHoles u v hs hu hv).isSome = true := by
    induction hs generalizing hu hv with
    | nil => rfl
    | cons h rest ih =>
      simp only [pairVScanHoles]
      have hnb := hdisj h List.mem_cons_self
      have hrest := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
      cases hcu : natContains u h <;> cases hcv : natContains v h
      · exact ih hrest hu hv
      · exact ih hrest hu (hv + 1)
      · exact ih hrest (hu + 1) hv
      · exact absurd ⟨(natContains_eq u h).mp hcu, (natContains_eq v h).mp hcv⟩ hnb
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp his
  rw [hres, (pairVScanHoles_eq hres).2]

private theorem pairVScanFinals_some_of_disj {u v : ℕ} {fs : List (List ℕ)}
    (hdisj : ∀ f ∈ fs, ¬(u ∈ f ∧ v ∈ f)) (fsq tu qu r5u r6u tv qv r5v r6v : ℕ) :
    pairVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v =
      some (faceSqSumAux fs fsq, vCountFinalsAux u fs tu qu r5u r6u, vCountFinalsAux v fs tv qv r5v
        r6v) := by
  have his : (pairVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v).isSome = true := by
    induction fs generalizing fsq tu qu r5u r6u tv qv r5v r6v with
    | nil => rfl
    | cons f rest ih =>
      have hnb := hdisj f List.mem_cons_self
      have hrest := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
      have hnotboth : ¬(natContains u f = true ∧ natContains v f = true) := fun ⟨hu, hv⟩ =>
        hnb ⟨(natContains_eq u f).mp hu, (natContains_eq v f).mp hv⟩
      have hnc3 : ∀ x a b c, (Nat.beq x a || Nat.beq x b || Nat.beq x c) = natContains x [a, b, c]
        := fun x a b c => by
        simp only [natContains]
        cases Nat.beq x a <;> cases Nat.beq x b <;> cases Nat.beq x c <;> rfl
      have hnc4 : ∀ x a b c d, (Nat.beq x a || Nat.beq x b || Nat.beq x c || Nat.beq x d) =
        natContains x [a, b, c, d] := fun x a b c d => by
        simp only [natContains]
        cases Nat.beq x a <;> cases Nat.beq x b <;> cases Nat.beq x c <;> cases Nat.beq x d <;> rfl
      have hnc5 : ∀ x a b c d e, (Nat.beq x a || Nat.beq x b || Nat.beq x c || Nat.beq x d ||
        Nat.beq x e) = natContains x [a, b, c, d, e] := fun x a b c d e => by
        simp only [natContains]
        cases Nat.beq x a <;> cases Nat.beq x b <;> cases Nat.beq x c <;> cases Nat.beq x d <;>
          cases Nat.beq x e <;> rfl
      have hnc6 : ∀ x a b c d e g, (Nat.beq x a || Nat.beq x b || Nat.beq x c || Nat.beq x d ||
        Nat.beq x e || Nat.beq x g) = natContains x [a, b, c, d, e, g] := fun x a b c d e g => by
        simp only [natContains]; cases Nat.beq x a <;> cases Nat.beq x b <;> cases Nat.beq x c <;>
        cases Nat.beq x d <;> cases Nat.beq x e <;> cases Nat.beq x g <;> rfl
      match f with
      | [a, b, c] =>
        simp only [pairVScanFinals, hnc3]
        cases hcu : natContains u _ <;> cases hcv : natContains v _ <;>
          simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact absurd ⟨hcu, hcv⟩ hnotboth
      | [a, b, c, d] =>
        simp only [pairVScanFinals, hnc4]
        cases hcu : natContains u _ <;> cases hcv : natContains v _ <;>
          simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact absurd ⟨hcu, hcv⟩ hnotboth
      | [a, b, c, d, e] =>
        simp only [pairVScanFinals, hnc5]
        cases hcu : natContains u _ <;> cases hcv : natContains v _ <;>
          simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact absurd ⟨hcu, hcv⟩ hnotboth
      | [a, b, c, d, e, g] =>
        simp only [pairVScanFinals, hnc6]
        cases hcu : natContains u _ <;> cases hcv : natContains v _ <;>
          simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · exact absurd ⟨hcu, hcv⟩ hnotboth
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        simp only [pairVScanFinals, listLenAux]; cases hcu : natContains u _ <;> cases hcv :
          natContains v _ <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true,
          ↓reduceIte]
        · exact ih hrest _ _ _ _ _ _ _ _ _
        · first | (split <;> exact ih hrest _ _ _ _ _ _ _ _ _) | exact ih hrest _ _ _ _ _ _ _ _ _
        · first | (split <;> exact ih hrest _ _ _ _ _ _ _ _ _) | exact ih hrest _ _ _ _ _ _ _ _ _
        · exact absurd ⟨hcu, hcv⟩ hnotboth
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp his
  rw [hres, (pairVScanFinals_eq hres).2]

private theorem getCInfo_buildCInfoList (nv vc hRestGmp vclExc adjVcl : ℕ) (vclOk : Bool)
    (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    let v := natGet l i
    getCInfo (buildCInfoList nv vc hRestGmp vclExc adjVcl vclOk l) i =
      if Nat.blt v nv then
        let b := if vclOk && adjBitZero adjVcl v then vclExc else 0
        ⟨true, getVCGmp vc v, permBitsGet hRestGmp v, b⟩
      else ⟨false, ⟨0, 0, 0, 0⟩, 0, 0⟩ := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (by simp at hi; omega)

private theorem checkContactsKilledS7A_exists {cInfos : List CVertInfo} {m pClose k fsqk effk : ℕ}
    {cs : List (ℕ × ℕ)} {prev0 : ℕ}
    (h : checkContactsKilledS7A cInfos m pClose k fsqk effk prev0 cs = true) :
    ∃ pref ci p rest, cs = pref ++ (ci, p) :: rest ∧
      let prevCi := (specInfo pref prev0 0).1
      let leftOpen := !(Nat.beq p 0 && Nat.beq ci (prevCi + 1))
      let rightOpen :=
        match rest with
        | [] => !(Nat.beq pClose 0 && Nat.beq m (ci + 1))
        | (nextCi, nextP) :: _ => !(Nat.beq nextP 0 && Nat.beq nextCi (ci + 1))
      let info := getCInfo cInfos (ci - 2)
      info.ok = true ∧
      checkPruneKnownS7 effk (fsqk + info.boost) (addFaceToVCount k info.cnt)
        (info.hRest + (if leftOpen then 1 else 0) + (if rightOpen then 1 else 0)) = true := by
  induction cs generalizing prev0 with
  | nil => simp [checkContactsKilledS7A] at h
  | cons cp rest ih =>
    rcases cp with ⟨ci, p⟩
    simp only [checkContactsKilledS7A] at h
    by_cases hok : (getCInfo cInfos (ci - 2)).ok = true
    · rw [ite_eq_left hok] at h
      have hstep_ih : checkContactsKilledS7A cInfos m pClose k fsqk effk ci rest = true →
          ∃ pref ci' p' rest', (ci, p) :: rest = pref ++ (ci', p') :: rest' ∧
            let prevCi := (specInfo pref prev0 0).1
            let leftOpen := !(Nat.beq p' 0 && Nat.beq ci' (prevCi + 1))
            let rightOpen := match rest' with
              | [] => !(Nat.beq pClose 0 && Nat.beq m (ci' + 1))
              | (nextCi, nextP) :: _ => !(Nat.beq nextP 0 && Nat.beq nextCi (ci' + 1))
            let info := getCInfo cInfos (ci' - 2)
            info.ok = true ∧ checkPruneKnownS7 effk (fsqk + info.boost) (addFaceToVCount k info.cnt)
              (info.hRest + (if leftOpen then 1 else 0) + (if rightOpen then 1 else 0)) = true :=
        fun hrest => by
        obtain ⟨pref', ci', p', rest', heq, hok', hpr'⟩ := ih hrest
        refine ⟨(ci, p) :: pref', ci', p', rest', by simp [heq], hok', ?_⟩
        have hsp : (specInfo ((ci, p) :: pref') prev0 0).1 = (specInfo pref' ci 0).1 := by
          rw [specInfo_fst_eq, specInfo_fst_eq]
          rfl
        simpa [hsp] using hpr'
      cases rest with
      | nil =>
        by_cases hpr : checkPruneKnownS7 effk (fsqk + (getCInfo cInfos (ci - 2)).boost)
          (addFaceToVCount k (getCInfo cInfos (ci - 2)).cnt)
            ((getCInfo cInfos (ci - 2)).hRest + (if (!(Nat.beq p 0 && Nat.beq ci (prev0 + 1))) =
              true then 1 else 0) + (if (!(Nat.beq pClose 0 && Nat.beq m (ci + 1))) = true then 1
              else 0)) = true
        · exact ⟨[], ci, p, [], rfl, hok, hpr⟩
        · rw [ite_eq_right hpr] at h; simp [checkContactsKilledS7A] at h
      | cons nxt tail =>
        rcases nxt with ⟨nextCi, nextP⟩
        by_cases hpr : checkPruneKnownS7 effk (fsqk + (getCInfo cInfos (ci - 2)).boost)
          (addFaceToVCount k (getCInfo cInfos (ci - 2)).cnt)
            ((getCInfo cInfos (ci - 2)).hRest + (if (!(Nat.beq p 0 && Nat.beq ci (prev0 + 1))) =
              true then 1 else 0) + (if (!(Nat.beq nextP 0 && Nat.beq nextCi (ci + 1))) = true then
              1 else 0)) = true
        · exact ⟨[], ci, p, (nextCi, nextP) :: tail, rfl, hok, hpr⟩
        · rw [ite_eq_right hpr] at h; exact hstep_ih h
    · rw [ite_eq_right hok] at h
      obtain ⟨pref', ci', p', rest', heq, hok', hpr'⟩ := ih h
      refine ⟨(ci, p) :: pref', ci', p', rest', by simp [heq], hok', ?_⟩
      have hsp : (specInfo ((ci, p) :: pref') prev0 0).1 = (specInfo pref' ci 0).1 := by
        rw [specInfo_fst_eq, specInfo_fst_eq]
        rfl
      simpa [hsp] using hpr'

/-! ## §3 Stack Invariant & Split Soundness (`runSplitS7A_sound`) -/

/-- Each replay frame satisfies the completion invariant with azimuth bounds enabled. -/
def StackAllDoneS7Azim (maxFace : ℕ) (arch : List (List (List ℕ))) : List StaticDagFrame → Prop
  | [] => True
  | .todo P :: rest => CertifiedS7Azim maxFace arch P ∧ StackAllDoneS7Azim maxFace arch rest
  | .commit _ P :: rest => CertifiedS7Azim maxFace arch P → StackAllDoneS7Azim maxFace arch rest

private theorem pushSpecsPrePrunedS7A_stack {maxFace : ℕ} {arch : List (List (List ℕ))}
    {P : PeelState} {C : List ℕ} {m : ℕ} {holesRest : List (List ℕ)} {c0 c1 fsqP : ℕ}
    {cInfos : List CVertInfo}
    {k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
     k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o : Bool}
    {sps : List PeelSpec} {rest : List StaticDagFrame}
    (h : StackAllDoneS7Azim maxFace arch
      (pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
        k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps rest)) :
    StackAllDoneS7Azim maxFace arch rest ∧
    ∀ sp ∈ sps,
      let (lastCi, extraLen) := specInfo sp.contacts 1 0
      let k := 2 + extraLen + sp.pClose
      let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))
      let c1Open := specC1Open m sp
      let killed01 :=
        match k with
        | 3 => (if c0Open then k3_0o else k3_0c) || (if c1Open then k3_1o else k3_1c)
        | 4 => (if c0Open then k4_0o else k4_0c) || (if c1Open then k4_1o else k4_1c)
        | 5 => (if c0Open then k5_0o else k5_0c) || (if c1Open then k5_1o else k5_1c)
        | 6 => (if c0Open then k6_0o else k6_0c) || (if c1Open then k6_1o else k6_1c)
        | _ => false
      let killedCt :=
        match sp.contacts with
        | [] => false
        | _ =>
          let fsqk := fsqP + squanderFaceFast k
          let effk := effSplitMaxFaceS7 maxFace fsqk
          checkContactsKilledS7A cInfos m sp.pClose k fsqk effk 1 sp.contacts
      let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
      let closedBad := match child.holes with
        | [] => Nat.blt child.nv 13 || Nat.blt 15 child.nv
        | _ => false
      killed01 = false → killedCt = false → closedBad = false → CertifiedS7Azim maxFace arch child
        := by
  induction sps with
  | nil => exact ⟨h, fun _ hmem => nomatch hmem⟩
  | cons sp tl ih =>
    simp only [pushSpecsPrePrunedS7A] at h
    set lastCi := (specInfo sp.contacts 1 0).1
    set extraLen := (specInfo sp.contacts 1 0).2
    set k := 2 + extraLen + sp.pClose
    set c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))
    set c1Open := specC1Open m sp
    set killed01 := match k with
      | 3 => (if c0Open then k3_0o else k3_0c) || (if c1Open then k3_1o else k3_1c)
      | 4 => (if c0Open then k4_0o else k4_0c) || (if c1Open then k4_1o else k4_1c)
      | 5 => (if c0Open then k5_0o else k5_0c) || (if c1Open then k5_1o else k5_1c)
      | 6 => (if c0Open then k6_0o else k6_0c) || (if c1Open then k6_1o else k6_1c)
      | _ => false
    by_cases hk : killed01 = true
    · change StackAllDoneS7Azim maxFace arch (if killed01 = true then _ else _) at h; rw
      [ite_eq_left hk] at h
      obtain ⟨hrest, htl⟩ := ih h
      refine ⟨hrest, fun sp' hm hk' hct' hcb' => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact Bool.noConfusion (hk.symm.trans hk')
      · exact htl sp' hm' hk' hct' hcb'
    · change StackAllDoneS7Azim maxFace arch (if killed01 = true then _ else _) at h; rw
      [ite_eq_right hk] at h
      set killedCt := match sp.contacts with
        | [] => false | _ => let fsqk := fsqP + squanderFaceFast k; checkContactsKilledS7A cInfos m
          sp.pClose k fsqk (effSplitMaxFaceS7 maxFace fsqk) 1 sp.contacts
      by_cases hct : killedCt = true
      · change StackAllDoneS7Azim maxFace arch (if killedCt = true then _ else _) at h; rw
        [ite_eq_left hct] at h
        obtain ⟨hrest, htl⟩ := ih h
        refine ⟨hrest, fun sp' hm hk' hct' hcb' => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact Bool.noConfusion (hct.symm.trans hct')
        · exact htl sp' hm' hk' hct' hcb'
      · change StackAllDoneS7Azim maxFace arch (if killedCt = true then _ else _) at h; rw
        [ite_eq_right hct] at h
        set child := applyPeelSpecFastC P C m holesRest c0 c1 sp
        set closedBad := match child.holes with
          | [] => Nat.blt child.nv 13 || Nat.blt 15 child.nv
          | _ => false
        by_cases hcb : closedBad = true
        · change StackAllDoneS7Azim maxFace arch (if closedBad = true then _ else _) at h; rw
          [ite_eq_left hcb] at h
          obtain ⟨hrest, htl⟩ := ih h
          refine ⟨hrest, fun sp' hm hk' hct' hcb' => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Bool.noConfusion (hcb.symm.trans hcb')
          · exact htl sp' hm' hk' hct' hcb'
        · change StackAllDoneS7Azim maxFace arch (if closedBad = true then _ else _) at h; rw
          [ite_eq_right hcb] at h
          simp only [StackAllDoneS7Azim] at h; obtain ⟨hrest, htl⟩ := ih h.2
          refine ⟨hrest, fun sp' hm hk' hct' hcb' => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact h.1
          · exact htl sp' hm' hk' hct' hcb'

private theorem vCountFinals_cons_mem_k {v : ℕ} {nf : List ℕ} {fs : List (List ℕ)}
    (hv : v ∈ nf) (hlo : 3 ≤ nf.length) (hhi : nf.length ≤ 6) :
    vCountFinalsAux v (nf :: fs) 0 0 0 0 = addFaceToVCount nf.length (vCountFinalsAux v fs 0 0 0 0)
      := by
  rw [vCountFinalsAux_cons, (natContains_eq v nf).mpr hv, listLenAux_eq, Nat.zero_add]
  simp only [↓reduceIte]
  have hcases : nf.length = 3 ∨ nf.length = 4 ∨ nf.length = 5 ∨ nf.length = 6 := by omega
  rcases hcases with h | h | h | h <;> (simp [h, addFaceToVCount, vCountFinalsAux_eq]; omega)

theorem faceSqSum_cons_eq (nf : List ℕ) (fs : List (List ℕ)) :
    faceSqSum (nf :: fs) = faceSqSum fs + squanderFaceFast nf.length := by
  unfold faceSqSum
  rw [faceSqSumAux_cons, listLenAux_eq, Nat.zero_add, faceSqSumAux_eq, faceSqSumAux_eq,
    Nat.zero_add]
  omega

private theorem squanderVertexFast_le_target (t q : ℕ) : squanderVertexFast t q ≤ 15410 := by
  unfold squanderVertexFast
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | t <;>
    rcases q with _ | _ | _ | _ | _ | q <;> first | decide | exact le_refl _

private theorem squanderVertexS7Exact_le_minVertexWeightS7_zero (effMaxF : ℕ) (c : VCountP) :
    squanderVertexS7Exact c.t c.q c.r5 c.r6 ≤ minVertexWeightS7 effMaxF c 0 := by
  unfold minVertexWeightS7
  simp only [Nat.add_zero]
  have hbeq0 : Nat.beq 0 0 = true := rfl
  rw [ite_eq_left hbeq0]
  split
  · rename_i h7
    have hgt : 7 < c.t + c.q + c.r5 + c.r6 := Nat.blt_eq.mp h7
    unfold squanderVertexS7Exact squanderTarget
    cases hr5 : c.r5 <;> cases hr6 : c.r6
    · exact squanderVertexFast_le_target c.t c.q
    · dsimp only; rw [ite_eq_left (by simp [Nat.blt_eq]; omega)]; exact le_refl _
    · dsimp only; rw [ite_eq_left (by simp [Nat.blt_eq]; omega)]; exact le_refl _
    · dsimp only; rw [ite_eq_left (by simp [Nat.blt_eq]; omega)]; exact le_refl _
  · split
    · rename_i h6
      obtain ⟨hrp, hgt6⟩ := Bool.and_eq_true_iff.mp h6
      have hrp' := Nat.blt_eq.mp hrp; have hgt6' := Nat.blt_eq.mp hgt6
      unfold squanderVertexS7Exact squanderTarget
      cases hr5 : c.r5 <;> cases hr6 : c.r6
      · omega
      · dsimp only; rw [ite_eq_left (by simp [Nat.blt_eq]; omega)]; exact le_refl _
      · dsimp only; rw [ite_eq_left (by simp [Nat.blt_eq]; omega)]; exact le_refl _
      · dsimp only; rw [ite_eq_left (by simp [Nat.blt_eq]; omega)]; exact le_refl _
    · exact le_refl _

private theorem splitSingleVertexPrunes {maxFace : ℕ} {P child : PeelState}
    {L : fgraph ℕ} {hL : GoodList L} {φ' : ℕ → ℕ}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (hemb' : Embeds child L hL φ') (hnv_le : P.nv ≤ child.nv) :
    ∀ (v hCheck : ℕ), v < P.nv →
      (vCountHoles child v = hCheck ∨ (1 ≤ hCheck ∧ hCheck ≤ vCountHoles child v)) →
      checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals))
        (faceSqSum child.finals) (vCountFinals child v) hCheck = true → False := by
  intro v hCheck hvlt hocc hck
  apply pruneSingleVS7_sound (maxFace := maxFace) (P := child) (v := v) _ hUniq hGN hRest ht
    hmaxF hemb'
  unfold pruneSingleVS7
  rw [singleVScanFinals_eq]
  have hnb : Nat.ble child.nv v = false := by
    cases hb : Nat.ble child.nv v
    · rfl
    · have := Nat.ble_eq.mp hb
      omega
  rw [ite_eq_right (by simp [hnb])]
  dsimp only
  unfold checkPruneKnownS7 at hck
  have hck_le := Nat.ble_eq.mp hck
  apply Nat.ble_eq.mpr
  have hmono : minVertexWeightS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals))
    (vCountFinals child v) hCheck ≤
      minVertexWeightS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals)) (vCountFinals
        child v) (vCountHoles child v) := by
    rcases hocc with heq | ⟨hpos, hle⟩
    · rw [heq]
    · exact minVertexWeightS7_mono_hOcc _ _ hpos hle
  exact le_trans hck_le (Nat.add_le_add_left hmono _)

private theorem splitBoostedVertexPrunes {maxFace : ℕ} {P child : PeelState}
    {L : fgraph ℕ} {hL : GoodList L} {φ' : ℕ → ℕ} {C : List Nat}
    {vcl vclExc adjVcl : Nat} {vclOk : Bool}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (hemb' : Embeds child L hL φ') (hnv_le : P.nv ≤ child.nv) (hnv15 : P.nv ≤ 15)
    (hadj_sound : vcl < 16 → ∀ v, adjBitZero adjVcl v = true →
      ∀ f ∈ P.finals, ¬(vcl ∈ f ∧ v ∈ f))
    (hvcl_props : vclOk = true → vcl < P.nv ∧ vcl ∉ C ∧ vCountHoles child vcl = 0 ∧
      vclExc = squanderVertexS7Exact (vCountFinals child vcl).t (vCountFinals child vcl).q
        (vCountFinals child vcl).r5 (vCountFinals child vcl).r6 -
        placedFaceSq (vCountFinals child vcl) ∧
      (∀ h ∈ child.holes, vcl ∉ h) ∧ (∀ f ∈ child.finals, vcl ∈ f → f ∈ P.finals)) :
    ∀ (v hCheck : ℕ), v < P.nv → v ∈ C →
      (vCountHoles child v = hCheck ∨ (1 ≤ hCheck ∧ hCheck ≤ vCountHoles child v)) →
      checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals))
        (faceSqSum child.finals + (if (vclOk && adjBitZero adjVcl v) = true then vclExc else 0))
        (vCountFinals child v) hCheck = true → False := by
  intro v hCheck hvlt hvC hocc hck
  by_cases hbo : (vclOk && adjBitZero adjVcl v) = true
  · rw [ite_eq_left hbo] at hck
    obtain ⟨hvcl_ok, hadj_v⟩ := Bool.and_eq_true_iff.mp hbo
    obtain ⟨hvcl_lt, hvcl_notC, hvcl_ch0, hvcl_exc_eq, hvcl_noH, hvcl_f⟩ := hvcl_props hvcl_ok
    by_cases hpos_exc : placedFaceSq (vCountFinals child vcl) <
        squanderVertexS7Exact (vCountFinals child vcl).t (vCountFinals child vcl).q
          (vCountFinals child vcl).r5 (vCountFinals child vcl).r6
    · apply prunePairVS7_sound (maxFace := maxFace) (P := child) (u := v) (v := vcl)
        _ hUniq hGN hRest ht hmaxF hemb'
      have hdisj_h : ∀ h ∈ child.holes, ¬(v ∈ h ∧ vcl ∈ h) := fun h hh ⟨_, hvcl_h⟩ => hvcl_noH
        h hh hvcl_h
      have hdisj_f : ∀ f ∈ child.finals, ¬(v ∈ f ∧ vcl ∈ f) := fun f hf ⟨hvf, hvclf⟩ =>
        hadj_sound (by omega) v hadj_v f (hvcl_f f hf hvclf) ⟨hvclf, hvf⟩
      unfold prunePairVS7
      have hnb1 : Nat.ble child.nv v = false := by
        cases hb : Nat.ble child.nv v with
        | false => rfl
        | true => have := Nat.ble_eq.mp hb; omega
      have hnb2 : Nat.ble child.nv vcl = false := by
        cases hb : Nat.ble child.nv vcl with
        | false => rfl
        | true => have := Nat.ble_eq.mp hb; omega
      have hne : Nat.beq v vcl = false := by
        cases hb : Nat.beq v vcl with
        | false => rfl
        | true => exact absurd ((Nat.eq_of_beq_eq_true hb) ▸ hvC) hvcl_notC
      rw [ite_eq_right (by simp [hnb1, hnb2, hne]), pairVScanHoles_some_of_disj hdisj_h 0 0,
        pairVScanFinals_some_of_disj hdisj_f 0 0 0 0 0 0 0 0 0]
      dsimp only
      unfold checkPruneKnownS7 at hck
      have hck_le := Nat.ble_eq.mp hck
      rw [hvcl_exc_eq] at hck_le
      have hmono : minVertexWeightS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals))
        (vCountFinals child v) hCheck ≤
          minVertexWeightS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals)) (vCountFinals
            child v) (vCountHoles child v) := by
        rcases hocc with heq | ⟨hpos, hle⟩
        · rw [heq]
        · exact minVertexWeightS7_mono_hOcc _ _ hpos hle
      have hle_wvcl := hvcl_ch0 ▸ squanderVertexS7Exact_le_minVertexWeightS7_zero
        (effSplitMaxFaceS7 maxFace (faceSqSum child.finals)) (vCountFinals child vcl)
      apply Nat.ble_eq.mpr
      change squanderTarget + placedFaceSq (vCountFinals child v) + placedFaceSq (vCountFinals
        child vcl) ≤
        faceSqSum child.finals + minVertexWeightS7 (effSplitMaxFaceS7 maxFace (faceSqSum
          child.finals)) (vCountFinals child v) (vCountHoles child v) +
        minVertexWeightS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals)) (vCountFinals
          child vcl) (vCountHoles child vcl)
      omega
    · have hzero_exc : vclExc = 0 := by rw [hvcl_exc_eq]; omega
      rw [hzero_exc, Nat.add_zero] at hck
      exact splitSingleVertexPrunes hUniq hGN hRest ht hmaxF hemb' hnv_le v hCheck hvlt hocc hck
  · rw [ite_eq_right hbo, Nat.add_zero] at hck
    exact splitSingleVertexPrunes hUniq hGN hRest ht hmaxF hemb' hnv_le v hCheck hvlt hocc hck

private theorem splitOutsidePrunes {maxFace : ℕ} {P : PeelState}
    {L : fgraph ℕ} {hL : GoodList L} {φ' : ℕ → ℕ} {C : List Nat} {holesRest : List (List Nat)}
    {m vc hRestGmp vcl veff veff2 fsqP vclExc veffH veffPl : Nat}
    {vclOk veffOk : Bool} {veffCnt : VCountP} {sp : PeelSpec}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (hvc_eq : ∀ v < 16, getVCGmp vc v = vCountFinals P v)
    (hh_eq : ∀ v < 16, permBitsGet hRestGmp v = vCountHolesAux v holesRest 0)
    (hnv15 : P.nv ≤ 15) (hm_eq : m = C.length) (hm3 : 3 ≤ C.length)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1))
    (hlc : (specInfo sp.contacts 1 0).1 < C.length) :
    let c0 := natGet C 0
    let c1 := natGet C 1
    let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
    let u2 := veff2 - 1
    let pairOk := if Nat.beq veff2 0 = true then false
      else veffOk && Nat.blt u2 P.nv && !Nat.beq veff u2 && !natContains u2 C &&
           noListContainsBoth veff u2 P.finals && noListContainsBoth veff u2 holesRest
    let veff2Cnt := if pairOk = true then getVCGmp vc u2 else ⟨0, 0, 0, 0⟩
    let veff2H := if pairOk = true then permBitsGet hRestGmp u2 else 0
    let veff2Pl := if pairOk = true then placedFaceSq veff2Cnt else 0
    (_ : Embeds child L hL φ') → (_ : P.nv ≤ child.nv) →
    (_ : faceSqSum child.finals =
      fsqP + squanderFaceFast (2 + (specInfo sp.contacts 1 0).2 + sp.pClose)) →
    (_ : vclOk = true → vcl < P.nv ∧ vcl ∉ C ∧ vCountHoles child vcl = 0 ∧
      vclExc = squanderVertexS7Exact (vCountFinals child vcl).t (vCountFinals child vcl).q
        (vCountFinals child vcl).r5 (vCountFinals child vcl).r6 -
        placedFaceSq (vCountFinals child vcl) ∧
      (∀ h ∈ child.holes, vcl ∉ h) ∧ (∀ f ∈ child.finals, vcl ∈ f → f ∈ P.finals)) →
    (_ : veffOk = true → veff < P.nv ∧ veff ∉ C ∧ veffCnt = vCountFinals child veff ∧
      veffH = vCountHoles child veff ∧ veffPl = placedFaceSq (vCountFinals child veff) ∧
      (∀ f ∈ child.finals, veff ∈ f → f ∈ P.finals) ∧
      (∀ h ∈ child.holes, veff ∈ h → h ∈ holesRest)) →
    outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H
      veff2Pl (2 + (specInfo sp.contacts 1 0).2 + sp.pClose) = true → False := by
  intro c0 c1 child u2 pairOk veff2Cnt veff2H veff2Pl hemb' hnv_le hfsq_child hvcl_props
    hveff_props hout
  have hsingle_kill := splitSingleVertexPrunes (P := P) hUniq hGN hRest ht hmaxF hemb' hnv_le
  unfold outKillS7A at hout; dsimp only at hout; rw [← hfsq_child] at hout
  rcases Bool.or_eq_true_iff.mp hout with h12 | h3
  · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
    · obtain ⟨hvcl_ok, hble⟩ := Bool.and_eq_true_iff.mp h1; have hle := Nat.ble_eq.mp hble
      obtain ⟨hvcl_lt, _, hvcl_ch0, hvcl_exc_eq, _, _⟩ := hvcl_props hvcl_ok
      rw [hvcl_exc_eq] at hle
      by_cases hpos_exc : placedFaceSq (vCountFinals child vcl) <
          squanderVertexS7Exact (vCountFinals child vcl).t (vCountFinals child vcl).q
            (vCountFinals child vcl).r5 (vCountFinals child vcl).r6
      · apply hsingle_kill vcl 0 hvcl_lt (Or.inl hvcl_ch0); unfold checkPruneKnownS7; apply
        Nat.ble_eq.mpr
        have hle_wvcl := squanderVertexS7Exact_le_minVertexWeightS7_zero (effSplitMaxFaceS7
          maxFace (faceSqSum child.finals)) (vCountFinals child vcl)
        omega
      · obtain ⟨wF, hadm, hw_lt⟩ := ht.2.2.2.2.2
        have hpl : faceSqSum child.finals ≤ (child.finals.map (wF ∘ faceOfFinal child L
          φ')).sum := faceSqSum_le_placed_w hemb' hadm.1
        have hpL := ((perm_L_finals_unplaced hUniq hemb').map wF).sum_eq
        rw [List.map_append, List.sum_append, List.map_map] at hpL
        change (L.map wF).sum = (child.finals.map (wF ∘ faceOfFinal child L φ')).sum +
          ((unplacedFaces child φ' L).map wF).sum at hpL
        unfold squanderTarget at hle hw_lt; omega
    · obtain ⟨hveff_ok, hble⟩ := Bool.and_eq_true_iff.mp h2; rw [ite_eq_left hveff_ok] at hble
      obtain ⟨hveff_lt, _, hcnt_e, hh_e, hpl_e, _, _⟩ := hveff_props hveff_ok
      apply hsingle_kill veff (vCountHoles child veff) hveff_lt (Or.inl rfl); unfold
        checkPruneKnownS7; rwa [hcnt_e, hh_e, hpl_e] at hble
  · obtain ⟨hpair_ok, hble⟩ := Bool.and_eq_true_iff.mp h3
    have hnz : Nat.beq veff2 0 = false := by
      cases hz : Nat.beq veff2 0
      · rfl
      · dsimp only [pairOk] at hpair_ok
        rw [hz] at hpair_ok
        cases hpair_ok
    have hp_unfold : (veffOk && Nat.blt u2 P.nv && !Nat.beq veff u2 && !natContains u2 C &&
        noListContainsBoth veff u2 P.finals && noListContainsBoth veff u2 holesRest) = true :=
          by
      dsimp only [pairOk] at hpair_ok; rw [hnz] at hpair_ok; simpa using hpair_ok
    obtain ⟨hp5, hdisj_h_b⟩ := Bool.and_eq_true_iff.mp hp_unfold; obtain ⟨hp4, hdisj_f_b⟩ :=
      Bool.and_eq_true_iff.mp hp5
    obtain ⟨hp3, hu2_notC_b⟩ := Bool.and_eq_true_iff.mp hp4; obtain ⟨hp2, hne_b⟩ :=
      Bool.and_eq_true_iff.mp hp3
    obtain ⟨hveff_ok, hu2_lt_b⟩ := Bool.and_eq_true_iff.mp hp2
    rw [ite_eq_left hveff_ok] at hble
    obtain ⟨hveff_lt, _, hcnt_e, hh_e, hpl_e, hveff_f, hveff_h⟩ := hveff_props hveff_ok
    have hu2_lt : u2 < P.nv := Nat.blt_eq.mp hu2_lt_b
    have hu2_notC : u2 ∉ C := fun hm => by
      have hm' := (natContains_eq u2 C).mpr hm
      rw [hm'] at hu2_notC_b
      simp at hu2_notC_b
    have hinv_2 := applyPeelSpecFastC_nonC_inv P C m holesRest c0 c1 sp hm_eq hm3 rfl rfl hcs
      hpw hlc hu2_lt hu2_notC
    have hcnt_2 : veff2Cnt = vCountFinals child u2 := by dsimp only [veff2Cnt]; rw
      [ite_eq_left hpair_ok, hvc_eq u2 (by omega), hinv_2.2.1]
    have hh_2 : veff2H = vCountHoles child u2 := by dsimp only [veff2H]; rw [ite_eq_left
      hpair_ok, hh_eq u2 (by omega), hinv_2.2.2.1]
    have hpl_2 : veff2Pl = placedFaceSq (vCountFinals child u2) := by dsimp only [veff2Pl]; rw
      [ite_eq_left hpair_ok, hcnt_2]
    apply prunePairVS7_sound (maxFace := maxFace) (P := child) (u := veff) (v := u2) _ hUniq
      hGN hRest ht hmaxF hemb'
    have hdisj_f : ∀ f ∈ child.finals, ¬(veff ∈ f ∧ u2 ∈ f) := fun f hf ⟨hef, h2f⟩ =>
      noListContainsBoth_sound hdisj_f_b f (hveff_f f hf hef) ⟨hef, h2f⟩
    have hdisj_h : ∀ h ∈ child.holes, ¬(veff ∈ h ∧ u2 ∈ h) := fun h hh ⟨heh, h2h⟩ =>
      noListContainsBoth_sound hdisj_h_b h (hveff_h h hh heh) ⟨heh, h2h⟩
    unfold prunePairVS7
    have hnb1 : Nat.ble child.nv veff = false := by
      cases hb : Nat.ble child.nv veff
      · rfl
      · have := Nat.ble_eq.mp hb
        omega
    have hnb2 : Nat.ble child.nv u2 = false := by
      cases hb : Nat.ble child.nv u2
      · rfl
      · have := Nat.ble_eq.mp hb
        omega
    have hne : Nat.beq veff u2 = false := by
      cases hb : Nat.beq veff u2
      · rfl
      · rw [hb] at hne_b
        simp at hne_b
    rw [ite_eq_right (by simp [hnb1, hnb2, hne]),
        pairVScanHoles_some_of_disj hdisj_h 0 0,
        pairVScanFinals_some_of_disj hdisj_f 0 0 0 0 0 0 0 0 0]
    dsimp only
    rwa [hcnt_e, hh_e, hpl_e, hcnt_2, hh_2, hpl_2] at hble

private theorem splitContactsPrune {P : PeelState} {C : List Nat} {holesRest : List (List Nat)}
    {m maxFace fsqP vc hRestGmp vclExc adjVcl : Nat} {vclOk : Bool} {sp : PeelSpec} {nf : List Nat}
    (hm_eq : m = C.length) (hnd : C.Nodup)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1)) (hnv15 : P.nv ≤ 15)
    (hvc_eq : ∀ v < 16, getVCGmp vc v = vCountFinals P v)
    (hh_eq : ∀ v < 16, permBitsGet hRestGmp v = vCountHolesAux v holesRest 0)
    (hnf_bounds : 3 ≤ nf.length ∧ nf.length ≤ 6)
    (hnflen : nf.length = 2 + (specInfo sp.contacts 1 0).2 + sp.pClose) :
    let c0 := natGet C 0
    let c1 := natGet C 1
    let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
    let cInfos := buildCInfoList P.nv vc hRestGmp vclExc adjVcl vclOk (dropFast 2 C)
    child.finals = nf :: P.finals →
    faceSqSum child.finals =
      fsqP + squanderFaceFast (2 + (specInfo sp.contacts 1 0).2 + sp.pClose) →
    (∀ (v hCheck : ℕ), v < P.nv → v ∈ C →
      (vCountHoles child v = hCheck ∨ (1 ≤ hCheck ∧ hCheck ≤ vCountHoles child v)) →
      checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals))
        (faceSqSum child.finals + (if (vclOk && adjBitZero adjVcl v) = true then vclExc else 0))
        (vCountFinals child v) hCheck = true → False) →
    (match sp.contacts with
     | [] => false
     | _ =>
       let fsqk := fsqP + squanderFaceFast (2 + (specInfo sp.contacts 1 0).2 + sp.pClose)
       let effk := effSplitMaxFaceS7 maxFace fsqk
       checkContactsKilledS7A cInfos m sp.pClose (2 + (specInfo sp.contacts 1 0).2 +
         sp.pClose) fsqk effk 1 sp.contacts) = true → False := by
  intro c0 c1 child cInfos hfin hfsq_child hboost_kill hct
  cases hcs_eq : sp.contacts with
  | nil => rw [hcs_eq] at hct; cases hct
  | cons cp0 cs0 =>
    rw [hcs_eq] at hct; dsimp only at hct
    rw [← hcs_eq] at hct
    obtain ⟨pref, ci, p, rest, hsp_eq, hinfo_ok, hck⟩ := checkContactsKilledS7A_exists hct
    have hci_mem : (ci, p) ∈ sp.contacts := by rw [hsp_eq]; simp
    have ⟨hci1, hci_lt⟩ := hcs (ci, p) hci_mem
    have hdrop_len : ci - 2 < (dropFast 2 C).length := by
      rw [dropFast_eq, List.length_drop]; omega
    have hget_drop : natGet (dropFast 2 C) (ci - 2) = natGet C ci := by
      rw [dropFast_eq, natGet_eq_getElem (by rw [List.length_drop]; omega),
          natGet_eq_getElem hci_lt, List.getElem_drop]
      congr 1; omega
    have hinfo_eq := getCInfo_buildCInfoList P.nv vc hRestGmp vclExc adjVcl vclOk (dropFast 2
      C) (ci - 2) hdrop_len
    rw [hget_drop] at hinfo_eq
    dsimp only [cInfos] at hinfo_ok hck
    rw [hinfo_eq] at hinfo_ok hck
    set v := natGet C ci
    have hvlt : v < P.nv := by
      by_cases hlt : Nat.blt v P.nv = true
      · exact Nat.blt_eq.mp hlt
      · rw [ite_eq_right hlt] at hinfo_ok; cases hinfo_ok
    have hvlt_b : Nat.blt v P.nv = true := Nat.blt_eq.mpr hvlt
    rw [ite_eq_left hvlt_b] at hck
    dsimp only at hck
    have hv_memC : v ∈ C := by
      dsimp only [v]; rw [natGet_eq_getElem hci_lt]; exact List.getElem_mem hci_lt
    have hcontact := applyContactsFast_subholes_exact_contact C m P.nv hm_eq hnd sp.pClose
      sp.contacts 1 P.nv [c0, c1] [] (le_refl P.nv) hcs hpw (fun _ h => by cases h)
      ci p (specInfo pref 1 0).1 rest pref hsp_eq rfl hvlt hci1
    have hv_nf : v ∈ nf := by
      have hfeq : nf = appendFast (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.1
          (freshRangeFastAux (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1
            sp.pClose) :=
        (List.cons.inj hfin).1.symm
      rw [hfeq, appendFast_eq]
      exact List.mem_append_left _ hcontact.1
    have hvc_child : vCountFinals child v = addFaceToVCount (2 + (specInfo sp.contacts 1 0).2
      + sp.pClose) (vCountFinals P v) := by
      unfold vCountFinals; rw [hfin, vCountFinals_cons_mem_k hv_nf hnf_bounds.1 hnf_bounds.2,
        hnflen]
    have hh_child : vCountHoles child v = vCountHolesAux v holesRest 0 +
        (if (!(Nat.beq p 0 && Nat.beq ci ((specInfo pref 1 0).1 + 1))) = true then 1 else 0) +
        (if (!(Nat.beq (match rest with | [] => sp.pClose | (_, nextP) :: _ => nextP) 0 &&
          Nat.beq (match rest with | [] => m | (nextCi, _) :: _ => nextCi) (ci + 1))) = true
            then 1 else 0) := by
      have hc2 := hcontact.2
      unfold vCountHoles child applyPeelSpecFastC; dsimp only
      rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append,
        List.length_append, Nat.zero_add]
      cases rest with
      | nil => dsimp only; rw [congrArg ((List.filter (fun h => decide (v ∈ h))
        holesRest).length + ·) hc2]; dsimp only; omega
      | cons nxt _ => rcases nxt with ⟨nextCi, nextP⟩; dsimp only; rw [congrArg ((List.filter
        (fun h => decide (v ∈ h)) holesRest).length + ·) hc2]; dsimp only; omega
    rw [hvc_eq v (by omega), hh_eq v (by omega), ← hfsq_child, ← hvc_child] at hck
    cases rest with
    | nil => exact hboost_kill v _ hvlt hv_memC (Or.inl hh_child) hck
    | cons nxt _ =>
      rcases nxt with ⟨nextCi, nextP⟩
      exact hboost_kill v _ hvlt hv_memC (Or.inl hh_child) hck

private theorem splitBoundaryHoleCounts {P : PeelState} {C : List Nat}
    {holesRest : List (List Nat)} {m : Nat} {sp : PeelSpec}
    (hm_eq : m = C.length) (hm3 : 3 ≤ C.length) (hnd : C.Nodup)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1))
    (hlc : (specInfo sp.contacts 1 0).1 < C.length) :
    let c0 := natGet C 0
    let c1 := natGet C 1
    let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
    (∀ (hopen : Bool),
              hopen = !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) →
              c0 < P.nv →
              vCountHoles child c0 = (if hopen then vCountHolesAux c0 holesRest 0 + 1 else
                vCountHolesAux c0 holesRest 0) ∨
              (1 ≤ (if hopen then vCountHolesAux c0 holesRest 0 + 1
                else vCountHolesAux c0 holesRest 0) ∧
               (if hopen then vCountHolesAux c0 holesRest 0 + 1
                else vCountHolesAux c0 holesRest 0) ≤ vCountHoles child c0)) ∧
    (∀ (hopen : Bool),
              hopen = specC1Open m sp → c1 < P.nv →
              vCountHoles child c1 = (if hopen then vCountHolesAux c1 holesRest 0 + 1 else
                vCountHolesAux c1 holesRest 0) ∨
              (1 ≤ (if hopen then vCountHolesAux c1 holesRest 0 + 1
                else vCountHolesAux c1 holesRest 0) ∧
               (if hopen then vCountHolesAux c1 holesRest 0 + 1
                else vCountHolesAux c1 holesRest 0) ≤ vCountHoles child c1)) := by
  intro c0 c1 child
  have hc0_occ : ∀ (hopen : Bool),
      hopen = !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) →
      c0 < P.nv →
      vCountHoles child c0 = (if hopen then vCountHolesAux c0 holesRest 0 + 1 else
        vCountHolesAux c0 holesRest 0) ∨
      (1 ≤ (if hopen then vCountHolesAux c0 holesRest 0 + 1 else vCountHolesAux c0 holesRest 0)
        ∧
       (if hopen then vCountHolesAux c0 holesRest 0 + 1 else vCountHolesAux c0 holesRest 0) ≤
         vCountHoles child c0) := by
    intro hopen hh hc0lt
    cases hopen with
    | true =>
      right; refine ⟨by simp, ?_⟩
      have hge := applyPeelSpecFastC_c0_hOcc_ge P C m holesRest c0 c1 sp hm_eq (by omega) rfl
        hlc
      dsimp only at hge; rw [← hh] at hge; simpa using hge
    | false =>
      left
      have hcl : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) = true :=
        by
        cases hb : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1))
        · rw [hb] at hh; simp at hh
        · rfl
      simpa using applyPeelSpecFastC_c0_hOcc_eq_of_closed P C m holesRest c0 c1 sp hm_eq (by
        omega) hnd rfl hc0lt hcs hpw hcl
  have hc1_occ : ∀ (hopen : Bool),
      hopen = specC1Open m sp → c1 < P.nv →
      vCountHoles child c1 = (if hopen then vCountHolesAux c1 holesRest 0 + 1 else
        vCountHolesAux c1 holesRest 0) ∨
      (1 ≤ (if hopen then vCountHolesAux c1 holesRest 0 + 1 else vCountHolesAux c1 holesRest 0)
        ∧
       (if hopen then vCountHolesAux c1 holesRest 0 + 1 else vCountHolesAux c1 holesRest 0) ≤
         vCountHoles child c1) := by
    intro hopen hh hc1lt
    cases hopen with
    | true =>
      right; refine ⟨by simp, ?_⟩
      have hge := applyPeelSpecFastC_c1_hOcc_ge P C m holesRest c0 c1 sp hm_eq (by omega) rfl
        (fun ci p rest hcons => by have := hcs (ci, p) (hcons ▸ List.mem_cons_self); omega)
      rw [← hh] at hge; simpa using hge
    | false =>
      left
      simpa using applyPeelSpecFastC_c1_hOcc_eq_of_closed P C m holesRest c0 c1 sp hm_eq hm3 hnd
        rfl hc1lt hcs hpw hh.symm
  exact ⟨hc0_occ, hc1_occ⟩

private theorem splitSoundGeometry {maxFace : ℕ} {P : PeelState} {hi rot vcl : ℕ}
    (hidx : hi < P.holes.length) :
    let h0 := match listGetOpt P.holes hi with | some h => h | none => []
    let C := rotateFast h0 rot
    let m := listLenAux C 0
    let c0 := natGet C 0
    let c1 := natGet C 1
    let holesRest := eraseIdxFast P.holes hi
    let fsqP := (scanFinalsGmpAdj vcl P.finals).1
    let vc := (scanFinalsGmpAdj vcl P.finals).2.1
    let adjVcl := (scanFinalsGmpAdj vcl P.finals).2.2
    let effMaxF := effSplitMaxFaceS7 maxFace fsqP
    let hRestGmp := scanHolesGmp holesRest 0
    ∀ (L : fgraph ℕ) (hL : GoodList L)
      (_ : AllUniq L) (_ : GoodListNodesStatic L hL) (_ : StaticIsRestricted (HL L
        hL))
      (_ : tameTightS7Fgraph L) (_ : ∀ F ∈ L, F.length ≤ maxFace) (φ : ℕ → ℕ) (_ :
          Embeds P L hL φ),
    ∃ (sp : PeelSpec) (φ' : ℕ → ℕ),
      fsqP = faceSqSum P.finals ∧
      (∀ v < 16, getVCGmp vc v = vCountFinals P v) ∧
      (vcl < 16 → ∀ v, adjBitZero adjVcl v = true → ∀ f ∈ P.finals, ¬(vcl ∈ f ∧ v ∈ f)) ∧
      (∀ v < 16, permBitsGet hRestGmp v = vCountHolesAux v holesRest 0) ∧
      P.nv ≤ 15 ∧
      sp ∈ validPeelSpecs effMaxF 15 P C ∧
      Embeds (applyPeelSpecFastC P C m holesRest c0 c1 sp) L hL φ' ∧
      m = C.length ∧ 3 ≤ C.length ∧ C.Nodup ∧
      (∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ ∀ x ∈ f, x < 16) ∧
      (∀ x ∈ C, x < 16) ∧
      (∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length) ∧
      sp.contacts.Pairwise (fun a b => a.1 < b.1) ∧
      (specInfo sp.contacts 1 0).1 < C.length := by
  intro h0 C m c0 c1 holesRest fsqP vc adjVcl effMaxF hRestGmp L hL hUniq hGN hRest ht hmaxF φ hemb
  have hnv15 : P.nv ≤ 15 := embeds_nv_le_15 hemb ht.2.1
  have hfs_props : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ f.Nodup ∧ ∀ x ∈ f, x < 16 := by
    intro f hf
    have hFL := (faceOfFinal_spec hemb hf).1
    have hl := length_faceOfFinal hemb hf
    have h9 := ht.1 _ hFL
    refine ⟨by omega, by omega, hemb.finals_nodup f hf, ?_⟩
    intro x hx
    have := hemb.finals_verts f hf x hx
    omega
  have hscan := scanFinalsGmpAdj_props (vcl := vcl) hfs_props (fun v _ => embeds_vCount_lt_16
    hUniq ht hemb v)
  have hfsq_eq : fsqP = faceSqSum P.finals := hscan.1
  have hhs_props : ∀ h ∈ holesRest, h.Nodup ∧ ∀ x ∈ h, x < 16 := by
    intro h hh
    have hmem := eraseIdxFast_subset P.holes hi h hh
    obtain ⟨_, hnd, _⟩ := hemb.holes_valid h hmem
    exact ⟨List.Nodup.of_map φ hnd, fun x hx => by have := hemb.holes_verts h hmem x hx; omega⟩
  have hh_eq := scanHolesGmp_eq hhs_props (fun v _ =>
    Nat.lt_of_le_of_lt (vCountHolesAux_eraseIdx_le v P.holes hi)
      (embeds_vCountHoles_lt_16 hUniq hGN hRest ht hmaxF hemb v))
  obtain ⟨P', hP'_mem, φ', hemb'⟩ := staticPeel_step_effS7 hUniq hGN hRest ht hmaxF hemb hidx
    (rot := rot)
  have h0_eq : h0 = P.holes.getD hi [] := by
    dsimp only [h0]; rw [listGetOpt_eq, List.getD_eq_getElem?_getD]; cases P.holes[hi]? <;> rfl
  have hC_eq : C = rotateList (P.holes.getD hi []) rot := by
    dsimp only [C]; rw [rotateFast_eq, h0_eq]
  have hm_eq : m = C.length := by dsimp only [m]; rw [listLenAux_eq, Nat.zero_add]
  have h0_mem : h0 ∈ P.holes := by
    rw [h0_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact
      List.getElem_mem hidx
  obtain ⟨hlen_h0, hnd_h0, _⟩ := hemb.holes_valid h0 h0_mem
  rw [List.length_map] at hlen_h0
  have hnd_h0' : h0.Nodup := List.Nodup.of_map φ hnd_h0
  have hC_perm : C.Perm h0 := by
    rw [hC_eq, ← h0_eq]; unfold rotateList
    have hne : (h0.length == 0) = false := by
      cases hh : h0.length
      · omega
      · rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hC_len : C.length = h0.length := hC_perm.length_eq
  have hC_nd : C.Nodup := hC_perm.nodup_iff.mpr hnd_h0'
  have hC_lt : ∀ x ∈ C, x < 16 := fun x hx => by
    have := hemb.holes_verts h0 h0_mem x (hC_perm.subset hx); omega
  unfold staticPeelSuccs at hP'_mem
  rw [← hC_eq, ← hfsq_eq] at hP'_mem
  obtain ⟨sp, hsp_mem, rfl⟩ := List.mem_map.mp hP'_mem
  have happ : applyPeelSpec P hi rot sp = applyPeelSpecFastC P C m holesRest c0 c1 sp :=
    (applyPeelSpecFastC_eq P hi rot sp).symm
  rw [happ] at hemb'
  have ⟨hcs, hpw⟩ := validPeelSpecsAux_contacts_pw hsp_mem
  have hlc := (validPeelSpecsAux_contacts_bounds hsp_mem (by omega)).1
  exact ⟨sp, φ', hfsq_eq, hscan.2.1, hscan.2.2, hh_eq, hnv15, hsp_mem, hemb', hm_eq, by omega,
    hC_nd,
    fun f hf => ⟨(hfs_props f hf).1, (hfs_props f hf).2.1, (hfs_props f hf).2.2.2⟩,
    hC_lt, fun c hc => by have := hcs c hc; omega, hpw, by omega⟩

private theorem splitShrinkStep {P : PeelState} {C : List ℕ} {m effMaxF eCur eNext : ℕ}
    {sp : PeelSpec} {k0c k0o k1c k1o out oK : Bool}
    (hsp : sp ∈ validPeelSpecs eCur 15 P C)
    (hprop : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose = eNext + 1 →
      (((if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
        k0o else k0c) || (if specC1Open m sp then k1o else k1c)) = true → False) ∧
      (oK = true → False) ∧
      (if Nat.ble (eNext + 1) effMaxF = true then
        (if oK = true then (true, true, true, true, true) else (k0c, k0o, k1c, k1o, false))
        else (false, false, false, false, false)) = (k0c, k0o, k1c, k1o, out)) :
    sp ∈ validPeelSpecs
      (if Nat.beq eCur (eNext + 1) && (out || (k0c && k0o) || (k1c && k1o)) then
        eNext else eCur) 15 P C := by
  have hkill_any_k : ∀ {kv : ℕ} (k0c k0o k1c k1o out oK : Bool),
      (((if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) = true then
        k0o else k0c) ||
        (if specC1Open m sp = true then k1o else k1c)) = true → False) →
      (oK = true → False) →
      (if Nat.ble kv effMaxF = true then (if oK = true then (true, true, true, true, true) else
        (k0c, k0o, k1c, k1o, false))
       else (false, false, false, false, false)) = (k0c, k0o, k1c, k1o, out) →
      (out || (k0c && k0o) || (k1c && k1o)) = true → False := by
    intro kv k0c k0o k1c k1o out oK h01_k hoK hp hall
    rcases Bool.or_eq_true_iff.mp hall with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with ho | h0
      · by_cases hke : Nat.ble kv effMaxF = true
        · by_cases hok : oK = true
          · exact hoK hok
          · rw [ite_eq_left hke, ite_eq_right hok] at hp
            have h_out : false = out := (by simpa only [Prod.mk.injEq] using hp :
              _ ∧ _ ∧ _ ∧ _ ∧ false = out).2.2.2.2
            subst h_out
            cases ho
        · rw [ite_eq_right hke] at hp
          have h_out : false = out := (by simpa only [Prod.mk.injEq] using hp : _ ∧ _ ∧ _ ∧ _ ∧
            false = out).2.2.2.2
          subst h_out; cases ho
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h0
        apply h01_k; by_cases hco : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1
          0).1 + 1)) = true <;> simp [hco, ha, hb]
    · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h3
      apply h01_k; cases h1 : specC1Open m sp <;> simp [ha, hb]
  by_cases hcl : (Nat.beq eCur (eNext + 1) && (out || (k0c && k0o) || (k1c && k1o))) = true
  · rw [ite_eq_left hcl]
    obtain ⟨he, ha⟩ := Bool.and_eq_true_iff.mp hcl
    have he' := Nat.eq_of_beq_eq_true he
    have hle := validPeelSpecsAux_len_le hsp
    by_cases hk : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose = eNext + 1
    · exact False.elim (hkill_any_k k0c k0o k1c k1o out oK (hprop hk).1 (hprop hk).2.1 (hprop
      hk).2.2 ha)
    · exact mem_validPeelSpecs_of_le (by omega) hsp (by omega)
  · rw [ite_eq_right hcl]; exact hsp

private def splitBoundaryFlags (maxFace fsqP size offset : ℕ) (outside c0Ok c1Ok : Bool)
    (b0 b1 hRest0 hRest1 : ℕ) (cnt0 cnt1 : VCountP) : Bool × Bool × Bool × Bool × Bool :=
  if Nat.ble size (effSplitMaxFaceS7 maxFace fsqP) then
    if outside then (true, true, true, true, true)
    else
      let fsq := fsqP + offset
      let eff := effSplitMaxFaceS7 maxFace fsq
      (c0Ok && checkPruneKnownS7 eff (fsq + b0) cnt0 hRest0,
       c0Ok && checkPruneKnownS7 eff (fsq + b0) cnt0 (hRest0 + 1),
       c1Ok && checkPruneKnownS7 eff (fsq + b1) cnt1 hRest1,
       c1Ok && checkPruneKnownS7 eff (fsq + b1) cnt1 (hRest1 + 1), false)
  else (false, false, false, false, false)

private theorem splitBoundaryFlags_eq (maxFace fsqP size offset : ℕ)
    (outside c0Ok c1Ok : Bool) (b0 b1 hRest0 hRest1 : ℕ) (cnt0 cnt1 : VCountP) :
    let flags := splitBoundaryFlags maxFace fsqP size offset outside c0Ok c1Ok b0 b1
      hRest0 hRest1 cnt0 cnt1
    (if Nat.ble size (effSplitMaxFaceS7 maxFace fsqP) = true then
      if outside = true then (true, true, true, true, true)
      else (flags.1, flags.2.1, flags.2.2.1, flags.2.2.2.1, false)
      else (false, false, false, false, false)) = flags := by
  cases heff : Nat.ble size (effSplitMaxFaceS7 maxFace fsqP) <;>
    cases outside <;> simp only [splitBoundaryFlags, heff, ↓reduceIte, Bool.false_eq_true]

/-- The boundary prune test cannot succeed for a specification whose child embeds: a kill at `c0` or
`c1` contradicts `hboost_kill`. -/
private theorem splitBoundaryPrune_absurd {P : PeelState} {C : List ℕ} {holesRest : List (List ℕ)}
    {m maxFace fsqP hRestGmp vclExc adjVcl : ℕ} {vclOk : Bool} {sp : PeelSpec}
    (outside : ℕ → Bool) (hnv15 : P.nv ≤ 15)
    (hh_eq : ∀ v < 16, permBitsGet hRestGmp v = vCountHolesAux v holesRest 0) :
    let c0 : ℕ := natGet C 0
    let c1 : ℕ := natGet C 1
    let child : PeelState := applyPeelSpecFastC P C m holesRest c0 c1 sp
    ∀ (_hout_absurd : outside (2 + (specInfo sp.contacts 1 0).2 + sp.pClose) = true → False),
    ∀ (_hboost_kill : ∀ (v hCheck : ℕ),
          v < P.nv →
            v ∈ C →
              vCountHoles child v = hCheck ∨ 1 ≤ hCheck ∧ hCheck ≤ vCountHoles child v →
                checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals))
                      (faceSqSum child.finals +
                        if (vclOk && adjBitZero adjVcl v) = true then vclExc else 0)
                      (vCountFinals child v) hCheck =
                    true →
                  False),
    let c0Ok : Bool := c0.blt P.nv
    let c1Ok : Bool := c1.blt P.nv
    let hRest0 : ℕ := permBitsGet hRestGmp c0
    let hRest1 : ℕ := permBitsGet hRestGmp c1
    let b0 : ℕ := if (vclOk && adjBitZero adjVcl c0) = true then vclExc else 0
    let b1 : ℕ := if (vclOk && adjBitZero adjVcl c1) = true then vclExc else 0
    ∀ (_hc0_memC : c0 ∈ C),
    ∀ (_hc1_memC : c1 ∈ C),
    ∀ (_hc0_occ : ∀ (hopen : Bool),
          hopen = !(sp.pClose.beq 0 && m.beq ((specInfo sp.contacts 1 0).1 + 1)) →
            natGet C 0 < P.nv →
              (vCountHoles
                    (applyPeelSpecFastC P C m holesRest (natGet C 0) (natGet C 1) sp)
                    (natGet C 0) =
                  if hopen = true then vCountHolesAux (natGet C 0) holesRest 0 + 1
                  else vCountHolesAux (natGet C 0) holesRest 0) ∨
                (1 ≤
                    if hopen = true then vCountHolesAux (natGet C 0) holesRest 0 + 1
                    else vCountHolesAux (natGet C 0) holesRest 0) ∧
                  (if hopen = true then vCountHolesAux (natGet C 0) holesRest 0 + 1
                    else vCountHolesAux (natGet C 0) holesRest 0) ≤
                    vCountHoles
                      (applyPeelSpecFastC P C m holesRest (natGet C 0) (natGet C 1) sp)
                      (natGet C 0)),
    ∀ (_hc1_occ : ∀ (hopen : Bool),
          hopen = specC1Open m sp →
            natGet C 1 < P.nv →
              (vCountHoles
                    (applyPeelSpecFastC P C m holesRest (natGet C 0) (natGet C 1) sp)
                    (natGet C 1) =
                  if hopen = true then vCountHolesAux (natGet C 1) holesRest 0 + 1
                  else vCountHolesAux (natGet C 1) holesRest 0) ∨
                (1 ≤
                    if hopen = true then vCountHolesAux (natGet C 1) holesRest 0 + 1
                    else vCountHolesAux (natGet C 1) holesRest 0) ∧
                  (if hopen = true then vCountHolesAux (natGet C 1) holesRest 0 + 1
                    else vCountHolesAux (natGet C 1) holesRest 0) ≤
                    vCountHoles
                      (applyPeelSpecFastC P C m holesRest (natGet C 0) (natGet C 1) sp)
                      (natGet C 1)),
    ∀ (foff : ℕ) (vc0 vc1 : VCountP) (heff_ok k0c k0o k1c k1o out : Bool),
      (if heff_ok = true then
            if outside (2 + (specInfo sp.contacts 1 0).2 + sp.pClose) = true then
              (true, true, true, true, true)
            else
              (c0Ok &&
                  checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff + b0)
                    vc0 hRest0,
                c0Ok &&
                  checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff + b0)
                    vc0 (hRest0 + 1),
                c1Ok &&
                  checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff + b1)
                    vc1 hRest1,
                c1Ok &&
                  checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff + b1)
                    vc1 (hRest1 + 1),
                false)
          else (false, false, false, false, false)) =
          (k0c, k0o, k1c, k1o, out) →
        faceSqSum child.finals = fsqP + foff →
          (c0Ok = true → vCountFinals child c0 = vc0) →
            (c1Ok = true → vCountFinals child c1 = vc1) →
              ((if
                        (!decide
                              ((sp.pClose.beq 0 && m.beq ((specInfo sp.contacts 1 0).1 + 1)) =
                                true)) =
                          true then
                      k0o
                    else k0c) ||
                    if specC1Open m sp = true then k1o else k1c) =
                  true →
                False := by
  intro c0 c1 child hout_absurd hboost_kill c0Ok c1Ok hRest0 hRest1 b0 b1 hc0_memC hc1_memC hc0_occ
    hc1_occ foff vc0 vc1 heff_ok k0c k0o k1c k1o out hp_eq hfsq_k hvc0_k hvc1_k h01_k
  by_cases he : heff_ok = true
  · by_cases ho : outside (2 + (specInfo sp.contacts 1 0).2 + sp.pClose) = true
    · exact hout_absurd ho
    · rw [ite_eq_left he, ite_eq_right ho] at hp_eq
      obtain ⟨hk0c, hk0o, hk1c, hk1o, _⟩ := (by simpa only [Prod.mk.injEq] using hp_eq :
        (c0Ok && checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff +
          b0) vc0 hRest0) = k0c ∧
        (c0Ok && checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff +
          b0) vc0 (hRest0 + 1)) = k0o ∧
        (c1Ok && checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff +
          b1) vc1 hRest1) = k1c ∧
        (c1Ok && checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff +
          b1) vc1 (hRest1 + 1)) = k1o ∧
        false = out)
      subst hk0c; subst hk0o; subst hk1c; subst hk1o
      rcases Bool.or_eq_true_iff.mp h01_k with h0' | h1'
      · by_cases hc0b : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 +
        1)) = true
        · simp only [hc0b, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] at h0'
          obtain ⟨hc0lt_b, hck⟩ := Bool.and_eq_true_iff.mp h0'
          have hc0lt := Nat.blt_eq.mp hc0lt_b
          have hocc := hc0_occ false (by simp [hc0b]) hc0lt
          dsimp only [hRest0] at hck
          rw [hh_eq c0 (by omega)] at hck
          apply hboost_kill c0 _ hc0lt hc0_memC
          · simpa only [Bool.false_eq_true, ↓reduceIte] using hocc
          · rwa [hfsq_k, hvc0_k hc0lt_b]
        · have hc0f := Bool.eq_false_iff.mpr hc0b
          rw [hc0f] at h0'
          obtain ⟨hc0lt_b, hck⟩ := Bool.and_eq_true_iff.mp h0'
          have hc0lt := Nat.blt_eq.mp hc0lt_b
          have hocc := hc0_occ true (by simp [hc0f]) hc0lt
          dsimp only [hRest0] at hck
          rw [hh_eq c0 (by omega)] at hck
          apply hboost_kill c0 _ hc0lt hc0_memC
          · simpa only [↓reduceIte] using hocc
          · rwa [hfsq_k, hvc0_k hc0lt_b]
      · cases hc1o : specC1Open m sp <;> rw [hc1o] at h1'
        all_goals
          simp only [Bool.false_eq_true, ↓reduceIte] at h1'
          obtain ⟨hc1lt_b, hck⟩ := Bool.and_eq_true_iff.mp h1'
          have hc1lt := Nat.blt_eq.mp hc1lt_b
          have hocc := hc1_occ _ hc1o.symm hc1lt
          dsimp only [hRest1] at hck
          rw [hh_eq c1 (by omega)] at hck
          apply hboost_kill c1 _ hc1lt hc1_memC
          · simpa only [Bool.false_eq_true, ↓reduceIte] using hocc
          · rwa [hfsq_k, hvc1_k hc1lt_b]
  · rw [ite_eq_right he] at hp_eq
    obtain ⟨hk0c, hk0o, hk1c, hk1o, _⟩ := (by simpa only [Prod.mk.injEq] using hp_eq :
      false = k0c ∧ false = k0o ∧ false = k1c ∧ false = k1o ∧ false = out)
    subst hk0c; subst hk0o; subst hk1c; subst hk1o; simp at h01_k

private theorem splitBoundaryPrune {P : PeelState} {C : List Nat} {holesRest : List (List Nat)}
    {m maxFace fsqP vc hRestGmp vclExc adjVcl : Nat} {vclOk : Bool}
    {sp : PeelSpec} {nf : List Nat} (outside : Nat → Bool)
    (hm_eq : m = C.length) (hm3 : 3 ≤ C.length) (hnd : C.Nodup)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1))
    (hlc : (specInfo sp.contacts 1 0).1 < C.length) (hnv15 : P.nv ≤ 15)
    (hvc_eq : ∀ v < 16, getVCGmp vc v = vCountFinals P v)
    (hh_eq : ∀ v < 16, permBitsGet hRestGmp v = vCountHolesAux v holesRest 0)
    (hnf_bounds : 3 ≤ nf.length ∧ nf.length ≤ 6)
    (hnflen : nf.length = 2 + (specInfo sp.contacts 1 0).2 + sp.pClose) :
    let c0 := natGet C 0
    let c1 := natGet C 1
    let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
    child.finals = nf :: P.finals →
    c0 ∈ nf → c1 ∈ nf →
    faceSqSum child.finals =
      fsqP + squanderFaceFast (2 + (specInfo sp.contacts 1 0).2 + sp.pClose) →
    (outside (2 + (specInfo sp.contacts 1 0).2 + sp.pClose) = true → False) →
    (∀ (v hCheck : ℕ), v < P.nv → v ∈ C →
      (vCountHoles child v = hCheck ∨ (1 ≤ hCheck ∧ hCheck ≤ vCountHoles child v)) →
      checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (faceSqSum child.finals))
        (faceSqSum child.finals + (if (vclOk && adjBitZero adjVcl v) = true then vclExc else 0))
        (vCountFinals child v) hCheck = true → False) →
    let effMaxF := effSplitMaxFaceS7 maxFace fsqP
    let c0Ok := Nat.blt c0 P.nv
    let c1Ok := Nat.blt c1 P.nv
    let cnt0 := getVCGmp vc c0
    let cnt1 := getVCGmp vc c1
    let hRest0 := permBitsGet hRestGmp c0
    let hRest1 := permBitsGet hRestGmp c1
    let b0 := if (vclOk && adjBitZero adjVcl c0) = true then vclExc else 0
    let b1 := if (vclOk && adjBitZero adjVcl c1) = true then vclExc else 0
    let k3_0c := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
      cnt0.r6⟩ hRest0
    let k3_0o := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
      cnt0.r6⟩ (hRest0 + 1)
    let k3_1c := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
      cnt1.r6⟩ hRest1
    let k3_1o := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
      cnt1.r6⟩ (hRest1 + 1)
    let p4 := splitBoundaryFlags maxFace fsqP 4 2058 (outside 4)
      c0Ok c1Ok b0 b1 hRest0 hRest1
      ⟨cnt0.t, cnt0.q + 1, cnt0.r5, cnt0.r6⟩ ⟨cnt1.t, cnt1.q + 1, cnt1.r5, cnt1.r6⟩
    let k4_0c := p4.1
    let k4_0o := p4.2.1
    let k4_1c := p4.2.2.1
    let k4_1o := p4.2.2.2.1
    let p5 := splitBoundaryFlags maxFace fsqP 5 4819 (outside 5)
      c0Ok c1Ok b0 b1 hRest0 hRest1
      ⟨cnt0.t, cnt0.q, cnt0.r5 + 1, cnt0.r6⟩ ⟨cnt1.t, cnt1.q, cnt1.r5 + 1, cnt1.r6⟩
    let k5_0c := p5.1
    let k5_0o := p5.2.1
    let k5_1c := p5.2.2.1
    let k5_1o := p5.2.2.2.1
    let p6 := splitBoundaryFlags maxFace fsqP 6 7120 (outside 6)
      c0Ok c1Ok b0 b1 hRest0 hRest1
      ⟨cnt0.t, cnt0.q, cnt0.r5, cnt0.r6 + 1⟩ ⟨cnt1.t, cnt1.q, cnt1.r5, cnt1.r6 + 1⟩
    let k6_0c := p6.1
    let k6_0o := p6.2.1
    let k6_1c := p6.2.2.1
    let k6_1o := p6.2.2.2.1
    (match 2 + (specInfo sp.contacts 1 0).2 + sp.pClose with
     | 3 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
       k3_0o else k3_0c) || (if specC1Open m sp then k3_1o else k3_1c)
     | 4 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
       k4_0o else k4_0c) || (if specC1Open m sp then k4_1o else k4_1c)
     | 5 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
       k5_0o else k5_0c) || (if specC1Open m sp then k5_1o else k5_1c)
     | 6 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
       k6_0o else k6_0c) || (if specC1Open m sp then k6_1o else k6_1c)
     | _ => false) = true → False := by
  intro c0 c1 child hfin hc0_nf hc1_nf hfsq_child hout_absurd hboost_kill
    effMaxF c0Ok c1Ok cnt0 cnt1 hRest0 hRest1 b0 b1 k3_0c k3_0o k3_1c k3_1o
    p4 k4_0c k4_0o k4_1c k4_1o p5 k5_0c k5_0o k5_1c k5_1o p6 k6_0c k6_0o k6_1c k6_1o
  have hc0_memC : c0 ∈ C := by
    change natGet C 0 ∈ C
    rw [natGet_eq_getElem (by omega)]
    exact List.getElem_mem _
  have hc1_memC : c1 ∈ C := by
    change natGet C 1 ∈ C
    rw [natGet_eq_getElem (by omega)]
    exact List.getElem_mem _
  obtain ⟨hc0_occ, hc1_occ⟩ := splitBoundaryHoleCounts (P := P) (holesRest := holesRest)
    hm_eq hm3 hnd hcs hpw hlc
  intro h01
  have hvc0_eq : vCountFinals child c0 = addFaceToVCount (2 + (specInfo sp.contacts 1 0).2 +
    sp.pClose) (vCountFinals P c0) := by
    unfold vCountFinals; rw [hfin, vCountFinals_cons_mem_k hc0_nf hnf_bounds.1 hnf_bounds.2,
      hnflen]
  have hvc1_eq : vCountFinals child c1 = addFaceToVCount (2 + (specInfo sp.contacts 1 0).2 +
    sp.pClose) (vCountFinals P c1) := by
    unfold vCountFinals; rw [hfin, vCountFinals_cons_mem_k hc1_nf hnf_bounds.1 hnf_bounds.2,
      hnflen]
  have hk_abs : ∀ (foff : ℕ) (vc0 vc1 : VCountP) (heff_ok : Bool)
      (k0c k0o k1c k1o out : Bool)
      (hp_eq : (if heff_ok = true then
          (if outside (2 + (specInfo sp.contacts 1 0).2 + sp.pClose) = true then
            (true, true, true, true,
            true)
        else (c0Ok && checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff
          + b0) vc0 hRest0,
              c0Ok && checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff
                + b0) vc0 (hRest0 + 1),
              c1Ok && checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff
                + b1) vc1 hRest1,
              c1Ok && checkPruneKnownS7 (effSplitMaxFaceS7 maxFace (fsqP + foff)) (fsqP + foff
                + b1) vc1 (hRest1 + 1), false))
        else (false, false, false, false, false)) = (k0c, k0o, k1c, k1o, out))
      (hfsq_k : faceSqSum child.finals = fsqP + foff)
      (hvc0_k : c0Ok = true → vCountFinals child c0 = vc0) (hvc1_k : c1Ok = true →
        vCountFinals child c1 = vc1)
      (h01_k : ((if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) =
        true then k0o else k0c) ||
        (if specC1Open m sp = true then k1o else k1c)) = true), False := by
    exact splitBoundaryPrune_absurd outside hnv15 hh_eq hout_absurd hboost_kill hc0_memC
      hc1_memC hc0_occ hc1_occ
  generalize hk_eq : 2 + (specInfo sp.contacts 1 0).2
    + sp.pClose = k at h01 hfsq_child hvc0_eq hvc1_eq hout_absurd hk_abs
  match k with
  | 3 =>
    have hfsq3 : faceSqSum child.finals = fsqP := by simpa [squanderFaceFast] using hfsq_child
    rcases Bool.or_eq_true_iff.mp h01 with h0' | h1'
    · cases hc0o : !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1))
          <;> rw [hc0o] at h0'
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte] at h0'
        obtain ⟨hc0lt_b, hck⟩ := Bool.and_eq_true_iff.mp h0'
        have hc0lt := Nat.blt_eq.mp hc0lt_b
        have hocc := hc0_occ _ hc0o.symm hc0lt
        dsimp only [hRest0, cnt0] at hck
        rw [hh_eq c0 (by omega), hvc_eq c0 (by omega)] at hck
        apply hboost_kill c0 _ hc0lt hc0_memC
        · simpa only [Bool.false_eq_true, ↓reduceIte] using hocc
        · rwa [hfsq3, hvc0_eq]
    · cases hc1o : specC1Open m sp <;> rw [hc1o] at h1'
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte] at h1'
        obtain ⟨hc1lt_b, hck⟩ := Bool.and_eq_true_iff.mp h1'
        have hc1lt := Nat.blt_eq.mp hc1lt_b
        have hocc := hc1_occ _ hc1o.symm hc1lt
        dsimp only [hRest1, cnt1] at hck
        rw [hh_eq c1 (by omega), hvc_eq c1 (by omega)] at hck
        apply hboost_kill c1 _ hc1lt hc1_memC
        · simpa only [Bool.false_eq_true, ↓reduceIte] using hocc
        · rwa [hfsq3, hvc1_eq]
  | 4 =>
    refine hk_abs 2058 ⟨cnt0.t, cnt0.q + 1, cnt0.r5, cnt0.r6⟩
      ⟨cnt1.t, cnt1.q + 1, cnt1.r5, cnt1.r6⟩ (Nat.ble 4 effMaxF)
      k4_0c k4_0o k4_1c k4_1o p4.2.2.2.2 rfl ?_ ?_ ?_ h01
    · simpa [squanderFaceFast] using hfsq_child
    · intro hc0
      have := Nat.blt_eq.mp hc0
      dsimp only [cnt0]
      rw [hvc0_eq, ← hvc_eq c0 (by omega)]
      rfl
    · intro hc1
      have := Nat.blt_eq.mp hc1
      dsimp only [cnt1]
      rw [hvc1_eq, ← hvc_eq c1 (by omega)]
      rfl
  | 5 =>
    refine hk_abs 4819 ⟨cnt0.t, cnt0.q, cnt0.r5 + 1, cnt0.r6⟩
      ⟨cnt1.t, cnt1.q, cnt1.r5 + 1, cnt1.r6⟩ (Nat.ble 5 effMaxF)
      k5_0c k5_0o k5_1c k5_1o p5.2.2.2.2 rfl ?_ ?_ ?_ h01
    · simpa [squanderFaceFast] using hfsq_child
    · intro hc0
      have := Nat.blt_eq.mp hc0
      dsimp only [cnt0]
      rw [hvc0_eq, ← hvc_eq c0 (by omega)]
      rfl
    · intro hc1
      have := Nat.blt_eq.mp hc1
      dsimp only [cnt1]
      rw [hvc1_eq, ← hvc_eq c1 (by omega)]
      rfl
  | 6 =>
    refine hk_abs 7120 ⟨cnt0.t, cnt0.q, cnt0.r5, cnt0.r6 + 1⟩
      ⟨cnt1.t, cnt1.q, cnt1.r5, cnt1.r6 + 1⟩ (Nat.ble 6 effMaxF)
      k6_0c k6_0o k6_1c k6_1o p6.2.2.2.2 rfl ?_ ?_ ?_ h01
    · simpa [squanderFaceFast] using hfsq_child
    · intro hc0
      have := Nat.blt_eq.mp hc0
      dsimp only [cnt0]
      rw [hvc0_eq, ← hvc_eq c0 (by omega)]
      rfl
    · intro hc1
      have := Nat.blt_eq.mp hc1
      dsimp only [cnt1]
      rw [hvc1_eq, ← hvc_eq c1 (by omega)]
      rfl
  | 0 | 1 | 2 | _ + 7 => cases h01

private theorem splitPrunes (maxFace : ℕ) (P : PeelState) (C : List Nat)
    (holesRest : List (List Nat))
    (m fsqP vc adjVcl hRestGmp vcl veff veff2 : ℕ) :
    let c0 := natGet C 0
    let c1 := natGet C 1
    let effMaxF := effSplitMaxFaceS7 maxFace fsqP
    let vclOk := Nat.blt vcl P.nv && !natContains vcl C && Nat.beq (permBitsGet hRestGmp vcl) 0
    let vclExc := if vclOk = true then
        let cv := getVCGmp vc vcl
        squanderVertexS7Exact cv.t cv.q cv.r5 cv.r6 - placedFaceSq cv
      else 0
    let veffOk := Nat.blt veff P.nv && !natContains veff C
    let veffCnt := if veffOk = true then getVCGmp vc veff else ⟨0, 0, 0, 0⟩
    let veffH := if veffOk = true then permBitsGet hRestGmp veff else 0
    let veffPl := if veffOk = true then placedFaceSq veffCnt else 0
    let u2 := veff2 - 1
    let pairOk := if Nat.beq veff2 0 = true then false
      else veffOk && Nat.blt u2 P.nv && !Nat.beq veff u2 && !natContains u2 C &&
           noListContainsBoth veff u2 P.finals && noListContainsBoth veff u2 holesRest
    let veff2Cnt := if pairOk = true then getVCGmp vc u2 else ⟨0, 0, 0, 0⟩
    let veff2H := if pairOk = true then permBitsGet hRestGmp u2 else 0
    let veff2Pl := if pairOk = true then placedFaceSq veff2Cnt else 0
    let c0Ok := Nat.blt c0 P.nv
    let c1Ok := Nat.blt c1 P.nv
    let cnt0 := getVCGmp vc c0
    let cnt1 := getVCGmp vc c1
    let hRest0 := permBitsGet hRestGmp c0
    let hRest1 := permBitsGet hRestGmp c1
    let b0 := if (vclOk && adjBitZero adjVcl c0) = true then vclExc else 0
    let b1 := if (vclOk && adjBitZero adjVcl c1) = true then vclExc else 0
    let k3_0c := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
      cnt0.r6⟩ hRest0
    let k3_0o := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
      cnt0.r6⟩ (hRest0 + 1)
    let k3_1c := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
      cnt1.r6⟩ hRest1
    let k3_1o := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
      cnt1.r6⟩ (hRest1 + 1)
    let oK4 := outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt
      veff2H veff2Pl 4
    let oK5 := outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt
      veff2H veff2Pl 5
    let oK6 := outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt
      veff2H veff2Pl 6
    let p4 := splitBoundaryFlags maxFace fsqP 4 2058 oK4 c0Ok c1Ok b0 b1 hRest0 hRest1
      ⟨cnt0.t, cnt0.q + 1, cnt0.r5, cnt0.r6⟩ ⟨cnt1.t, cnt1.q + 1, cnt1.r5, cnt1.r6⟩
    let k4_0c := p4.1
    let k4_0o := p4.2.1
    let k4_1c := p4.2.2.1
    let k4_1o := p4.2.2.2.1
    let p5 := splitBoundaryFlags maxFace fsqP 5 4819 oK5 c0Ok c1Ok b0 b1 hRest0 hRest1
      ⟨cnt0.t, cnt0.q, cnt0.r5 + 1, cnt0.r6⟩ ⟨cnt1.t, cnt1.q, cnt1.r5 + 1, cnt1.r6⟩
    let k5_0c := p5.1
    let k5_0o := p5.2.1
    let k5_1c := p5.2.2.1
    let k5_1o := p5.2.2.2.1
    let p6 := splitBoundaryFlags maxFace fsqP 6 7120 oK6 c0Ok c1Ok b0 b1 hRest0 hRest1
      ⟨cnt0.t, cnt0.q, cnt0.r5, cnt0.r6 + 1⟩ ⟨cnt1.t, cnt1.q, cnt1.r5, cnt1.r6 + 1⟩
    let k6_0c := p6.1
    let k6_0o := p6.2.1
    let k6_1c := p6.2.2.1
    let k6_1o := p6.2.2.2.1
    let cInfos := buildCInfoList P.nv vc hRestGmp vclExc adjVcl vclOk (dropFast 2 C)
    ∀ {L : fgraph ℕ} {hL : GoodList L}
        (_ : AllUniq L) (_ : GoodListNodesStatic L hL) (_ : StaticIsRestricted (HL L hL))
        (_ : tameTightS7Fgraph L) (_ : ∀ F ∈ L, F.length ≤ maxFace) {φ' : ℕ → ℕ} {sp :
            PeelSpec},
        fsqP = faceSqSum P.finals →
        (∀ v < 16, getVCGmp vc v = vCountFinals P v) →
        (vcl < 16 → ∀ v, adjBitZero adjVcl v = true → ∀ f ∈ P.finals, ¬(vcl ∈ f ∧ v ∈ f)) →
        (∀ v < 16, permBitsGet hRestGmp v = vCountHolesAux v holesRest 0) →
        P.nv ≤ 15 → m = C.length → 3 ≤ C.length → C.Nodup →
        (∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length) →
        sp.contacts.Pairwise (fun a b => a.1 < b.1) →
        (specInfo sp.contacts 1 0).1 < C.length →
        Embeds (applyPeelSpecFastC P C m holesRest c0 c1 sp) L hL φ' →
        let k := 2 + (specInfo sp.contacts 1 0).2 + sp.pClose
        let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1))
        let c1Open := specC1Open m sp
        (outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H
          veff2Pl k = true → False) ∧
        ((match k with
          | 3 => (if c0Open then k3_0o else k3_0c) || (if c1Open then k3_1o else k3_1c)
          | 4 => (if c0Open then k4_0o else k4_0c) || (if c1Open then k4_1o else k4_1c)
          | 5 => (if c0Open then k5_0o else k5_0c) || (if c1Open then k5_1o else k5_1c)
          | 6 => (if c0Open then k6_0o else k6_0c) || (if c1Open then k6_1o else k6_1c)
          | _ => false) = true → False) ∧
        ((match sp.contacts with
          | [] => false
          | _ =>
            let fsqk := fsqP + squanderFaceFast k
            let effk := effSplitMaxFaceS7 maxFace fsqk
            checkContactsKilledS7A cInfos m sp.pClose k fsqk effk 1 sp.contacts) =
            true → False) := by
  intro c0 c1 effMaxF vclOk vclExc veffOk veffCnt veffH veffPl u2 pairOk veff2Cnt veff2H veff2Pl
    c0Ok c1Ok cnt0 cnt1 hRest0 hRest1 b0 b1 k3_0c k3_0o k3_1c k3_1o
    oK4 oK5 oK6 p4 k4_0c k4_0o k4_1c k4_1o p5 k5_0c k5_0o k5_1c k5_1o
    p6 k6_0c k6_0o k6_1c k6_1o cInfos
    L hL hUniq hGN hRest ht hmaxF φ' sp hfsq_eq hvc_eq hadj_sound hh_eq hnv15 hm_eq hm3 hnd
    hcs hpw hlc hemb'
  set child := applyPeelSpecFastC P C m holesRest c0 c1 sp
  obtain ⟨nf, hfin, hnflen, hc0_nf, hc1_nf⟩ := applyPeelSpecFastC_newFace_props P C m holesRest
    c0 c1 sp
  have hFL := (faceOfFinal_spec hemb' (by rw [hfin]; exact List.mem_cons_self)).1
  have hnf_le := length_faceOfFinal hemb' (by rw [hfin]; exact List.mem_cons_self)
  have h9 := ht.1 _ hFL
  have hnf_bounds : 3 ≤ nf.length ∧ nf.length ≤ 6 := ⟨by omega, by omega⟩
  have hnv_le : P.nv ≤ child.nv := by
    have haux : ∀ (cs : List (ℕ × ℕ)) (lc nv : ℕ) (fa : List ℕ) (ha : List (List ℕ)),
        nv ≤ (applyContactsFast C cs lc nv fa ha).2.1 := by
      intro cs; induction cs with
      | nil => intro _ _ _ _; exact le_refl _
      | cons cp rest ih =>
        intro lc nv fa ha; rcases cp with ⟨ci, p⟩
        simp only [applyContactsFast]
        exact Nat.le_trans (Nat.le_add_right nv p) (ih ci (nv + p) _ _)
    have := haux sp.contacts 1 P.nv [c0, c1] []
    change P.nv ≤ (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 + sp.pClose
    omega
  have hfsq_child : faceSqSum child.finals = fsqP + squanderFaceFast (2 + (specInfo sp.contacts
    1 0).2 + sp.pClose) := by
    rw [hfin, faceSqSum_cons_eq, hnflen, hfsq_eq]
  have hvcl_props : vclOk = true → vcl < P.nv ∧ vcl ∉ C ∧ vCountHoles child vcl = 0 ∧
      vclExc = squanderVertexS7Exact (vCountFinals child vcl).t (vCountFinals child vcl).q
        (vCountFinals child vcl).r5 (vCountFinals child vcl).r6 - placedFaceSq (vCountFinals
          child vcl) ∧
      (∀ h ∈ child.holes, ¬(vcl ∈ h)) ∧ (∀ f ∈ child.finals, vcl ∈ f → f ∈ P.finals) := fun
        hvcl_ok => by
    have hp := Bool.and_eq_true_iff.mp hvcl_ok; have hp1 := Bool.and_eq_true_iff.mp hp.1
    have hlt : vcl < P.nv := Nat.blt_eq.mp hp1.1
    have hnotC : vcl ∉ C := fun hm => by
      have := (natContains_eq vcl C).mpr hm
      rw [this] at hp1
      simp at hp1
    have hh0 : vCountHolesAux vcl holesRest 0 = 0 := by
      rw [← hh_eq vcl (by omega)]
      exact Nat.eq_of_beq_eq_true hp.2
    have hinv_v := applyPeelSpecFastC_nonC_inv P C m holesRest c0 c1 sp hm_eq hm3 rfl rfl hcs
      hpw hlc hlt hnotC
    have hhchild : vCountHoles child vcl = 0 := hinv_v.2.2.1.trans hh0
    refine ⟨hlt, hnotC, hhchild, ?_, ?_, fun f hf hvf => ?_⟩
    · dsimp only [vclExc]; rw [ite_eq_left hvcl_ok, hvc_eq vcl (by omega), hinv_v.2.1]
    · intro h hh hvh; rcases hinv_v.2.2.2 h hh with hhr | hnot
      · have h0' : (holesRest.filter fun x => decide (vcl ∈ x)).length = 0 := by
          rw [vCountHolesAux_eq, Nat.zero_add] at hh0
          exact hh0
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0'; exact h0' h hhr
          (decide_eq_true hvh)
      · exact hnot hvh
    · rw [hfin] at hf
      rcases List.mem_cons.mp hf with rfl | hfp
      · exact False.elim (hinv_v.1 _ hfin hvf)
      · exact hfp
  have hboost_kill := splitBoostedVertexPrunes hUniq hGN hRest ht hmaxF hemb' hnv_le hnv15
    hadj_sound hvcl_props
  have hveff_props : veffOk = true → veff < P.nv ∧ veff ∉ C ∧ veffCnt = vCountFinals child veff
    ∧
      veffH = vCountHoles child veff ∧ veffPl = placedFaceSq (vCountFinals child veff) ∧
      (∀ f ∈ child.finals, veff ∈ f → f ∈ P.finals) ∧ (∀ h ∈ child.holes, veff ∈ h → h ∈
        holesRest) := fun hve => by
    obtain ⟨hlt_b, hnc_b⟩ := Bool.and_eq_true_iff.mp hve
    have hlt : veff < P.nv := Nat.blt_eq.mp hlt_b
    have hnotC : veff ∉ C := fun hm => by
      have hm' := (natContains_eq veff C).mpr hm
      rw [hm'] at hnc_b
      simp at hnc_b
    have hinv_e := applyPeelSpecFastC_nonC_inv P C m holesRest c0 c1 sp hm_eq hm3 rfl rfl hcs
      hpw hlc hlt hnotC
    have hce : veffCnt = vCountFinals child veff := by dsimp only [veffCnt]; rw [ite_eq_left
      hve, hvc_eq veff (by omega), hinv_e.2.1]
    refine ⟨hlt, hnotC, hce, by dsimp only [veffH]; rw [ite_eq_left hve, hh_eq veff (by omega),
      hinv_e.2.2.1],
      by dsimp only [veffPl]; rw [ite_eq_left hve, hce], fun f hf hef => ?_, fun h hh heh => ?_⟩
    · rw [hfin] at hf
      rcases List.mem_cons.mp hf with rfl | hfp
      · exact False.elim (hinv_e.1 _ hfin hef)
      · exact hfp
    · rcases hinv_e.2.2.2 h hh with hhr | hnot
      · exact hhr
      · exact False.elim (hnot heh)
  have hout_absurd := splitOutsidePrunes (veff2 := veff2) hUniq hGN hRest ht hmaxF hvc_eq
    hh_eq hnv15 hm_eq hm3 hcs hpw hlc hemb' hnv_le hfsq_child hvcl_props hveff_props
  have h01_absurd := splitBoundaryPrune
    (outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl
      pairOk veff2Cnt veff2H veff2Pl)
    hm_eq hm3 hnd hcs hpw hlc hnv15 hvc_eq hh_eq hnf_bounds hnflen hfin hc0_nf hc1_nf
    hfsq_child hout_absurd hboost_kill
  have hct_absurd := splitContactsPrune hm_eq hnd hcs hpw hnv15 hvc_eq hh_eq hnf_bounds
    hnflen hfin hfsq_child hboost_kill
  exact ⟨hout_absurd, h01_absurd, hct_absurd⟩

private theorem splitChildVertexCount {child : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hUniq : AllUniq L) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hemb : Embeds child L hL φ) :
    (match child.holes with
     | [] => Nat.blt child.nv 13 || Nat.blt 15 child.nv
     | _ => false) = false := by
  cases hholes : child.holes with
  | cons _ _ => rfl
  | nil =>
    obtain ⟨_, _, hcount⟩ := holes_nil_all_placed hUniq hRest hemb hholes
    have hlo : 13 ≤ child.nv := hcount ▸ ht.2.1.1
    have hhi : child.nv ≤ 15 := hcount ▸ ht.2.1.2
    apply Bool.or_eq_false_iff.mpr
    exact ⟨Bool.eq_false_iff.mpr fun h => Nat.not_lt_of_ge hlo (Nat.blt_eq.mp h),
      Bool.eq_false_iff.mpr fun h => Nat.not_lt_of_ge hhi (Nat.blt_eq.mp h)⟩

theorem runSplitS7A_sound {maxFace : ℕ} {arch : List (List (List ℕ))}
    {P : PeelState} {hi rot vcl veff veff2 : ℕ} {tailFrames st' : List StaticDagFrame}
    (hrun : runSplitS7A maxFace P hi rot vcl veff veff2 tailFrames = some st')
    (hst' : StackAllDoneS7Azim maxFace arch st') :
    CertifiedS7Azim maxFace arch P ∧ StackAllDoneS7Azim maxFace arch tailFrames := by
  unfold runSplitS7A at hrun
  by_cases hidx_b : Nat.blt hi (listLenAux P.holes 0) = true
  · rw [ite_eq_left hidx_b] at hrun
    unfold runSplitS7ABody at hrun
    have hidx : hi < P.holes.length := by
      have := Nat.blt_eq.mp hidx_b; rw [listLenAux_eq, Nat.zero_add] at this; exact this
    let h0 := match listGetOpt P.holes hi with | some h => h | none => []
    let C := rotateFast h0 rot
    let m := listLenAux C 0
    let c0 := natGet C 0
    let c1 := natGet C 1
    let holesRest := eraseIdxFast P.holes hi
    let fsqP := (scanFinalsGmpAdj vcl P.finals).1
    let vc := (scanFinalsGmpAdj vcl P.finals).2.1
    let adjVcl := (scanFinalsGmpAdj vcl P.finals).2.2
    let effMaxF := effSplitMaxFaceS7 maxFace fsqP
    let hRestGmp := scanHolesGmp holesRest 0
    let vclOk := Nat.blt vcl P.nv && !natContains vcl C && Nat.beq (permBitsGet hRestGmp vcl) 0
    let vclExc := if vclOk = true then
        let cv := getVCGmp vc vcl
        squanderVertexS7Exact cv.t cv.q cv.r5 cv.r6 - placedFaceSq cv
      else 0
    let veffOk := Nat.blt veff P.nv && !natContains veff C
    let veffCnt := if veffOk = true then getVCGmp vc veff else ⟨0, 0, 0, 0⟩
    let veffH := if veffOk = true then permBitsGet hRestGmp veff else 0
    let veffPl := if veffOk = true then placedFaceSq veffCnt else 0
    let u2 := veff2 - 1
    let pairOk := if Nat.beq veff2 0 = true then false
      else veffOk && Nat.blt u2 P.nv && !Nat.beq veff u2 && !natContains u2 C &&
           noListContainsBoth veff u2 P.finals && noListContainsBoth veff u2 holesRest
    let veff2Cnt := if pairOk = true then getVCGmp vc u2 else ⟨0, 0, 0, 0⟩
    let veff2H := if pairOk = true then permBitsGet hRestGmp u2 else 0
    let veff2Pl := if pairOk = true then placedFaceSq veff2Cnt else 0
    let c0Ok := Nat.blt c0 P.nv
    let c1Ok := Nat.blt c1 P.nv
    let cnt0 := getVCGmp vc c0
    let cnt1 := getVCGmp vc c1
    let hRest0 := permBitsGet hRestGmp c0
    let hRest1 := permBitsGet hRestGmp c1
    let b0 := if (vclOk && adjBitZero adjVcl c0) = true then vclExc else 0
    let b1 := if (vclOk && adjBitZero adjVcl c1) = true then vclExc else 0
    let k3_0c := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
      cnt0.r6⟩ hRest0
    let k3_0o := c0Ok && checkPruneKnownS7 effMaxF (fsqP + b0) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
      cnt0.r6⟩ (hRest0 + 1)
    let k3_1c := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
      cnt1.r6⟩ hRest1
    let k3_1o := c1Ok && checkPruneKnownS7 effMaxF (fsqP + b1) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
      cnt1.r6⟩ (hRest1 + 1)
    let oK4 := outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt
      veff2H veff2Pl 4
    let oK5 := outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt
      veff2H veff2Pl 5
    let oK6 := outKillS7A maxFace fsqP vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt
      veff2H veff2Pl 6
    let p4 := splitBoundaryFlags maxFace fsqP 4 2058 oK4 c0Ok c1Ok b0 b1 hRest0 hRest1
      ⟨cnt0.t, cnt0.q + 1, cnt0.r5, cnt0.r6⟩ ⟨cnt1.t, cnt1.q + 1, cnt1.r5, cnt1.r6⟩
    let k4_0c := p4.1
    let k4_0o := p4.2.1
    let k4_1c := p4.2.2.1
    let k4_1o := p4.2.2.2.1
    let out4 := p4.2.2.2.2
    let p5 := splitBoundaryFlags maxFace fsqP 5 4819 oK5 c0Ok c1Ok b0 b1 hRest0 hRest1
      ⟨cnt0.t, cnt0.q, cnt0.r5 + 1, cnt0.r6⟩ ⟨cnt1.t, cnt1.q, cnt1.r5 + 1, cnt1.r6⟩
    let k5_0c := p5.1
    let k5_0o := p5.2.1
    let k5_1c := p5.2.2.1
    let k5_1o := p5.2.2.2.1
    let out5 := p5.2.2.2.2
    let p6 := splitBoundaryFlags maxFace fsqP 6 7120 oK6 c0Ok c1Ok b0 b1 hRest0 hRest1
      ⟨cnt0.t, cnt0.q, cnt0.r5, cnt0.r6 + 1⟩ ⟨cnt1.t, cnt1.q, cnt1.r5, cnt1.r6 + 1⟩
    let k6_0c := p6.1
    let k6_0o := p6.2.1
    let k6_1c := p6.2.2.1
    let k6_1o := p6.2.2.2.1
    let out6 := p6.2.2.2.2
    let eff1 := if (Nat.beq effMaxF 6 && (out6 || (k6_0c && k6_0o) || (k6_1c && k6_1o))) = true then
      5 else effMaxF
    let eff2 := if (Nat.beq eff1 5 && (out5 || (k5_0c && k5_0o) || (k5_1c && k5_1o))) = true then 4
      else eff1
    let eff3 := if (Nat.beq eff2 4 && (out4 || (k4_0c && k4_0o) || (k4_1c && k4_1o))) = true then 3
      else eff2
    let cInfos := buildCInfoList P.nv vc hRestGmp vclExc adjVcl vclOk (dropFast 2 C)
    have hstep_prep := splitSoundGeometry (maxFace := maxFace) (rot := rot) (vcl := vcl) hidx
    have hkill_any := @splitPrunes maxFace P C holesRest m fsqP vc adjVcl hRestGmp vcl veff veff2
    -- Shrink `effMaxF → eff1 → eff2 → eff3`!
    have hsp_shrink : ∀ {L : fgraph ℕ} {hL : GoodList L}
        (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
        (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ' : ℕ → ℕ} {sp :
            PeelSpec},
        fsqP = faceSqSum P.finals →
        (∀ v < 16, getVCGmp vc v = vCountFinals P v) →
        (vcl < 16 → ∀ v, adjBitZero adjVcl v = true → ∀ f ∈ P.finals, ¬(vcl ∈ f ∧ v ∈ f)) →
        (∀ v < 16, permBitsGet hRestGmp v = vCountHolesAux v holesRest 0) →
        P.nv ≤ 15 → sp ∈ validPeelSpecs effMaxF 15 P C →
        m = C.length → 3 ≤ C.length → C.Nodup →
        (∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length) →
        sp.contacts.Pairwise (fun a b => a.1 < b.1) →
        (specInfo sp.contacts 1 0).1 < C.length →
        Embeds (applyPeelSpecFastC P C m holesRest c0 c1 sp) L hL φ' →
        sp ∈ validPeelSpecs eff3 15 P C := by
      intro L hL hUniq hGN hRest ht hmaxF φ' sp hfsq_eq hvc_eq hadj_sound hh_eq hnv15 hsp0 hm_eq hm3
        hnd hcs hpw hlc hemb'
      obtain ⟨hout, h01, _⟩ := hkill_any hUniq hGN hRest ht hmaxF hfsq_eq hvc_eq hadj_sound hh_eq
        hnv15 hm_eq hm3 hnd hcs hpw hlc hemb'
      have hsp1 := splitShrinkStep (m := m) (effMaxF := effMaxF) (eNext := 5)
        (k0c := k6_0c) (k0o := k6_0o) (k1c := k6_1c) (k1o := k6_1o) (out := out6) (oK := oK6)
        hsp0 fun hsize => ⟨fun hk => h01 (by rw [hsize]; exact hk),
          fun ho => hout (by dsimp only; rw [hsize]; exact ho),
          splitBoundaryFlags_eq maxFace fsqP 6 7120 oK6 c0Ok c1Ok b0 b1 hRest0 hRest1 _ _⟩
      have hsp2 := splitShrinkStep (m := m) (effMaxF := effMaxF) (eNext := 4)
        (k0c := k5_0c) (k0o := k5_0o) (k1c := k5_1c) (k1o := k5_1o) (out := out5) (oK := oK5)
        hsp1 fun hsize => ⟨fun hk => h01 (by rw [hsize]; exact hk),
          fun ho => hout (by dsimp only; rw [hsize]; exact ho),
          splitBoundaryFlags_eq maxFace fsqP 5 4819 oK5 c0Ok c1Ok b0 b1 hRest0 hRest1 _ _⟩
      exact splitShrinkStep (m := m) (effMaxF := effMaxF) (eNext := 3)
        (k0c := k4_0c) (k0o := k4_0o) (k1c := k4_1c) (k1o := k4_1o) (out := out4) (oK := oK4)
        hsp2 fun hsize => ⟨fun hk => h01 (by rw [hsize]; exact hk),
          fun ho => hout (by dsimp only; rw [hsize]; exact ho),
          splitBoundaryFlags_eq maxFace fsqP 4 2058 oK4 c0Ok c1Ok b0 b1 hRest0 hRest1 _ _⟩
    -- Normalize `hrun` and split on the early-kill `eff3 == 3` branch!
    have hrun' : (if (Nat.beq eff3 3 && ((k3_0c && k3_0o) || (k3_1c && k3_1o))) = true then some
      tailFrames
         else some (pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
           k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
             k6_1o
           (validSpecsGmp eff3 15 P.nv (buildAdjGmp P.finals 0) C m eff3 1 2 0 []) tailFrames)) =
             some st' := hrun
    by_cases hkill3 : (Nat.beq eff3 3 && ((k3_0c && k3_0o) || (k3_1c && k3_1o))) = true
    · rw [ite_eq_left hkill3, Option.some.injEq] at hrun'; subst hrun'; refine ⟨?_, hst'⟩
      intro L hL hUniq hGN hRest ht hmaxF _ φ hemb; exfalso
      obtain ⟨sp, φ', hfsq_eq, hvc_eq, hadj_sound, hh_eq, hnv15, hsp_mem, hemb', hm_eq, hm3, hnd, _,
        _, hcs, hpw, hlc⟩ := hstep_prep L hL hUniq hGN hRest ht hmaxF φ hemb
      have hsp3 := hsp_shrink hUniq hGN hRest ht hmaxF hfsq_eq hvc_eq hadj_sound hh_eq hnv15 hsp_mem
        hm_eq hm3 hnd hcs hpw hlc hemb'
      obtain ⟨he3, hk3all⟩ := Bool.and_eq_true_iff.mp hkill3; have he3' := Nat.eq_of_beq_eq_true he3
      have hle3 : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose ≤ 3 := by
        rw [he3'] at hsp3
        exact validPeelSpecsAux_len_le hsp3
      obtain ⟨nf, hfin, hnflen, _, _⟩ := applyPeelSpecFastC_newFace_props P C m holesRest c0 c1 sp
      have hFL := (faceOfFinal_spec hemb' (by rw [hfin]; exact List.mem_cons_self)).1
      have hnf_le := length_faceOfFinal hemb' (by rw [hfin]; exact List.mem_cons_self); have h9 :=
        ht.1 _ hFL
      have hk3 : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose = 3 := by omega
      have h01 := (hkill_any hUniq hGN hRest ht hmaxF hfsq_eq hvc_eq hadj_sound hh_eq hnv15 hm_eq
        hm3 hnd hcs hpw hlc hemb').2.1
      apply h01
      rw [hk3]
      change ((if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
        k3_0o else k3_0c) || (if specC1Open m sp then k3_1o else k3_1c)) = true
      rcases Bool.or_eq_true_iff.mp hk3all with h0' | h1'
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h0'; cases !(Nat.beq sp.pClose 0 && Nat.beq m
        ((specInfo sp.contacts 1 0).1 + 1)) <;> simp [ha, hb]
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1'; cases specC1Open m sp <;> simp [ha, hb]
    · rw [ite_eq_right hkill3, Option.some.injEq] at hrun'; subst hrun'
      obtain ⟨htail, hstack⟩ := pushSpecsPrePrunedS7A_stack hst'; refine ⟨?_, htail⟩
      intro L hL hUniq hGN hRest ht hmaxF W φ hemb
      obtain ⟨sp, φ', hfsq_eq, hvc_eq, hadj_sound, hh_eq, hnv15, hsp_mem, hemb', hm_eq, hm3, hnd,
        hfs_p, hC_lt, hcs, hpw, hlc⟩ := hstep_prep L hL hUniq hGN hRest ht hmaxF φ hemb
      have hsp3 := hsp_shrink hUniq hGN hRest ht hmaxF hfsq_eq hvc_eq hadj_sound hh_eq hnv15 hsp_mem
        hm_eq hm3 hnd hcs hpw hlc hemb'
      have hsp_gmp :
        sp ∈ validSpecsGmp eff3 15 P.nv (buildAdjGmp P.finals 0) C m eff3 1 2 0 [] := by
        have hlen : 1 < C.length := by change 3 ≤ C.length at hm3; omega
        have hmC : m = C.length := hm_eq
        rw [validSpecsGmp_eq eff3 15 P C m hmC hfs_p hC_lt eff3 1 2 0 hlen [],
          validPeelSpecsFast_eq, List.append_nil, hmC]
        exact hsp3
      have hcert_sp := hstack sp hsp_gmp; dsimp only at hcert_sp
      obtain ⟨_, h01_abs, hct_abs⟩ := hkill_any hUniq hGN hRest ht hmaxF hfsq_eq hvc_eq hadj_sound
        hh_eq hnv15 hm_eq hm3 hnd hcs hpw hlc hemb'
      by_cases hk01 : (match 2 + (specInfo sp.contacts 1 0).2 + sp.pClose with
           | 3 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
             k3_0o else k3_0c) || (if specC1Open m sp then k3_1o else k3_1c)
           | 4 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
             k4_0o else k4_0c) || (if specC1Open m sp then k4_1o else k4_1c)
           | 5 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
             k5_0o else k5_0c) || (if specC1Open m sp then k5_1o else k5_1c)
           | 6 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then
             k6_0o else k6_0c) || (if specC1Open m sp then k6_1o else k6_1c) | _ => false) = true
      · exact False.elim (h01_abs hk01)
      · by_cases hct :
            (match sp.contacts with
             | [] => false
             | _ => checkContactsKilledS7A cInfos m sp.pClose (2 + (specInfo sp.contacts 1 0).2 +
               sp.pClose)
                 (fsqP + squanderFaceFast (2 + (specInfo sp.contacts 1 0).2 + sp.pClose))
                   (effSplitMaxFaceS7 maxFace (fsqP + squanderFaceFast (2 + (specInfo sp.contacts 1
                   0).2 + sp.pClose))) 1 sp.contacts) = true
        · exact False.elim (hct_abs hct)
        · exact hcert_sp (Bool.eq_false_iff.mpr hk01) (Bool.eq_false_iff.mpr hct)
            (splitChildVertexCount hUniq hRest ht hemb') L hL hUniq hGN hRest ht hmaxF W φ' hemb'
  · rw [ite_eq_right hidx_b] at hrun; cases hrun

/-! ## §5 Incremental Split & Loop/DAG Kernel Equivalence (`checkPackedStaticDagS7AK_imp`) -/

private def contactsTailInv (m : Nat) (contactsRev : List (Nat × Nat)) (isTop c1Open : Bool) (lastCi
  curLen : Nat) : Prop :=
  let cs := revAccK contactsRev []
  isTop = decide (contactsRev = []) ∧
  (isTop = false → c1Open = match cs with | (2, 0) :: _ => false | _ => true) ∧
  specInfo cs 1 0 = (lastCi, curLen - 2) ∧ 2 ≤ curLen ∧
  (contactsRev = [] → lastCi = 1) ∧ (contactsRev ≠ [] → 2 ≤ lastCi ∧ lastCi < m) ∧
  (∀ cp ∈ cs, 1 < cp.1 ∧ cp.1 ≤ lastCi ∧ cp.1 < m) ∧ cs.Pairwise (fun a b => a.1 < b.1)

private theorem splitPushChild (ctx : SplitCtxS7A) (child : PeelState)
    (tail : List DagFrameS7A) (hres : FramesInv tail)
    (hinv : StateInv ctx.P ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask)
    (hfin : child.finals = List.rec [] (fun f _ _ => f) child.finals :: ctx.P.finals) :
    let frames := Bool.rec
      (checkFaceAndAddS7A (List.rec [] (fun f _ _ => f) child.finals)
        ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask
        (fun nf' fsq' vc' adj' fmask' => DagFrameS7A.todo child nf' fsq' vc' adj' fmask' :: tail)
        (DagFrameS7A.todoSlow child :: tail))
      (DagFrameS7A.todoSlow child :: tail) (Nat.ble 16 child.nv)
    FramesInv frames ∧
      mapFrameToSpec frames = StaticDagFrame.todo child :: mapFrameToSpec tail := by
  intro frames
  dsimp only [frames]
  have hslow : FramesInv (DagFrameS7A.todoSlow child :: tail) ∧
      mapFrameToSpec (DagFrameS7A.todoSlow child :: tail) =
        StaticDagFrame.todo child :: mapFrameToSpec tail := by
    refine ⟨fun fr hm => ?_, rfl⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · trivial
    · exact hres fr hm
  cases hnv16 : Nat.ble 16 child.nv
  · have hlt16 : child.nv < 16 := Nat.lt_of_not_le fun hl => by
      rw [Nat.ble_eq.mpr hl] at hnv16
      cases hnv16
    have hP_eq : (⟨child.nv, List.rec [] (fun f _ _ => f) child.finals :: ctx.P.finals,
        child.holes⟩ : PeelState) = child := by
      cases hc : child with
      | mk nv fs hs =>
        rw [hc] at hfin
        dsimp only at hfin
        change (⟨nv, List.rec [] (fun f _ _ => f) fs :: ctx.P.finals, hs⟩ : PeelState) =
          ⟨nv, fs, hs⟩
        rw [← hfin]
    refine checkFaceAndAddS7A_preserves child.nv ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask
      ctx.P.finals _ (StateInvList_mono_nv hinv hlt16) _ _
      (fun r => FramesInv r ∧ mapFrameToSpec r = StaticDagFrame.todo child :: mapFrameToSpec tail)
      hslow (fun nf' fsq' vc' adj' fmask' hinv' => ?_)
    refine ⟨fun fr hm => ?_, rfl⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hP_eq ▸ hinv'
    · exact hres fr hm
  · exact hslow

private theorem closeLoopBoundaryMask
    (ctx : SplitCtxS7A) (contactsRev : List (Nat × Nat)) (isTop c1Open : Bool)
    (lastCi curLen p : Nat)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
      k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o : Bool)
    (hm3456 : ctx.kMask = Nat.add (kMask4Bits k3_0c k3_0o k3_1c k3_1o)
      (Nat.add (Nat.shiftLeft (kMask4Bits k4_0c k4_0o k4_1c k4_1o) 4)
      (Nat.add (Nat.shiftLeft (kMask4Bits k5_0c k5_0o k5_1c k5_1o) 8)
        (Nat.shiftLeft (kMask4Bits k6_0c k6_0o k6_1c k6_1o) 12))))
    (htail : contactsTailInv ctx.m contactsRev isTop c1Open lastCi curLen) :
    Bool.rec false (Bool.rec false (Nat.beq (Nat.land (Nat.shiftRight ctx.kMask
    (Nat.add (Nat.shiftLeft (Nat.sub (Nat.add curLen p) 3) 2)
      (Nat.add (Bool.rec 2 0 (Bool.rec false (Nat.beq ctx.m (Nat.add lastCi 1)) (Nat.beq p 0)))
      (Bool.rec 1 0 (Bool.rec c1Open (Bool.rec true (Bool.rec true false (Nat.beq ctx.m 2))
        (Nat.beq p 0)) isTop))))) 1) 1)
      (Nat.ble (Nat.add curLen p) 6)) (Nat.ble 3 (Nat.add curLen p)) =
      match 2 + (curLen - 2) + p with
      | 3 => (if (!(Nat.beq p 0 && Nat.beq ctx.m (lastCi + 1))) = true then k3_0o else k3_0c) ||
        (if specC1Open ctx.m ⟨revAccK contactsRev [], p⟩ = true then k3_1o else k3_1c)
      | 4 => (if (!(Nat.beq p 0 && Nat.beq ctx.m (lastCi + 1))) = true then k4_0o else k4_0c) ||
        (if specC1Open ctx.m ⟨revAccK contactsRev [], p⟩ = true then k4_1o else k4_1c)
      | 5 => (if (!(Nat.beq p 0 && Nat.beq ctx.m (lastCi + 1))) = true then k5_0o else k5_0c) ||
        (if specC1Open ctx.m ⟨revAccK contactsRev [], p⟩ = true then k5_1o else k5_1c)
      | 6 => (if (!(Nat.beq p 0 && Nat.beq ctx.m (lastCi + 1))) = true then k6_0o else k6_0c) ||
        (if specC1Open ctx.m ⟨revAccK contactsRev [], p⟩ = true then k6_1o else k6_1c)
      | _ => false := by
  rcases htail with ⟨htop, hc1o, hsi, hcl2, _, hcrne, _, _⟩
  have hk_eq : Nat.add curLen p = 2 + (curLen - 2) + p := by
    change curLen + p = 2 + (curLen - 2) + p
    omega
  have hc1_eq : Bool.rec c1Open (Bool.rec true (Bool.rec true false (Nat.beq ctx.m 2)) (Nat.beq
    p 0)) isTop = specC1Open ctx.m ⟨revAccK contactsRev [], p⟩ := by
    cases contactsRev with
    | nil =>
      have htr : isTop = true := htop
      rw [htr]
      dsimp only [revAccK]
      cases h1 : Nat.beq p 0 <;> cases h2 : Nat.beq ctx.m 2 <;> simp [specC1Open, h1, h2]
    | cons x xs =>
      have hif : isTop = false := by simp [htop]
      have hge2 := (hcrne (by simp)).1; rw [hif, hc1o hif]
      cases hcs : revAccK (x :: xs) [] with
      | nil =>
        rw [hcs] at hsi
        change (1, 0) = (lastCi, curLen - 2) at hsi
        have := congrArg Prod.fst hsi
        omega
      | cons hd tl =>
        rcases hd with ⟨a, b⟩
        cases a with
        | zero => rfl
        | succ a =>
          cases a with
          | zero => rfl
          | succ a =>
            cases a with
            | zero => cases b <;> rfl
            | succ _ => rfl
  rw [show Nat.shiftLeft (Nat.sub (Nat.add curLen p) 3) 2 = Nat.mul 4 (Nat.sub (Nat.add curLen
    p) 3) from by rw [nat_shiftLeft_eq]; change _ * 4 = 4 * _; omega]
  rw [hc1_eq, hm3456, ← hk_eq]
  have hc01 : ∀ b1 b2 : Bool, Nat.add (Bool.rec 2 0 b1) (Bool.rec 1 0 b2) < 4 := fun b1 b2 =>
    by cases b1 <;> cases b2 <;> decide
  have h0eq : (!Bool.rec false (Nat.beq ctx.m (Nat.add lastCi 1)) (Nat.beq p 0)) = !(Nat.beq p
    0 && Nat.beq ctx.m (lastCi + 1)) := by
    rw [nat_add_eq]; cases Nat.beq p 0 <;> cases Nat.beq ctx.m (lastCi + 1) <;> rfl
  match Nat.add curLen p with
  | 3 | 4 | 5 | 6 =>
    first
    | rw [testBit_kMask4_3 _ _ _ _ (kMask4Bits_lt16 _ _ _ _) (kMask4Bits_lt16 _ _ _ _)
      (kMask4Bits_lt16 _ _ _ _) (kMask4Bits_lt16 _ _ _ _) _ (hc01 _ _)]
    | rw [testBit_kMask4_4 _ _ _ _ (kMask4Bits_lt16 _ _ _ _) (kMask4Bits_lt16 _ _ _ _)
      (kMask4Bits_lt16 _ _ _ _) (kMask4Bits_lt16 _ _ _ _) _ (hc01 _ _)]
    | rw [testBit_kMask4_5 _ _ _ _ (kMask4Bits_lt16 _ _ _ _) (kMask4Bits_lt16 _ _ _ _)
      (kMask4Bits_lt16 _ _ _ _) (kMask4Bits_lt16 _ _ _ _) _ (hc01 _ _)]
    | rw [testBit_kMask4_6 _ _ _ _ (kMask4Bits_lt16 _ _ _ _) (kMask4Bits_lt16 _ _ _ _)
      (kMask4Bits_lt16 _ _ _ _) (kMask4Bits_lt16 _ _ _ _) _ (hc01 _ _)]
    rw [kMask4Bits_bit, h0eq]
    cases (Nat.beq p 0 && Nat.beq ctx.m (lastCi + 1)) <;> cases specC1Open ctx.m ⟨revAccK
      contactsRev [], p⟩ <;> rfl
  | 0 | 1 | 2 | _ + 7 => rfl

/-- `n ≤ 12` and `n < 13` agree as Boolean tests. -/
private theorem ble_twelve_eq_blt_thirteen (n : ℕ) : n.ble 12 = n.blt 13 := by
  cases h1 : Nat.ble n 12 <;> cases h2 : Nat.blt n 13 <;> try rfl
  · have := Nat.blt_eq.mp h2
    have ht : Nat.ble n 12 = true := Nat.ble_eq.mpr (by omega)
    rw [ht] at h1
    cases h1
  · have := Nat.ble_eq.mp h1
    have ht : Nat.blt n 13 = true := Nat.blt_eq.mpr (by omega)
    rw [ht] at h2
    cases h2

/-- The reversed contact check agrees with the forward check on a nonempty contact list. -/
private theorem checkContactsKilledRevS7A_cons_eq (ctx : SplitCtxS7A) (C : List ℕ)
    (lastCi curLen : ℕ)
    (hinv : StateInv ctx.P ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask)
    (hc : ∀ (i : ℕ), cGet4S7A ctx.cBits i = natGet C i) (hm : ctx.m = listLenAux C 0)
    (hvcl : ctx.vclOk = true → ctx.vcl < 16) (p : ℕ) :
    let cInfos : List CVertInfo := buildCInfoList ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc
        (scanFinalsGmpAdj ctx.vcl ctx.P.finals).2.2 ctx.vclOk (dropFast 2 C)
    ∀ (x : ℕ × ℕ),
    ∀ (xs : List (ℕ × ℕ)),
    ∀ (_hmem : ∀ cp ∈ revAccK (x :: xs) [], 1 < cp.1 ∧ cp.1 ≤ lastCi ∧ cp.1 < ctx.m),
    checkContactsKilledRevS7A ctx (ctx.fsq + squanderFaceFast (2 + (curLen - 2) + p))
        (effSplitMaxFaceS7 ctx.maxFace (ctx.fsq + squanderFaceFast (2 + (curLen - 2) + p)))
        (2 + (curLen - 2) + p) (x :: xs) ctx.m (p.beq 0) =
      checkContactsKilledS7A cInfos ctx.m p (2 + (curLen - 2) + p)
        (ctx.fsq + squanderFaceFast (2 + (curLen - 2) + p))
        (effSplitMaxFaceS7 ctx.maxFace (ctx.fsq + squanderFaceFast (2 + (curLen - 2) + p))) 1
        (revAccK (x :: xs) []) := by
  intro cInfos x xs hmem
  have hmlen : ctx.m = C.length := by rw [hm, listLenAux_eq_len, Nat.zero_add]
  have hcc := checkContactsKilledRevS7A_eq ctx C (ctx.fsq + squanderFaceFast (2 + (curLen
    - 2) + p))
    (effSplitMaxFaceS7 ctx.maxFace (ctx.fsq + squanderFaceFast (2 + (curLen - 2) + p))) (2
      + (curLen - 2) + p) (x :: xs) ctx.m (Nat.beq p 0) hinv hc hmlen hvcl
    (fun cp hm' => by
      have hm'' := (revAccK_mem (x :: xs) [] cp).mpr (.inl hm')
      exact ⟨(hmem cp hm'').1, (hmem cp hm'').2.2⟩)
  rw [hcc]; cases hp0 : Nat.beq p 0
  · exact checkContactsKilledS7A_pClose_congr _ ctx.m _ p _ _ _ (by rw [hp0]; rfl) 1
      (revAccK (x :: xs) [])
  · rw [Nat.eq_of_beq_eq_true hp0]; rfl

private theorem closeLoopS7A_inv (ctx : SplitCtxS7A) (C : List Nat) (contactsRev : List (Nat × Nat))
    (isTop c1Open : Bool) (lastCi curLen count p : Nat) (acc : List DagFrameS7A)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o
      : Bool)
    (hinv : StateInv ctx.P ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask)
    (hc : ∀ i, cGet4S7A ctx.cBits i = natGet C i) (hc0 : ctx.c0 = natGet C 0) (hc1 : ctx.c1 = natGet
      C 1)
    (hcext : ctx.Cext = appendFast C [ctx.c0]) (hm : ctx.m = listLenAux C 0) (hvcl : ctx.vclOk =
      true → ctx.vcl < 16)
    (hm3456 : ctx.kMask = Nat.add (kMask4Bits k3_0c k3_0o k3_1c k3_1o) (Nat.add (Nat.shiftLeft
      (kMask4Bits k4_0c k4_0o k4_1c k4_1o) 4)
      (Nat.add (Nat.shiftLeft (kMask4Bits k5_0c k5_0o k5_1c k5_1o) 8) (Nat.shiftLeft (kMask4Bits
        k6_0c k6_0o k6_1c k6_1o) 12))))
    (htail : contactsTailInv ctx.m contactsRev isTop c1Open lastCi curLen) (hacc : FramesInv acc) :
    let res := closeLoopS7A ctx contactsRev isTop c1Open lastCi curLen count p acc
    let cInfos := buildCInfoList ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl
      ctx.P.finals).2.2 ctx.vclOk (dropFast 2 C)
    let specs := (closeLoopGmp ctx.adj C ctx.m lastCi count p []).map (fun sp => ⟨revAccK
      contactsRev [] ++ sp.contacts, sp.pClose⟩)
    FramesInv res ∧ mapFrameToSpec res = pushSpecsPrePrunedS7A ctx.maxFace ctx.P C ctx.m
      ctx.holesRest ctx.c0 ctx.c1 ctx.fsq cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
        k6_1o specs (mapFrameToSpec acc) := by
  induction count generalizing p with
  | zero => exact ⟨hacc, rfl⟩
  | succ c ih =>
    rcases ih (p + 1) with ⟨hres, hmap⟩
    have hstepK : closeLoopS7A ctx contactsRev isTop c1Open lastCi curLen (c + 1) p acc =
        (let tail := closeLoopS7A ctx contactsRev isTop c1Open lastCi curLen c (Nat.add p 1) acc
         let edgeSkip := Bool.rec false (Bool.rec (hasEdgeGmpS7AK ctx.adj (cGet4S7A ctx.cBits
           lastCi) ctx.c0) false (Nat.ble ctx.m (Nat.add lastCi 1))) (Nat.beq p 0)
         Bool.rec
           (let k := Nat.add curLen p
            let c0Closed := Bool.rec false (Nat.beq ctx.m (Nat.add lastCi 1)) (Nat.beq p 0)
            let c1Op := Bool.rec c1Open (Bool.rec true (Bool.rec true false (Nat.beq ctx.m 2))
              (Nat.beq p 0)) isTop
            let killed01 := Bool.rec false (Bool.rec false (Nat.beq (Nat.land (Nat.shiftRight
              ctx.kMask (Nat.add (Nat.shiftLeft (Nat.sub k 3) 2) (Nat.add (Bool.rec 2 0 c0Closed)
              (Bool.rec 1 0 c1Op)))) 1) 1) (Nat.ble k 6)) (Nat.ble 3 k)
            Bool.rec
              (let killedCt := List.rec false (fun _ _ _ =>
                 let fsqk := Nat.add ctx.fsq (squanderFaceFastS7AK k)
                 checkContactsKilledRevS7A ctx fsqk (effSplitMaxFaceS7K ctx.maxFace fsqk) k
                   contactsRev ctx.m (Nat.beq p 0)) contactsRev
               Bool.rec
                 (let child := applyPeelSpecExtFastS7A ctx.P ctx.Cext ctx.cBits ctx.m
                    ctx.holesRest ctx.c0 ctx.c1 contactsRev p
                  let pushChild := Bool.rec (checkFaceAndAddS7A (List.rec [] (fun f _ _ => f)
                    child.finals) ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask
                    (fun nf' fsq' vc' adj' fmask' =>
                      DagFrameS7A.todo child nf' fsq' vc' adj' fmask' :: tail)
                    (DagFrameS7A.todoSlow child :: tail))
                    (DagFrameS7A.todoSlow child :: tail) (Nat.ble 16 child.nv)
                  List.rec (Bool.rec (Bool.rec pushChild tail (Nat.ble 16 child.nv)) tail
                    (Nat.ble child.nv 12)) (fun _ _ _ => pushChild) child.holes)
                 tail killedCt)
              tail killed01)
           tail edgeSkip) := rfl
    have hstepS : closeLoopGmp ctx.adj C ctx.m lastCi (c + 1) p [] =
        (let tail := closeLoopGmp ctx.adj C ctx.m lastCi c (p + 1) []
         if (Nat.beq p 0 && Nat.blt (lastCi + 1) ctx.m && hasEdgeGmp ctx.adj (natGet C lastCi)
           (natGet C 0)) then tail else ⟨[], p⟩ :: tail) := rfl
    rw [hstepK, hstepS]; dsimp only
    have hes : Bool.rec false (Bool.rec (hasEdgeGmpS7AK ctx.adj (cGet4S7A ctx.cBits lastCi) ctx.c0)
      false (Nat.ble ctx.m (Nat.add lastCi 1))) (Nat.beq p 0) =
        (Nat.beq p 0 && Nat.blt (lastCi + 1) ctx.m && hasEdgeGmp ctx.adj (natGet C lastCi) (natGet C
          0)) := by
      rw [hasEdgeGmpS7AK_eq, hc lastCi, hc0, nat_ble_eq_not_blt]; cases Nat.beq p 0 <;> cases
        Nat.blt (lastCi + 1) ctx.m <;> rfl
    rw [hes]
    cases (Nat.beq p 0 && Nat.blt (lastCi + 1) ctx.m && hasEdgeGmp ctx.adj (natGet C lastCi) (natGet
      C 0))
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.append_nil]
      let cInfos := buildCInfoList ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl
        ctx.P.finals).2.2 ctx.vclOk (dropFast 2 C)
      have hstepP : pushSpecsPrePrunedS7A ctx.maxFace ctx.P C ctx.m ctx.holesRest ctx.c0 ctx.c1
        ctx.fsq cInfos
          k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
            k6_1o
          (⟨revAccK contactsRev [], p⟩ :: (closeLoopGmp ctx.adj C ctx.m lastCi c (p + 1) []).map
            (fun sp => ⟨revAccK contactsRev [] ++ sp.contacts, sp.pClose⟩)) (mapFrameToSpec acc) =
          (let sp : PeelSpec := ⟨revAccK contactsRev [], p⟩; let k := 2 + (specInfo sp.contacts 1
            0).2 + sp.pClose
           let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq ctx.m ((specInfo sp.contacts 1 0).1 + 1));
             let c1Open := specC1Open ctx.m sp
           let killed01 := match k with
             | 3 => (if c0Open = true then k3_0o else k3_0c) || (if c1Open = true then k3_1o else
               k3_1c)
             | 4 => (if c0Open = true then k4_0o else k4_0c) || (if c1Open = true then k4_1o else
               k4_1c)
             | 5 => (if c0Open = true then k5_0o else k5_0c) || (if c1Open = true then k5_1o else
               k5_1c)
             | 6 => (if c0Open = true then k6_0o else k6_0c) || (if c1Open = true then k6_1o else
               k6_1c)
             | _ => false
           let tailS := pushSpecsPrePrunedS7A ctx.maxFace ctx.P C ctx.m ctx.holesRest ctx.c0 ctx.c1
             ctx.fsq cInfos
             k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o
               k6_1c k6_1o
             ((closeLoopGmp ctx.adj C ctx.m lastCi c (p + 1) []).map (fun sp => ⟨revAccK contactsRev
               [] ++ sp.contacts, sp.pClose⟩)) (mapFrameToSpec acc)
           if killed01 = true then tailS else
             let killedCt := match sp.contacts with
               | [] => false
               | _ =>
                 let fsqk := ctx.fsq + squanderFaceFast k
                 checkContactsKilledS7A cInfos ctx.m sp.pClose k fsqk
                   (effSplitMaxFaceS7 ctx.maxFace fsqk) 1 sp.contacts
             if killedCt = true then tailS else
               let child := applyPeelSpecFastC ctx.P C ctx.m ctx.holesRest ctx.c0 ctx.c1 sp
               if (match child.holes with
                   | [] => Nat.blt child.nv 13 || Nat.blt 15 child.nv
                   | _ => false) = true then tailS
               else StaticDagFrame.todo child :: tailS) := rfl
      rw [hstepP]; dsimp only
      have hk01_eq := closeLoopBoundaryMask ctx contactsRev isTop c1Open lastCi curLen p
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
        k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o hm3456 htail
      obtain ⟨_, _, hsi, hcl2, _, _, hmem, hord⟩ := htail
      rw [hsi]; dsimp only
      have hk_eq : Nat.add curLen p = 2 + (curLen - 2) + p := by
        change curLen + p = 2 + (curLen - 2) + p
        omega
      rw [hk01_eq]
      cases (match 2 + (curLen - 2) + p with
          | 3 => (if (!(Nat.beq p 0 && Nat.beq ctx.m (lastCi + 1))) = true then k3_0o else k3_0c) ||
            (if specC1Open ctx.m ⟨revAccK contactsRev [], p⟩ = true then k3_1o else k3_1c)
          | 4 => (if (!(Nat.beq p 0 && Nat.beq ctx.m (lastCi + 1))) = true then k4_0o else k4_0c) ||
            (if specC1Open ctx.m ⟨revAccK contactsRev [], p⟩ = true then k4_1o else k4_1c)
          | 5 => (if (!(Nat.beq p 0 && Nat.beq ctx.m (lastCi + 1))) = true then k5_0o else k5_0c) ||
            (if specC1Open ctx.m ⟨revAccK contactsRev [], p⟩ = true then k5_1o else k5_1c)
          | 6 => (if (!(Nat.beq p 0 && Nat.beq ctx.m (lastCi + 1))) = true then k6_0o else k6_0c) ||
            (if specC1Open ctx.m ⟨revAccK contactsRev [], p⟩ = true then k6_1o else k6_1c)
          | _ => false)
      · have hct_eq : List.rec false (fun _ _ _ => let fsqk := Nat.add ctx.fsq (squanderFaceFastS7AK
        (Nat.add curLen p)); checkContactsKilledRevS7A ctx fsqk (effSplitMaxFaceS7K ctx.maxFace
        fsqk) (Nat.add curLen p) contactsRev ctx.m (Nat.beq p 0)) contactsRev =
            (let fsqk := ctx.fsq + squanderFaceFast (2 + (curLen - 2) + p); checkContactsKilledS7A
              cInfos ctx.m p (2 + (curLen - 2) + p) fsqk (effSplitMaxFaceS7 ctx.maxFace fsqk) 1
              (revAccK contactsRev [])) := by
          cases contactsRev with
          | nil => rfl
          | cons x xs =>
            dsimp only; rw [squanderFaceFastS7AK_eq, effSplitMaxFaceS7K_eq, hk_eq, nat_add_eq]
            exact checkContactsKilledRevS7A_cons_eq ctx C lastCi curLen hinv hc hm hvcl p x xs hmem
        have hm_ct : (match revAccK contactsRev [] with
            | [] => false
            | _ =>
              let fsqk := ctx.fsq + squanderFaceFast (2 + (curLen - 2) + p)
              checkContactsKilledS7A cInfos ctx.m p (2 + (curLen - 2) + p) fsqk
                (effSplitMaxFaceS7 ctx.maxFace fsqk) 1 (revAccK contactsRev [])) =
            (let fsqk := ctx.fsq + squanderFaceFast (2 + (curLen - 2) + p); checkContactsKilledS7A
              cInfos ctx.m p (2 + (curLen - 2) + p) fsqk (effSplitMaxFaceS7 ctx.maxFace fsqk) 1
              (revAccK contactsRev [])) := by
          cases revAccK contactsRev [] <;> rfl
        rw [hct_eq, hm_ct]
        cases checkContactsKilledS7A cInfos ctx.m p (2 + (curLen - 2) + p) (ctx.fsq +
          squanderFaceFast (2 + (curLen - 2) + p)) (effSplitMaxFaceS7 ctx.maxFace (ctx.fsq +
          squanderFaceFast (2 + (curLen - 2) + p))) 1 (revAccK contactsRev [])
        · have hchild := applyPeelSpecExtS7A_eq ctx.P C ctx.cBits ctx.m ctx.holesRest ctx.c0 ctx.c1
            (revAccK contactsRev []) p hc hc0 hc1 hm (fun cp hm' => (hmem cp hm').1) hord
          dsimp only; rw [applyPeelSpecExtFastS7A_eq, hcext, hchild]
          let child := applyPeelSpecFastC ctx.P C ctx.m ctx.holesRest ctx.c0 ctx.c1 ⟨revAccK
            contactsRev [], p⟩
          have h12 : Nat.ble child.nv 12 = Nat.blt child.nv 13 :=
            ble_twelve_eq_blt_thirteen child.nv
          have h16 : Nat.ble 16 child.nv = Nat.blt 15 child.nv := nat_ble_succ_eq_blt 15 child.nv
          have hfin : child.finals = List.rec [] (fun f _ _ => f) child.finals :: ctx.P.finals := by
            dsimp only [child]
            unfold applyPeelSpecFastC
            rfl
          have hpush := splitPushChild ctx child _ hres hinv hfin
          dsimp only [child] at h12 h16 hpush; rw [h16] at hpush
          cases (applyPeelSpecFastC ctx.P C ctx.m ctx.holesRest ctx.c0 ctx.c1 ⟨revAccK contactsRev
            [], p⟩).holes with
          | nil =>
            dsimp only; rw [h12, h16]
            cases Nat.blt (applyPeelSpecFastC ctx.P C ctx.m ctx.holesRest ctx.c0 ctx.c1 ⟨revAccK
              contactsRev [], p⟩).nv 13 <;>
              cases h15 : Nat.blt 15 (applyPeelSpecFastC ctx.P C ctx.m ctx.holesRest ctx.c0 ctx.c1
                ⟨revAccK contactsRev [], p⟩).nv <;>
              try exact ⟨hres, hmap⟩
            rw [h15] at hpush
            dsimp only at hpush
            refine ⟨hpush.1, ?_⟩
            simp only [hpush.2, hmap, Bool.false_eq_true, Bool.or_self, ↓reduceIte]
            rfl
          | cons _ _ =>
            dsimp only
            rw [h16]
            refine ⟨hpush.1, ?_⟩
            simp only [hpush.2, hmap, Bool.false_eq_true, ↓reduceIte]
            rfl
        · exact ⟨hres, hmap⟩
      · exact ⟨hres, hmap⟩
    · simp only [↓reduceIte]; exact ⟨hres, hmap⟩

private theorem contPLoopS7A_inv (ctx : SplitCtxS7A) (C : List Nat) (lastCi nextCi curLen curFresh :
  Nat)
    (contactsRev : List (Nat × Nat)) (isTop c1Open : Bool)
    (recK : Nat → Nat → Nat → List (Nat × Nat) → Bool → Bool → List DagFrameS7A → List DagFrameS7A)
    (recS : Nat → Nat → Nat → List PeelSpec → List PeelSpec)
    (count p : Nat) (tail : List DagFrameS7A) (cInfos : List CVertInfo)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o
      : Bool)
    (hc : ∀ i, cGet4S7A ctx.cBits i = natGet C i) (_hnxt : lastCi + 1 ≤ nextCi ∧ nextCi < ctx.m)
    (_htail_inv : contactsTailInv ctx.m contactsRev isTop c1Open lastCi curLen)
    (hrec : ∀ p' tail', FramesInv tail' →
      let c1Op' := Bool.rec c1Open (Bool.rec true (Bool.rec true false (Nat.beq p' 0)) (Nat.beq
        nextCi 2)) isTop
      let res := recK nextCi (Nat.add (Nat.add curLen p') 1) (Nat.add curFresh p') ((nextCi, p') ::
        contactsRev) false c1Op' tail'
      let sps := (recS nextCi (curLen + p' + 1) (curFresh + p') []).map (fun sp => ⟨revAccK
        ((nextCi, p') :: contactsRev) [] ++ sp.contacts, sp.pClose⟩)
      FramesInv res ∧ mapFrameToSpec res = pushSpecsPrePrunedS7A ctx.maxFace ctx.P C ctx.m
        ctx.holesRest ctx.c0 ctx.c1 ctx.fsq cInfos
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
          k6_1o sps (mapFrameToSpec tail'))
    (htail : FramesInv tail) :
    let res := contPLoopS7A ctx lastCi nextCi curLen curFresh contactsRev isTop c1Open recK count p
      tail
    let sps := (contPLoopGmp ctx.adj C lastCi nextCi curLen curFresh recS count p []).map (fun sp =>
      ⟨revAccK contactsRev [] ++ sp.contacts, sp.pClose⟩)
    FramesInv res ∧ mapFrameToSpec res = pushSpecsPrePrunedS7A ctx.maxFace ctx.P C ctx.m
      ctx.holesRest ctx.c0 ctx.c1 ctx.fsq cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
        k6_1o sps (mapFrameToSpec tail) := by
  induction count generalizing p with
  | zero => exact ⟨htail, rfl⟩
  | succ c ih =>
    rcases ih (p + 1) with ⟨ht1, hmap1⟩
    have hstepK : contPLoopS7A ctx lastCi nextCi curLen curFresh contactsRev isTop c1Open recK (c +
      1) p tail =
        (let tail1 := contPLoopS7A ctx lastCi nextCi curLen curFresh contactsRev isTop c1Open recK c
          (Nat.add p 1) tail
         let edgeSkip := Bool.rec false (Bool.rec (hasEdgeGmpS7AK ctx.adj (cGet4S7A ctx.cBits
           lastCi) (cGet4S7A ctx.cBits nextCi)) false (Nat.ble nextCi (Nat.add lastCi 1))) (Nat.beq
           p 0)
         Bool.rec (recK nextCi (Nat.add (Nat.add curLen p) 1) (Nat.add curFresh p) ((nextCi, p) ::
           contactsRev) false
           (Bool.rec c1Open (Bool.rec true (Bool.rec true false (Nat.beq p 0)) (Nat.beq nextCi 2))
             isTop) tail1) tail1 edgeSkip) := rfl
    have hstepS : contPLoopGmp ctx.adj C lastCi nextCi curLen curFresh recS (c + 1) p [] =
        (let tail1 := contPLoopGmp ctx.adj C lastCi nextCi curLen curFresh recS c (p + 1) []
         if (Nat.beq p 0 && Nat.blt (lastCi + 1) nextCi && hasEdgeGmp ctx.adj (natGet C lastCi)
           (natGet C nextCi)) then tail1
         else prependContact (nextCi, p) (recS nextCi (curLen + p + 1) (curFresh + p) []) tail1) :=
           rfl
    rw [hstepK, hstepS]; dsimp only
    have hes : Bool.rec false (Bool.rec (hasEdgeGmpS7AK ctx.adj (cGet4S7A ctx.cBits lastCi)
      (cGet4S7A ctx.cBits nextCi)) false (Nat.ble nextCi (Nat.add lastCi 1))) (Nat.beq p 0) =
        (Nat.beq p 0 && Nat.blt (lastCi + 1) nextCi && hasEdgeGmp ctx.adj (natGet C lastCi) (natGet
          C nextCi)) := by
      rw [hasEdgeGmpS7AK_eq, hc lastCi, hc nextCi, nat_ble_eq_not_blt]; cases Nat.beq p 0 <;> cases
        Nat.blt (lastCi + 1) nextCi <;> rfl
    rw [hes]; cases (Nat.beq p 0 && Nat.blt (lastCi + 1) nextCi && hasEdgeGmp ctx.adj (natGet C
      lastCi) (natGet C nextCi))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hrec p _ ht1 with ⟨hr, hmr⟩
      have hprep : ∀ xs ys : List PeelSpec, ((prependContact (nextCi, p) xs ys).map (fun sp :
        PeelSpec => (⟨revAccK contactsRev [] ++ sp.contacts, sp.pClose⟩ : PeelSpec))) =
          (xs.map fun sp : PeelSpec => (⟨revAccK ((nextCi, p) :: contactsRev) [] ++ sp.contacts,
            sp.pClose⟩ : PeelSpec)) ++
          (ys.map fun sp : PeelSpec => (⟨revAccK contactsRev [] ++ sp.contacts, sp.pClose⟩ :
            PeelSpec)) := fun xs ys => by
        induction xs with | nil => rfl | cons sp _ ihx => unfold prependContact; simp only
          [List.map_cons, revAccK_cons_s7a, List.append_assoc, ihx]; rfl
      rw [hprep, pushSpecsPrePrunedS7A_append, ← hmap1]; exact ⟨hr, hmr⟩
    · simp only [↓reduceIte]; exact ⟨ht1, hmap1⟩

private theorem contCiLoopS7A_inv (ctx : SplitCtxS7A) (C : List Nat) (lastCi curLen curFresh maxP2 :
  Nat)
    (contactsRev : List (Nat × Nat)) (isTop c1Open : Bool)
    (recK : Nat → Nat → Nat → List (Nat × Nat) → Bool → Bool → List DagFrameS7A → List DagFrameS7A)
    (recS : Nat → Nat → Nat → List PeelSpec → List PeelSpec)
    (count nextCi : Nat) (tail : List DagFrameS7A) (cInfos : List CVertInfo)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o
      : Bool)
    (hc : ∀ i, cGet4S7A ctx.cBits i = natGet C i) (hnxt : lastCi + 1 ≤ nextCi ∧ nextCi + count ≤
      ctx.m)
    (htail_inv : contactsTailInv ctx.m contactsRev isTop c1Open lastCi curLen)
    (hrec : ∀ nci p' tail', lastCi + 1 ≤ nci → nci < ctx.m → FramesInv tail' →
      let c1Op' := Bool.rec c1Open (Bool.rec true (Bool.rec true false (Nat.beq p' 0)) (Nat.beq nci
        2)) isTop
      let res := recK nci (Nat.add (Nat.add curLen p') 1) (Nat.add curFresh p') ((nci, p') ::
        contactsRev) false c1Op' tail'
      let sps := (recS nci (curLen + p' + 1) (curFresh + p') []).map (fun sp => ⟨revAccK ((nci, p')
        :: contactsRev) [] ++ sp.contacts, sp.pClose⟩)
      FramesInv res ∧ mapFrameToSpec res = pushSpecsPrePrunedS7A ctx.maxFace ctx.P C ctx.m
        ctx.holesRest ctx.c0 ctx.c1 ctx.fsq cInfos
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
          k6_1o sps (mapFrameToSpec tail'))
    (htail : FramesInv tail) :
    let res := contCiLoopS7A ctx lastCi curLen curFresh maxP2 contactsRev isTop c1Open recK count
      nextCi tail
    let sps := (contCiLoopGmp ctx.adj C lastCi curLen curFresh maxP2 recS count nextCi []).map (fun
      sp => ⟨revAccK contactsRev [] ++ sp.contacts, sp.pClose⟩)
    FramesInv res ∧ mapFrameToSpec res = pushSpecsPrePrunedS7A ctx.maxFace ctx.P C ctx.m
      ctx.holesRest ctx.c0 ctx.c1 ctx.fsq cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
        k6_1o sps (mapFrameToSpec tail) := by
  induction count generalizing nextCi with
  | zero => exact ⟨htail, rfl⟩
  | succ c ih =>
    rcases ih (nextCi + 1) (by omega) with ⟨ht1, hmap1⟩
    have hstepK : contCiLoopS7A ctx lastCi curLen curFresh maxP2 contactsRev isTop c1Open recK (c +
      1) nextCi tail =
        contPLoopS7A ctx lastCi nextCi curLen curFresh contactsRev isTop c1Open recK (Nat.add maxP2
          1) 0
          (contCiLoopS7A ctx lastCi curLen curFresh maxP2 contactsRev isTop c1Open recK c (Nat.add
            nextCi 1) tail) := rfl
    have hstepS : contCiLoopGmp ctx.adj C lastCi curLen curFresh maxP2 recS (c + 1) nextCi [] =
        contPLoopGmp ctx.adj C lastCi nextCi curLen curFresh recS (maxP2 + 1) 0
          (contCiLoopGmp ctx.adj C lastCi curLen curFresh maxP2 recS c (nextCi + 1) []) := rfl
    rw [hstepK, hstepS, contPLoopGmp_acc, List.map_append]; dsimp only; rw
      [pushSpecsPrePrunedS7A_append, ← hmap1]
    exact contPLoopS7A_inv ctx C lastCi nextCi curLen curFresh contactsRev isTop c1Open recK recS
      (maxP2 + 1) 0 _ cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
        k6_1o
      hc ⟨hnxt.1, by omega⟩ htail_inv (fun p' tail' => hrec nextCi p' tail' hnxt.1 (by omega)) ht1

private theorem contactsTailInv_step (m lastCi nextCi curLen p : Nat) (contactsRev : List (Nat ×
  Nat)) (isTop c1Open : Bool)
    (htail : contactsTailInv m contactsRev isTop c1Open lastCi curLen) (hnxt : lastCi + 1 ≤ nextCi ∧
      nextCi < m) :
    contactsTailInv m ((nextCi, p) :: contactsRev) false
      (Bool.rec c1Open (Bool.rec true (Bool.rec true false (Nat.beq p 0)) (Nat.beq nextCi 2)) isTop)
      nextCi (curLen + p + 1) := by
  rcases htail with ⟨htop, hc1o, hsi, hcl2, hcr0, hcrne, hmem, hord⟩
  have hcs_eq : revAccK ((nextCi, p) :: contactsRev) [] = revAccK contactsRev [] ++ [(nextCi, p)] :=
    revAccK_cons_s7a _ _ []
  have hge2 : 2 ≤ nextCi := by
    cases contactsRev with
    | nil => rw [hcr0 rfl] at hnxt; omega
    | cons _ _ => have := (hcrne (by simp)).1; omega
  refine ⟨rfl, fun _ => ?_, ?_, by omega, (fun h => by cases h), (fun _ => ⟨hge2, hnxt.2⟩), ?_, ?_⟩
  · cases contactsRev with
    | nil =>
      rw [show isTop = true from htop, hcs_eq]
      change Bool.rec true (Bool.rec true false (Nat.beq p 0)) (Nat.beq nextCi 2) = match [(nextCi,
        p)] with | (2, 0) :: _ => false | _ => true
      cases h2 : Nat.beq nextCi 2 <;> cases hp0 : Nat.beq p 0
      · cases nextCi with | zero => rfl | succ a => cases a with | zero => rfl | succ a => cases a
        with | zero => simp at h2 | succ _ => rfl
      · cases nextCi with | zero => rfl | succ a => cases a with | zero => rfl | succ a => cases a
        with | zero => simp at h2 | succ _ => rfl
      · have := Nat.eq_of_beq_eq_true h2; subst this; cases p with | zero => simp at hp0 | succ _ =>
        rfl
      · have h2e := Nat.eq_of_beq_eq_true h2; have hp0e := Nat.eq_of_beq_eq_true hp0; subst h2e;
        subst hp0e; rfl
    | cons x xs =>
      have hf : isTop = false := by simp [htop]
      have hge2' := (hcrne (by simp)).1; rw [hcs_eq, hf, hc1o hf]
      cases hcs : revAccK (x :: xs) [] with
      | nil => rw [hcs] at hsi; dsimp only [specInfo] at hsi; have := congrArg Prod.fst hsi; omega
      | cons hd tl =>
        rcases hd with ⟨a, b⟩
        cases a with
        | zero => rfl
        | succ a =>
          cases a with
          | zero => rfl
          | succ a =>
            cases a with
            | zero => cases b <;> rfl
            | succ _ => rfl
  · rw [hcs_eq]; have h1 := specInfo_append_fst (revAccK contactsRev []) [(nextCi, p)] 1 0
    have h2 := specInfo_append_snd (revAccK contactsRev []) [(nextCi, p)] 1 0
    rw [congrArg Prod.fst hsi] at h1 h2; rw [congrArg Prod.snd hsi] at h2
    exact Prod.ext h1 (by dsimp only at h2 ⊢; rw [h2]; simp only [specInfo]; omega)
  · rw [hcs_eq]; intro cp hm'
    rcases List.mem_append.mp hm' with h1 | h2
    · exact ⟨(hmem cp h1).1, by have := (hmem cp h1).2.1; omega, (hmem cp h1).2.2⟩
    · simp only [List.mem_singleton] at h2; subst h2; exact ⟨by omega, Nat.le_refl _, hnxt.2⟩
  · rw [hcs_eq]; refine List.pairwise_append.mpr ⟨hord, List.pairwise_singleton _ _, fun a ha b hb
    => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; have := (hmem a ha).2.1; omega

private theorem validSpecsS7A_inv (eff3 : Nat) (ctx : SplitCtxS7A) (C : List Nat) (fuel : Nat)
    (lastCi curLen curFresh : Nat) (contactsRev : List (Nat × Nat)) (isTop c1Open : Bool) (tail :
      List DagFrameS7A)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o
      : Bool)
    (hinv : StateInv ctx.P ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask)
    (hc : ∀ i, cGet4S7A ctx.cBits i = natGet C i) (hc0 : ctx.c0 = natGet C 0) (hc1 : ctx.c1 = natGet
      C 1)
    (hcext : ctx.Cext = appendFast C [ctx.c0]) (hm : ctx.m = listLenAux C 0) (hvcl : ctx.vclOk =
      true → ctx.vcl < 16)
    (hm3456 : ctx.kMask = Nat.add (kMask4Bits k3_0c k3_0o k3_1c k3_1o) (Nat.add (Nat.shiftLeft
      (kMask4Bits k4_0c k4_0o k4_1c k4_1o) 4)
      (Nat.add (Nat.shiftLeft (kMask4Bits k5_0c k5_0o k5_1c k5_1o) 8) (Nat.shiftLeft (kMask4Bits
        k6_0c k6_0o k6_1c k6_1o) 12))))
    (htail_inv : contactsTailInv ctx.m contactsRev isTop c1Open lastCi curLen) (htail : FramesInv
      tail) :
    let res := validSpecsS7A eff3 ctx fuel lastCi curLen curFresh contactsRev isTop c1Open tail
    let cInfos := buildCInfoList ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl
      ctx.P.finals).2.2 ctx.vclOk (dropFast 2 C)
    let sps := (validSpecsGmp eff3 15 ctx.P.nv ctx.adj C ctx.m fuel lastCi curLen curFresh []).map
      (fun sp => ⟨revAccK contactsRev [] ++ sp.contacts, sp.pClose⟩)
    FramesInv res ∧ mapFrameToSpec res = pushSpecsPrePrunedS7A ctx.maxFace ctx.P C ctx.m
      ctx.holesRest ctx.c0 ctx.c1 ctx.fsq cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
        k6_1o sps (mapFrameToSpec tail) := by
  induction fuel generalizing lastCi curLen curFresh contactsRev isTop c1Open tail with
  | zero => exact ⟨htail, rfl⟩
  | succ f ih =>
    have hstepK : validSpecsS7A eff3 ctx (f + 1) lastCi curLen curFresh contactsRev isTop c1Open
      tail =
        (let tail1 := Bool.rec tail (Bool.rec tail (let next0 := Nat.add lastCi 1; Bool.rec
          (let maxP2 := natMinS7AK (Nat.sub eff3 (Nat.add curLen 1)) (Nat.sub 15 (Nat.add ctx.P.nv
            curFresh))
           contCiLoopS7A ctx lastCi curLen curFresh maxP2 contactsRev isTop c1Open (validSpecsS7A
             eff3 ctx f) (Nat.sub ctx.m next0) next0 tail)
          tail (Nat.ble ctx.m next0)) (Nat.ble (Nat.add ctx.P.nv curFresh) 15)) (Nat.ble (Nat.add
            curLen 1) eff3)
         Bool.rec tail1 (Bool.rec tail1 (let minP := Bool.rec (Nat.sub 3 curLen) 0 (Nat.ble 3
           curLen)
           let maxP := natMinS7AK (Nat.sub eff3 curLen) (Nat.sub 15 (Nat.add ctx.P.nv curFresh))
           Bool.rec tail1 (closeLoopS7A ctx contactsRev isTop c1Open lastCi curLen (Nat.add (Nat.sub
             maxP minP) 1) minP tail1) (Nat.ble minP maxP))
           (Nat.ble (Nat.add ctx.P.nv curFresh) 15)) (Nat.ble curLen eff3)) := rfl
    have hstepS : validSpecsGmp eff3 15 ctx.P.nv ctx.adj C ctx.m (f + 1) lastCi curLen curFresh [] =
        (let tail1 := if Nat.ble (curLen + 1) eff3 && Nat.ble (ctx.P.nv + curFresh) 15 && Nat.blt
          (lastCi + 1) ctx.m then
            contCiLoopGmp ctx.adj C lastCi curLen curFresh (natMin (eff3 - (curLen + 1)) (15 -
              (ctx.P.nv + curFresh)))
              (validSpecsGmp eff3 15 ctx.P.nv ctx.adj C ctx.m f) (ctx.m - (lastCi + 1)) (lastCi + 1)
                [] else []
         if Nat.ble curLen eff3 && Nat.ble (ctx.P.nv + curFresh) 15 then
           let minP := if Nat.blt curLen 3 then 3 - curLen else 0
           let maxP := natMin (eff3 - curLen) (15 - (ctx.P.nv + curFresh))
           if Nat.ble minP maxP then closeLoopGmp ctx.adj C ctx.m lastCi (maxP - minP + 1) minP
             tail1 else tail1
         else tail1) := rfl
    rw [hstepK, hstepS]; dsimp only
    have ht1 : FramesInv (Bool.rec tail (Bool.rec tail (Bool.rec (contCiLoopS7A ctx lastCi curLen
      curFresh (natMinS7AK (Nat.sub eff3 (Nat.add curLen 1)) (Nat.sub 15 (Nat.add ctx.P.nv
      curFresh))) contactsRev isTop c1Open (validSpecsS7A eff3 ctx f) (Nat.sub ctx.m (Nat.add lastCi
      1)) (Nat.add lastCi 1) tail) tail (Nat.ble ctx.m (Nat.add lastCi 1))) (Nat.ble (Nat.add
      ctx.P.nv curFresh) 15)) (Nat.ble (Nat.add curLen 1) eff3)) ∧
        mapFrameToSpec (Bool.rec tail (Bool.rec tail (Bool.rec (contCiLoopS7A ctx lastCi curLen
          curFresh (natMinS7AK (Nat.sub eff3 (Nat.add curLen 1)) (Nat.sub 15 (Nat.add ctx.P.nv
          curFresh))) contactsRev isTop c1Open (validSpecsS7A eff3 ctx f) (Nat.sub ctx.m (Nat.add
          lastCi 1)) (Nat.add lastCi 1) tail) tail (Nat.ble ctx.m (Nat.add lastCi 1))) (Nat.ble
          (Nat.add ctx.P.nv curFresh) 15)) (Nat.ble (Nat.add curLen 1) eff3)) =
        pushSpecsPrePrunedS7A ctx.maxFace ctx.P C ctx.m ctx.holesRest ctx.c0 ctx.c1 ctx.fsq
          (buildCInfoList ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl
          ctx.P.finals).2.2 ctx.vclOk (dropFast 2 C))
          k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
            k6_1o
          ((if (Nat.ble (curLen + 1) eff3 && Nat.ble (ctx.P.nv + curFresh) 15 && Nat.blt (lastCi +
            1) ctx.m) = true then
              contCiLoopGmp ctx.adj C lastCi curLen curFresh (natMin (eff3 - (curLen + 1)) (15 -
                (ctx.P.nv + curFresh)))
                (validSpecsGmp eff3 15 ctx.P.nv ctx.adj C ctx.m f) (ctx.m - (lastCi + 1)) (lastCi +
                  1) [] else []).map
            fun sp => ⟨revAccK contactsRev [] ++ sp.contacts, sp.pClose⟩) (mapFrameToSpec tail) :=
              by
      rw [nat_ble_eq_not_blt (Nat.add lastCi 1) ctx.m]
      cases Nat.ble (curLen + 1) eff3 <;> cases Nat.ble (ctx.P.nv + curFresh) 15 <;> cases hlt :
        Nat.blt (lastCi + 1) ctx.m <;> try (exact ⟨htail, rfl⟩)
      simp only [Bool.and_self, ↓reduceIte, natMinS7AK_eq]
      exact contCiLoopS7A_inv ctx C lastCi curLen curFresh _ contactsRev isTop c1Open _ _ (ctx.m -
        (lastCi + 1)) (lastCi + 1) tail _
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
          k6_1o
        hc ⟨Nat.le_refl _, by have := Nat.blt_eq.mp hlt; omega⟩ htail_inv
        (fun nci p' tail' hlo hhi ht' => ih nci (curLen + p' + 1) (curFresh + p') ((nci, p') ::
          contactsRev) false _ tail' (contactsTailInv_step _ _ _ _ _ _ _ _ htail_inv ⟨hlo, hhi⟩)
          ht')
        htail
    have hminp : Bool.rec (Nat.sub 3 curLen) 0 (Nat.ble 3 curLen) = if Nat.blt curLen 3 = true then
      3 - curLen else 0 := by
      rw [nat_ble_eq_not_blt]; cases Nat.blt curLen 3 <;> rfl
    have hsub : ∀ a b : Nat, a.sub b = a - b := fun _ _ => rfl
    rw [hminp] at *; simp only [nat_add_eq, hsub, natMinS7AK_eq] at ht1 ⊢
    cases Nat.ble curLen eff3 <;> cases hce2 : Nat.ble (ctx.P.nv + curFresh) 15 <;>
      try (rw [hce2] at ht1
           simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ht1 ⊢
           exact ht1)
    rw [hce2] at ht1; simp only [Bool.and_self, ↓reduceIte]
    cases Nat.ble (if Nat.blt curLen 3 = true then 3 - curLen else 0) (natMin (eff3 - curLen) (15 -
      (ctx.P.nv + curFresh)))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ht1
    · simp only [↓reduceIte]; rw [closeLoopGmp_acc, List.map_append, pushSpecsPrePrunedS7A_append, ←
      ht1.2]
      exact closeLoopS7A_inv ctx C contactsRev isTop c1Open lastCi curLen _ _ _
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
          k6_1o
        hinv hc hc0 hc1 hcext hm hvcl hm3456 htail_inv ht1.1

private theorem evalKMaskRowS7A_eq_kMask (effk fsqP b0K b0S b1K b1S : Nat) (c0Ok c1Ok : Bool)
    (t0 q0 r50 r60 h0 p0 t1 q1 r51 r61 h1 p1 : Nat) (hb0 : c0Ok = true → b0K = b0S) (hb1 : c1Ok =
      true → b1K = b1S)
    (hp0 : p0 = Nat.add (Nat.add (Nat.mul 2058 q0) (Nat.mul 4819 r50)) (Nat.mul 7120 r60))
    (hp1 : p1 = Nat.add (Nat.add (Nat.mul 2058 q1) (Nat.mul 4819 r51)) (Nat.mul 7120 r61)) :
    evalKMaskRowS7A effk (Nat.add fsqP b0K) (Nat.add fsqP b1K) c0Ok c1Ok t0 q0 r50 r60 h0 p0 t1 q1
      r51 r61 h1 p1 =
    kMask4Bits (c0Ok && checkPruneKnownS7 effk (fsqP + b0S) ⟨t0, q0, r50, r60⟩ h0) (c0Ok &&
      checkPruneKnownS7 effk (fsqP + b0S) ⟨t0, q0, r50, r60⟩ (h0 + 1))
      (c1Ok && checkPruneKnownS7 effk (fsqP + b1S) ⟨t1, q1, r51, r61⟩ h1) (c1Ok && checkPruneKnownS7
        effk (fsqP + b1S) ⟨t1, q1, r51, r61⟩ (h1 + 1)) := by
  have hbit : ∀ bK bS h' (cOk : Bool) (vc : VCountP), (cOk = true → bK = bS) →
      Bool.rec false (checkPruneKnownPfsqS7K effk (Nat.add fsqP bK) vc.t vc.q vc.r5 vc.r6 h'
        (Nat.add (Nat.add (Nat.mul 2058 vc.q) (Nat.mul 4819 vc.r5)) (Nat.mul 7120 vc.r6))) cOk =
      (cOk && checkPruneKnownS7 effk (fsqP + bS) vc h') := fun bK bS h' cOk vc hb => by
    rcases vc with ⟨t, q, r5, r6⟩
    cases h : cOk with
    | false => rfl
    | true => simp only [hb h, Bool.true_and, checkPruneKnownPfsqS7K_eq]; rfl
  unfold evalKMaskRowS7A kMask4Bits; dsimp only; rw [hp0, hp1]
  rw [hbit b0K b0S h0 c0Ok ⟨t0, q0, r50, r60⟩ hb0, hbit b0K b0S (h0 + 1) c0Ok ⟨t0, q0, r50, r60⟩
    hb0,
    hbit b1K b1S h1 c1Ok ⟨t1, q1, r51, r61⟩ hb1, hbit b1K b1S (h1 + 1) c1Ok ⟨t1, q1, r51, r61⟩ hb1]

theorem pushSpecsPrePrunedS7A_tail (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 fsqP : Nat) (cInfos : List CVertInfo)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o
      : Bool) (sps : List PeelSpec) (st : List StaticDagFrame) :
    pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos k3_0c k3_0o k3_1c k3_1o k4_0c
      k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps [] ++ st =
    pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos k3_0c k3_0o k3_1c k3_1o k4_0c
      k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps st := by
  induction sps with
  | nil => rfl
  | cons _ _ ih =>
    rw [pushSpecsPrePrunedS7A.eq_2, pushSpecsPrePrunedS7A.eq_2]
    exact ite3_cons_append _ _ _ _ _ _ _ ih

private noncomputable def splitRowS7A (maxFace fsq vc hRestGmp veff veff2 : Nat)
    (vclOk veffOk pairOk : Bool) (vclExc c0 c1 nv adjVcl k foff : Nat) (vc0 vc1 : VCountP) :
    Bool × Bool × Bool × Bool × Bool :=
  if Nat.ble k (effSplitMaxFaceS7 maxFace fsq) then
    let veffCnt := if veffOk then getVCGmp vc veff else ⟨0, 0, 0, 0⟩
    let veffH := if veffOk then permBitsGet hRestGmp veff else 0
    let veffPl := if veffOk then placedFaceSq (getVCGmp vc veff) else 0
    let veff2Cnt := if pairOk then getVCGmp vc (veff2 - 1) else ⟨0, 0, 0, 0⟩
    let veff2H := if pairOk then permBitsGet hRestGmp (veff2 - 1) else 0
    let veff2Pl := if pairOk then placedFaceSq (getVCGmp vc (veff2 - 1)) else 0
    if outKillS7A maxFace fsq vclOk vclExc veffOk veffCnt veffH veffPl pairOk veff2Cnt veff2H
      veff2Pl k then (true, true, true, true, true)
    else
      let fk := fsq + foff
      let ek := effSplitMaxFaceS7 maxFace fk
      let b0 := if vclOk && adjBitZero adjVcl c0 then vclExc else 0
      let b1 := if vclOk && adjBitZero adjVcl c1 then vclExc else 0
      (Nat.blt c0 nv && checkPruneKnownS7 ek (fk + b0) vc0 (permBitsGet hRestGmp c0),
       Nat.blt c0 nv && checkPruneKnownS7 ek (fk + b0) vc0 (permBitsGet hRestGmp c0 + 1),
       Nat.blt c1 nv && checkPruneKnownS7 ek (fk + b1) vc1 (permBitsGet hRestGmp c1),
       Nat.blt c1 nv && checkPruneKnownS7 ek (fk + b1) vc1 (permBitsGet hRestGmp c1 + 1), false)
  else (false, false, false, false, false)

private theorem splitRowS7A_km (maxFace fsq vc hRestGmp veff veff2 : Nat) (vclOk veffOk pairOk :
  Bool)
    (vclExc c0 c1 nv adjVcl b0 b1 hRest0 hRest1 : Nat) (c0Ok c1Ok : Bool)
    (hb0 : c0Ok = true → b0 = if (vclOk && adjBitZero adjVcl c0) = true then vclExc else 0)
    (hb1 : c1Ok = true → b1 = if (vclOk && adjBitZero adjVcl c1) = true then vclExc else 0)
    (hpair : pairOk = true → veffOk = true) (k foff t0' q0' r50' r60' p0' t1' q1' r51' r61' p1' :
      Nat)
    (hfoff : foff = squanderFaceFast k)
    (hp0' : p0' = Nat.add (Nat.add (Nat.mul 2058 q0') (Nat.mul 4819 r50')) (Nat.mul 7120 r60'))
    (hp1' : p1' = Nat.add (Nat.add (Nat.mul 2058 q1') (Nat.mul 4819 r51')) (Nat.mul 7120 r61'))
    (hpr0 : c0Ok = Nat.blt c0 nv) (hpr1 : c1Ok = Nat.blt c1 nv)
    (hr0 : hRest0 = permBitsGet hRestGmp c0) (hr1 : hRest1 = permBitsGet hRestGmp c1) :
    let t := splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1 nv
      adjVcl k foff ⟨t0', q0', r50', r60'⟩ ⟨t1', q1', r51', r61'⟩
    Bool.rec 0 (Bool.rec (evalKMaskRowS7A (effSplitMaxFaceS7 maxFace (Nat.add fsq foff)) (Nat.add
      (Nat.add fsq foff) b0) (Nat.add (Nat.add fsq foff) b1)
      c0Ok c1Ok t0' q0' r50' r60' hRest0 p0' t1' q1' r51' r61' hRest1 p1') 15
      (outKillFastS7A maxFace (Nat.add fsq foff) vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc))
        (Nat.ble k (effSplitMaxFaceS7 maxFace fsq)) =
    kMask4Bits t.1 t.2.1 t.2.2.1 t.2.2.2.1 := by
  subst hfoff; subst hpr0; subst hpr1; subst hr0; subst hr1; unfold splitRowS7A
  rw [outKillFastS7A_eq _ _ _ _ _ _ _ _ _ _ hpair, nat_add_eq]
  have hok_eq : outKillS7A maxFace (fsq + squanderFaceFast k) vclOk vclExc veffOk (if veffOk then
    getVCGmp vc veff else ⟨0, 0, 0, 0⟩) (if veffOk then permBitsGet hRestGmp veff else 0) (if veffOk
    then placedFaceSq (getVCGmp vc veff) else 0) pairOk (if pairOk then getVCGmp vc (veff2 - 1) else
    ⟨0, 0, 0, 0⟩) (if pairOk then permBitsGet hRestGmp (veff2 - 1) else 0) (if pairOk then
    placedFaceSq (getVCGmp vc (veff2 - 1)) else 0) 3 =
      outKillS7A maxFace fsq vclOk vclExc veffOk (if veffOk then getVCGmp vc veff else ⟨0, 0, 0, 0⟩)
        (if veffOk then permBitsGet hRestGmp veff else 0) (if veffOk then placedFaceSq (getVCGmp vc
        veff) else 0) pairOk (if pairOk then getVCGmp vc (veff2 - 1) else ⟨0, 0, 0, 0⟩) (if pairOk
        then permBitsGet hRestGmp (veff2 - 1) else 0) (if pairOk then placedFaceSq (getVCGmp vc
        (veff2 - 1)) else 0) k := by
    unfold outKillS7A; rw [show squanderFaceFast 3 = 0 from rfl, Nat.add_zero]
  rw [hok_eq, evalKMaskRowS7A_eq_kMask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 hp0' hp1']
  cases Nat.ble k (effSplitMaxFaceS7 maxFace fsq)
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]
    cases outKillS7A maxFace fsq vclOk vclExc veffOk _ _ _ pairOk _ _ _ k
    · simp
    · simp
      rfl

private theorem splitRowS7A_out (maxFace fsq vc hRestGmp veff veff2 : Nat) (vclOk veffOk pairOk :
  Bool)
    (vclExc c0 c1 nv adjVcl k foff : Nat) (vc0 vc1 : VCountP) :
    let t := splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1 nv
      adjVcl k foff vc0 vc1
    ((t.1 && t.2.1) || (t.2.2.1 && t.2.2.2.1)) = (t.2.2.2.2 || (t.1 && t.2.1) || (t.2.2.1 &&
      t.2.2.2.1)) := by
  unfold splitRowS7A
  cases Nat.ble k (effSplitMaxFaceS7 maxFace fsq)
  · rfl
  · dsimp only
    cases outKillS7A maxFace fsq vclOk vclExc veffOk _ _ _ pairOk _ _ _ k <;> rfl

private theorem runSplitS7AFast_pack_some (maxFace : Nat) (P : PeelState) (nf fsq vc adj fmask :
  Nat)
    (C : List Nat) (cBits m : Nat) (holesRest : List (List Nat)) (c0 c1 hRestGmp vclExc vcl : Nat)
      (vclOk : Bool) (eff3 : Nat) (tailFrames : List DagFrameS7A)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o
      : Bool)
    (hinv : StateInv P nf fsq vc adj fmask) (hpk : packC4CheckedS7A C 0 0 = some cBits)
    (hc0 : c0 = natGet C 0) (hc1 : c1 = natGet C 1) (hm : m = listLenAux C 0) (hvcl16 : vclOk = true
      → vcl < 16) (htail : FramesInv tailFrames) :
    let km := Nat.add (kMask4Bits k3_0c k3_0o k3_1c k3_1o) (Nat.add (Nat.shiftLeft (kMask4Bits k4_0c
      k4_0o k4_1c k4_1o) 4)
      (Nat.add (Nat.shiftLeft (kMask4Bits k5_0c k5_0o k5_1c k5_1o) 8) (Nat.shiftLeft (kMask4Bits
        k6_0c k6_0o k6_1c k6_1o) 12)))
    let res := validSpecsS7A eff3 ⟨maxFace, P, nf, fsq, vc, adj, fmask, appendS7AK C [c0], cBits, m,
      holesRest, c0, c1, hRestGmp, vclExc, vcl, vclOk, km⟩ eff3 1 2 0 [] true true tailFrames
    FramesInv res ∧ mapFrameToSpec res = pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsq
      (buildCInfoList P.nv vc hRestGmp vclExc (scanFinalsGmpAdj vcl P.finals).2.2 vclOk (dropFast 2
      C))
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c
        k6_1o (validSpecsGmp eff3 15 P.nv (buildAdjGmp P.finals 0) C m eff3 1 2 0 [])
        (mapFrameToSpec tailFrames) := by
  have htop_inv : contactsTailInv m [] true true 1 2 := ⟨rfl, fun h => False.elim (Bool.noConfusion
    h), rfl, Nat.le_refl 2, fun _ => rfl, fun h => False.elim (h rfl), fun _ hm => (by cases hm),
    List.Pairwise.nil⟩
  have hv := validSpecsS7A_inv eff3 ⟨maxFace, P, nf, fsq, vc, adj, fmask, appendS7AK C [c0], cBits,
    m, holesRest, c0, c1, hRestGmp, vclExc, vcl, vclOk, _⟩
    C eff3 1 2 0 [] true true tailFrames k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o
      k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o
    hinv (cGet4S7A_packC4CheckedS7A_eq C cBits hpk).2 hc0 hc1 (appendS7AK_eq C [c0]) hm hvcl16 rfl
      htop_inv htail
  have hsp_id : ∀ sps : List PeelSpec, sps.map (fun sp => ⟨revAccK [] [] ++ sp.contacts, sp.pClose⟩)
    = sps := fun sps => by
    induction sps with
    | nil => rfl
    | cons _ _ ihs => exact congrArg (_ :: ·) ihs
  rw [hsp_id] at hv; exact ⟨hv.1, by rw [← hinv.2.2.2.2.2.2.2.2.1, hv.2]⟩

private theorem stateScanFinals (P : PeelState) {nf fsq vc adj fmask : Nat} (vcl : Nat)
    (hinv : StateInv P nf fsq vc adj fmask) :
    (scanFinalsGmpAdj vcl P.finals).1 = fsq ∧ (scanFinalsGmpAdj vcl P.finals).2.1 =
      vc := by
  unfold scanFinalsGmpAdj; by_cases h16 : Nat.ble 16 vcl = true
  · simp only [h16, ↓reduceIte]; exact ⟨by rw [faceSqSum_eq_scanFinalsGmp P.finals 0 0]; exact
    hinv.2.2.2.2.1.symm, hinv.2.2.2.2.2.2.1.symm⟩
  · simp only [h16, Bool.false_eq_true, ↓reduceIte]; have hinvS := (scanFinalsGmpAdjAux_inv vcl
    P.finals hinv.2.2.2.1 0 0 0).1
    exact ⟨by rw [congrArg Prod.fst hinvS, faceSqSum_eq_scanFinalsGmp P.finals 0 0]; exact
      hinv.2.2.2.2.1.symm, by rw [hinv.2.2.2.2.2.2.1]; exact congrArg Prod.snd hinvS⟩

private theorem splitFast_pair_enabled {P : PeelState} {nf fsq vc adj fmask : Nat}
    (hinv : StateInv P nf fsq vc adj fmask) (C : List Nat)
    (holesRest : List (List Nat)) (veff veff2 : Nat) :
    let veffOk := Nat.blt veff P.nv && !natContains veff C
    let pairOk := if Nat.beq veff2 0 then false else veffOk && Nat.blt (veff2 - 1) P.nv &&
      !Nat.beq veff (veff2 - 1) && !natContains (veff2 - 1) C &&
      noListContainsBoth veff (veff2 - 1) P.finals && noListContainsBoth veff (veff2 - 1) holesRest
    (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Bool.rec false
      (noListContainsBoth veff (veff2 - 1) holesRest) (fmaskDisjointS7A fmask veff (veff2 - 1)))
      false (natContains (veff2 - 1) C)) false (Nat.beq veff (veff2 - 1))) false (Nat.ble P.nv
      (veff2 - 1))) veffOk) false (Nat.beq veff2 0) = pairOk) ∧
    (pairOk = true → veffOk = true) := by
  intro veffOk pairOk
  constructor
  · dsimp only [pairOk]; rw [nat_ble_eq_not_blt]; cases Nat.beq veff2 0 <;> try rfl
    cases hve : veffOk <;> try rfl
    cases hu2 : Nat.blt (veff2 - 1) P.nv <;> try rfl
    have hve_lt : Nat.blt veff P.nv = true := by
      cases hb : Nat.blt veff P.nv
      · simp [veffOk, hb] at hve
      · rfl
    have hve16 : veff < 16 := Nat.lt_trans (Nat.blt_eq.mp hve_lt) hinv.1
    rw [hinv.2.2.2.2.2.2.2.2.2.2 veff (veff2 - 1) hve16 (Nat.lt_trans (Nat.blt_eq.mp hu2) hinv.1)]
    cases Nat.beq veff (veff2 - 1) <;> cases natContains (veff2 - 1) C <;> cases
      noListContainsBoth veff (veff2 - 1) P.finals <;> cases noListContainsBoth veff (veff2 - 1)
      holesRest <;> rfl
  · intro hp
    cases h0z : Nat.beq veff2 0
    · simp only [pairOk, h0z, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hp
      exact hp.1.1.1.1.1
    · simp [pairOk, h0z] at hp

private theorem runSplitS7A_append_frames (maxFace : Nat) (P : PeelState)
    (holeIdx rot vcl veff veff2 : Nat) (trail newFs : List StaticDagFrame)
    (hlt : Nat.blt holeIdx (listLenAux P.holes 0) = true)
    (hrs : runSplitS7A maxFace P holeIdx rot vcl veff veff2 [] = some newFs) :
    runSplitS7A maxFace P holeIdx rot vcl veff veff2 trail = some (newFs ++ trail) := by
  unfold runSplitS7A at hrs ⊢
  simp only [hlt, ↓reduceIte, runSplitS7ABody] at hrs ⊢
  have hite : ∀ (c : Bool) (x y : List StaticDagFrame), x ++ trail = y →
      (if c = true then some ([] : List StaticDagFrame) else some x) = some newFs →
      (if c = true then some (trail) else some y) = some (newFs ++
        trail) := fun c x y hxy hx => by
    cases c <;> (injection hx with h1; subst h1; simp [hxy])
  exact hite _ _ _ (pushSpecsPrePrunedS7A_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _) hrs

private theorem runSplitS7A_normalized (maxFace : Nat) (P : PeelState)
    (holeIdx rot vcl veff veff2 fsq vc : Nat) (h0 : List Nat)
    (hlt : Nat.blt holeIdx (listLenAux P.holes 0) = true)
    (hh0_rec : Option.rec [] (fun h => h) (listGetOpt P.holes holeIdx) = h0)
    (hscan_s : (scanFinalsGmpAdj vcl P.finals).1 = fsq ∧
      (scanFinalsGmpAdj vcl P.finals).2.1 = vc) :
    let C := rotateFast h0 rot
    let m := listLenAux C 0
    let c0 := natGet C 0
    let c1 := natGet C 1
    let holesRest := eraseIdxFast P.holes holeIdx
    let hRestGmp := scanHolesGmp holesRest 0
    let vclOk := Nat.blt vcl P.nv && !natContains vcl C && Nat.beq (permBitsGet hRestGmp vcl) 0
    let veffOk := Nat.blt veff P.nv && !natContains veff C
    let pairOk := if Nat.beq veff2 0 then false else veffOk && Nat.blt (veff2 - 1) P.nv &&
      !Nat.beq veff (veff2 - 1) && !natContains (veff2 - 1) C &&
      noListContainsBoth veff (veff2 - 1) P.finals && noListContainsBoth veff (veff2 - 1) holesRest
    let vclExc := if vclOk then
      let cv := getVCGmp vc vcl
      squanderVertexS7Exact cv.t cv.q cv.r5 cv.r6 - placedFaceSq cv
      else 0
    let c0Ok := Nat.blt c0 P.nv
    let c1Ok := Nat.blt c1 P.nv
    let hRest0 := permBitsGet hRestGmp c0
    let hRest1 := permBitsGet hRestGmp c1
    let effMaxF := effSplitMaxFaceS7 maxFace fsq
    let adjVcl := (scanFinalsGmpAdj vcl
      P.finals).2.2
    let b0s := if vclOk && adjBitZero adjVcl c0 then vclExc else 0
    let b1s := if vclOk &&
      adjBitZero adjVcl c1 then vclExc else 0
    let cnt0 := getVCGmp vc c0
    let cnt1 := getVCGmp vc c1
    let k3_0c := c0Ok && checkPruneKnownS7 effMaxF (fsq + b0s) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
      cnt0.r6⟩ hRest0
    let k3_0o := c0Ok && checkPruneKnownS7 effMaxF (fsq + b0s) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
      cnt0.r6⟩ (hRest0 + 1)
    let k3_1c := c1Ok && checkPruneKnownS7 effMaxF (fsq + b1s) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
      cnt1.r6⟩ hRest1
    let k3_1o := c1Ok && checkPruneKnownS7 effMaxF (fsq + b1s) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
      cnt1.r6⟩ (hRest1 + 1)
    let row4 := splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
      P.nv adjVcl 4 2058 ⟨cnt0.t, cnt0.q + 1, cnt0.r5, cnt0.r6⟩ ⟨cnt1.t, cnt1.q + 1, cnt1.r5,
      cnt1.r6⟩
    let row5 := splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
      P.nv adjVcl 5 4819 ⟨cnt0.t, cnt0.q, cnt0.r5 + 1, cnt0.r6⟩ ⟨cnt1.t, cnt1.q, cnt1.r5 + 1,
      cnt1.r6⟩
    let row6 := splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
      P.nv adjVcl 6 7120 ⟨cnt0.t, cnt0.q, cnt0.r5, cnt0.r6 + 1⟩ ⟨cnt1.t, cnt1.q, cnt1.r5, cnt1.r6
      + 1⟩
    let eff1 := if Nat.beq effMaxF 6 && (row6.2.2.2.2 || (row6.1 && row6.2.1) || (row6.2.2.1 &&
      row6.2.2.2.1)) then 5 else effMaxF
    let eff2 := if Nat.beq eff1 5 && (row5.2.2.2.2 || (row5.1 && row5.2.1) || (row5.2.2.1 &&
      row5.2.2.2.1)) then 4 else eff1
    let eff3 := if Nat.beq eff2 4 && (row4.2.2.2.2 || (row4.1 && row4.2.1) || (row4.2.2.1 &&
      row4.2.2.2.1)) then 3 else eff2
    ∀ st0 : List StaticDagFrame, runSplitS7A maxFace P holeIdx rot vcl veff veff2
        st0 =
          if Nat.beq eff3 3 && ((k3_0c && k3_0o) || (k3_1c && k3_1o)) then some st0
          else some (pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsq (buildCInfoList P.nv vc
            hRestGmp vclExc adjVcl vclOk (dropFast 2 C))
            k3_0c k3_0o k3_1c k3_1o row4.1 row4.2.1 row4.2.2.1 row4.2.2.2.1 row5.1 row5.2.1
              row5.2.2.1 row5.2.2.2.1 row6.1 row6.2.1 row6.2.2.1 row6.2.2.2.1
            (validSpecsGmp eff3 15 P.nv (buildAdjGmp P.finals 0) C m eff3 1 2 0 []) st0) := by
  intro C m c0 c1 holesRest hRestGmp vclOk veffOk pairOk vclExc c0Ok c1Ok hRest0 hRest1
    effMaxF adjVcl b0s b1s cnt0 cnt1 k3_0c k3_0o k3_1c k3_1o row4 row5 row6 eff1 eff2 eff3 st0
  unfold runSplitS7A
  simp only [hlt, ↓reduceIte, hscan_s.1, hscan_s.2]
  have hpl_ite : ∀ (b : Bool) (x d : VCountP), (if b then placedFaceSq (if b then x else d)
    else 0) = (if b then placedFaceSq x else 0) := fun b _ _ => by cases b <;> rfl
  cases hopt : listGetOpt P.holes holeIdx
  · simp only [show rotateFast [] rot = rotateFast h0 rot from by rw [← hh0_rec, hopt]]
    dsimp only [row4, row5, row6]
    simp only [runSplitS7ABody, hpl_ite, splitRowS7A]
    rfl
  · rename_i hv
    simp only [show rotateFast hv rot = rotateFast h0 rot from by rw [← hh0_rec, hopt]]
    dsimp only [row4, row5, row6]
    simp only [runSplitS7ABody, hpl_ite, splitRowS7A]
    rfl

private theorem shiftLeft_four (v : Nat) : Nat.shiftLeft v 4 = Nat.mul 16 v := by
  rw [nat_shiftLeft_eq]
  change v * 16 = 16 * v
  exact Nat.mul_comm v 16

private theorem rotateFastS7AK_zero_guard (l : List Nat) (rot : Nat) :
    Bool.rec (rotateFastS7AK l rot) l (Nat.beq rot 0) = rotateFastS7AK l rot := by
  cases hr0 : Nat.beq rot 0
  · rfl
  · have := Nat.eq_of_beq_eq_true hr0
    subst this
    unfold rotateFastS7AK
    cases l
    · rfl
    · dsimp only [List.rec]
      rw [show Nat.mod 0 _ = 0 from Nat.zero_mod _]
      rfl

private theorem splitMask_mem (C : List Nat) (v : Nat) :
    bitMemS7A (C.foldl (fun m x => Nat.lor m (Nat.shiftLeft 1 x)) 0) v = natContains v C := by
  rw [bitMemS7A_eq, foldl_lor_bit_iff]
  simp

private theorem splitFast_vertex_enabled (P : PeelState) (C : List Nat)
    (hRestGmp vcl veff : Nat) (hnv : P.nv < 16) :
    let vclOk := Nat.blt vcl P.nv && !natContains vcl C && Nat.beq (permBitsGet hRestGmp vcl) 0
    let veffOk := Nat.blt veff P.nv && !natContains veff C
    (Bool.rec (Bool.rec (Nat.beq (permBitsGet hRestGmp vcl) 0) false (natContains vcl C)) false
      (Nat.ble P.nv vcl) = vclOk) ∧ (vclOk = true → vcl < 16) ∧
    (Bool.rec (Bool.rec true false (natContains veff C)) false (Nat.ble P.nv veff) = veffOk) := by
  intro vclOk veffOk
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [vclOk]
    rw [nat_ble_eq_not_blt]
    cases Nat.blt vcl P.nv <;> cases natContains vcl C <;> rfl
  · intro h
    exact Nat.lt_trans (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1) hnv
  · dsimp only [veffOk]
    rw [nat_ble_eq_not_blt]
    cases Nat.blt veff P.nv <;> cases natContains veff C <;> rfl

private theorem splitFast_packed_positions (C : List Nat) (cBits : Nat)
    (hpk : packC4CheckedS7A C 0 0 = some cBits) :
    Nat.land cBits 15 = natGet C 0 ∧ Nat.land (Nat.shiftRight cBits 4) 15 = natGet C 1 ∧
      0 + C.length = listLenAux C 0 := by
  have hc4 := (cGet4S7A_packC4CheckedS7A_eq C cBits hpk).2
  have hlen_acc : ∀ (xs : List Nat) a, listLenS7AK xs a = a + xs.length := fun xs => by
    induction xs with
    | nil => intro a; simp [listLenS7AK]
    | cons _ xs ih =>
      intro a
      change listLenS7AK _ (a.add 1) = _
      rw [ih]
      change a + 1 + xs.length = a + (xs.length + 1)
      omega
  refine ⟨?_, ?_, ?_⟩
  · have := hc4 0
    unfold cGet4S7A at this
    simpa using this
  · have := hc4 1
    unfold cGet4S7A at this
    simpa using this
  · rw [← listLenS7AK_eq]
    exact (hlen_acc C 0).symm

private theorem splitFast_effective_face (a b x : Nat) (bt : Bool) :
     Bool.rec x (Bool.rec a b bt) (Nat.beq x a) = if
  Nat.beq x a && bt then b else x := by
  cases hx : Nat.beq x a
  · rfl
  · have := Nat.eq_of_beq_eq_true hx
    subst this
    cases bt <;> rfl

theorem runSplitS7AFast_imp (maxFace : Nat) (P : PeelState)
  (nf fsq vc adj fmask holeIdx rot vcl veff veff2 : Nat) (tailFrames : List DagFrameS7A)
  (res : List DagFrameS7A) (hinv : StateInv P nf fsq vc adj fmask) (htail : FramesInv tailFrames)
  (h : runSplitS7AFast maxFace P nf fsq vc adj fmask holeIdx rot vcl veff veff2 tailFrames = some
  res) : FramesInv res ∧ runSplitS7A maxFace P holeIdx rot vcl veff veff2
  (mapFrameToSpec tailFrames) = some (mapFrameToSpec res) := by
  unfold runSplitS7AFast at h
  rw [extractHoleScanS7A_eq P.holes holeIdx] at h
  cases hlt : Nat.blt holeIdx (listLenAux P.holes 0)
  · rw [hlt] at h; cases h
  · rw [hlt] at h; simp only [↓reduceIte] at h
    rw [rotateFastS7AK_zero_guard, rotateFastS7AK_eq,
      packC4MaskLenS7A_eq, noListContainsBothK_eq] at h
    obtain ⟨h0, hh0_rec⟩ : ∃ h0 : List Nat, Option.rec (motive := fun _ => List Nat) []
        (fun h => h) (listGetOpt P.holes holeIdx) = h0 := ⟨_, rfl⟩
    rw [hh0_rec] at h
    let C := rotateFast h0 rot; let m := listLenAux C 0; let c0 := natGet C 0; let c1 := natGet C 1;
      let holesRest := eraseIdxFast P.holes holeIdx
    let hRestGmp := scanHolesGmp holesRest 0
    have hscan_s := stateScanFinals P vcl hinv
    let vclOk := Nat.blt vcl P.nv && !natContains vcl C && Nat.beq (permBitsGet hRestGmp vcl) 0
    let veffOk := Nat.blt veff P.nv && !natContains veff C
    obtain ⟨hvclOk_eq, hvcl16, hveffOk_eq⟩ := splitFast_vertex_enabled P C hRestGmp vcl veff hinv.1
    let pairOk := if Nat.beq veff2 0 then false else veffOk && Nat.blt (veff2 - 1) P.nv && !Nat.beq
      veff (veff2 - 1) && !natContains (veff2 - 1) C && noListContainsBoth veff (veff2 - 1) P.finals
      && noListContainsBoth veff (veff2 - 1) holesRest
    obtain ⟨hpairOk_eq, hpair_imp⟩ := splitFast_pair_enabled hinv C holesRest veff veff2
    dsimp only [hRestGmp, holesRest, C] at hvclOk_eq hveffOk_eq hpairOk_eq
    cases hpk : packC4CheckedS7A C 0 0
    · rw [hpk] at h; dsimp only at h; simp only [runSplitS7AK_eq, appendS7AK_eq] at h
      cases hrs : runSplitS7A maxFace P holeIdx rot vcl veff veff2 []
      · rw [hrs] at h; cases h
      · rw [hrs] at h; injection h with hres; subst hres; rename_i newFs
        have hrt := runSplitS7A_append_frames maxFace P holeIdx rot vcl veff veff2
          (mapFrameToSpec tailFrames) newFs hlt hrs
        exact ⟨framesInv_append (framesInv_mapTodoSlow _) htail, by rw [mapFrameToSpec_append,
          mapFrameToSpec_mapTodoSlow, appendFast_eq, hrt]⟩
    · rename_i cBits; rw [hpk] at h; dsimp only at h
      obtain ⟨hc0_eq, hc1_eq, hm_eq⟩ := splitFast_packed_positions C cBits hpk
      simp only [outKillHoistedS7A_eq] at h
      simp only [hc0_eq, hc1_eq, shiftLeft_four] at h
      rw [show (0 + C.length) = m from hm_eq] at h
      have hsub2 : veff2.sub 1 = veff2 - 1 := rfl
      rw [show (List.foldl (fun m v => Nat.lor m (Nat.shiftLeft 1 v)) 0 (rotateFast h0 rot)) =
        C.foldl (fun m v => Nat.lor m (Nat.shiftLeft 1 v)) 0 from rfl] at h
      simp only [splitMask_mem, permBitsGetS7AK_eq] at h
      rw [hvclOk_eq, hveffOk_eq, hsub2, hpairOk_eq, nat_ble_succ_eq_blt, nat_ble_succ_eq_blt] at h
      have hvclExc_eq : Bool.rec 0 (let xv := Nat.land (Nat.shiftRight vc (Nat.mul 16 vcl)) 65535;
        let tv := Nat.land xv 15; let qv := Nat.land (Nat.shiftRight xv 4) 15
          let r5v := Nat.land (Nat.shiftRight xv 8) 15; let r6v := Nat.shiftRight xv 12
          Nat.sub (squanderVertexS7ExactFastK tv qv r5v r6v) (Nat.add (Nat.add (Nat.mul 2058 qv)
            (Nat.mul 4819 r5v)) (Nat.mul 7120 r6v))) vclOk =
          if vclOk then let cv := getVCGmp vc vcl; squanderVertexS7Exact cv.t cv.q cv.r5 cv.r6 -
            placedFaceSq cv else 0 := by
        dsimp only
        have hvc := getVCGmp_bit_eq vc vcl
        rw [squanderVertexS7ExactFastK_eq, squanderVertexS7ExactK_eq]
        cases vclOk
        · rfl
        · simp only [↓reduceIte, ← hvc, placedFaceSq]
          rfl
      rw [hvclExc_eq] at h
      simp only [effSplitMaxFaceS7K_eq, evalKMaskRowFastS7A_eq] at h
      let vclExc := if vclOk then let cv := getVCGmp vc vcl; squanderVertexS7Exact cv.t cv.q cv.r5
        cv.r6 - placedFaceSq cv else 0
      have hb_fn : ∀ u, Nat.blt u P.nv = true → Bool.rec 0 (Bool.rec 0 vclExc (fmaskDisjointS7A
        fmask vcl u)) vclOk =
          if (vclOk && adjBitZero (scanFinalsGmpAdj vcl P.finals).2.2 u) = true then vclExc else 0
            := fun u hu => by
        cases hv : vclOk
        · rfl
        · rw [(adjBitZero_scanFinalsGmpAdj hinv (hvcl16 hv)
            (Nat.lt_trans (Nat.blt_eq.mp hu) hinv.1)).2.2]
          cases fmaskDisjointS7A fmask vcl u <;> rfl
      have hvc0 := getVCGmp_bit_eq vc c0
      have hvc1 := getVCGmp_bit_eq vc c1
      dsimp only at hvc0 hvc1
      let c0Ok := Nat.blt c0 P.nv; let c1Ok := Nat.blt c1 P.nv
      let x0 := Nat.land (Nat.shiftRight vc (Nat.mul 16 c0)) 65535; let t0 := Nat.land x0 15; let q0
        := Nat.land (Nat.shiftRight x0 4) 15
      let r50 := Nat.land (Nat.shiftRight x0 8) 15; let r60 := Nat.shiftRight x0 12; let pfsq0 :=
        Nat.add (Nat.add (Nat.mul 2058 q0) (Nat.mul 4819 r50)) (Nat.mul 7120 r60)
      let x1 := Nat.land (Nat.shiftRight vc (Nat.mul 16 c1)) 65535; let t1 := Nat.land x1 15; let q1
        := Nat.land (Nat.shiftRight x1 4) 15
      let r51 := Nat.land (Nat.shiftRight x1 8) 15; let r61 := Nat.shiftRight x1 12; let pfsq1 :=
        Nat.add (Nat.add (Nat.mul 2058 q1) (Nat.mul 4819 r51)) (Nat.mul 7120 r61)
      let hRest0 := permBitsGet hRestGmp c0; let hRest1 := permBitsGet hRestGmp c1
      let b0 : Nat := Bool.rec (motive := fun _ => Nat) 0 (Bool.rec (motive := fun _ => Nat) 0
        vclExc (fmaskDisjointS7A fmask vcl c0)) vclOk
      let b1 : Nat := Bool.rec (motive := fun _ => Nat) 0 (Bool.rec (motive := fun _ => Nat) 0
        vclExc (fmaskDisjointS7A fmask vcl c1)) vclOk
      let effMaxF := effSplitMaxFaceS7 maxFace fsq; let adjVcl := (scanFinalsGmpAdj vcl
        P.finals).2.2
      let b0s := if vclOk && adjBitZero adjVcl c0 then vclExc else 0; let b1s := if vclOk &&
        adjBitZero adjVcl c1 then vclExc else 0
      let cnt0 := getVCGmp vc c0; let cnt1 := getVCGmp vc c1
      let k3_0c := c0Ok && checkPruneKnownS7 effMaxF (fsq + b0s) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
        cnt0.r6⟩ hRest0
      let k3_0o := c0Ok && checkPruneKnownS7 effMaxF (fsq + b0s) ⟨cnt0.t + 1, cnt0.q, cnt0.r5,
        cnt0.r6⟩ (hRest0 + 1)
      let k3_1c := c1Ok && checkPruneKnownS7 effMaxF (fsq + b1s) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
        cnt1.r6⟩ hRest1
      let k3_1o := c1Ok && checkPruneKnownS7 effMaxF (fsq + b1s) ⟨cnt1.t + 1, cnt1.q, cnt1.r5,
        cnt1.r6⟩ (hRest1 + 1)
      let row4 := splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
        P.nv adjVcl 4 2058 ⟨cnt0.t, cnt0.q + 1, cnt0.r5, cnt0.r6⟩ ⟨cnt1.t, cnt1.q + 1, cnt1.r5,
        cnt1.r6⟩
      let row5 := splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
        P.nv adjVcl 5 4819 ⟨cnt0.t, cnt0.q, cnt0.r5 + 1, cnt0.r6⟩ ⟨cnt1.t, cnt1.q, cnt1.r5 + 1,
        cnt1.r6⟩
      let row6 := splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
        P.nv adjVcl 6 7120 ⟨cnt0.t, cnt0.q, cnt0.r5, cnt0.r6 + 1⟩ ⟨cnt1.t, cnt1.q, cnt1.r5, cnt1.r6
        + 1⟩
      let eff1 := if Nat.beq effMaxF 6 && (row6.2.2.2.2 || (row6.1 && row6.2.1) || (row6.2.2.1 &&
        row6.2.2.2.1)) then 5 else effMaxF
      let eff2 := if Nat.beq eff1 5 && (row5.2.2.2.2 || (row5.1 && row5.2.1) || (row5.2.2.1 &&
        row5.2.2.2.1)) then 4 else eff1
      let eff3 := if Nat.beq eff2 4 && (row4.2.2.2.2 || (row4.1 && row4.2.1) || (row4.2.2.1 &&
        row4.2.2.2.1)) then 3 else eff2
      have hm3_eq : evalKMaskRowS7A (effSplitMaxFaceS7 maxFace fsq) (Nat.add fsq b0) (Nat.add fsq
        b1) c0Ok c1Ok (Nat.add t0 1) q0 r50 r60 hRest0 pfsq0 (Nat.add t1 1) q1 r51 r61 hRest1 pfsq1
        =
          kMask4Bits k3_0c k3_0o k3_1c k3_1o := by
        dsimp only [k3_0c, k3_0o, k3_1c, k3_1o, effMaxF, adjVcl, b0s, b1s, cnt0, cnt1]
        rw [← hvc0, ← hvc1]; exact evalKMaskRowS7A_eq_kMask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (hb_fn c0) (hb_fn c1) rfl rfl
      have hkm_row := fun k foff t0' q0' r50' r60' p0' t1' q1' r51' r61' p1' hfoff hp0' hp1' =>
        splitRowS7A_km maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1 P.nv
          adjVcl b0 b1 hRest0 hRest1 c0Ok c1Ok (hb_fn c0) (hb_fn c1) hpair_imp k foff t0' q0' r50'
          r60' p0' t1' q1' r51' r61' p1' hfoff hp0' hp1' rfl rfl rfl rfl
      have hm_row4 := hkm_row 4 2058 t0 (q0 + 1) r50 r60 _ t1 (q1 + 1) r51 r61 _ rfl (placed_add_q
        q0 r50 r60) (placed_add_q q1 r51 r61)
      have hm_row5 := hkm_row 5 4819 t0 q0 (r50 + 1) r60 _ t1 q1 (r51 + 1) r61 _ rfl (placed_add_r5
        q0 r50 r60) (placed_add_r5 q1 r51 r61)
      have hm_row6 := hkm_row 6 7120 t0 q0 r50 (r60 + 1) _ t1 q1 r51 (r61 + 1) _ rfl (placed_add_r6
        q0 r50 r60) (placed_add_r6 q1 r51 r61)
      have hc0e : cnt0 = ⟨t0, q0, r50, r60⟩ := hvc0.symm
      have hc1e : cnt1 = ⟨t1, q1, r51, r61⟩ := hvc1.symm
      have hr4 : splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
        P.nv adjVcl 4 2058 ⟨t0, q0 + 1, r50, r60⟩ ⟨t1, q1 + 1, r51, r61⟩ = row4 := by
        dsimp only [row4]
        rw [hc0e, hc1e]
      have hr5 : splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
        P.nv adjVcl 5 4819 ⟨t0, q0, r50 + 1, r60⟩ ⟨t1, q1, r51 + 1, r61⟩ = row5 := by
        dsimp only [row5]
        rw [hc0e, hc1e]
      have hr6 : splitRowS7A maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
        P.nv adjVcl 6 7120 ⟨t0, q0, r50, r60 + 1⟩ ⟨t1, q1, r51, r61 + 1⟩ = row6 := by
        dsimp only [row6]
        rw [hc0e, hc1e]
      rw [hr4] at hm_row4; rw [hr5] at hm_row5; rw [hr6] at hm_row6
      rw [hm3_eq, hm_row4, hm_row5, hm_row6] at h
      simp only [kMask4Bits_eq15] at h
      have hout_l : ∀ cond b1 b2 b3 b4 : Bool, Bool.rec false ((b1 && b2) || (b3 && b4)) cond =
        (cond && ((b1 && b2) || (b3 && b4))) := fun c _ _ _ _ => by cases c <;> rfl
      rw [splitFast_effective_face 6 5, splitFast_effective_face 5 4, splitFast_effective_face 4
        3, splitRowS7A_out maxFace fsq vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc c0 c1
        P.nv adjVcl 4 2058 _ _, splitRowS7A_out maxFace fsq vc hRestGmp veff veff2 vclOk veffOk
        pairOk vclExc c0 c1 P.nv adjVcl 5 4819 _ _, splitRowS7A_out maxFace fsq vc hRestGmp veff
        veff2 vclOk veffOk pairOk vclExc c0 c1 P.nv adjVcl 6 7120 _ _, hout_l] at h
      change Bool.rec _ _ (Nat.beq eff3 3 && ((k3_0c && k3_0o) || (k3_1c && k3_1o))) = some res at h
      have hrun_eq := runSplitS7A_normalized maxFace P holeIdx rot vcl veff veff2 fsq vc h0
        hlt hh0_rec hscan_s
      cases hk3 : Nat.beq eff3 3 && ((k3_0c && k3_0o) || (k3_1c && k3_1o))
      · rw [hk3] at h; dsimp only at h; injection h with hres
        let km := Nat.add (kMask4Bits k3_0c k3_0o k3_1c k3_1o) (Nat.add (Nat.shiftLeft (kMask4Bits
          row4.1 row4.2.1 row4.2.2.1 row4.2.2.2.1) 4)
          (Nat.add (Nat.shiftLeft (kMask4Bits row5.1 row5.2.1 row5.2.2.1 row5.2.2.2.1) 8)
            (Nat.shiftLeft (kMask4Bits row6.1 row6.2.1 row6.2.2.1 row6.2.2.2.1) 12)))
        have hres_eq : ∀ (e1 e2 : Nat) (x : SplitCtxS7A), e1 = eff3 → e2 = eff3 → x = ⟨maxFace, P,
            nf, fsq, vc, adj, fmask, appendS7AK C [c0], cBits, m, holesRest, c0, c1, hRestGmp,
            vclExc, vcl, vclOk, km⟩ → validSpecsS7A e1 x e2 1 2 0 [] true true tailFrames = res →
            FramesInv res ∧ runSplitS7A maxFace P holeIdx rot vcl veff veff2
            (mapFrameToSpec tailFrames) = some (mapFrameToSpec res) := by
          intro e1 e2 x he1 he2 hx hxr; rw [he1, he2, hx] at hxr; subst hxr
          have hv := runSplitS7AFast_pack_some maxFace P nf fsq vc adj fmask C cBits m holesRest
            c0 c1 hRestGmp vclExc vcl vclOk eff3 tailFrames k3_0c k3_0o k3_1c k3_1o row4.1
            row4.2.1 row4.2.2.1 row4.2.2.2.1 row5.1 row5.2.1 row5.2.2.1 row5.2.2.2.1 row6.1
            row6.2.1 row6.2.2.1 row6.2.2.2.1 hinv hpk rfl rfl rfl hvcl16 htail
          refine ⟨hv.1, ?_⟩
          rw [hrun_eq, hk3]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact congrArg some hv.2.symm
        exact hres_eq _ _ _ (by dsimp only [eff3, eff2, eff1, effMaxF, row4, row5, row6,
          splitRowS7A]) (by dsimp only [eff3, eff2, eff1, effMaxF, row4, row5, row6, splitRowS7A])
          (by
            rw [SplitCtxS7A.mk.injEq]
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, ?_⟩
            dsimp only [km]; rw [← shiftLeft_four]) hres
      · rw [hk3] at h
        dsimp only at h
        injection h with hres
        subst hres
        refine ⟨htail, ?_⟩
        rw [hrun_eq, hk3]
        rfl

end Kepler.Graphs.StaticCert
