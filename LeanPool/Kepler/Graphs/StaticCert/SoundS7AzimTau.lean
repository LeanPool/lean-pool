/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundS7Base
public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7Azim
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sound S7Azim Tau

Pure-Abstract Soundness of the Open-Hole `azim_tau + y,e,r` Euler Disk Farkas LP Checker
  (`Kepler.Graphs.StaticCert.SoundS7AzimTau`).

  ZERO imports of `FAN`, `Text.Local`, or `ArchiveData`!
  Defines `AzimTauWitness (L : fgraph ℕ)` and `CertifiedS7Azim`, proves the elementary
  per-hole Euler disk identity `hole_partition_euler_of_embeds` on top of `Embeds`,
  and proves `pruneAzimTauS7A_sound` against `CheckerS7Azim.pruneAzimTauS7A`.

  True Standard Three: `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

/-! ## §1 Pure-Abstract `AzimTauWitness` & `CertifiedS7Azim` -/

/-- Pure real-arithmetic witness on a static `fgraph ℕ` `L` capturing the exact verified
`StarData` / `tauVEF_p2` / `lprhoFan` / `sum_tauVEF_upper_bound` inequalities.
Constructed in `StaticPeel` from `Contravening V`; ZERO `FAN`/`Text`/`ArchiveData` dependency here.
-/
structure AzimTauWitness (L : fgraph ℕ) where
  /-- Azimuth assigned to each oriented dart. -/
  a : ℕ × ℕ → ℝ
  /-- Radially weighted azimuth assigned to each oriented dart. -/
  r : ℕ × ℕ → ℝ
  /-- Real excess score assigned to each face cycle. -/
  τ : List ℕ → ℝ
  /-- Radial length at each vertex. -/
  y : ℕ → ℝ
  /-- Symmetric length of the edge underlying each oriented dart. -/
  e : ℕ × ℕ → ℝ
  /-- Solid-angle reference constant with the required rational bounds. -/
  s0 : ℝ
  /-- Scaled natural weight assigned to each face cycle. -/
  w : List ℕ → ℕ
  hs0_lo : (0.551285598432530805 : ℝ) ≤ s0
  hs0_hi : s0 ≤ (0.551285598432530811 : ℝ)
  hw_adm : admissibleS7F w L
  hw_lt : (L.map w).sum < squanderTarget
  hw_le : ∀ F ∈ L, (w F : ℝ) ≤ (10000 : ℝ) * τ F
  hτ_nn : ∀ F ∈ L, 0 ≤ τ F
  hτ_quad : ∀ F ∈ L, F.length = 4 → (0.2058 : ℝ) ≤ τ F
  hτ_pent : ∀ F ∈ L, F.length = 5 → (0.4819 : ℝ) ≤ τ F
  hτ_hex : ∀ F ∈ L, F.length = 6 → (0.712 : ℝ) ≤ τ F
  hsum_τ_lt : (L.map τ).sum < (1.540659 : ℝ)
  hy_bounds : ∀ v ∈ vertsF L, (2 : ℝ) ≤ y v ∧ y v ≤ (2.52 : ℝ)
  he_sym : ∀ u v, e (u, v) = e (v, u)
  he_bounds : ∀ F ∈ L, ∀ d ∈ listPairs F, (2 : ℝ) ≤ e d ∧ e d ≤ (2.52 : ℝ)
  ha_tri : ∀ F ∈ L, F.length = 3 → ∀ d ∈ listPairs F, (0.852 : ℝ) ≤ a d ∧ a d ≤ (1.893 : ℝ)
  ha_nontri : ∀ F ∈ L, 3 < F.length → ∀ d ∈ listPairs F, (1.15 : ℝ) ≤ a d ∧ a d ≤ (3.141593 : ℝ)
  hr_eq : ∀ F ∈ L, ∀ d ∈ listPairs F,
    r d = a d * (1 + ((50 / 13 : ℝ) * s0 / (2 * Real.pi)) * (y d.1 - 2))
  hτ_eq : ∀ F ∈ L,
    τ F = ((listPairs F).map r).sum - ((F.length : ℝ) - 2) * (Real.pi + s0)
  hsum_a : ∀ v ∈ vertsF L,
    (((L.flatMap listPairs).filter (fun d => Nat.beq d.1 v)).map a).sum = 2 * Real.pi
  hsum_r : ∀ v ∈ vertsF L,
    (((L.flatMap listPairs).filter (fun d => Nat.beq d.1 v)).map r).sum =
      2 * Real.pi + (50 / 13 : ℝ) * s0 * (y v - 2)
  htri_p1 : ∀ F ∈ L, F.length = 3 → ∀ d ∈ listPairs F, (0.77 : ℝ) ≤ τ F + 0.626 * a d
  htri_p2 : ∀ F ∈ L, F.length = 3 → ∀ d ∈ listPairs F, (-0.32 : ℝ) ≤ τ F - 0.259 * a d
  htri_p3 : ∀ F ∈ L, F.length = 3 → ∀ d ∈ listPairs F, (-0.724 : ℝ) ≤ τ F - 0.507 * a d
  htri_112 : ∀ F ∈ L, F.length = 3 → ∀ (j : ℕ) (hj : j < F.length),
    let v := F[j]'hj
    let vn := F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega))
    let vp := F[(j + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega))
    (-1.581 : ℝ) ≤ τ F - 0.18 * (y v + y vn + y vp) - 0.125 * (e (v, vn) + e (v, vp))
  htri_107 : ∀ F ∈ L, F.length = 3 → ∀ (j : ℕ) (hj : j < F.length),
    let v := F[j]'hj
    let vn := F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega))
    let vp := F[(j + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega))
    (2.942 : ℝ) ≤ r (v, vn) + 0.3639 * (y vn + y vp + e (v, vn) + e (v, vp)) - 0.6 * y v
  hquad_q3 : ∀ F ∈ L, F.length = 4 → ∀ d ∈ listPairs F, (1.433 : ℝ) ≤ τ F + 0.7573 * a d
  hquad_q4 : ∀ F ∈ L, F.length = 4 → ∀ d ∈ listPairs F, (-0.777 : ℝ) ≤ τ F - 0.453 * a d
  hnontri_106 : ∀ F ∈ L, 3 < F.length → ∀ (j : ℕ) (hj : j < F.length),
    let v := F[j]'hj
    let vn := F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega))
    let vp := F[(j + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega))
    (4.215 : ℝ) ≤ a (v, vn) + 0.402 * (y vn + y vp + e (v, vn) + e (v, vp)) - 0.315 * y v

/-- `CertifiedS7Azim` extends `CertifiedS7` with an `AzimTauWitness L` hypothesis.
Every `CertifiedS7` trivially implies `CertifiedS7Azim`. -/
def CertifiedS7Azim (maxFace : ℕ) (arch : List (List (List ℕ))) (P : PeelState) : Prop :=
  ∀ (L : fgraph ℕ) (hL : GoodList L),
    AllUniq L → GoodListNodesStatic L hL → StaticIsRestricted (HL L hL) →
    tameTightS7Fgraph L → (∀ F ∈ L, F.length ≤ maxFace) →
    AzimTauWitness L →
    ∀ (φ : ℕ → ℕ), Embeds P L hL φ → inIso L {a | a ∈ arch}

theorem certifiedS7_to_azim {maxFace : ℕ} {arch : List (List (List ℕ))} {P : PeelState}
    (h : CertifiedS7 maxFace arch P) : CertifiedS7Azim maxFace arch P :=
  fun L hL hU hG hR ht hm _ φ he => h L hL hU hG hR ht hm φ he

/-! ## §2 Elementary Real Bounds Derived from `AzimTauWitness` -/

theorem pi_s0_bounds {s0 : ℝ} (hlo : (0.551285598432530805 : ℝ) ≤ s0)
    (hhi : s0 ≤ (0.551285598432530811 : ℝ)) :
    (6.283185 : ℝ) ≤ 2 * Real.pi ∧ 2 * Real.pi ≤ (6.283186 : ℝ) ∧
    (3.692878 : ℝ) ≤ Real.pi + s0 ∧ Real.pi + s0 ≤ (3.692879 : ℝ) ∧
    2 * s0 ≤ (1.102572 : ℝ) ∧
    (2.120329 : ℝ) ≤ (50 / 13 : ℝ) * s0 ∧ (50 / 13 : ℝ) * s0 ≤ (2.120330 : ℝ) ∧
    (0.337460 : ℝ) ≤ (50 / 13 : ℝ) * s0 / (2 * Real.pi) ∧
    (50 / 13 : ℝ) * s0 / (2 * Real.pi) ≤ (0.337462 : ℝ) := by
  have hp1 : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hp2 : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have h2p_pos : (0 : ℝ) < 2 * Real.pi := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ h2p_pos]; linarith
  · rw [div_le_iff₀ h2p_pos]; linarith

theorem az_τ_le_tgt {L : fgraph ℕ} (W : AzimTauWitness L) {F : List ℕ} (hF : F ∈ L) :
    W.τ F ≤ (1.540659 : ℝ) := by
  have hle : W.τ F ≤ (L.map W.τ).sum := by
    have haux : ∀ (l : List (List ℕ)), F ∈ l → (∀ G ∈ l, 0 ≤ W.τ G) → W.τ F ≤ (l.map W.τ).sum := by
      intro l; induction l with
      | nil => intro h; cases h
      | cons g gs ih =>
        intro hmem hnn
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have hgs : 0 ≤ (gs.map W.τ).sum :=
            List.sum_nonneg fun x hx => by
              obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hx
              exact hnn G (List.mem_cons_of_mem _ hG)
          linarith
        · have h1 := ih hmem' (fun G hG => hnn G (List.mem_cons_of_mem _ hG))
          linarith [hnn g List.mem_cons_self]
    exact haux L hF W.hτ_nn
  linarith [W.hsum_τ_lt]

theorem az_a_r_bounds {L : fgraph ℕ} (W : AzimTauWitness L)
    {F : List ℕ} (hF : F ∈ L) (hlen : 3 ≤ F.length) {d : ℕ × ℕ} (hd : d ∈ listPairs F) :
    (0.852 : ℝ) ≤ W.a d ∧ (0.852 : ℝ) ≤ W.r d ∧ W.r d ≤ W.a d * (1 + (0.337462 : ℝ) * (W.y d.1 - 2))
      ∧
    W.a d * (1 + (0.337460 : ℝ) * (W.y d.1 - 2)) ≤ W.r d ∧
    (F.length = 3 → (0.852 : ℝ) ≤ W.a d ∧ W.a d ≤ (1.893 : ℝ) ∧ (0.852 : ℝ) ≤ W.r d ∧ W.r d ≤ (2.226
      : ℝ)) ∧
    (3 < F.length → (1.15 : ℝ) ≤ W.a d ∧ W.a d ≤ (3.141593 : ℝ) ∧ (1.15 : ℝ) ≤ W.r d ∧ W.r d ≤
      (3.693 : ℝ)) := by
  have hdv : d.1 ∈ vertsF L := by
    unfold vertsF; rw [List.mem_eraseDups, List.mem_flatten]
    exact ⟨F, hF, (List.of_mem_zip hd).1⟩
  have hy := W.hy_bounds d.1 hdv
  have hc := pi_s0_bounds W.hs0_lo W.hs0_hi
  have hr := W.hr_eq F hF d hd
  have ha_ge : (0.852 : ℝ) ≤ W.a d := by
    by_cases h3 : F.length = 3
    · exact (W.ha_tri F hF h3 d hd).1
    · linarith [(W.ha_nontri F hF (by omega) d hd).1]
  have hr_lo : W.a d * (1 + (0.337460 : ℝ) * (W.y d.1 - 2)) ≤ W.r d := by
    rw [hr]
    have h1 : (0.337460 : ℝ) * (W.y d.1 - 2) ≤ (50 / 13 : ℝ) * W.s0 / (2 * Real.pi) * (W.y d.1 - 2)
      :=
      mul_le_mul_of_nonneg_right hc.2.2.2.2.2.2.2.1 (by linarith [hy.1])
    nlinarith [ha_ge, h1]
  have hr_hi : W.r d ≤ W.a d * (1 + (0.337462 : ℝ) * (W.y d.1 - 2)) := by
    rw [hr]
    have h1 : (50 / 13 : ℝ) * W.s0 / (2 * Real.pi) * (W.y d.1 - 2) ≤ (0.337462 : ℝ) * (W.y d.1 - 2)
      :=
      mul_le_mul_of_nonneg_right hc.2.2.2.2.2.2.2.2 (by linarith [hy.1])
    nlinarith [ha_ge, h1]
  have hr_ge_a : W.a d ≤ W.r d := by nlinarith [hr_lo, hy.1, ha_ge]
  refine ⟨ha_ge, by linarith, hr_hi, hr_lo, ?_, ?_⟩
  · intro h3
    obtain ⟨ha1, ha2⟩ := W.ha_tri F hF h3 d hd
    refine ⟨ha1, ha2, by linarith, by nlinarith [hr_hi, hy.2, ha2]⟩
  · intro hgt
    obtain ⟨ha1, ha2⟩ := W.ha_nontri F hF hgt d hd
    refine ⟨ha1, ha2, by linarith, by nlinarith [hr_hi, hy.2, ha2]⟩

theorem az_mcc_f_bounds {L : fgraph ℕ} (W : AzimTauWitness L)
    {F : List ℕ} (hF : F ∈ L) (hlen : 3 ≤ F.length) {d : ℕ × ℕ} (hd : d ∈ listPairs F) :
    let clo := if F.length = 3 then (0.287515 : ℝ) else (0.388079 : ℝ)
    let chi := if F.length = 3 then (0.638816 : ℝ) else (1.060169 : ℝ)
    clo * (W.y d.1 - 2) ≤ W.r d - W.a d ∧ W.r d - W.a d ≤ chi * (W.y d.1 - 2) := by
  have hdv : d.1 ∈ vertsF L := by
    unfold vertsF; rw [List.mem_eraseDups, List.mem_flatten]
    exact ⟨F, hF, (List.of_mem_zip hd).1⟩
  have hy := W.hy_bounds d.1 hdv
  obtain ⟨_, _, hr_hi, hr_lo, htri, hnt⟩ := az_a_r_bounds W hF hlen hd
  by_cases h3 : F.length = 3
  · obtain ⟨ha1, ha2, _, _⟩ := htri h3
    simp only [h3, ↓reduceIte]
    constructor <;> nlinarith [hy.1, ha1, ha2, hr_lo, hr_hi]
  · obtain ⟨ha1, ha2, _, _⟩ := hnt (by omega)
    simp only [h3, ↓reduceIte]
    constructor <;> nlinarith [hy.1, ha1, ha2, hr_lo, hr_hi]

/-! ## §3 Elementary Per-Hole Euler Disk Partition (`hole_partition_euler_of_embeds`) -/

private theorem arcSlice_length {C : List ℕ} {iStart iEnd : ℕ}
    (h1 : iStart ≤ iEnd) (h2 : iEnd ≤ C.length) (hpos : 1 ≤ C.length) :
    (arcSlice C iStart iEnd).length = iEnd - iStart + 1 := by
  unfold arcSlice
  rw [List.length_take, List.length_drop, List.length_append, List.length_take]
  have : min 1 C.length = 1 := Nat.min_eq_left hpos
  omega

private theorem freshRange_length (start n : ℕ) : (freshRange start n).length = n := by
  unfold freshRange; simp

private theorem mem_arcSlice_sub' {C : List ℕ} {iStart iEnd v : ℕ}
    (hv : v ∈ arcSlice C iStart iEnd) : v ∈ C := by
  unfold arcSlice at hv
  have h1 := List.mem_of_mem_drop (List.mem_of_mem_take hv)
  rcases List.mem_append.mp h1 with hC | hT
  · exact hC
  · exact List.mem_of_mem_take hT

private theorem mem_arcSlice_of_range' {C : List ℕ} {iStart iEnd k : ℕ}
    (h1 : iStart ≤ k) (h2 : k ≤ iEnd) (hk : k < C.length) :
    C[k]'hk ∈ arcSlice C iStart iEnd := by
  unfold arcSlice
  have hidx : k - iStart < (((C ++ C.take 1).drop iStart).take (iEnd - iStart + 1)).length := by
    rw [List.length_take, List.length_drop, List.length_append]; omega
  have hget : (((C ++ C.take 1).drop iStart).take (iEnd - iStart + 1))[k - iStart]'hidx = C[k]'hk :=
    by
    rw [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega)]
    congr 1; omega
  rw [← hget]; exact List.getElem_mem hidx

private theorem freshRange_ge' {start n v : ℕ} (hv : v ∈ freshRange start n) : start ≤ v := by
  unfold freshRange at hv; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv; omega

private theorem freshRange_lt' {start n v : ℕ} (hv : v ∈ freshRange start n) : v < start + n := by
  unfold freshRange at hv; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  rw [List.mem_range] at hi; omega

private theorem mem_freshRange_iff {start n v : ℕ} :
    v ∈ freshRange start n ↔ start ≤ v ∧ v < start + n := by
  constructor
  · exact fun hv => ⟨freshRange_ge' hv, freshRange_lt' hv⟩
  · intro ⟨h1, h2⟩
    unfold freshRange
    exact List.mem_map.mpr ⟨v - start, List.mem_range.mpr (by omega), by omega⟩

private theorem applyContacts_euler_aux (nv0 : ℕ) {C : List ℕ} {cs : List (ℕ × ℕ)}
    {lastCi nextV : ℕ} {faceAcc : List ℕ} {holesAcc : List (List ℕ)}
    (hlast : 1 ≤ lastCi) (hlast_lt : lastCi < C.length)
    (hnv : nv0 ≤ nextV)
    (hfa_ge2 : 2 ≤ faceAcc.length)
    (heul : faceAcc.length + (holesAcc.map (fun sh => sh.length - 2)).sum = lastCi + 1 + 2 * (nextV
      - nv0))
    (hface : ∀ u ∈ faceAcc, u ∈ C ∨ nv0 ≤ u)
    (hholes : ∀ sh ∈ holesAcc, ∀ u ∈ sh, u ∈ C ∨ nv0 ≤ u)
    (hcs_lt : ∀ c ∈ cs, c.1 < C.length)
    (hcs_inc : (cs.map Prod.fst).Pairwise (· < ·))
    (hcs_gt : ∀ c ∈ cs, lastCi < c.1) :
    let res := applyContacts C cs lastCi nextV faceAcc holesAcc
    1 ≤ res.1 ∧ res.1 < C.length ∧ nextV ≤ res.2.1 ∧ 2 ≤ res.2.2.1.length ∧
    res.2.2.1.length + (res.2.2.2.map (fun sh => sh.length - 2)).sum = res.1 + 1 + 2 * (res.2.1 -
      nv0) ∧
    (∀ u ∈ res.2.2.1, u ∈ C ∨ nv0 ≤ u) ∧
    (∀ sh ∈ res.2.2.2, ∀ u ∈ sh, u ∈ C ∨ nv0 ≤ u) ∧
    (∀ k (hk : k < C.length), lastCi < k → k ≤ res.1 →
      C[k]'hk ∈ res.2.2.1 ∨ ∃ sh ∈ res.2.2.2, C[k]'hk ∈ sh) ∧
    (∀ u ∈ faceAcc, u ∈ res.2.2.1) ∧
    (∀ sh ∈ holesAcc, sh ∈ res.2.2.2) ∧
    (∀ u, nextV ≤ u → u < res.2.1 → u ∈ res.2.2.1) := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil =>
    refine ⟨hlast, hlast_lt, le_refl _, hfa_ge2, heul, hface, hholes, fun k hk h1 h2 => ?_,
      fun _ h => h, fun _ h => h, fun u h1 h2 => by simp [applyContacts] at h2; omega⟩
    simp only [applyContacts] at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨nextCi, p⟩
    have hnc_lt : nextCi < C.length := hcs_lt (nextCi, p) List.mem_cons_self
    have hnc_gt : lastCi < nextCi := hcs_gt (nextCi, p) List.mem_cons_self
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hcs_inc
    have htl_lt : ∀ c ∈ tl, c.1 < C.length := fun c hc => hcs_lt c (List.mem_cons_of_mem _ hc)
    have htl_gt : ∀ c ∈ tl, nextCi < c.1 := fun c hc => hcs_inc.1 c.1 ⟨c, hc, rfl⟩
    let fresh := freshRange nextV p
    let faceAcc' := faceAcc ++ fresh ++ [C.getD nextCi 0]
    let holesAcc' :=
      if p == 0 && nextCi == lastCi + 1 then holesAcc
      else holesAcc ++ [arcSlice C lastCi nextCi ++ fresh.reverse]
    have hnc_eq : C.getD nextCi 0 = C[nextCi]'hnc_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnc_lt]; rfl
    have hnc_mem : C.getD nextCi 0 ∈ C := hnc_eq ▸ List.getElem_mem hnc_lt
    have hf_len : faceAcc'.length = faceAcc.length + p + 1 := by
      simp [faceAcc', fresh, freshRange_length]; omega
    have harc_len : (arcSlice C lastCi nextCi ++ fresh.reverse).length = nextCi - lastCi + 1 + p :=
      by
      rw [List.length_append, arcSlice_length (by omega) (by omega) (by omega), List.length_reverse,
        freshRange_length]
    have hh_sum : (holesAcc'.map (fun sh => sh.length - 2)).sum =
        (holesAcc.map (fun sh => sh.length - 2)).sum + (nextCi - lastCi + p - 1) := by
      dsimp only [holesAcc']
      split
      · rename_i hskip
        simp only [Bool.and_eq_true, beq_iff_eq] at hskip; omega
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, harc_len];
        omega
    have heul' : faceAcc'.length + (holesAcc'.map (fun sh => sh.length - 2)).sum =
        nextCi + 1 + 2 * (nextV + p - nv0) := by omega
    have hface' : ∀ u ∈ faceAcc', u ∈ C ∨ nv0 ≤ u := by
      intro u hu; simp only [faceAcc', List.mem_append, List.mem_singleton] at hu
      rcases hu with (hu | hu) | rfl
      · exact hface u hu
      · exact Or.inr (le_trans hnv (freshRange_ge' hu))
      · exact Or.inl hnc_mem
    have hholes' : ∀ sh ∈ holesAcc', ∀ u ∈ sh, u ∈ C ∨ nv0 ≤ u := by
      intro sh hsh u hu; dsimp only [holesAcc'] at hsh; split at hsh
      · exact hholes sh hsh u hu
      · rcases List.mem_append.mp hsh with hsh1 | hsh2
        · exact hholes sh hsh1 u hu
        · rw [List.mem_singleton.mp hsh2] at hu
          rcases List.mem_append.mp hu with ha | hf
          · exact Or.inl (mem_arcSlice_sub' ha)
          · exact Or.inr (le_trans hnv (freshRange_ge' (List.mem_reverse.mp hf)))
    have hih := ih (lastCi := nextCi) (nextV := nextV + p) (by omega) hnc_lt (by omega)
      (by omega) heul' hface' hholes' htl_lt hcs_inc.2 htl_gt
    rcases hih with ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩
    refine ⟨hr1, hr2, Nat.le_trans (Nat.le_add_right _ _) hr3, hr4, hr5, hr6, hr7, ?_, ?_, ?_, ?_⟩
    · intro k hk hgt hle
      by_cases hk_le : k ≤ nextCi
      · by_cases hk_eq : k = nextCi
        · subst hk_eq; left; apply hr9; rw [← hnc_eq]; simp [faceAcc']
        · have hne_skip : ¬(p == 0 && nextCi == lastCi + 1) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]; omega
          right; refine ⟨arcSlice C lastCi nextCi ++ fresh.reverse, hr10 _ (by simp [holesAcc',
            hne_skip]),
            List.mem_append_left _ (mem_arcSlice_of_range' (by omega) hk_le hk)⟩
      · exact hr8 k hk (by omega) hle
    · intro u hu; apply hr9; exact List.mem_append_left _ (List.mem_append_left _ hu)
    · intro sh hsh
      apply hr10
      dsimp only [holesAcc']
      split
      · exact hsh
      · exact List.mem_append_left _ hsh
    · intro u h1 h2
      by_cases hu : u < nextV + p
      · exact hr9 u (List.mem_append_left _ (List.mem_append_right _ (mem_freshRange_iff.mpr ⟨h1,
        hu⟩)))
      · exact hr11 u (by omega) h2

private theorem validPeelSpecsAux_props {maxFace maxVerts : ℕ} {P : PeelState} {C : List ℕ}
    {m fuel lastCi curLen curFresh : ℕ} {sp : PeelSpec}
    (hsp : sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh) :
    (∀ c ∈ sp.contacts, c.1 < m) ∧
    (sp.contacts.map Prod.fst).Pairwise (· < ·) ∧
    (∀ c ∈ sp.contacts, lastCi < c.1) := by
  induction fuel generalizing lastCi curLen curFresh sp with
  | zero => simp [validPeelSpecsAux] at hsp
  | succ f ih =>
    unfold validPeelSpecsAux at hsp; dsimp only at hsp
    rcases List.mem_append.mp hsp with hcl | hco
    · split at hcl
      · by_cases hmp : (if curLen < 3 then 3 - curLen else 0) ≤
            (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts
              - (P.nv + curFresh))
        · rw [ite_eq_left hmp] at hcl
          obtain ⟨dp, _, hfm⟩ := List.mem_filterMap.mp hcl
          by_cases he : ((if curLen < 3 then 3 - curLen else 0) + dp == 0 && decide (lastCi + 1 < m)
            && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) = true
          · rw [ite_eq_left he] at hfm; cases hfm
          · rw [ite_eq_right he] at hfm; cases hfm; exact ⟨by simp, by simp, by simp⟩
        · rw [ite_eq_right hmp] at hcl; cases hcl
      · cases hcl
    · split at hco
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨dci, hdci, hco1⟩ := List.mem_flatMap.mp hco
        obtain ⟨p, _, hco2⟩ := List.mem_flatMap.mp hco1
        split at hco2
        · cases hco2
        · obtain ⟨sp', hsp', rfl⟩ := List.mem_map.mp hco2
          obtain ⟨h1, h2, h3⟩ := ih hsp'
          rw [List.mem_range] at hdci
          refine ⟨?_, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hct
            · omega
            · exact h1 c hct
          · simp only [List.map_cons, List.pairwise_cons, List.mem_map]
            exact ⟨fun a ⟨c, hc, ha⟩ => ha ▸ h3 c hc, h2⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hct
            · omega
            · exact Nat.lt_trans (by omega) (h3 c hct)
      · cases hco

private theorem peel_step_euler_cover {maxFace maxVerts : ℕ} {P P' : PeelState}
    {h₀ : List ℕ} {rest : List (List ℕ)}
    (hph : P.holes = h₀ :: rest) (hge2 : 2 ≤ h₀.length)
    (hmem : P' ∈ staticPeelSuccs maxFace maxVerts P 0 0) :
    P.nv ≤ P'.nv ∧
    (∃ newFace subHoles,
      P'.finals = newFace :: P.finals ∧
      P'.holes = rest ++ subHoles ∧
      (newFace.length - 2) + (subHoles.map (fun sh => sh.length - 2)).sum =
        (h₀.length - 2) + 2 * (P'.nv - P.nv) ∧
      (∀ u ∈ newFace, u ∈ h₀ ∨ P.nv ≤ u) ∧
      (∀ sh ∈ subHoles, ∀ u ∈ sh, u ∈ h₀ ∨ P.nv ≤ u) ∧
      (∀ v ∈ h₀, v ∈ newFace ∨ ∃ sh ∈ subHoles, v ∈ sh) ∧
      (∀ u, P.nv ≤ u → u < P'.nv → u ∈ newFace)) := by
  unfold staticPeelSuccs at hmem
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp hmem
  have hC : rotateList (P.holes.getD 0 []) 0 = h₀ := by
    rw [hph]; simp only [List.getD_cons_zero, rotateList]
    have hne0 : (h₀.length == 0) = false := by
      cases hb : (h₀.length == 0) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) (by omega)
    simp [hne0]
  rw [hC] at hsp
  obtain ⟨hcs_lt, hcs_inc, hcs_gt⟩ := validPeelSpecsAux_props hsp
  unfold applyPeelSpec; dsimp only
  rw [hC, hph, List.eraseIdx_zero]
  set res := applyContacts h₀ sp.contacts 1 P.nv [h₀.getD 0 0, h₀.getD 1 0] []
  have hc0 : h₀.getD 0 0 = h₀[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hc1 : h₀.getD 1 0 = h₀[1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hinit_f : ∀ u ∈ [h₀.getD 0 0, h₀.getD 1 0], u ∈ h₀ ∨ P.nv ≤ u := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact Or.inl (hc0 ▸ List.getElem_mem (by omega))
    · exact Or.inl (hc1 ▸ List.getElem_mem (by omega))
  obtain ⟨hr1, hr2, hnv_le, hfa_ge2, heul_r, hf_res, hh_res, hcov, hsub_f, hsub_h, hfr_res⟩ :=
    applyContacts_euler_aux P.nv (by omega) (by omega) (le_refl P.nv) (holesAcc := []) (by simp) (by
      simp)
      hinit_f (fun _ h => nomatch h) hcs_lt hcs_inc hcs_gt
  let newFace := res.2.2.1 ++ freshRange res.2.1 sp.pClose
  let subHoles :=
    if sp.pClose == 0 && h₀.length == res.1 + 1 then res.2.2.2
    else res.2.2.2 ++ [arcSlice h₀ res.1 h₀.length ++ (freshRange res.2.1 sp.pClose).reverse]
  have hnf_len : newFace.length = res.2.2.1.length + sp.pClose := by
    simp [newFace, freshRange_length]
  have hr2' : res.1 < h₀.length := hr2
  have hsh_sum : (subHoles.map (fun sh => sh.length - 2)).sum =
      (res.2.2.2.map (fun sh => sh.length - 2)).sum + (h₀.length - res.1 + sp.pClose - 1) := by
    dsimp only [subHoles]; split
    · rename_i hs; simp only [Bool.and_eq_true, beq_iff_eq] at hs; omega
    · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.length_append, arcSlice_length (by omega) (le_refl _) (by omega), List.length_reverse,
          freshRange_length]; omega
  refine ⟨Nat.le_trans hnv_le (Nat.le_add_right _ _), newFace, subHoles, rfl, rfl, ?_, ?_, ?_, ?_,
    ?_⟩
  · have heul_res : res.2.2.1.length + (res.2.2.2.map (fun sh => sh.length - 2)).sum =
        res.1 + 1 + 2 * (res.2.1 - P.nv) := heul_r
    have hfa' : 2 ≤ res.2.2.1.length := hfa_ge2
    have hnv_res : P.nv ≤ res.2.1 := hnv_le
    change newFace.length - 2 + (subHoles.map (fun sh => sh.length - 2)).sum =
      h₀.length - 2 + 2 * (res.2.1 + sp.pClose - P.nv)
    omega
  · intro u hu; rcases List.mem_append.mp hu with h1 | h2
    · exact hf_res u h1
    · exact Or.inr (le_trans hnv_le (freshRange_ge' h2))
  · intro sh hsh u hu; dsimp only [subHoles] at hsh; split at hsh
    · exact hh_res sh hsh u hu
    · rcases List.mem_append.mp hsh with hsh1 | hsh2
      · exact hh_res sh hsh1 u hu
      · rw [List.mem_singleton.mp hsh2] at hu
        rcases List.mem_append.mp hu with ha | hf
        · exact Or.inl (mem_arcSlice_sub' ha)
        · exact Or.inr (le_trans hnv_le (freshRange_ge' (List.mem_reverse.mp hf)))
  · intro v hv; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hk0 : k = 0
    · subst hk0; left; apply List.mem_append_left; apply hsub_f; rw [← hc0]; exact
      List.mem_cons_self
    · by_cases hk1 : k = 1
      · subst hk1; left; apply List.mem_append_left; apply hsub_f; rw [← hc1]; exact
        List.mem_cons_of_mem _ List.mem_cons_self
      · by_cases hkle : k ≤ res.1
        · rcases hcov k hk (by omega) hkle with hf | ⟨sh, hsh, hvsh⟩
          · exact Or.inl (List.mem_append_left _ hf)
          · right
            refine ⟨sh, ?_, hvsh⟩
            dsimp only [subHoles]
            split
            · exact hsh
            · exact List.mem_append_left _ hsh
        · have hne_skip : ¬(sp.pClose == 0 && h₀.length == res.1 + 1) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]; omega
          right; refine ⟨arcSlice h₀ res.1 h₀.length ++ (freshRange res.2.1 sp.pClose).reverse, ?_,
            ?_⟩
          · simp [subHoles, hne_skip]
          · exact List.mem_append_left _ (mem_arcSlice_of_range' (by omega) (by omega) hk)
  · intro u h1 h2
    by_cases hu : u < res.2.1
    · exact List.mem_append_left _ (hfr_res u h1 hu)
    · exact List.mem_append_right _ (mem_freshRange_iff.mpr ⟨by omega, h2⟩)

private theorem list_sum_map_sub_flatten {α : Type*} (ls : List (List α)) (f : α → ℕ) :
    (ls.flatten.map f).sum = (ls.map fun l => (l.map f).sum).sum := by
  induction ls with
  | nil => simp
  | cons a rest ih => simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, ih]

private theorem list_sum_map_len_flatten {α : Type*} (ls : List (List α)) :
    ls.flatten.length = (ls.map List.length).sum := by
  induction ls with
  | nil => simp
  | cons a rest ih => simp [List.flatten_cons, List.length_append, ih]

private theorem hole_partition_empty {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hRest : StaticIsRestricted (HL L hL))
    (P : PeelState) (φ : ℕ → ℕ) (hemb : Embeds P L hL φ) (hnil : P.holes = []) :
      ∃ (H_faces : List (List (List ℕ))) (H_int : List (List ℕ)),
        H_faces.length = P.holes.length ∧
        H_int.length = P.holes.length ∧
        (unplacedFaces P φ L).Perm H_faces.flatten ∧
        H_int.flatten.Nodup ∧
        (∀ x ∈ H_int.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j < H_int.length),
          ((H_faces[j]'hj').map (fun F => F.length - 2)).sum =
            ((P.holes[j]'hj).length - 2) + 2 * (H_int[j]'hj'').length) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj →
          ∃ F ∈ H_faces[j]'hj', φ v ∈ F) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈
          H_faces[j]'hj' →
          ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j < H_int.length)
          (F : List ℕ), F ∈ H_faces[j]'hj' → ∀ x ∈ F, x ∈ (P.holes[j]'hj).map φ ∨ x ∈ H_int[j]'hj'')
            := by
  obtain ⟨_, hunp, _⟩ := holes_nil_all_placed hUniq hRest hemb hnil
  exact ⟨[], [], by simp [hnil], by simp [hnil], by simp [hunp], by simp,
    fun _ h => by simp at h,
    fun j hj => by simp [hnil] at hj,
    fun j hj => by simp [hnil] at hj,
    fun j hj => by simp [hnil] at hj,
    fun j hj => by simp [hnil] at hj⟩

-- Sum the Euler count over the subholes of the expanded hole.
private theorem sum_subholes_euler {P' : PeelState} {rest subHoles : List (List ℕ)}
    (hP'_hol : P'.holes = rest ++ subHoles)
    {H' : List (List (List ℕ))} {I' : List (List ℕ)}
    (hH'_len : H'.length = P'.holes.length) (hI'_len : I'.length = P'.holes.length)
    (hI'_eul : ∀ (j : ℕ) (hj : j < P'.holes.length) (hj' : j < H'.length)
      (hj'' : j < I'.length),
      ((H'[j]'hj').map (fun F => F.length - 2)).sum =
        ((P'.holes[j]'hj).length - 2) + 2 * (I'[j]'hj'').length) :
    let H_sub := H'.drop rest.length
    let I_sub := I'.drop rest.length
    (H_sub.map fun l => (l.map fun F => F.length - 2).sum).sum =
        (subHoles.map fun sh => sh.length - 2).sum + 2 * (I_sub.map List.length).sum := by
  intro H_sub I_sub
  have hH_sub_len : H_sub.length = subHoles.length := by
    rw [List.length_drop, hH'_len, hP'_hol, List.length_append]
    omega
  have hI_sub_len : I_sub.length = subHoles.length := by
    rw [List.length_drop, hI'_len, hP'_hol, List.length_append]
    omega
  have hcongr : ∀ (k : ℕ), k ≤ subHoles.length →
      ((H_sub.take k).map fun l => (l.map fun F => F.length - 2).sum).sum =
      ((subHoles.take k).map fun sh => sh.length - 2).sum + 2 * ((I_sub.take k).map
        List.length).sum := by
    intro k; induction k with
    | zero => intros; simp
    | succ k ihk =>
      intro hks
      have h1 : H_sub.take (k + 1) = H_sub.take k ++ [H_sub[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have h2 : subHoles.take (k + 1) = subHoles.take k ++ [subHoles[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have h3 : I_sub.take (k + 1) = I_sub.take k ++ [I_sub[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [h1, h2, h3]; simp only [List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have hprev := ihk (by omega)
      have hcur := hI'_eul (rest.length + k)
        (by rw [hP'_hol, List.length_append]; omega)
        (by rw [hH'_len, hP'_hol, List.length_append]; omega)
        (by rw [hI'_len, hP'_hol, List.length_append]; omega)
      have hHindex : rest.length + k < H'.length := by
        rw [hH'_len, hP'_hol, List.length_append]
        omega
      have hIindex : rest.length + k < I'.length := by
        rw [hI'_len, hP'_hol, List.length_append]
        omega
      have hgeH : H_sub[k]'(by omega) = H'[rest.length + k]'hHindex :=
        List.getElem_drop
      have hgeI : I_sub[k]'(by omega) = I'[rest.length + k]'hIindex :=
        List.getElem_drop
      have hgeS : P'.holes[rest.length + k]'(by rw [hP'_hol, List.length_append]; omega)
        = subHoles[k]'(by omega) := by
        simp [hP'_hol, List.getElem_append_right (Nat.le_add_right rest.length k)]
      rw [hgeH, hgeI]; rw [hgeS] at hcur; omega
  simpa [List.take_of_length_le (Nat.le_of_eq hH_sub_len),
         List.take_of_length_le (Nat.le_of_eq hI_sub_len)] using hcongr subHoles.length
           (le_refl _)

-- Reassemble the faces and interior vertices removed from the expanded hole.
private theorem reassemble_hole_partition {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {P P' : PeelState} {φ φ' : ℕ → ℕ}
    (hemb : Embeds P L hL φ) (hemb' : Embeds P' L hL φ')
    (hφ_eq : ∀ v < P.nv, φ' v = φ v) (hnv_le : P.nv ≤ P'.nv)
    {h₀ newFace : List ℕ} {rest subHoles : List (List ℕ)}
    (hph : P.holes = h₀ :: rest) (hP'_fin : P'.finals = newFace :: P.finals)
    (hP'_hol : P'.holes = rest ++ subHoles)
    {H' : List (List (List ℕ))} {I' : List (List ℕ)}
    (hH'_len : H'.length = P'.holes.length) (hI'_len : I'.length = P'.holes.length)
    (hH'_perm : (unplacedFaces P' φ' L).Perm H'.flatten) (hI'_nd : I'.flatten.Nodup)
    (hI'_disj : ∀ x ∈ I'.flatten, x ∈ vertsF L ∧ ∀ v < P'.nv, φ' v ≠ x) :
    let F₀ := faceOfFinal P' L φ' newFace
    let H_rest := H'.take rest.length
    let H_sub := H'.drop rest.length
    let I_rest := I'.take rest.length
    let I_sub := I'.drop rest.length
    let freshImg := (freshRange P.nv (P'.nv - P.nv)).map φ'
    let faces := (F₀ :: H_sub.flatten) :: H_rest
    let interiors := (freshImg ++ I_sub.flatten) :: I_rest
    faces.length = P.holes.length ∧ interiors.length = P.holes.length ∧
      (unplacedFaces P φ L).Perm faces.flatten ∧ interiors.flatten.Nodup ∧
      (∀ x ∈ interiors.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x) := by
  intro F₀ H_rest H_sub I_rest I_sub freshImg faces interiors
  have hH'_split : H' = H_rest ++ H_sub := (List.take_append_drop rest.length H').symm
  have hI'_split : I' = I_rest ++ I_sub := (List.take_append_drop rest.length I').symm
  have hH_rest_len : H_rest.length = rest.length := by
    rw [List.length_take, hH'_len, hP'_hol, List.length_append]
    omega
  have hI_rest_len : I_rest.length = rest.length := by
    rw [List.length_take, hI'_len, hP'_hol, List.length_append]
    omega
  have hunp_perm : (unplacedFaces P φ L).Perm (F₀ :: unplacedFaces P' φ' L) := by
    have hp1 := perm_L_finals_unplaced hUniq hemb
    have hp2 := perm_L_finals_unplaced hUniq hemb'
    have hfin_eq : P'.finals.map (faceOfFinal P' L φ') = F₀ :: P.finals.map (faceOfFinal P L
      φ) := by
      rw [hP'_fin, List.map_cons]; congr 1
      apply List.map_congr_left; intro f hf
      have hmf : f.map φ' = f.map φ := List.map_congr_left fun u hu => hφ_eq u
        (hemb.finals_verts f hf u hu)
      obtain ⟨hFL1, hc1⟩ := faceOfFinal_spec hemb' (by
        rw [hP'_fin]
        exact List.mem_cons_of_mem _ hf)
      obtain ⟨hFL2, hc2⟩ := faceOfFinal_spec hemb hf
      rw [hmf] at hc1
      exact cong_eq_of_allUniq hL hUniq hFL1 hFL2 (cong_trans (cong_sym hc1) hc2)
    rw [hfin_eq, List.cons_append] at hp2
    exact (List.perm_append_left_iff _).mp (hp1.symm.trans (hp2.trans List.perm_middle.symm))
  have hfr_nd : freshImg.Nodup := by
    have hnd_r : (freshRange P.nv (P'.nv - P.nv)).Nodup := by
      unfold freshRange
      exact List.Nodup.map (fun a b h => by omega) List.nodup_range
    exact List.Nodup.map_on (fun a ha b hb hab => by
      have ha' := freshRange_lt' ha; have hb' := freshRange_lt' hb
      exact hemb'.inj (show a < P'.nv by omega) (show b < P'.nv by omega) hab) hnd_r
  have hflat_perm : ((freshImg ++ I_sub.flatten) :: I_rest).flatten.Perm (freshImg ++
    I'.flatten) := by
    simp only [List.flatten_cons, List.append_assoc]
    refine List.Perm.append_left freshImg ?_
    rw [hI'_split, List.flatten_append]; exact List.perm_append_comm
  change ((F₀ :: H_sub.flatten) :: H_rest).length = P.holes.length ∧
    ((freshImg ++ I_sub.flatten) :: I_rest).length = P.holes.length ∧
      (unplacedFaces P φ L).Perm ((F₀ :: H_sub.flatten) :: H_rest).flatten ∧
      ((freshImg ++ I_sub.flatten) :: I_rest).flatten.Nodup ∧
      (∀ x ∈ ((freshImg ++ I_sub.flatten) :: I_rest).flatten,
        x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x)
  rw [hph]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hH_rest_len]
  · simp [hI_rest_len]
  · refine hunp_perm.trans ?_
    simp only [List.flatten_cons, List.cons_append]
    refine List.Perm.cons F₀ (hH'_perm.trans ?_)
    rw [hH'_split, List.flatten_append]; exact List.perm_append_comm
  · refine (List.Perm.nodup_iff hflat_perm).mpr ?_
    rw [List.nodup_append]
    refine ⟨hfr_nd, hI'_nd, fun x hxF y hyI hxy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hxF
    exact (hI'_disj y hyI).2 u (by have := freshRange_lt' hu; omega) hxy
  · intro x hx
    rcases List.mem_append.mp (hflat_perm.subset hx) with hxF | hxI
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hxF
      have hult : u < P'.nv := by have := freshRange_lt' hu; omega
      have huge : P.nv ≤ u := freshRange_ge' hu
      refine ⟨mem_vertsF_of_lt_nv hemb' hult, fun v hv hEq => ?_⟩
      have hEq' : φ' v = φ' u := by rw [hφ_eq v hv]; exact hEq
      have := hemb'.inj (show v < P'.nv by omega) hult hEq'; omega
    · obtain ⟨hxv, hxne⟩ := hI'_disj x hxI
      exact ⟨hxv, fun v hv hEq => hxne v (by omega) (by rw [hφ_eq v hv]; exact hEq)⟩

private theorem placed_darts_length_le {L : fgraph ℕ} {hL : GoodList L}
    {P : PeelState} {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    (placedDarts P φ).length ≤ (listOfDarts L).length :=
  List.Subperm.length_le (List.subperm_of_subset hemb.finals_darts_nodup
    (fun _ h => placedDarts_subset_listOfDarts hemb h))

/-- Every vertex of a hole of `P` lies in one of the faces that the partition of the holes of `P'`
assigns to it. -/
private theorem hole_partition_cover_step {L : fgraph ℕ} (hL : GoodList L)
    (P : PeelState) (φ : ℕ → ℕ) (hemb : Embeds P L hL φ) (P' : PeelState) (φ' : ℕ → ℕ)
    (hφ_eq : ∀ v < P.nv, φ' v = φ v) (hemb' : Embeds P' L hL φ') (H' : List (List (List ℕ)))
    (I' : List (List ℕ)) (hH'_len : H'.length = P'.holes.length)
    (hI'_len : I'.length = P'.holes.length)
    (hH'_cov : ∀ (j : ℕ) (hj : j < P'.holes.length) (hj' : j < H'.length),
          ∀ v ∈ P'.holes[j], ∃ F ∈ H'[j], φ' v ∈ F) (h₀ : List ℕ) (rest : List (List ℕ))
    (hph : P.holes = h₀ :: rest) (hnv_le : P.nv ≤ P'.nv) (newFace : List ℕ)
    (subHoles : List (List ℕ))
    (hP'_hol : P'.holes = rest ++ subHoles)
    (hcov0 : ∀ v ∈ h₀, v ∈ newFace ∨ ∃ sh ∈ subHoles, v ∈ sh) :
    let F₀ : List ℕ := faceOfFinal P' L φ' newFace
    ∀ (_hnf_in : newFace ∈ P'.finals),
    let H_rest : List (List (List ℕ)) := List.take rest.length H'
    let H_sub : List (List (List ℕ)) := List.drop rest.length H'
    let I_rest : List (List ℕ) := List.take rest.length I'
    let I_sub : List (List ℕ) := List.drop rest.length I'
    ∀ (_hI_rest_len : I_rest.length = rest.length),
    ∀ (_hH_sub_len : H_sub.length = subHoles.length),
    ∀ (_hI_sub_len : I_sub.length = subHoles.length),
    ∀ (j : ℕ),
    ∀ (_hj : j < (h₀ :: rest).length),
    ∀ (_hj' : j < ((F₀ :: H_sub.flatten) :: H_rest).length),
    ∀ (v : ℕ),
    ∀ (_hv : v ∈ (h₀ :: rest)[j]),
    ∃ F ∈ ((F₀ :: H_sub.flatten) :: H_rest)[j], φ v ∈ F := by
  intro F₀ hnf_in H_rest H_sub I_rest I_sub hI_rest_len hH_sub_len hI_sub_len j hj hj' v hv
  cases j with
  | zero =>
    simp only [List.getElem_cons_zero] at hv ⊢
    rcases hcov0 v hv with hvnf | ⟨sh, hsh, hvsh⟩
    · refine ⟨F₀, List.mem_cons_self, ?_⟩
      have hv_lt : v < P.nv := hemb.holes_verts h₀
        (by rw [hph]; exact List.mem_cons_self) v hv
      rw [← hφ_eq v hv_lt]; exact (mem_faceOfFinal_iff hemb' hnf_in (by omega)).mpr hvnf
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hsh
      have hk' : rest.length + k < P'.holes.length := by
        rw [hP'_hol, List.length_append]
        omega
      have hv_sh' : v ∈ P'.holes[rest.length + k]'hk' := by
        simpa [hP'_hol, List.getElem_append_right (Nat.le_add_right rest.length k)] using
          hvsh
      obtain ⟨F, hFH', hFv⟩ := hH'_cov (rest.length + k) hk' (by omega) v hv_sh'
      have hv_lt : v < P.nv := hemb.holes_verts h₀
        (by rw [hph]; exact List.mem_cons_self) v hv
      rw [hφ_eq v hv_lt] at hFv
      refine ⟨F, List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨H'[rest.length + k]'(by
        omega), ?_, hFH'⟩), hFv⟩
      have hget : H_sub[k]'(by omega) = H'[rest.length + k]'(by omega) := List.getElem_drop
      rw [← hget]; exact List.getElem_mem (by omega)
  | succ j' =>
    simp only [List.getElem_cons_succ] at hv ⊢
    have hj'_rest : j' < rest.length := by simp at hj; omega
    have hj'_P' : j' < P'.holes.length := by rw [hP'_hol, List.length_append]; omega
    have hv' : v ∈ P'.holes[j']'hj'_P' := by
      simpa [hP'_hol, List.getElem_append_left hj'_rest] using hv
    obtain ⟨F, hFH', hFv⟩ := hH'_cov j' hj'_P' (by omega) v hv'
    have hr : rest[j'] ∈ P.holes := by
      rw [hph]
      exact List.mem_cons_of_mem _ (List.getElem_mem hj'_rest)
    have hv_lt : v < P.nv := hemb.holes_verts _ hr v hv
    rw [hφ_eq v hv_lt] at hFv
    exact ⟨F, by simpa [H_rest, List.getElem_take] using hFH', hFv⟩

private theorem hole_partition_euler_aux
    {maxFace maxVerts : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (hmaxV : ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, ∃ d ∈ listOfDarts L, d.1 = v) → vs.length ≤
      maxVerts) :
    ∀ (rem : ℕ) (P : PeelState) (φ : ℕ → ℕ),
      Embeds P L hL φ →
      (listOfDarts L).length - (placedDarts P φ).length ≤ rem →
      ∃ (H_faces : List (List (List ℕ))) (H_int : List (List ℕ)),
        H_faces.length = P.holes.length ∧
        H_int.length = P.holes.length ∧
        (unplacedFaces P φ L).Perm H_faces.flatten ∧
        H_int.flatten.Nodup ∧
        (∀ x ∈ H_int.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j < H_int.length),
          ((H_faces[j]'hj').map (fun F => F.length - 2)).sum =
            ((P.holes[j]'hj).length - 2) + 2 * (H_int[j]'hj'').length) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj →
          ∃ F ∈ H_faces[j]'hj', φ v ∈ F) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈
          H_faces[j]'hj' →
          ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j < H_int.length)
          (F : List ℕ), F ∈ H_faces[j]'hj' → ∀ x ∈ F, x ∈ (P.holes[j]'hj).map φ ∨ x ∈ H_int[j]'hj'')
            := by
  intro rem; induction rem with
  | zero =>
    intro P φ hemb hrem0
    by_cases hnil : P.holes = []
    · exact hole_partition_empty hUniq hRest P φ hemb hnil
    · exfalso
      have hidx : 0 < P.holes.length := List.length_pos_of_ne_nil hnil
      obtain ⟨P', _, φ', _, hemb', hgt⟩ := staticPeel_step hUniq hGN hRest hemb hmaxF hmaxV hidx 0
      have hle' := placed_darts_length_le hemb'
      omega
  | succ rem ih =>
    intro P φ hemb hrem
    by_cases hnil : P.holes = []
    · exact hole_partition_empty hUniq hRest P φ hemb hnil
    · have hidx : 0 < P.holes.length := List.length_pos_of_ne_nil hnil
      obtain ⟨P', hP'_mem, φ', hφ_eq, hemb', hgt⟩ := staticPeel_step hUniq hGN hRest hemb hmaxF
        hmaxV hidx 0
      have hle' := placed_darts_length_le hemb'
      obtain ⟨H', I', hH'_len, hI'_len, hH'_perm, hI'_nd, hI'_disj, hI'_eul, hH'_cov, hH'_own,
        hH'_vert⟩ :=
        ih P' φ' hemb' (by omega)
      cases hph : P.holes with
      | nil => exact absurd hph hnil
      | cons h₀ rest =>
        have hh₀_ge2 : 2 ≤ h₀.length := by
          have hv0 := hemb.holes_valid h₀ (by rw [hph]; exact List.mem_cons_self)
          have hge3 : 3 ≤ (h₀.map φ).length := hv0.1
          simp only [List.length_map] at hge3; omega
        obtain ⟨hnv_le, newFace, subHoles, hP'_fin, hP'_hol, heul_step, hnf_v, hsh_v, hcov0, hfr_nf⟩
          :=
          peel_step_euler_cover hph hh₀_ge2 hP'_mem
        let F₀ := faceOfFinal P' L φ' newFace
        have hnf_in : newFace ∈ P'.finals := by rw [hP'_fin]; exact List.mem_cons_self
        have hF₀_len : F₀.length = newFace.length := length_faceOfFinal hemb' hnf_in
        let H_rest := H'.take rest.length
        let H_sub := H'.drop rest.length
        let I_rest := I'.take rest.length
        let I_sub := I'.drop rest.length
        let freshImg := (freshRange P.nv (P'.nv - P.nv)).map φ'
        have hH_rest_len : H_rest.length = rest.length := by
          rw [List.length_take, hH'_len, hP'_hol, List.length_append]; omega
        have hI_rest_len : I_rest.length = rest.length := by
          rw [List.length_take, hI'_len, hP'_hol, List.length_append]; omega
        have hH_sub_len : H_sub.length = subHoles.length := by
          rw [List.length_drop, hH'_len, hP'_hol, List.length_append]; omega
        have hI_sub_len : I_sub.length = subHoles.length := by
          rw [List.length_drop, hI'_len, hP'_hol, List.length_append]; omega
        obtain ⟨hfaces_len, hint_len, hfaces_perm, hint_nd, hint_disj⟩ :=
          reassemble_hole_partition hUniq hemb hemb' hφ_eq hnv_le hph hP'_fin hP'_hol hH'_len
            hI'_len hH'_perm hI'_nd hI'_disj
        rw [hph] at hfaces_len hint_len
        refine ⟨(F₀ :: H_sub.flatten) :: H_rest, (freshImg ++ I_sub.flatten) :: I_rest,
          hfaces_len, hint_len, hfaces_perm, hint_nd, hint_disj, ?_, ?_, ?_, ?_⟩
        · intro j hj hj' hj''
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.map_cons, List.sum_cons, hF₀_len,
              list_sum_map_sub_flatten, List.length_append, list_sum_map_len_flatten]
            have hfl : freshImg.length = P'.nv - P.nv := by simp [freshImg, freshRange_length]
            have hsum_eq : (H_sub.map fun l => (l.map fun F => F.length - 2).sum).sum =
                (subHoles.map fun sh => sh.length - 2).sum + 2 * (I_sub.map List.length).sum :=
              sum_subholes_euler hP'_hol hH'_len hI'_len hI'_eul
            omega
          | succ j' =>
            simp only [List.getElem_cons_succ]
            have hj'_rest : j' < rest.length := by simp at hj; omega
            have hcur := hI'_eul j' (by rw [hP'_hol, List.length_append]; omega)
              (by rw [hH'_len, hP'_hol, List.length_append]; omega)
              (by rw [hI'_len, hP'_hol, List.length_append]; omega)
            simpa [H_rest, I_rest, hP'_hol, List.getElem_take, List.getElem_append_left hj'_rest]
              using hcur
        · intro j hj hj' v hv
          exact hole_partition_cover_step hL P φ hemb P' φ' hφ_eq hemb' H' I' hH'_len
            hI'_len hH'_cov h₀ rest hph hnv_le newFace subHoles hP'_hol hcov0 hnf_in
            hI_rest_len hH_sub_len hI_sub_len j hj hj' v hv
        · intro j hj hj' F hF v hv hFv
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hF ⊢
            rcases List.mem_cons.mp hF with rfl | hFsub
            · have hvnf : v ∈ newFace := (mem_faceOfFinal_iff hemb' hnf_in (by omega)).mp (by
                rwa [hφ_eq v hv])
              rcases hnf_v v hvnf with hvh0 | hge
              · exact hvh0
              · omega
            · obtain ⟨L_sh, hL_sh, hFL_sh⟩ := List.mem_flatten.mp hFsub
              obtain ⟨k, hk_sub, rfl⟩ := List.mem_iff_getElem.mp hL_sh
              have hk_P' : rest.length + k < P'.holes.length := by
                rw [hP'_hol, List.length_append]
                omega
              have hF_in' : F ∈ H'[rest.length + k]'(by omega) := by
                simpa [H_sub, List.getElem_drop] using hFL_sh
              have hv_sh := hH'_own (rest.length + k) hk_P' (by omega) F hF_in' v
                (by omega) (by rwa [hφ_eq v hv])
              have hsh_mem : P'.holes[rest.length + k]'hk_P' ∈ subHoles := by
                simp [hP'_hol, List.getElem_append_right (Nat.le_add_right rest.length k)]
              rcases hsh_v _ hsh_mem v hv_sh with hvh0 | hge
              · exact hvh0
              · omega
          | succ j' =>
            simp only [List.getElem_cons_succ] at hF ⊢
            have hj'_rest : j' < rest.length := by simp at hj; omega
            have hj'_P' : j' < P'.holes.length := by rw [hP'_hol, List.length_append]; omega
            have hF_in' : F ∈ H'[j']'(by omega) := by simpa [H_rest, List.getElem_take] using hF
            have hv_r := hH'_own j' hj'_P' (by omega) F hF_in' v (by omega) (by rwa [hφ_eq v hv])
            simpa [hP'_hol, List.getElem_append_left hj'_rest] using hv_r
        · intro j hj hj' hj'' F hF x hx
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hF ⊢
            rcases List.mem_cons.mp hF with rfl | hFsub
            · obtain ⟨_, hcF⟩ := faceOfFinal_spec hemb' hnf_in
              obtain ⟨rn, hrn⟩ := hcF
              change x ∈ faceOfFinal P' L φ' newFace at hx
              rw [hrn, List.mem_rotate] at hx
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
              rcases hnf_v u hu with hvh0 | hge
              · left
                have hu_old : u < P.nv :=
                  hemb.holes_verts h₀ (by rw [hph]; exact List.mem_cons_self) u hvh0
                exact List.mem_map.mpr ⟨u, hvh0, (hφ_eq u hu_old).symm⟩
              · right; apply List.mem_append_left
                have hu' := hemb'.finals_verts newFace hnf_in u hu
                exact List.mem_map.mpr ⟨u, mem_freshRange_iff.mpr ⟨hge, by omega⟩, rfl⟩
            · obtain ⟨L_sh, hL_sh, hFL_sh⟩ := List.mem_flatten.mp hFsub
              obtain ⟨k, hk_sub, rfl⟩ := List.mem_iff_getElem.mp hL_sh
              have hk_P' : rest.length + k < P'.holes.length := by
                rw [hP'_hol, List.length_append]
                omega
              have hF_in' : F ∈ H'[rest.length + k]'(by omega) := by
                simpa [H_sub, List.getElem_drop] using hFL_sh
              rcases hH'_vert (rest.length + k) hk_P' (by omega) (by omega) F hF_in' x hx with hmap
                | hIin
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmap
                have hsh_mem : P'.holes[rest.length + k]'hk_P' ∈ subHoles := by
                  simp [hP'_hol, List.getElem_append_right (Nat.le_add_right rest.length k)]
                rcases hsh_v _ hsh_mem u hu with hvh0 | hge
                · left
                  have hu_old : u < P.nv :=
                    hemb.holes_verts h₀ (by rw [hph]; exact List.mem_cons_self) u hvh0
                  exact List.mem_map.mpr ⟨u, hvh0, (hφ_eq u hu_old).symm⟩
                · right; apply List.mem_append_left
                  have hu' := hemb'.holes_verts _ (List.getElem_mem hk_P') u hu
                  exact List.mem_map.mpr ⟨u, mem_freshRange_iff.mpr ⟨hge, by omega⟩, rfl⟩
              · right; apply List.mem_append_right
                refine List.mem_flatten.mpr ⟨I'[rest.length + k]'(by omega), ?_, hIin⟩
                have hget : I_sub[k]'(by omega) = I'[rest.length + k]'(by omega) :=
                  List.getElem_drop
                rw [← hget]; exact List.getElem_mem (by omega)
          | succ j' =>
            simp only [List.getElem_cons_succ] at hF ⊢
            have hj'_rest : j' < rest.length := by simp at hj; omega
            have hj'_P' : j' < P'.holes.length := by rw [hP'_hol, List.length_append]; omega
            have hF_in' : F ∈ H'[j']'(by omega) := by simpa [H_rest, List.getElem_take] using hF
            rcases hH'_vert j' hj'_P' (by omega) (by omega) F hF_in' x hx with hmap | hIin
            · left; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmap
              have hu_r : u ∈ rest[j']'hj'_rest := by
                simpa [hP'_hol, List.getElem_append_left hj'_rest] using hu
              have hr : rest[j'] ∈ P.holes := by
                rw [hph]
                exact List.mem_cons_of_mem _ (List.getElem_mem hj'_rest)
              have hu_lt : u < P.nv := hemb.holes_verts _ hr u hu_r
              exact List.mem_map.mpr ⟨u, hu_r, (hφ_eq u hu_lt).symm⟩
            · right; simpa [I_rest, List.getElem_take] using hIin

theorem hole_partition_euler_of_embeds
    {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht10 : tame10F L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {P : PeelState} {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    ∃ (H_faces : List (List (List ℕ))) (H_int : List (List ℕ)),
      H_faces.length = P.holes.length ∧
      H_int.length = P.holes.length ∧
      (unplacedFaces P φ L).Perm H_faces.flatten ∧
      H_int.flatten.Nodup ∧
      (∀ x ∈ H_int.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x) ∧
      (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j < H_int.length),
        ((H_faces[j]'hj').map (fun F => F.length - 2)).sum =
          ((P.holes[j]'hj).length - 2) + 2 * (H_int[j]'hj'').length) ∧
      (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj →
        ∃ F ∈ H_faces[j]'hj', φ v ∈ F) ∧
      (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈
        H_faces[j]'hj' →
        ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) ∧
      (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j < H_int.length)
        (F : List ℕ), F ∈ H_faces[j]'hj' → ∀ x ∈ F, x ∈ (P.holes[j]'hj).map φ ∨ x ∈ H_int[j]'hj'')
          :=
  hole_partition_euler_aux hUniq hGN hRest hmaxF (maxV_of_tame10 ht10)
    (listOfDarts L).length P φ hemb (Nat.sub_le _ _)

/-! ## §4 64-Bit-Stride Carry-Free Lane Arithmetic -/

/-- Read the selected 64-bit coefficient from the packed azimuth accumulator. -/
def azGet64 (a c : ℕ) : ℕ :=
  (a / 2 ^ (64 * c)) % 2 ^ 64

theorem azMask64_eq : azMask64 = 2 ^ 64 - 1 := by decide
theorem azLim64_eq : azLim64 = 2 ^ 64 := by decide

theorem land_azMask64 (a : ℕ) : Nat.land a azMask64 = a % 2 ^ 64 := by
  rw [azMask64_eq]
  change a &&& (2 ^ 64 - 1) = a % 2 ^ 64
  exact Nat.and_two_pow_sub_one_eq_mod a 64

theorem shiftRight_64 (a : ℕ) : Nat.shiftRight a 64 = a / 2 ^ 64 := by
  change a >>> 64 = a / 2 ^ 64; exact Nat.shiftRight_eq_div_pow a 64

theorem azGet64_div_64 (a c : ℕ) : azGet64 (a / 2 ^ 64) c = azGet64 a (c + 1) := by
  unfold azGet64; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 3; omega

theorem azGet64_zero (a : ℕ) : azGet64 a 0 = Nat.land a azMask64 := by
  unfold azGet64; rw [land_azMask64]; simp

theorem azAddSlot_snd (a t col val : ℕ) : (azAddSlot a t col val).2 = t + val := rfl
theorem azAddSlot_fst (a t col val : ℕ) :
    (azAddSlot a t col val).1 = a + val * 2 ^ (64 * col) := by
  unfold azAddSlot
  have hs1 : Nat.shiftLeft col 6 = 64 * col := by
    change col <<< 6 = 64 * col; rw [Nat.shiftLeft_eq]; omega
  rw [hs1]; change a + val <<< (64 * col) = _; rw [Nat.shiftLeft_eq]

private theorem azGet64_add_mul_pow (a val col c : ℕ) (hfit : azGet64 a col + val < 2 ^ 64) :
    azGet64 (a + val * 2 ^ (64 * col)) c = if c = col then azGet64 a c + val else azGet64 a c := by
  have hp_pos : 0 < 2 ^ (64 * col) := Nat.two_pow_pos _
  have h64_pos : 0 < 2 ^ 64 := Nat.two_pow_pos _
  by_cases hcc : c = col
  · subst hcc; simp only [↓reduceIte, azGet64]
    have hq : (a + val * 2 ^ (64 * c)) / 2 ^ (64 * c) = a / 2 ^ (64 * c) + val := by
      rw [Nat.add_mul_div_right _ _ hp_pos]
    rw [hq]
    have hdm := Nat.div_add_mod (a / 2 ^ (64 * c)) (2 ^ 64)
    have heq : a / 2 ^ (64 * c) + val = (a / 2 ^ (64 * c) % 2 ^ 64 + val) + 2 ^ 64 * (a / 2 ^ (64 *
      c) / 2 ^ 64) := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simpa [azGet64] using hfit)]
  · simp only [hcc, ↓reduceIte, azGet64]
    rcases Nat.lt_or_gt_of_ne hcc with hlt | hgt
    · have hd : 64 * col = 64 * c + 64 * (col - c) := by omega
      have hge1 : 1 ≤ col - c := by omega
      have hmul : val * 2 ^ (64 * col) = (val * 2 ^ (64 * (col - c))) * 2 ^ (64 * c) := by
        rw [hd, Nat.pow_add]; ring
      rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      have hdvd : 2 ^ 64 ∣ 2 ^ (64 * (col - c)) := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, show val * (2 ^ 64 * q) = 2 ^ 64 * (val * q) by ring, Nat.add_mul_mod_self_left]
    · have hdm := Nat.div_add_mod (a / 2 ^ (64 * col)) (2 ^ 64)
      have hdiv_col : (a + val * 2 ^ (64 * col)) / 2 ^ (64 * col) = a / 2 ^ (64 * col) + val :=
        Nat.add_mul_div_right _ _ hp_pos
      have hdiv_next : (a + val * 2 ^ (64 * col)) / 2 ^ (64 * (col + 1)) = a / 2 ^ (64 * (col + 1))
        := by
        rw [show 2 ^ (64 * (col + 1)) = 2 ^ (64 * col) * 2 ^ 64 by rw [← Nat.pow_add]; congr 1,
            ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_col]
        have heq : a / 2 ^ (64 * col) + val = (a / 2 ^ (64 * col) % 2 ^ 64 + val) + 2 ^ 64 * (a / 2
          ^ (64 * col) / 2 ^ 64) := by omega
        rw [heq, Nat.mul_comm (2 ^ 64), Nat.add_mul_div_right _ _ h64_pos,
            Nat.div_eq_of_lt (by simpa [azGet64] using hfit), Nat.zero_add]
      have hsplit : 2 ^ (64 * c) = 2 ^ (64 * (col + 1)) * 2 ^ (64 * (c - (col + 1))) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_next]

private theorem azGet64_le_sum {a N c : ℕ} (hc : c < N) :
    azGet64 a c ≤ ∑ j ∈ Finset.range N, azGet64 a j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hc)

private theorem sum_azGet64_add_slot {a N col val : ℕ} (hcol : col < N)
    (hsum : ∑ j ∈ Finset.range N, azGet64 a j + val < 2 ^ 64)
    (hz : ∀ j ≥ N, azGet64 a j = 0) :
    (∀ j ≥ N, azGet64 (a + val * 2 ^ (64 * col)) j = 0) ∧
    (∑ j ∈ Finset.range N, azGet64 (a + val * 2 ^ (64 * col)) j =
      ∑ j ∈ Finset.range N, azGet64 a j + val) := by
  have hle : azGet64 a col ≤ ∑ j ∈ Finset.range N, azGet64 a j := azGet64_le_sum hcol
  have hfit : azGet64 a col + val < 2 ^ 64 := by omega
  constructor
  · intro j hj
    rw [azGet64_add_mul_pow _ _ _ _ hfit, ite_eq_right (by omega)]
    exact hz j hj
  · calc ∑ j ∈ Finset.range N, azGet64 (a + val * 2 ^ (64 * col)) j
        = ∑ j ∈ Finset.range N, (if j = col then azGet64 a j + val else azGet64 a j) :=
          Finset.sum_congr rfl fun j _ => azGet64_add_mul_pow _ _ _ _ hfit
      _ = ∑ j ∈ Finset.range N, (azGet64 a j + if j = col then val else 0) :=
          Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ = ∑ j ∈ Finset.range N, azGet64 a j + ∑ j ∈ Finset.range N, (if j = col then val else 0) :=
          Finset.sum_add_distrib
      _ = ∑ j ∈ Finset.range N, azGet64 a j + val := by
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hcol)]

private theorem dot64_add_slot {a N col val : ℕ} {x : ℕ → ℝ} (hcol : col < N)
    (hsum : ∑ j ∈ Finset.range N, azGet64 a j + val < 2 ^ 64) :
    (∑ j ∈ Finset.range N, (azGet64 (a + val * 2 ^ (64 * col)) j : ℝ) * x j) =
      (∑ j ∈ Finset.range N, (azGet64 a j : ℝ) * x j) + (val : ℝ) * x col := by
  have hle : azGet64 a col ≤ ∑ j ∈ Finset.range N, azGet64 a j := azGet64_le_sum hcol
  have hfit : azGet64 a col + val < 2 ^ 64 := by omega
  calc ∑ j ∈ Finset.range N, (azGet64 (a + val * 2 ^ (64 * col)) j : ℝ) * x j
      = ∑ j ∈ Finset.range N, ((azGet64 a j : ℝ) * x j + if j = col then (val : ℝ) * x j else 0) :=
        Finset.sum_congr rfl fun j _ => by
          rw [azGet64_add_mul_pow _ _ _ _ hfit]; split_ifs <;> push_cast <;> ring
    _ = (∑ j ∈ Finset.range N, (azGet64 a j : ℝ) * x j) + ∑ j ∈ Finset.range N, (if j = col then
      (val : ℝ) * x j else 0) :=
        Finset.sum_add_distrib
    _ = (∑ j ∈ Finset.range N, (azGet64 a j : ℝ) * x j) + (val : ℝ) * x col := by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hcol)]

private theorem azAddSlot_spec {N : ℕ} {x : ℕ → ℝ} {a t col val : ℕ}
    (hz : ∀ j ≥ N, azGet64 a j = 0) (hs : ∑ j ∈ Finset.range N, azGet64 a j = t)
    (hcol : col < N) (hlt : t + val < 2 ^ 64) :
    let p := azAddSlot a t col val
    (∀ j ≥ N, azGet64 p.1 j = 0) ∧
    (∑ j ∈ Finset.range N, azGet64 p.1 j = p.2) ∧
    (∑ j ∈ Finset.range N, (azGet64 p.1 j : ℝ) * x j) =
      (∑ j ∈ Finset.range N, (azGet64 a j : ℝ) * x j) + (val : ℝ) * x col := by
  have hfst := azAddSlot_fst a t col val
  have hsnd := azAddSlot_snd a t col val
  change (∀ j ≥ N, azGet64 (azAddSlot a t col val).1 j = 0) ∧
    (∑ j ∈ Finset.range N, azGet64 (azAddSlot a t col val).1 j = (azAddSlot a t col val).2) ∧ _
  rw [hfst, hsnd]
  have hsum : ∑ j ∈ Finset.range N, azGet64 a j + val < 2 ^ 64 := by rwa [hs]
  obtain ⟨hz', hs'⟩ := sum_azGet64_add_slot hcol hsum hz
  exact ⟨hz', by rw [hs', hs], dot64_add_slot (x := x) hcol hsum⟩

/-- Real dot product of the unpacked coefficients with the first N quantities. -/
def azDot (N : ℕ) (x : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (azGet64 a j : ℝ) * x j

/-- The packed coefficients vanish past the active columns and sum to the stored total. -/
structure AzSlots (N : ℕ) (a t : ℕ) : Prop where
  z : ∀ j ≥ N, azGet64 a j = 0
  s : ∑ j ∈ Finset.range N, azGet64 a j = t

/-- Positive and negative accumulators encode the coefficients and certify the scaled lower
bound. -/
structure AzInv (N : ℕ) (x : ℕ → ℝ) (aP aN tP tN gp gn : ℕ) : Prop where
  sP : AzSlots N aP tP
  sN : AzSlots N aN tN
  ineq : (gp : ℝ) - (gn : ℝ) ≤ (1000000 : ℝ) * (azDot N x aP - azDot N x aN)

theorem azInv_zero (N : ℕ) (x : ℕ → ℝ) : AzInv N x 0 0 0 0 0 0 where
  sP := ⟨fun _ _ => by simp [azGet64], by simp [azGet64]⟩
  sN := ⟨fun _ _ => by simp [azGet64], by simp [azGet64]⟩
  ineq := by simp [azDot, azGet64]

theorem azSlots_add {N a t col val : ℕ} {x : ℕ → ℝ}
    (h : AzSlots N a t) (hcol : col < N) (hlt : t + val < 2 ^ 64) :
    AzSlots N (azAddSlot a t col val).1 (azAddSlot a t col val).2 ∧
    azDot N x (azAddSlot a t col val).1 = azDot N x a + (val : ℝ) * x col := by
  obtain ⟨hz, hs, hd⟩ := azAddSlot_spec (x := x) h.z h.s hcol hlt
  exact ⟨⟨hz, hs⟩, hd⟩

/-! ## §5 Helper Lemmas for `azAccum*`, `azAddRangeP`, `azClose*`, & `listPairs` -/

theorem azGetOpt_eq_some {α : Type} {l : List α} {i : ℕ} {a : α}
    (h : azGetOpt l i = some a) : ∃ hi : i < l.length, l[i]'hi = a := by
  induction l generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨by simp, Option.some.inj h⟩
    | succ i' =>
      obtain ⟨hi, heq⟩ := ih h
      exact ⟨by simpa using Nat.succ_lt_succ hi, heq⟩

theorem azGetNat_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    azGetNat l i = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (by simpa using hi)

theorem listLenAux_az_eq (l : List (List ℕ)) (acc : ℕ) : listLenAux l acc = acc + l.length := by
  induction l generalizing acc with
  | nil => simp [listLenAux]
  | cons _ _ ih => simp only [listLenAux, ih, List.length_cons]; omega

theorem listLenAux_nat_eq (l : List ℕ) (acc : ℕ) : listLenAux l acc = acc + l.length := by
  induction l generalizing acc with
  | nil => simp [listLenAux]
  | cons _ _ ih => simp only [listLenAux, ih, List.length_cons]; omega

theorem azBuildOff_spec (ls : List (List ℕ)) (acc : ℕ) :
    (azBuildOff ls acc).1 = acc + (ls.map List.length).sum ∧
    (azBuildOff ls acc).2.length = ls.length ∧
    ∀ (i : ℕ) (_hi : i < ls.length) (hi' : i < (azBuildOff ls acc).2.length),
      (azBuildOff ls acc).2[i]'hi' = acc + ((ls.take i).map List.length).sum := by
  induction ls generalizing acc with
  | nil => exact ⟨by simp [azBuildOff], by simp [azBuildOff], fun i hi => by simp at hi⟩
  | cons f fs ih =>
    obtain ⟨htot, hlen, hget⟩ := ih (acc + f.length)
    have hfl : listLenAux f 0 = f.length := by simpa using listLenAux_nat_eq f 0
    have heq_add : acc.add f.length = acc + f.length := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [azBuildOff, hfl, heq_add, List.map_cons, List.sum_cons]
      rw [htot]; omega
    · simp only [azBuildOff, hfl, heq_add, List.length_cons, hlen]
    · intro i hi hi'
      cases i with
      | zero => simp [azBuildOff]
      | succ i' =>
        have hi_fs : i' < fs.length := by simpa using hi
        have hi'_fs : i' < (azBuildOff fs (acc + f.length)).2.length := by omega
        have hg := hget i' hi_fs hi'_fs
        simp only [azBuildOff, hfl, heq_add, List.getElem_cons_succ, List.take_succ_cons,
          List.map_cons, List.sum_cons]
        rw [hg]; omega

private theorem azAllLt_spec {nv : ℕ} {l : List ℕ} (h : azAllLt nv l = true) : ∀ v ∈ l, v < nv := by
  induction l with
  | nil => intro _ hv; cases hv
  | cons x xs ih =>
    simp only [azAllLt, Bool.and_eq_true, Nat.blt_eq] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact h.1
    · exact ih h.2 v hv'

private theorem azNoAdjEq_spec {l : List ℕ} {first : ℕ} (h : azNoAdjEq l first = true) :
    (∀ (j : ℕ) (hj : j + 1 < l.length), l[j]'(by omega) ≠ l[j + 1]'hj) ∧
    (∀ (hl : 0 < l.length), l[l.length - 1]'(by omega) ≠ first) := by
  induction l with
  | nil => exact ⟨fun j hj => by simp at hj, fun hl => by simp at hl⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [azNoAdjEq, Bool.not_eq_true'] at h
      refine ⟨fun j hj => by simp at hj, ?_⟩
      intro _ he
      change x = first at he
      rw [he, Nat.beq_refl] at h
      exact Bool.noConfusion h
    | cons y rest =>
      simp only [azNoAdjEq, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h1, h2⟩ := ih h.2
      have hne : x ≠ y := fun he => by subst he; simp at h
      refine ⟨fun j hj => ?_, fun _ => by simpa [Nat.succ_sub_succ_eq_sub] using h2 (by simp)⟩
      cases j with
      | zero => exact hne
      | succ j' => exact h1 j' (by simpa using hj)

theorem azValidFinals_spec {nv : ℕ} {fs : List (List ℕ)} (h : azValidFinals nv fs = true) :
    ∀ f ∈ fs, 3 ≤ f.length ∧ f.length ≤ 6 ∧ (∀ v ∈ f, v < nv) ∧
      (∀ (j : ℕ) (hj : j < f.length), f[j]'hj ≠ f[(j + 1) % f.length]'(Nat.mod_lt _ (by omega))) :=
        by
  induction fs with
  | nil => intro _ hf; cases hf
  | cons f rest ih =>
    cases f with
    | nil => simp [azValidFinals] at h
    | cons a as =>
      simp only [azValidFinals, Bool.and_eq_true, Nat.ble_eq, listLenAux_nat_eq, Nat.zero_add] at h
      obtain ⟨⟨⟨⟨h3, h6⟩, hall⟩, hno⟩, hrest⟩ := h
      obtain ⟨hadj, hwrap⟩ := azNoAdjEq_spec hno
      intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
      · refine ⟨h3, h6, azAllLt_spec hall, fun j hj => ?_⟩
        by_cases hlt : j + 1 < (a :: as).length
        · have hm : (j + 1) % (a :: as).length = j + 1 := Nat.mod_eq_of_lt hlt
          rw [show (a :: as)[(j + 1) % (a :: as).length]'(Nat.mod_lt _ (by omega)) = (a :: as)[j +
            1]'hlt by
            congr 1]
          exact hadj j hlt
        · have heq : j + 1 = (a :: as).length := by omega
          have hm : (j + 1) % (a :: as).length = 0 := by rw [heq, Nat.mod_self]
          have hje : j = (a :: as).length - 1 := by omega
          simpa [hm, hje] using hwrap (by simp)
      · exact ih hrest g hg'

theorem azValidHoles_spec {nv : ℕ} {hs : List (List ℕ)} (h : azValidHoles nv hs = true) :
    ∀ g ∈ hs, 2 ≤ g.length ∧ g.length ≤ 15 ∧ ∀ v ∈ g, v < nv := by
  induction hs with
  | nil => intro _ hg; cases hg
  | cons g rest ih =>
    simp only [azValidHoles, Bool.and_eq_true, Nat.ble_eq, listLenAux_nat_eq, Nat.zero_add] at h
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨h.1.1.1, h.1.1.2, azAllLt_spec h.1.2⟩
    · exact ih h.2 x hx'

theorem azEIdx_sym (u v : ℕ) : azEIdx u v = azEIdx v u := by
  unfold azEIdx
  by_cases h1 : u ≤ v
  · by_cases h2 : v ≤ u
    · have : u = v := by omega
      subst this; rfl
    · simp [Nat.ble_eq.mpr h1, Nat.ble_eq, h2]
  · have h2 : v ≤ u := by omega
    simp [Nat.ble_eq, h1, Nat.ble_eq.mpr h2]

theorem azEIdx_lt {u v nv : ℕ} (hu : u < nv) (hv : v < nv) (hne : u ≠ v) :
    azEIdx u v < nv * (nv - 1) / 2 := by
  have hle : ∀ a b, a < b → b < nv → b * (b - 1) / 2 + a < nv * (nv - 1) / 2 := by
    intro a b hab hbn
    have hd1 : 2 ∣ b * (b - 1) := Nat.even_mul_pred_self b |>.two_dvd
    have hd2 : 2 ∣ nv * (nv - 1) := Nat.even_mul_pred_self nv |>.two_dvd
    have hmul : b * (b - 1) + 2 * a + 2 ≤ nv * (nv - 1) := by
      have hb1 : b + 1 ≤ nv := by omega
      have ha1 : a + 1 ≤ b := by omega
      have : b * (b - 1) + 2 * b = (b + 1) * b := by
        cases b with | zero => omega | succ b' => simp only [Nat.add_sub_cancel]; ring
      have hmono : (b + 1) * b ≤ nv * (nv - 1) := Nat.mul_le_mul hb1 (by omega)
      omega
    rcases hd1 with ⟨q1, hq1⟩
    rcases hd2 with ⟨q2, hq2⟩
    omega
  unfold azEIdx
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · simp only [Nat.ble_eq.mpr (le_of_lt hlt), ↓reduceIte]
    exact hle u v hlt hv
  · have hb : Nat.ble u v = false := by
      cases h : Nat.ble u v with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp h) (by omega)
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact hle v u hgt hu

theorem azAddFaceVertSlot_mono {v off : ℕ} :
    ∀ (us : List ℕ) (j mult a t : ℕ) (hit : Bool) (cont : ℕ → ℕ → Bool → Bool),
      (∀ a' t' hit', cont a' t' hit' = true → t' < 2 ^ 64) →
      azAddFaceVertSlot v off j mult us a t hit cont = true →
      t < 2 ^ 64 ∧ t + (us.filter (fun u => Nat.beq u v)).length * (mult * azSC) < 2 ^ 64 := by
  intro us; induction us with
  | nil =>
    intro j mult a t hit cont hlt hrun
    simp only [azAddFaceVertSlot, List.filter_nil, List.length_nil, Nat.zero_mul,
      Nat.add_zero] at hrun ⊢
    exact ⟨hlt a t hit hrun, hlt a t hit hrun⟩
  | cons u us ih =>
    intro j mult a t hit cont hlt hrun
    unfold azAddFaceVertSlot at hrun
    by_cases huv : u = v
    · simp only [Nat.beq_eq.mpr huv, ↓reduceIte] at hrun
      obtain ⟨h1, h2⟩ := ih (j + 1) mult (azAddSlot a t (off + j) (mult * azSC)).1
        (t + mult * azSC) true cont hlt hrun
      have hlen : ((u :: us).filter (fun w => Nat.beq w v)).length =
          (us.filter (fun w => Nat.beq w v)).length + 1 := by
        simp [Nat.beq_eq.mpr huv]
      rw [hlen]
      have : t + ((us.filter (fun w => Nat.beq w v)).length + 1) * (mult * azSC) =
          t + mult * azSC + (us.filter (fun w => Nat.beq w v)).length * (mult * azSC) := by ring
      exact ⟨by omega, by omega⟩
    · have hb : Nat.beq u v = false := by
        cases h : Nat.beq u v with
        | false => rfl
        | true => exact absurd (Nat.beq_eq.mp h) huv
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
      have hlen : ((u :: us).filter (fun w => Nat.beq w v)).length =
          (us.filter (fun w => Nat.beq w v)).length := by simp [hb]
      rw [hlen]; exact ih (j + 1) mult a t hit cont hlt hrun

theorem azAddFaceVertSlot_spec {N v off : ℕ} {x : ℕ → ℝ} :
    ∀ (us : List ℕ) (j mult a t : ℕ) (hit : Bool) (cont : ℕ → ℕ → Bool → Bool),
      off + j + us.length ≤ N →
      AzSlots N a t →
      (∀ a' t' hit', cont a' t' hit' = true → t' < 2 ^ 64) →
      (∀ a' t' hit', cont a' t' hit' = true → AzSlots N a' t' →
        azDot N x a' = azDot N x a +
          ((mult * azSC : ℕ) : ℝ) * (((us.zipIdx j).filter (fun p => Nat.beq p.1 v)).map (fun p => x
            (off + p.2))).sum →
        (hit' = true ↔ hit = true ∨ v ∈ us) → False) →
      azAddFaceVertSlot v off j mult us a t hit cont = true → False := by
  intro us; induction us with
  | nil =>
    intro j mult a t hit cont _ hsl _ hcont hrun
    exact hcont a t hit hrun hsl (by simp) (by simp)
  | cons u us ih =>
    intro j mult a t hit cont hN hsl hlt hcont hrun
    have hmo := azAddFaceVertSlot_mono (u :: us) j mult a t hit cont hlt hrun
    unfold azAddFaceVertSlot at hrun
    by_cases huv : u = v
    · simp only [Nat.beq_eq.mpr huv, ↓reduceIte] at hrun
      have hstep_lt : t + mult * azSC < 2 ^ 64 := by
        have hlen : 1 ≤ ((u :: us).filter (fun w => Nat.beq w v)).length := by
          simp [Nat.beq_eq.mpr huv]
        have : mult * azSC ≤ ((u :: us).filter (fun w => Nat.beq w v)).length * (mult * azSC) :=
          Nat.le_mul_of_pos_left _ hlen
        omega
      have hcol : off + j < N := by simp only [List.length_cons] at hN; omega
      obtain ⟨hsl1, hd1⟩ := azSlots_add (x := x) hsl hcol hstep_lt
      refine ih (j + 1) mult (azAddSlot a t (off + j) (mult * azSC)).1
        (azAddSlot a t (off + j) (mult * azSC)).2 true cont
        (by simp only [List.length_cons] at hN; omega) hsl1 hlt (fun a' t' hit' hc hsl' hd' hhf =>
          ?_) hrun
      refine hcont a' t' hit' hc hsl' ?_ ?_
      · rw [hd', hd1]
        simp only [List.zipIdx_cons, List.filter_cons, Nat.beq_eq.mpr huv, ↓reduceIte,
          List.map_cons, List.sum_cons]; ring
      · simpa only [List.mem_cons, huv, eq_self, true_or, or_true] using hhf
    · have hb : Nat.beq u v = false := by
        cases h : Nat.beq u v with
        | false => rfl
        | true => exact absurd (Nat.beq_eq.mp h) huv
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
      refine ih (j + 1) mult a t hit cont (by simp only [List.length_cons] at hN; omega) hsl hlt
        (fun a' t' hit' hc hsl' hd' hhf => ?_) hrun
      refine hcont a' t' hit' hc hsl' ?_ ?_
      · rw [hd']; simp [List.zipIdx_cons, hb]
      · simpa only [List.mem_cons, Ne.symm huv, false_or] using hhf

/-! ## §6 Range Accumulation Helpers -/

theorem azAddRangeP_mono {base c n a t : ℕ} {cont : ℕ → ℕ → Bool}
    (hcont : ∀ a' t', cont a' t' = true → t' < 2 ^ 64)
    (hrun : azAddRangeP base c n a t cont = true) :
    t < 2 ^ 64 ∧ t + n * c < 2 ^ 64 := by
  induction n generalizing base a t with
  | zero => simp only [azAddRangeP, Nat.zero_mul, Nat.add_zero] at hrun ⊢; exact ⟨hcont a t hrun,
    hcont a t hrun⟩
  | succ n ih =>
    simp only [azAddRangeP] at hrun
    obtain ⟨h1, h2⟩ := ih (base := base + 1) (a := (azAddSlot a t base c).1) (t := t + c) hrun
    have : t + (n + 1) * c = t + c + n * c := by ring
    exact ⟨by omega, by omega⟩

theorem azAddRangeP_spec {N base c : ℕ} {x : ℕ → ℝ} :
    ∀ (n a t : ℕ) (cont : ℕ → ℕ → Bool),
      base + n ≤ N →
      AzSlots N a t →
      (∀ a' t', cont a' t' = true → t' < 2 ^ 64) →
      (∀ a' t', cont a' t' = true → AzSlots N a' t' →
        azDot N x a' = azDot N x a + (c : ℝ) * ∑ j ∈ Finset.range n, x (base + j) → False) →
      azAddRangeP base c n a t cont = true → False := by
  intro n; induction n generalizing base with
  | zero =>
    intro a t cont _ hsl _ hcont hrun
    exact hcont a t hrun hsl (by simp)
  | succ n ih =>
    intro a t cont hN hsl hlt hcont hrun
    have hlt_all := azAddRangeP_mono hlt hrun
    have hstep_lt : t + c < 2 ^ 64 := by
      have : c ≤ (n + 1) * c := Nat.le_mul_of_pos_left c (by omega)
      omega
    obtain ⟨hsl1, hd1⟩ := azSlots_add (x := x) hsl (show base < N by omega) hstep_lt
    simp only [azAddRangeP] at hrun
    refine ih (base := base + 1) (azAddSlot a t base c).1 (azAddSlot a t base c).2 cont
      (by omega) hsl1 hlt (fun a' t' hc hsl' hd' => ?_) hrun
    refine hcont a' t' hc hsl' ?_
    rw [hd', hd1, Finset.sum_range_succ']
    have hsh : ∑ k ∈ Finset.range n, x (base + 1 + k) = ∑ k ∈ Finset.range n, x (base + (k + 1)) :=
      Finset.sum_congr rfl fun k _ => by congr 1; omega
    rw [hsh, Nat.add_zero]; ring

end Kepler.Graphs.StaticCert
