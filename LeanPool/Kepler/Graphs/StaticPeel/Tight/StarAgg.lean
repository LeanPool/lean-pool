/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: NodeStar, StarAgg
module

public import LeanPool.Kepler.Graphs.StaticPeel.Tight.PentCut3Way

/-! ### Section: `NodeStar` -/

@[expose] public section

section

namespace Kepler.Text.Tame.Tight

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs idsLpIneqs lpIneqProp)
open Kepler.Text.LP.GeoCore.Point (lprhazimFan lprhoFan lplnFan lpynFan lptauFan lpConst1
  azimDart_nonneg)
open Kepler.Text.LP.GeoCore.HeadSupply (lprhoFan_eq_exact lplnFan_eq_linear lprhoFan_bounds)
open Kepler.Text.LP.GeoCore.RealConst (pi_bounds_d20 sol0_bounds_d18 piLoQ piHiQ sol0LoQ sol0HiQ)
open Kepler.Text.LP.GeoCore.YBridge (azimDart_eq_dihY_clean rhazimFan_eq_rhazim_clean
  dart3_tauFan_eq_taum)
open Kepler.Text.LP.GeoCore.Ineq106 (deltaY_pos_of_Icc_252 y4pFan_ge_252_of_card_gt_3)

/-! ## §1 Pure Real-Arithmetic Cyclic `StarData` Record -/

/-- Pure real-arithmetic cyclic node-star data at a degree-`k` vertex of a contravening fan. -/
structure StarData (k : ℕ) where
  hk : 1 ≤ k
  /-- y-coordinate component at index 1. -/
  y1 : ℝ
  /-- Radial length at the adjacent vertex in cyclic order. -/
  u : Fin k → ℝ
  /-- Edge length from the central vertex to its neighbor in cyclic order. -/
  e : Fin k → ℝ
  /-- Azimuth of the incident face at the central vertex. -/
  a : Fin k → ℝ
  /-- Squander of the incident face. -/
  t : Fin k → ℝ
  /-- Weighted azimuth of the incident face. -/
  r : Fin k → ℝ
  /-- Length of the face boundary cycle. -/
  flen : Fin k → ℕ
  hy1 : 2 ≤ y1 ∧ y1 ≤ 2.52
  hu : ∀ i, 2 ≤ u i ∧ u i ≤ 2.52
  he : ∀ i, 2 ≤ e i ∧ e i ≤ 2.52
  hflen : ∀ i, 3 ≤ flen i ∧ flen i ≤ 6
  ha_nn : ∀ i, 0 ≤ a i
  ha_hi : ∀ i, a i ≤ (3.141593 : ℝ)
  ht_nn : ∀ i, 0 ≤ t i
  hr_ge_a : ∀ i, a i ≤ r i
  hsum_a_lo : (6.283185 : ℝ) ≤ ∑ i : Fin k, a i
  hsum_a_hi : ∑ i : Fin k, a i ≤ (6.283186 : ℝ)
  hsum_r_lo : (6.283185 : ℝ) + 2.120329 * (y1 - 2) ≤ ∑ i : Fin k, r i
  hsum_r_hi : ∑ i : Fin k, r i ≤ (6.283186 : ℝ) + 2.120330 * (y1 - 2)
  hsum_t_hi : ∑ i : Fin k, t i ≤ (1.541 : ℝ)
  htri_p1 : ∀ i, flen i = 3 → (0.77 : ℝ) ≤ t i + 0.626 * a i
  htri_p2 : ∀ i, flen i = 3 → (-0.32 : ℝ) ≤ t i - 0.259 * a i
  htri_p3 : ∀ i, flen i = 3 → (-0.724 : ℝ) ≤ t i - 0.507 * a i
  htri_112 : ∀ i, flen i = 3 →
    (-1.581 : ℝ) ≤ t i - 0.18 * (y1 + u i + u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
      - 0.125 * (e i + e ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
  htri_107 : ∀ i, flen i = 3 →
    (2.942 : ℝ) ≤ r i + 0.3639 * (u i + u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      + e i + e ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) - 0.6 * y1
  htri_az_lo : ∀ i, flen i = 3 → (0.852 : ℝ) ≤ a i
  htri_az_hi : ∀ i, flen i = 3 → a i ≤ (1.893 : ℝ)
  hquad_q3 : ∀ i, flen i = 4 → (1.433 : ℝ) ≤ t i + 0.7573 * a i
  hquad_q4 : ∀ i, flen i = 4 → (-0.777 : ℝ) ≤ t i - 0.453 * a i
  hquad_tau : ∀ i, flen i = 4 → (0.206 : ℝ) ≤ t i
  hpent_tau : ∀ i, flen i = 5 → (0.4819 : ℝ) ≤ t i
  hpent_cut : ∀ i, flen i = 5 →
    PentCut3WayProp y1 (u i) (u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
      (e i) (e ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (a i) (t i)
  hhex_tau : ∀ i, flen i = 6 → (0.712 : ℝ) ≤ t i
  hnontri_106 : ∀ i, 3 < flen i →
    (4.215 : ℝ) ≤ a i + 0.402 * (u i + u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      + e i + e ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) - 0.315 * y1
  hnontri_az_lo : ∀ i, 3 < flen i → (1.15 : ℝ) ≤ a i

/-- Cyclic successor on `Fin k` (requires `1 ≤ k`). -/
def finNext {k : ℕ} (hk : 1 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩

/-- Cyclic shift bijection `i ↦ (i + s) % k` on `Fin k`. -/
def finShift {k : ℕ} (hk : 1 ≤ k) (s : ℕ) : Fin k ≃ Fin k where
  toFun i := ⟨(i.val + s) % k, Nat.mod_lt _ (by omega)⟩
  invFun j := ⟨(j.val + (k - s % k)) % k, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hsm : s % k ≤ k := le_of_lt (Nat.mod_lt s (by omega))
    have h1 : ((i.val + s) % k + (k - s % k)) % k = (i.val + s + (k - s % k)) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : i.val + s + (k - s % k) = i.val + (s / k + 1) * k := by
      have hdm := Nat.div_add_mod s k
      rw [show (s / k + 1) * k = k * (s / k) + k by ring]; omega
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    apply Fin.ext; dsimp only
    have hsm : s % k ≤ k := le_of_lt (Nat.mod_lt s (by omega))
    have h1 : ((j.val + (k - s % k)) % k + s) % k = (j.val + (k - s % k) + s) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : j.val + (k - s % k) + s = j.val + (s / k + 1) * k := by
      have hdm := Nat.div_add_mod s k
      rw [show (s / k + 1) * k = k * (s / k) + k by ring]; omega
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private theorem finShift_next {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (i : Fin k) :
    finShift hk s ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
      ⟨((finShift hk s i).val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  apply Fin.ext; simp only [finShift, Equiv.coe_fn_mk]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  symm
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

/-- Cyclic rotation of `StarData k` by `s` steps. -/
def StarData.rotate {k : ℕ} (S : StarData k) (s : ℕ) : StarData k where
  hk := S.hk
  y1 := S.y1
  u i := S.u (finShift S.hk s i)
  e i := S.e (finShift S.hk s i)
  a i := S.a (finShift S.hk s i)
  t i := S.t (finShift S.hk s i)
  r i := S.r (finShift S.hk s i)
  flen i := S.flen (finShift S.hk s i)
  hy1 := S.hy1
  hu i := S.hu _
  he i := S.he _
  hflen i := S.hflen _
  ha_nn i := S.ha_nn _
  ha_hi i := S.ha_hi _
  ht_nn i := S.ht_nn _
  hr_ge_a i := S.hr_ge_a _
  hsum_a_lo := by rw [Equiv.sum_comp (finShift S.hk s) S.a]; exact S.hsum_a_lo
  hsum_a_hi := by rw [Equiv.sum_comp (finShift S.hk s) S.a]; exact S.hsum_a_hi
  hsum_r_lo := by rw [Equiv.sum_comp (finShift S.hk s) S.r]; exact S.hsum_r_lo
  hsum_r_hi := by rw [Equiv.sum_comp (finShift S.hk s) S.r]; exact S.hsum_r_hi
  hsum_t_hi := by rw [Equiv.sum_comp (finShift S.hk s) S.t]; exact S.hsum_t_hi
  htri_p1 i hi := S.htri_p1 _ hi
  htri_p2 i hi := S.htri_p2 _ hi
  htri_p3 i hi := S.htri_p3 _ hi
  htri_112 i hi := by rw [finShift_next S.hk s i]; exact S.htri_112 _ hi
  htri_107 i hi := by rw [finShift_next S.hk s i]; exact S.htri_107 _ hi
  htri_az_lo i hi := S.htri_az_lo _ hi
  htri_az_hi i hi := S.htri_az_hi _ hi
  hquad_q3 i hi := S.hquad_q3 _ hi
  hquad_q4 i hi := S.hquad_q4 _ hi
  hquad_tau i hi := S.hquad_tau _ hi
  hpent_tau i hi := S.hpent_tau _ hi
  hpent_cut i hi := by rw [finShift_next S.hk s i]; exact S.hpent_cut _ hi
  hhex_tau i hi := S.hhex_tau _ hi
  hnontri_106 i hi := by rw [finShift_next S.hk s i]; exact S.hnontri_106 _ hi
  hnontri_az_lo i hi := S.hnontri_az_lo _ hi

theorem StarData.rotate_sum_t {k : ℕ} (S : StarData k) (s : ℕ) :
    ∑ i : Fin k, (S.rotate s).t i = ∑ i : Fin k, S.t i :=
  Equiv.sum_comp (finShift S.hk s) S.t

open Classical in
theorem StarData.rotate_sum_t_filter {k : ℕ} (S : StarData k) (s : ℕ) (P : ℕ → Prop) :
    ∑ i ∈ Finset.univ.filter (fun i => P ((S.rotate s).flen i)), (S.rotate s).t i =
      ∑ i ∈ Finset.univ.filter (fun i => P (S.flen i)), S.t i := by
  refine Finset.sum_bij (fun i _ => finShift S.hk s i) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ h; exact (finShift S.hk s).injective h
  · intro j hj
    refine ⟨(finShift S.hk s).symm j, ?_, (finShift S.hk s).apply_symm_apply j⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [StarData.rotate] using (Finset.mem_filter.mp hj).2
  · intro _ _; rfl

theorem StarData.rotate_count {k : ℕ} (S : StarData k) (s : ℕ) (m : ℕ) :
    (Finset.univ.filter (fun i => (S.rotate s).flen i = m)).card =
      (Finset.univ.filter (fun i => S.flen i = m)).card := by
  refine Finset.card_bij (fun i _ => finShift S.hk s i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ h; exact (finShift S.hk s).injective h
  · intro j hj
    refine ⟨(finShift S.hk s).symm j, ?_, (finShift S.hk s).apply_symm_apply j⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [StarData.rotate] using (Finset.mem_filter.mp hj).2

/-! ## §2 Finite Orbit Cyclic Enumeration -/

private theorem orbit_fin_spec {α : Type*} (f : Equiv.Perm α) (x : α)
    (hfin : (orbitMap f x).Finite) :
    let k := (orbitMap f x).ncard
    1 ≤ k ∧
    Function.Injective (fun i : Fin k => (f ^ i.val) x) ∧
    (∀ y, y ∈ orbitMap f x ↔ ∃ i : Fin k, (f ^ i.val) x = y) ∧
    (f ^ k) x = x := by
  set k := (orbitMap f x).ncard with hk_def
  have hne : (orbitMap f x).Nonempty := ⟨x, ⟨0, rfl⟩⟩
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr hne)
  have hinj : Function.Injective (fun i : Fin k => (f ^ i.val) x) := by
    have hlt_ne : ∀ a b : Fin k, a.val < b.val → (f ^ a.val) x ≠ (f ^ b.val) x := by
      intro a b hlt hab
      have hfix : (f^[b.val - a.val]) x = x := by
        have h1 : (f ^ a.val) ((f ^ (b.val - a.val)) x) = (f ^ a.val) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega]
          exact hab.symm
        simpa [Equiv.Perm.coe_pow] using (f ^ a.val).injective h1
      have hle := card_orbit_le f (by omega : b.val - a.val ≠ 0) hfix
      omega
    intro a b hab
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact absurd hab (hlt_ne a b hlt)
    · exact heq
    · exact absurd hab.symm (hlt_ne b a hgt)
  have himg_sub : Set.range (fun i : Fin k => (f ^ i.val) x) ⊆ orbitMap f x := by
    rintro y ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
  have himg_card : (Set.range (fun i : Fin k => (f ^ i.val) x)).ncard = k := by
    rw [← Set.image_univ, hinj.injOn.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
  have himg_eq : Set.range (fun i : Fin k => (f ^ i.val) x) = orbitMap f x :=
    Set.eq_of_subset_of_ncard_le himg_sub (by omega) hfin
  have hiff : ∀ y, y ∈ orbitMap f x ↔ ∃ i : Fin k, (f ^ i.val) x = y := fun y => by
    rw [← himg_eq]; exact Set.mem_range
  have hfk : (f ^ k) x = x := by
    obtain ⟨m, hm⟩ := (hiff ((f ^ k) x)).mp ⟨k, rfl⟩
    by_cases hm0 : m.val = 0
    · rw [← hm, hm0]; rfl
    · exfalso
      have hfix : (f^[k - m.val]) x = x := by
        have h1 : (f ^ m.val) ((f ^ (k - m.val)) x) = (f ^ m.val) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show m.val + (k - m.val) = k by omega]
          exact hm.symm
        simpa [Equiv.Perm.coe_pow] using (f ^ m.val).injective h1
      have hle := card_orbit_le f (by omega : k - m.val ≠ 0) hfix
      omega
  exact ⟨hk1, hinj, hiff, hfk⟩

theorem orbit_eq_of_mem {α : Type*} (f : Equiv.Perm α) {x y : α}
    (hfin : (orbitMap f x).Finite) (hy : y ∈ orbitMap f x) :
    orbitMap f y = orbitMap f x := by
  obtain ⟨_, _, hiff, hfk⟩ := orbit_fin_spec f x hfin
  set k := (orbitMap f x).ncard
  obtain ⟨i, rfl⟩ := (hiff y).mp hy
  ext z
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m + i.val, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  · intro hz
    obtain ⟨j, rfl⟩ := (hiff z).mp hz
    refine ⟨j.val + k - i.val, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, show j.val + k - i.val + i.val = j.val + k by omega,
        pow_add, Equiv.Perm.mul_apply, hfk]

/-! ## §3 Per-Dart Real Bounds on `kcH V hfan` -/

private theorem two_mul_h0_eq_ns : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num

private theorem lpIneq_get_ns (hlpineq : LpIneqs) (id : String) (hid : id ∈ idsLpIneqs) :
    lpIneqProp id := hlpineq id hid

private theorem ybox6_ns {V : Set V3} (hlpfan : LpFan V (ESTD V)) {y : V3 × V3}
    (hy1 : y ∈ dart1OfFan V (ESTD V)) :
    ((2 : ℝ) ≤ y1Fan y ∧ y1Fan y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y2Fan y ∧ y2Fan y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y3Fan V (ESTD V) y ∧ y3Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y4Fan V (ESTD V) y ∧ y4Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y5Fan V (ESTD V) y ∧ y5Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y6Fan y ∧ y6Fan y ≤ 2.52) := by
  have hfan := hlpfan.1; have hsub := hlpfan.2.2.2.1; have hpack := hlpfan.2.2.2.2
  exact ⟨⟨by linarith [y1_lo hfan hsub hy1], by linarith [y1_hi hfan hsub hy1, two_mul_h0_eq_ns]⟩,
    ⟨by linarith [y2_lo hfan hsub hy1], by linarith [y2_hi hfan hsub hy1, two_mul_h0_eq_ns]⟩,
    ⟨by linarith [y3_lo hfan hsub hy1], by linarith [y3_hi hfan hsub hy1, two_mul_h0_eq_ns]⟩,
    ⟨by linarith [y4_lo hfan hpack hy1], by linarith [y4_hi_std2 hfan rfl hy1, two_mul_h0_eq_ns]⟩,
    ⟨by linarith [y5_lo hfan hpack hy1], by linarith [y5_hi_std2 hfan rfl hy1, two_mul_h0_eq_ns]⟩,
    ⟨by linarith [y6_lo hfan hpack hy1], by linarith [y6_hi_std2 rfl hy1, two_mul_h0_eq_ns]⟩⟩

private theorem two_eq_two0_ns : (2.0 : ℝ) = 2 := by norm_num

private theorem up02_ns {y : ℝ} (h : (2 : ℝ) ≤ y ∧ y ≤ 2.52) : (2.0 : ℝ) ≤ y ∧ y ≤ (2.52 : ℝ) :=
  ⟨two_eq_two0_ns ▸ h.1, h.2⟩

private theorem dart3_tau_eq_taum_ns {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hmain : lpMainEstimate) {y : V3 × V3} (hy3 : y ∈ dartsK 3 (hypermapOfFanTl V (ESTD V)
      hlpfan.1)) :
    tauVEFP2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face y) =
      taum (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
        (y5Fan V (ESTD V) y) (y6Fan y) := by
  have hnn := ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y hy3
  have h1 := dart3_tauFan_eq_taum hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hy3 hnn
  have h2 : tauVEFP2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face y) =
      lptauFan V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face y) := by
    unfold lptauFan; rw [abs_of_nonneg hnn]
  rw [h2]; exact h1

private theorem per_dart_ineq106 {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hlpineq : LpIneqs) {y : V3 × V3} (hy1 : y ∈ dart1OfFan V (ESTD V))
    (hgt : 3 < ((hypermapOfFanTl V (ESTD V) hlpfan.1).face y).ncard) :
    (4.215 : ℝ) ≤ azimDart V (ESTD V) y +
      0.402 * (y2Fan y + y3Fan V (ESTD V) y + y5Fan V (ESTD V) y + y6Fan y) - 0.315 * y1Fan y := by
  obtain ⟨b1, b2, b3, _, b5, b6⟩ := ybox6_ns hlpfan hy1
  have hy4p := y4pFan_ge_252_of_card_gt_3 hlpfan hy1 hgt
  have hst : Kepler.Assembly.lpIneqStatement079 := lpIneq_get_ns hlpineq "3020140039" (by decide)
  have h79 := hst _ _ _ 2.52 _ _ (up02_ns b1) (up02_ns b2) (up02_ns b3)
    ⟨le_refl _, le_refl _⟩ (up02_ns b5) (up02_ns b6)
  have hd_pos := deltaY_pos_of_Icc_252 b1 b2 b3 b5 b6
  have hd_nn : 0 ≤ deltaY (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y)
      (y4pFan V (ESTD V) y) (y5Fan V (ESTD V) y) (y6Fan y) := by
    rcases y with ⟨v, w⟩
    have h4 := DELTA_Y_POS_4POINTS (0 : V3) v w (sigmaFan 0 V (ESTD V) v w)
    have hy := ys_eq_alt hlpfan.1 hy1
    simpa [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2, dist_zero_left,
      dist_comm] using h4
  have hmono := dih_y_mono_p22 _ _ _ 2.52 _ _ _ hy4p (by linarith [b1.1]) (by norm_num) hd_pos hd_nn
  have haz := azimDart_eq_dihY_clean hlpfan.1 hlpfan.2.1 hy1
  rw [haz]; norm_num at h79 ⊢; linarith

private theorem two_pi_rho_bounds {v : V3} (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2.52) :
    (6.283185 : ℝ) + 2.120329 * (‖v‖ - 2) ≤ lprhoFan v * (2 * Real.pi) ∧
    lprhoFan v * (2 * Real.pi) ≤ (6.283186 : ℝ) + 2.120330 * (‖v‖ - 2) := by
  have hv' : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := ⟨hv.1, by linarith [hv.2, two_mul_h0_eq_ns]⟩
  rw [lprhoFan_eq_exact hv']
  have hln : lplnFan v = (2.52 - ‖v‖) / 0.52 := by
    unfold lplnFan lpynFan lmfun
    have hh0 : h0 = 1.26 := rfl
    have hle : ‖v‖ ≤ 2.52 := hv.2
    rw [ite_eq_left_iff.mpr fun h => absurd (by rw [hh0]; linarith : ‖v‖ / 2 ≤ h0) h, hh0]
    norm_num; ring
  rw [hln]
  unfold lpConst1
  have hpi_ne : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have halg : (1 + sol0 / Real.pi * (1 - (2.52 - ‖v‖) / 0.52)) *
      (2 * Real.pi) = 2 * Real.pi + (50 / 13 : ℝ) * sol0 * (‖v‖ - 2) := by
    field_simp [hpi_ne]; ring
  rw [halg]
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  obtain ⟨hs1, hs2⟩ := sol0_bounds_d18
  have hpi_lo : (6.283185 : ℝ) ≤ 2 * Real.pi := by
    have : (6.283185 : ℝ) ≤ 2 * (piLoQ : ℝ) := by unfold piLoQ; norm_num
    linarith
  have hpi_hi : 2 * Real.pi ≤ (6.283186 : ℝ) := by
    have : 2 * (piHiQ : ℝ) ≤ (6.283186 : ℝ) := by unfold piHiQ; norm_num
    linarith
  have hsc_lo : (2.120329 : ℝ) ≤ (50 / 13 : ℝ) * sol0 := by
    have : (2.120329 : ℝ) ≤ (50 / 13 : ℝ) * (sol0LoQ : ℝ) := by unfold sol0LoQ; norm_num
    linarith
  have hsc_hi : (50 / 13 : ℝ) * sol0 ≤ (2.120330 : ℝ) := by
    have : (50 / 13 : ℝ) * (sol0HiQ : ℝ) ≤ (2.120330 : ℝ) := by unfold sol0HiQ; norm_num
    linarith
  have hnn : 0 ≤ ‖v‖ - 2 := by linarith [hv.1]
  have hm1 := mul_le_mul_of_nonneg_right hsc_lo hnn
  have hm2 := mul_le_mul_of_nonneg_right hsc_hi hnn
  constructor <;> linarith

/-! ## §4 Master Node-Star Extraction Theorem (`starData_of_node`) -/

private theorem nodeOrbitStep {α : Type*} (f : Equiv.Perm α) (d : α) {k : ℕ}
    (hcycle : (f ^ k) d = d) (i : Fin k) :
    f ((f ^ i.val) d) = (f ^ ((i.val + 1) % k)) d := by
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i.val + 1 = k := by omega
    rw [heq, Nat.mod_self, hcycle]
    rfl

private theorem nodeOrbit_first_of_dart {V : Set V3} (hfan : FAN 0 V (ESTD V))
    (d : V3 × V3) (hd : d ∈ (kcH V hfan).darts) (n : ℕ) :
    (((kcH V hfan).nodeMap ^ n) d).1 = d.1 ∧
      ((kcH V hfan).nodeMap ^ n) d ∈ dart1OfFan V (ESTD V) := by
  induction n with
  | zero => exact ⟨rfl, dartsTl_mem hd⟩
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, nodeMapTl_apply ih.2]
    refine ⟨ih.1, ?_⟩
    exact Kepler.Text.LP.GeoCore.YBridge.sigmaFan_mem_dart1_clean hfan ih.2

private theorem starAzimuthSums (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hfs : FullySurrounded V (ESTD V)) {d : V3 × V3} (hHd : d ∈ (kcH V hfan).darts)
    {k : ℕ} (ds : Fin k → V3 × V3)
    (hds_node : ∀ i, ds i ∈ (kcH V hfan).node d)
    (hds_inj : Function.Injective ds)
    (hds_iff : ∀ y, y ∈ (kcH V hfan).node d ↔ ∃ i, ds i = y)
    (hds_fst : ∀ i, (ds i).1 = d.1) :
    (6.283185 : ℝ) ≤ (∑ i, azimDart V (ESTD V) (ds i)) ∧
    (∑ i, azimDart V (ESTD V) (ds i)) ≤ (6.283186 : ℝ) ∧
    (∑ i, lprhazimFan V (ESTD V) (ds i)) = lprhoFan d.1 * (2 * Real.pi) := by
  let H := kcH V hfan
  have hfinN : (H.node d).Finite := orbitMap_finite H.nodeMap_permutes d
  -- Sum over `Fin k` ↔ `setSum (H.node d)`
  have hsum_node : ∀ g : V3 × V3 → ℝ, ∑ i : Fin k, g (ds i) = setSum (H.node d) g := by
    intro g
    simp only [setSum, hfinN, ↓reduceDIte]
    refine Finset.sum_bij (fun i _ => ds i) ?_ ?_ ?_ ?_
    · intro i _; exact hfinN.mem_toFinset.mpr (hds_node i)
    · intro a _ b _ hab; exact hds_inj hab
    · intro y hy
      obtain ⟨i, hi⟩ := (hds_iff y).mp (hfinN.mem_toFinset.mp hy)
      exact ⟨i, Finset.mem_univ i, hi⟩
    · intro _ _; rfl
  -- Sum of `azimDart` = `2 * pi`
  have hsum_az : ∑ i : Fin k, azimDart V (ESTD V) (ds i) = 2 * Real.pi := by
    rw [hsum_node]
    exact SUM_AZIM_DART_NODE_TL hfan (dartsTl_mem hHd) (fun y hy _ => hfs y hy)
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  have hsum_a_lo : (6.283185 : ℝ) ≤ ∑ i : Fin k, azimDart V (ESTD V) (ds i) := by
    rw [hsum_az]
    have : (6.283185 : ℝ) ≤ 2 * (piLoQ : ℝ) := by unfold piLoQ; norm_num
    linarith
  have hsum_a_hi : ∑ i : Fin k, azimDart V (ESTD V) (ds i) ≤ (6.283186 : ℝ) := by
    rw [hsum_az]
    have : 2 * (piHiQ : ℝ) ≤ (6.283186 : ℝ) := by unfold piHiQ; norm_num
    linarith
  -- Sum of `lprhazimFan` = `lprhoFan d.1 * (2 * pi)`
  have hsum_r_eq : ∑ i : Fin k, lprhazimFan V (ESTD V) (ds i) = lprhoFan d.1 * (2 * Real.pi) := by
    have hpt : ∀ i : Fin k, lprhazimFan V (ESTD V) (ds i) = lprhoFan d.1 * azimDart V (ESTD V) (ds
      i) := by
      intro i
      change lprhoFan (ds i).1 * azimDart V (ESTD V) (ds i) = _
      rw [hds_fst i]
    simp_rw [hpt, ← Finset.mul_sum, hsum_az]
  exact ⟨hsum_a_lo, hsum_a_hi, hsum_r_eq⟩

open Classical in
private theorem starFaceClasses {V : Set V3} {E : Set (Set V3)} (H : Hypermap (V3 × V3))
    (hsimple : H.Simple) (d : V3 × V3) {k : ℕ} (ds : Fin k → V3 × V3)
    (hds_node : ∀ i, ds i ∈ H.node d) (hds_darts : ∀ i, ds i ∈ H.darts)
    (hds_inj : Function.Injective ds) (hds_iff : ∀ y, y ∈ H.node d ↔ ∃ i, ds i = y) :
    ∀ (P : ℕ → Prop),
      (Finset.univ.filter (fun i : Fin k => P (H.face (ds i)).ncard)).card =
        ({f | f ∈ setOfFaceMeetingNode H d ∧ P f.ncard}).ncard ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => P (H.face (ds i)).ncard),
          tauVEFP2 V E (H.face (ds i)) =
        setSum {f | f ∈ setOfFaceMeetingNode H d ∧ P f.ncard} (fun f => tauVEFP2 V E f) := by
  have hface_inj : ∀ i j : Fin k, H.face (ds i) = H.face (ds j) → i = j := by
    intro i j hfeq
    apply hds_inj
    have hcycle : H.node (ds i) = H.node d :=
      orbit_eq_of_mem H.nodeMap (orbitMap_finite H.nodeMap_permutes d) (hds_node i)
    have hmem : ds j ∈ H.node (ds i) ∩ H.face (ds i) := by
      refine ⟨hcycle.symm ▸ hds_node j, ?_⟩
      rw [hfeq]
      exact ⟨0, rfl⟩
    rw [hsimple (ds i) (hds_darts i), Set.mem_singleton_iff] at hmem
    exact hmem.symm
  intro P
  set Sset : Set (Set (V3 × V3)) := {f | f ∈ setOfFaceMeetingNode H d ∧ P f.ncard}
  have hfinS : Sset.Finite := (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1
  have hcard_eq : (Finset.univ.filter (fun i : Fin k => P (H.face (ds i)).ncard)).card =
      hfinS.toFinset.card := by
    refine Finset.card_bij (fun i _ => H.face (ds i)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hfinS.mem_toFinset.mpr ⟨⟨ds i, hds_darts i, rfl, hds_node i⟩, hi⟩
    · intro a _ b _ hab; exact hface_inj a b hab
    · intro f hf
      obtain ⟨⟨y, _, rfl, hny⟩, hP⟩ := hfinS.mem_toFinset.mp hf
      obtain ⟨i, hi⟩ := (hds_iff y).mp hny
      change ds i = y at hi
      refine ⟨i, ?_, by rw [hi]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hP⟩
  have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin k => P (H.face (ds i)).ncard),
        tauVEFP2 V E (H.face (ds i)) =
      ∑ f ∈ hfinS.toFinset, tauVEFP2 V E f := by
    refine Finset.sum_bij (fun i _ => H.face (ds i)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hfinS.mem_toFinset.mpr ⟨⟨ds i, hds_darts i, rfl, hds_node i⟩, hi⟩
    · intro a _ b _ hab; exact hface_inj a b hab
    · intro f hf
      obtain ⟨⟨y, _, rfl, hny⟩, hP⟩ := hfinS.mem_toFinset.mp hf
      obtain ⟨i, hi⟩ := (hds_iff y).mp hny
      change ds i = y at hi
      refine ⟨i, ?_, by rw [hi]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hP⟩
    · intro _ _; rfl
  refine ⟨?_, ?_⟩
  · rw [hcard_eq, ← Set.ncard_eq_toFinset_card Sset hfinS]
  · simp only [setSum, hfinS, ↓reduceDIte]; exact hsum_eq

/-- The three linear bounds between `τ` and the azimuth at a dart of a triangle. -/
private theorem triangleDart_tau_azim_bounds {V : Set V3} (hfan : FAN 0 V (ESTD V))
    (hlpfan : LpFan V (ESTD V)) (hfs : FullySurrounded V (ESTD V)) (hlpineq : LpIneqs)
    (hmain : lpMainEstimate) {x : V3 × V3} (hx : x ∈ (kcH V hfan).darts)
    (hx1 : x ∈ dart1OfFan V (ESTD V)) (h3 : ((kcH V hfan).face x).ncard = 3) :
    (0.77 : ℝ) ≤ tauVEFP2 V (ESTD V) ((kcH V hfan).face x) + 0.626 * azimDart V (ESTD V) x ∧
    (-0.32 : ℝ) ≤ tauVEFP2 V (ESTD V) ((kcH V hfan).face x) - 0.259 * azimDart V (ESTD V) x ∧
    (-0.724 : ℝ) ≤ tauVEFP2 V (ESTD V) ((kcH V hfan).face x) - 0.507 * azimDart V (ESTD V) x := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6_ns hlpfan hx1
  have htau := dart3_tau_eq_taum_ns hlpfan hmain ⟨hx, h3⟩
  have haz : azimDart V (ESTD V) x =
      dihY (y1Fan x) (y2Fan x) (y3Fan V (ESTD V) x)
        (y4pFan V (ESTD V) x) (y5Fan V (ESTD V) x) (y6Fan x) :=
    azimDart_eq_dihY_clean hfan hfs hx1
  rw [y4p_eq_y4 hfan ⟨hx, h3⟩] at haz
  refine ⟨?_, ?_, ?_⟩
  · have hst : Kepler.Assembly.lpIneqStatement088 := lpIneq_get_ns hlpineq "3296257235" (by decide)
    have hlp := hst _ _ _ _ _ _ (up02_ns b1) (up02_ns b2) (up02_ns b3) (up02_ns b4) (up02_ns b5)
      (up02_ns b6)
    rw [htau, haz]; norm_num at hlp ⊢; linarith
  · have hst : Kepler.Assembly.lpIneqStatement087 := lpIneq_get_ns hlpineq "8519146937" (by decide)
    have hlp := hst _ _ _ _ _ _ (up02_ns b1) (up02_ns b2) (up02_ns b3) (up02_ns b4) (up02_ns b5)
      (up02_ns b6)
    rw [htau, haz]; norm_num at hlp ⊢; linarith
  · have hst : Kepler.Assembly.lpIneqStatement086 := lpIneq_get_ns hlpineq "4667071578" (by decide)
    have hlp := hst _ _ _ _ _ _ (up02_ns b1) (up02_ns b2) (up02_ns b3) (up02_ns b4) (up02_ns b5)
      (up02_ns b6)
    rw [htau, haz]; norm_num at hlp ⊢; linarith

/-- Extract a `StarData k` record (`k = ((kcH V hfan).node d).ncard`) at any dart `d`
of a contravening fan `(V, ESTD V)`, linked identically to `setSum` and face-class
cardinalities on `kcH V hfan`. -/
theorem starData_of_node (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) (hmain : lpMainEstimate)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) :
    ∃ S : StarData ((kcH V hfan).node d).ncard,
      (∑ i, S.t i = setSum (setOfFaceMeetingNode (kcH V hfan) d) (fun f => tauVEFP2 V (ESTD V) f))
        ∧
      (∑ i ∈ Finset.univ.filter (fun i => S.flen i = 3), S.t i =
        setSum (setOfTrianglesMeetingNode (kcH V hfan) d) (fun f => tauVEFP2 V (ESTD V) f)) ∧
      (∑ i ∈ Finset.univ.filter (fun i => S.flen i ≤ 4), S.t i =
        setSum (setOfTQMeetingNode (kcH V hfan) d) (fun f => tauVEFP2 V (ESTD V) f)) ∧
      ((Finset.univ.filter (fun i => S.flen i = 3)).card =
        (setOfTrianglesMeetingNode (kcH V hfan) d).ncard) ∧
      ((Finset.univ.filter (fun i => S.flen i = 4)).card =
        (setOfQuadrilateralsMeetingNode (kcH V hfan) d).ncard) ∧
      ((Finset.univ.filter (fun i => S.flen i = 5)).card =
        (setOfPentMeetingNode (kcH V hfan) d).ncard) ∧
      ((Finset.univ.filter (fun i => S.flen i = 6)).card =
        (setOfHexMeetingNode (kcH V hfan) d).ncard) := by
  classical
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have h9 : Tame9a (kcH V hfan) := kcTame9a V hfan hc
  have hsimple : (kcH V hfan).Simple := JGTDEBU4 V hc hfan
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  set H := kcH V hfan
  have hfinN : (H.node d).Finite := orbitMap_finite H.nodeMap_permutes d
  obtain ⟨hk1, hds_inj, hds_iff, hfk⟩ := orbit_fin_spec H.nodeMap d hfinN
  set k := (H.node d).ncard
  change 1 ≤ k at hk1
  change (H.nodeMap ^ k) d = d at hfk
  let ds : Fin k → V3 × V3 := fun i => (H.nodeMap ^ i.val) d
  have hds_node : ∀ i : Fin k, ds i ∈ H.node d := fun i => ⟨i.val, rfl⟩
  have hds_darts : ∀ i : Fin k, ds i ∈ H.darts := fun i => node_mem_darts H hHd (hds_node i)
  have hds_dart1 : ∀ i : Fin k, ds i ∈ dart1OfFan V (ESTD V) := fun i => dartsTl_mem (hds_darts i)
  have hds_dartOf : ∀ i : Fin k, ds i ∈ dartOfFan V (ESTD V) := fun i => Or.inr (hds_dart1 i)
  have hds_step : ∀ i : Fin k, H.nodeMap (ds i) = ds ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
    nodeOrbitStep H.nodeMap d hfk
  have hds_fst : ∀ i : Fin k, (ds i).1 = d.1 :=
    fun i => (nodeOrbit_first_of_dart hfan d hHd i.val).1
  have hds_sigma : ∀ i : Fin k,
      sigmaFan 0 V (ESTD V) (ds i).1 (ds i).2 = (ds ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).2 :=
        by
    intro i
    have h1 := hds_step i
    rw [nodeMapTl_apply (hds_dart1 i)] at h1
    exact congrArg Prod.snd h1
  -- Coordinate identities for `ds i`
  have hy1_eq : ∀ i : Fin k, y1Fan (ds i) = ‖d.1‖ := fun i => by
    unfold y1Fan; rw [hds_fst i]
  have hy2_eq : ∀ i : Fin k, y2Fan (ds i) = ‖(ds i).2‖ := fun _ => rfl
  have hy3_eq : ∀ i : Fin k, y3Fan V (ESTD V) (ds i) =
      ‖(ds ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).2‖ := fun i => by
    rw [(ys_eq_alt hfan (hds_dart1 i)).2.2.1, hds_sigma i]
  have hy6_eq : ∀ i : Fin k, y6Fan (ds i) = dist d.1 (ds i).2 := fun i => by
    rw [(ys_eq_alt hfan (hds_dart1 i)).2.2.2.2.2, hds_fst i]
  have hy5_eq : ∀ i : Fin k, y5Fan V (ESTD V) (ds i) =
      dist d.1 (ds ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).2 := fun i => by
    rw [(ys_eq_alt hfan (hds_dart1 i)).2.2.2.2.1, hds_sigma i, hds_fst i]
  obtain ⟨hsum_a_lo, hsum_a_hi, hsum_r_eq⟩ :=
    starAzimuthSums V hfan hfs hHd ds hds_node hds_inj hds_iff hds_fst
  have hy1_b : 2 ≤ ‖d.1‖ ∧ ‖d.1‖ ≤ 2.52 := by
    have h := (ybox6_ns hlpfan (dartsTl_mem hHd)).1; simpa [y1Fan] using h
  obtain ⟨hsum_r_lo', hsum_r_hi'⟩ := two_pi_rho_bounds hy1_b
  have hclass_bij := starFaceClasses (V := V) (E := ESTD V) H hsimple d ds
    hds_node hds_darts hds_inj hds_iff
  have hsum_t_all : ∑ i : Fin k, tauVEFP2 V (ESTD V) (H.face (ds i)) =
      setSum (setOfFaceMeetingNode H d) (fun f => tauVEFP2 V (ESTD V) f) := by
    have hall := (hclass_bij (fun _ => True)).2
    simp only [Finset.filter_true, and_true] at hall
    exact hall
  refine ⟨{
    hk := hk1
    y1 := ‖d.1‖
    u := fun i => ‖(ds i).2‖
    e := fun i => dist d.1 (ds i).2
    a := fun i => azimDart V (ESTD V) (ds i)
    t := fun i => tauVEFP2 V (ESTD V) (H.face (ds i))
    r := fun i => lprhazimFan V (ESTD V) (ds i)
    flen := fun i => (H.face (ds i)).ncard
    hy1 := hy1_b
    hu := fun i => (ybox6_ns hlpfan (hds_dart1 i)).2.1
    he := fun i => by simpa [hy6_eq i] using (ybox6_ns hlpfan (hds_dart1 i)).2.2.2.2.2
    hflen := fun i => h9 (ds i) (hds_darts i)
    ha_nn := fun i => azimDart_nonneg V (ESTD V) (ds i)
    ha_hi := fun i => by
      have hlt : azimDart V (ESTD V) (ds i) < Real.pi := hfs (ds i) (hds_dartOf i)
      have hpi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
      linarith
    ht_nn := fun i => by
      have hcard := h9 (ds i) (hds_darts i)
      have h3456 : (H.face (ds i)).ncard = 3 ∨ (H.face (ds i)).ncard = 4 ∨
          (H.face (ds i)).ncard = 5 ∨ (H.face (ds i)).ncard = 6 := by omega
      rcases h3456 with h3 | h4 | h5 | h6
      · exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 (ds i) ⟨hds_darts i, h3⟩
      · linarith [ineq_tau4_tauVEF_std V hlpfan hmain.1 (ds i) ⟨hds_darts i, h4⟩]
      · linarith [ineq_tau5_tauVEF_std V hlpfan hmain.1 (ds i) ⟨hds_darts i, h5⟩]
      · linarith [ineq_tau6_tauVEF_std V hlpfan hmain.1 (ds i) ⟨hds_darts i, h6⟩]
    hr_ge_a := fun i => by
      have hb : 2 ≤ ‖(ds i).1‖ ∧ ‖(ds i).1‖ ≤ 2 * h0 := by
        rw [hds_fst i]; exact ⟨hy1_b.1, by linarith [hy1_b.2, two_mul_h0_eq_ns]⟩
      have hrho1 : 1 ≤ lprhoFan (ds i).1 := (lprhoFan_bounds hb).1
      have hann := azimDart_nonneg V (ESTD V) (ds i)
      change azimDart V (ESTD V) (ds i) ≤ lprhoFan (ds i).1 * azimDart V (ESTD V) (ds i)
      nlinarith
    hsum_a_lo := hsum_a_lo
    hsum_a_hi := hsum_a_hi
    hsum_r_lo := by rw [hsum_r_eq]; exact hsum_r_lo'
    hsum_r_hi := by rw [hsum_r_eq]; exact hsum_r_hi'
    hsum_t_hi := by rw [hsum_t_all]; exact kcTausumHi V hfan hc hmain d
    htri_p1 := fun i h3 => (triangleDart_tau_azim_bounds hfan hlpfan hfs hlpineq hmain (hds_darts i)
      (hds_dart1 i) h3).1
    htri_p2 := fun i h3 => (triangleDart_tau_azim_bounds hfan hlpfan hfs hlpineq hmain (hds_darts i)
      (hds_dart1 i) h3).2.1
    htri_p3 := fun i h3 => (triangleDart_tau_azim_bounds hfan hlpfan hfs hlpineq hmain (hds_darts i)
      (hds_dart1 i) h3).2.2
    htri_112 := fun i h3 => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6_ns hlpfan (hds_dart1 i)
      have htau := dart3_tau_eq_taum_ns hlpfan hmain ⟨hds_darts i, h3⟩
      have hst : Kepler.Assembly.lpIneqStatement085 := lpIneq_get_ns hlpineq "1395142356" (by
        decide)
      have hgt := hst _ _ _ _ _ _ (up02_ns b1) (up02_ns b2) (up02_ns b3) (up02_ns b4) (up02_ns b5)
        (up02_ns b6)
      rw [htau, ← hy1_eq i, ← hy2_eq i, ← hy3_eq i, ← hy6_eq i, ← hy5_eq i]
      norm_num at hgt ⊢; linarith [b4.1]
    htri_107 := fun i h3 => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6_ns hlpfan (hds_dart1 i)
      have hrh : lprhazimFan V (ESTD V) (ds i) =
          rhazim (y1Fan (ds i)) (y2Fan (ds i)) (y3Fan V (ESTD V) (ds i))
            (y4pFan V (ESTD V) (ds i)) (y5Fan V (ESTD V) (ds i)) (y6Fan (ds i)) :=
        rhazimFan_eq_rhazim_clean hfan hfs hsub (hds_dart1 i)
      rw [y4p_eq_y4 hfan ⟨hds_darts i, h3⟩] at hrh
      have hst : Kepler.Assembly.lpIneqStatement080 := lpIneq_get_ns hlpineq "5957966880" (by
        decide)
      have hgt := hst _ _ _ _ _ _ (up02_ns b1) (up02_ns b2) (up02_ns b3) (up02_ns b4) (up02_ns b5)
        (up02_ns b6)
      rw [hrh, ← hy1_eq i, ← hy2_eq i, ← hy3_eq i, ← hy6_eq i, ← hy5_eq i]
      norm_num at hgt ⊢; linarith [b4.1]
    htri_az_lo := fun i h3 =>
      le_of_lt (kcAzimTriLo V hfan hc hlpineq (hds_dartOf i) h3)
    htri_az_hi := fun i h3 =>
      le_of_lt (kcAzimTriHi V hfan hc (hds_dartOf i) h3)
    hquad_q3 := fun i h4 =>
      kcQ3_per_dart V hfan hc hlpineq hmain (hds_dart1 i) h4
    hquad_q4 := fun i h4 =>
      kcQ4_per_dart V hfan hc hlpineq hmain (hds_dart1 i) h4
    hquad_tau := fun i h4 => ineq_tau4_tauVEF_std V hlpfan hmain.1 (ds i) ⟨hds_darts i, h4⟩
    hpent_tau := fun i h5 => ineq_tau5_tauVEF_std V hlpfan hmain.1 (ds i) ⟨hds_darts i, h5⟩
    hpent_cut := fun i h5 => by
      have h := pent_cut_3way hlpfan hlpineq hmain (hds_dart1 i) h5
      rwa [hy1_eq i, hy2_eq i, hy3_eq i, hy6_eq i, hy5_eq i] at h
    hhex_tau := fun i h6 => ineq_tau6_tauVEF_std V hlpfan hmain.1 (ds i) ⟨hds_darts i, h6⟩
    hnontri_106 := fun i hgt => by
      have h := per_dart_ineq106 hlpfan hlpineq (hds_dart1 i) hgt
      rw [hy1_eq i, hy2_eq i, hy3_eq i, hy6_eq i, hy5_eq i] at h; linarith
    hnontri_az_lo := fun i hgt =>
      le_of_lt (kcAzimNontri V hfan hc (hds_dartOf i) hgt)
  }, hsum_t_all, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setOfTriangles_eq_filter]
    have h := (hclass_bij (fun n => n = 3)).2
    convert h using 2; ext i; simp
  · rw [setOfTQMeetingNode]
    have h := (hclass_bij (fun n => n ≤ 4)).2
    convert h using 2; ext i; simp
  · rw [setOfTriangles_eq_filter]
    have h := (hclass_bij (fun n => n = 3)).1
    convert h using 2; ext i; simp
  · rw [setOfQuads_eq_filter]
    have h := (hclass_bij (fun n => n = 4)).1
    convert h using 2; ext i; simp
  · rw [setOfPentMeetingNode]
    have h := (hclass_bij (fun n => n = 5)).1
    convert h using 2; ext i; simp
  · rw [setOfHexMeetingNode]
    have h := (hclass_bij (fun n => n = 6)).1
    convert h using 2; ext i; simp

end Kepler.Text.Tame.Tight
end

/-! ### Section: `StarAgg` -/
section

namespace Kepler.Text.Tame.Tight


/-- Exact `b_tame` table (matches `StaticTamePlanarHypermap.staticBTame` verbatim). -/
def starBTame (p q : ℕ) : ℝ :=
  if p = 0 ∧ q = 3 then 0.618 else if p = 0 ∧ q = 4 then 0.97 else
    if p = 1 ∧ q = 2 then 0.656 else if p = 1 ∧ q = 3 then 0.618 else
      if p = 2 ∧ q = 1 then 0.797 else if p = 2 ∧ q = 2 then 0.412 else
        if p = 2 ∧ q = 3 then 1.2851 else if p = 3 ∧ q = 1 then 0.311 else
          if p = 3 ∧ q = 2 then 0.817 else if p = 4 ∧ q = 0 then 0.347 else
            if p = 4 ∧ q = 1 then 0.366 else if p = 5 ∧ q = 0 then 0.04 else
              if p = 5 ∧ q = 1 then 1.136 else if p = 6 ∧ q = 0 then 0.686 else
                if p = 7 ∧ q = 0 then 1.450 else 1.541

/-- Plain non-dependent scalar summary of a `StarData k`. -/
structure StarAggData where
  /-- Number of incident triangular faces. -/
  p : ℕ
  /-- Number of incident quadrilateral faces. -/
  q : ℕ
  /-- Number of incident pentagonal faces. -/
  r : ℕ
  /-- Total squander over incident triangles. -/
  T3 : ℝ
  /-- Total squander over incident quadrilaterals. -/
  T4 : ℝ
  /-- Total squander over incident pentagons. -/
  T5 : ℝ
  /-- Total azimuth over incident triangles. -/
  A3 : ℝ
  /-- Total azimuth over incident quadrilaterals. -/
  A4 : ℝ
  /-- Total azimuth over incident pentagons. -/
  A5 : ℝ
  hT3nn : 0 ≤ T3
  hT4nn : 0 ≤ T4
  hT5nn : 0 ≤ T5
  hAlo : (6.283185 : ℝ) ≤ A3 + A4 + A5
  hAhi : A3 + A4 + A5 ≤ (6.283186 : ℝ)
  hThi : T3 + T4 + T5 ≤ (1.541 : ℝ)
  hP1 : (0.77 : ℝ) * (p : ℝ) ≤ T3 + 0.626 * A3
  hP2 : (-0.32 : ℝ) * (p : ℝ) ≤ T3 - 0.259 * A3
  hP3 : (-0.724 : ℝ) * (p : ℝ) ≤ T3 - 0.507 * A3
  hA3lo : (0.852 : ℝ) * (p : ℝ) ≤ A3
  hA3hi : A3 ≤ (1.893 : ℝ) * (p : ℝ)
  hQ3 : (1.433 : ℝ) * (q : ℝ) ≤ T4 + 0.7573 * A4
  hQ4 : (-0.777 : ℝ) * (q : ℝ) ≤ T4 - 0.453 * A4
  hT4lo : (0.206 : ℝ) * (q : ℝ) ≤ T4
  hA4lo : (1.15 : ℝ) * (q : ℝ) ≤ A4
  hA4hi : A4 ≤ (3.141593 : ℝ) * (q : ℝ)
  hT5lo : (0.4819 : ℝ) * (r : ℝ) ≤ T5
  hA5lo : (1.15 : ℝ) * (r : ℝ) ≤ A5
  hA5hi : A5 ≤ (3.141593 : ℝ) * (r : ℝ)

private theorem sum_filter_linear_le {k : ℕ} (F : Finset (Fin k)) (g h : Fin k → ℝ) (c : ℝ)
    (hpt : ∀ i ∈ F, c ≤ g i + h i) :
    (F.card : ℝ) * c ≤ ∑ i ∈ F, g i + ∑ i ∈ F, h i := by
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h1
  exact h1

private theorem sum_filter_sub_le {k : ℕ} (F : Finset (Fin k)) (g h : Fin k → ℝ) (c m : ℝ)
    (hpt : ∀ i ∈ F, c ≤ g i - m * h i) :
    c * (F.card : ℝ) ≤ ∑ i ∈ F, g i - m * ∑ i ∈ F, h i := by
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  exact h1

/-- Extract the scalar `StarAggData` from any `S : StarData k`. -/
def starAggOf {k : ℕ} (S : StarData k) :
    { A : StarAggData //
      A.p = (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card ∧
      A.q = (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card ∧
      A.r = (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card ∧
      A.p + A.q + A.r = k ∧
      A.T3 = ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i = 3), S.t i ∧
      A.T3 + A.T4 = ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4), S.t i ∧
      A.T3 + A.T4 + A.T5 = ∑ i : Fin k, S.t i } := by
  set F3 := Finset.univ.filter (fun i : Fin k => S.flen i = 3)
  set F4 := Finset.univ.filter (fun i : Fin k => S.flen i = 4)
  set F5 := Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)
  set FTQ := Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4)
  have hd34 : Disjoint F3 F4 := by
    rw [Finset.disjoint_left]; intro i h3 h4
    simp only [F3, F4, Finset.mem_filter, Finset.mem_univ, true_and] at h3 h4; omega
  have hFTQ : F3 ∪ F4 = FTQ := by
    ext i; simp only [F3, F4, FTQ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := S.hflen i; omega
  have hdTQ5 : Disjoint FTQ F5 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [FTQ, F5, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hAll : FTQ ∪ F5 = Finset.univ := by
    ext i; simp only [FTQ, F5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hcard : F3.card + F4.card + F5.card = k := by
    have h1 := Finset.card_union_of_disjoint hd34
    have h2 := Finset.card_union_of_disjoint hdTQ5
    rw [hFTQ] at h1; rw [hAll, Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hsum_split : ∀ g : Fin k → ℝ,
      (∑ i ∈ F3, g i) + (∑ i ∈ F4, g i) = ∑ i ∈ FTQ, g i ∧
      (∑ i ∈ F3, g i) + (∑ i ∈ F4, g i) + (∑ i ∈ F5, g i) = ∑ i : Fin k, g i := by
    intro g
    have h1 : (∑ i ∈ F3, g i) + (∑ i ∈ F4, g i) = ∑ i ∈ FTQ, g i := by
      rw [← Finset.sum_union hd34, hFTQ]
    have h2 : (∑ i ∈ FTQ, g i) + (∑ i ∈ F5, g i) = ∑ i : Fin k, g i := by
      rw [← Finset.sum_union hdTQ5, hAll]
    exact ⟨h1, by rw [h1]; exact h2⟩
  have hT_sp := hsum_split S.t
  have hA_sp := hsum_split S.a
  refine ⟨{
    p := F3.card
    q := F4.card
    r := F5.card
    T3 := ∑ i ∈ F3, S.t i
    T4 := ∑ i ∈ F4, S.t i
    T5 := ∑ i ∈ F5, S.t i
    A3 := ∑ i ∈ F3, S.a i
    A4 := ∑ i ∈ F4, S.a i
    A5 := ∑ i ∈ F5, S.a i
    hT3nn := Finset.sum_nonneg fun i _ => S.ht_nn i
    hT4nn := Finset.sum_nonneg fun i _ => S.ht_nn i
    hT5nn := Finset.sum_nonneg fun i _ => S.ht_nn i
    hAlo := by rw [hA_sp.2]; exact S.hsum_a_lo
    hAhi := by rw [hA_sp.2]; exact S.hsum_a_hi
    hThi := by rw [hT_sp.2]; exact S.hsum_t_hi
    hP1 := by
      have h := sum_filter_linear_le F3 S.t (fun i => 0.626 * S.a i) 0.77 fun i hi =>
        S.htri_p1 i (Finset.mem_filter.mp hi).2
      rwa [← Finset.mul_sum, mul_comm] at h
    hP2 := by exact sum_filter_sub_le F3 S.t S.a (-0.32) 0.259 fun i hi =>
      S.htri_p2 i (Finset.mem_filter.mp hi).2
    hP3 := by exact sum_filter_sub_le F3 S.t S.a (-0.724) 0.507 fun i hi =>
      S.htri_p3 i (Finset.mem_filter.mp hi).2
    hA3lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F3) => S.htri_az_lo i (Finset.mem_filter.mp hi).2
      rwa [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
    hA3hi := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F3) => S.htri_az_hi i (Finset.mem_filter.mp hi).2
      rwa [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
    hQ3 := by
      have h := sum_filter_linear_le F4 S.t (fun i => 0.7573 * S.a i) 1.433 fun i hi =>
        S.hquad_q3 i (Finset.mem_filter.mp hi).2
      rwa [← Finset.mul_sum, mul_comm] at h
    hQ4 := by exact sum_filter_sub_le F4 S.t S.a (-0.777) 0.453 fun i hi =>
      S.hquad_q4 i (Finset.mem_filter.mp hi).2
    hT4lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F4) => S.hquad_tau i (Finset.mem_filter.mp hi).2
      rwa [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
    hA4lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F4) =>
        S.hnontri_az_lo i (by have := (Finset.mem_filter.mp hi).2; omega)
      rwa [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
    hA4hi := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ F4) => S.ha_hi i
      rwa [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
    hT5lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F5) => by
        have h5 : 5 ≤ S.flen i := (Finset.mem_filter.mp hi).2
        have h6 : S.flen i ≤ 6 := (S.hflen i).2
        rcases (by omega : S.flen i = 5 ∨ S.flen i = 6) with h5' | h6'
        · exact S.hpent_tau i h5'
        · exact le_trans (by norm_num) (S.hhex_tau i h6')
      rwa [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
    hA5lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F5) =>
        S.hnontri_az_lo i (by have := (Finset.mem_filter.mp hi).2; omega)
      rwa [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
    hA5hi := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ F5) => S.ha_hi i
      rwa [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
  }, rfl, rfl, rfl, hcard, rfl, hT_sp.1, hT_sp.2⟩

/-! ## Pure Scalar Arithmetic Theorems on `StarAggData` -/

private theorem agg_deg_le_7 (A : StarAggData) : A.p + A.q + A.r ≤ 7 := by
  by_contra hgt
  have h8 : (8 : ℝ) ≤ (A.p : ℝ) + (A.q : ℝ) + (A.r : ℝ) := by
    exact_mod_cast (show 8 ≤ A.p + A.q + A.r by omega)
  have hqnn : (0 : ℝ) ≤ (A.q : ℝ) := Nat.cast_nonneg _
  have hrnn : (0 : ℝ) ≤ (A.r : ℝ) := Nat.cast_nonneg _
  linarith [A.hAhi, A.hA3lo, A.hA4lo, A.hA5lo]

private theorem agg_tame12o_deg_le_6 (A : StarAggData) (hr : 1 ≤ A.r) :
    A.p + A.q + A.r ≤ 6 := by
  have h7 := agg_deg_le_7 A
  by_contra hgt
  by_cases hp5 : A.p ≤ 5
  · have hpR : (A.p : ℝ) ≤ 5 := by exact_mod_cast hp5
    have h7R : (A.p : ℝ) + (A.q : ℝ) + (A.r : ℝ) = 7 := by
      exact_mod_cast (show A.p + A.q + A.r = 7 by omega)
    linarith [A.hAhi, A.hA3lo, A.hA4lo, A.hA5lo]
  · have hp6 : A.p = 6 := by omega
    have hq0 : A.q = 0 := by omega
    have hr1 : A.r = 1 := by omega
    have h1 := A.hP1; rw [hp6] at h1
    have h2 := A.hA4lo; rw [hq0] at h2
    have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr1] at h3 h4
    norm_num at h1 h2 h3 h4
    linarith [A.hAhi, A.hThi, A.hT4nn]

private theorem agg_tame12o_deg6_501 (A : StarAggData)
    (hr : 1 ≤ A.r) (h6 : A.p + A.q + A.r = 6) : A.p = 5 ∧ A.q = 0 ∧ A.r = 1 := by
  by_cases hp2 : A.p ≤ 2
  · exfalso
    have hpR : (A.p : ℝ) ≤ 2 := by exact_mod_cast hp2
    have h6R : (A.p : ℝ) + (A.q : ℝ) + (A.r : ℝ) = 6 := by exact_mod_cast h6
    linarith [A.hAhi, A.hA3lo, A.hA4lo, A.hA5lo]
  · by_cases hp5 : A.p = 5
    · exact ⟨hp5, by omega, by omega⟩
    · exfalso
      have hp34 : A.p = 3 ∨ A.p = 4 := by omega
      rcases hp34 with hp | hp
      · have hq012 : A.q = 0 ∨ A.q = 1 ∨ A.q = 2 := by omega
        rcases hq012 with hq | hq | hq
        · have hr' : A.r = 3 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hA4lo; rw [hq] at h2
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h3 h4; linarith [A.hAhi, A.hThi, A.hT4nn]
        · have hr' : A.r = 2 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hQ3; have h2' := A.hT4lo; rw [hq] at h2 h2'
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h2' h3 h4; linarith [A.hAhi, A.hThi]
        · have hr' : A.r = 1 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hQ3; have h2' := A.hT4lo; rw [hq] at h2 h2'
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h2' h3 h4; linarith [A.hAhi, A.hThi]
      · have hq01 : A.q = 0 ∨ A.q = 1 := by omega
        rcases hq01 with hq | hq
        · have hr' : A.r = 2 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hA4lo; rw [hq] at h2
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h3 h4; linarith [A.hAhi, A.hThi, A.hT4nn]
        · have hr' : A.r = 1 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hQ3; have h2' := A.hT4lo; rw [hq] at h2 h2'
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h2' h3 h4; linarith [A.hAhi, A.hThi]

private theorem agg_r0_deg3 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 3) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  have hp_le : A.p ≤ 3 := by omega
  interval_cases hp : A.p
  · have hq : A.q = 3 := by omega
    rw [hq]; have : starBTame 0 3 = 0.618 := by norm_num [starBTame]
    have h1 := A.hT4lo; rw [hq] at h1; norm_num at h1; linarith [A.hT3nn]
  · have hq : A.q = 2 := by omega
    rw [hq]; have : starBTame 1 2 = 0.656 := by norm_num [starBTame]
    have h1 := A.hP2; have h2 := A.hP3; have h3 := A.hA3hi; rw [hp] at h1 h2 h3
    have h4 := A.hQ4; rw [hq] at h4; norm_num at h1 h2 h3 h4; linarith [A.hAlo]
  · have hq : A.q = 1 := by omega
    rw [hq]; have : starBTame 2 1 = 0.797 := by norm_num [starBTame]
    have h1 := A.hP2; have h2 := A.hP3; have h3 := A.hA3lo; rw [hp] at h1 h2 h3
    have h4 := A.hQ4; rw [hq] at h4; norm_num at h1 h2 h3 h4; linarith [A.hAlo]
  · have hq : A.q = 0 := by omega
    exfalso
    have h1 := A.hA3hi; rw [hp] at h1
    have h2 := A.hA4hi; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAlo]

private theorem agg_r0_deg4 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 4) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  have hp_le : A.p ≤ 4 := by omega
  interval_cases hp : A.p
  · have hq : A.q = 4 := by omega
    rw [hq]; have : starBTame 0 4 = 0.97 := by norm_num [starBTame]
    have h1 := A.hA3lo; rw [hp] at h1
    have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAhi, A.hT3nn]
  · have hq : A.q = 3 := by omega
    rw [hq]; have : starBTame 1 3 = 0.618 := by norm_num [starBTame]
    have h1 := A.hT4lo; rw [hq] at h1; norm_num at h1; linarith [A.hT3nn]
  · have hq : A.q = 2 := by omega
    rw [hq]; have : starBTame 2 2 = 0.412 := by norm_num [starBTame]
    have h1 := A.hT4lo; rw [hq] at h1; norm_num at h1; linarith [A.hT3nn]
  · have hq : A.q = 1 := by omega
    rw [hq]; have : starBTame 3 1 = 0.311 := by norm_num [starBTame]
    have h1 := A.hP2; rw [hp] at h1
    have h2 := A.hQ4; have h3 := A.hT4lo; have h4 := A.hA4lo; rw [hq] at h2 h3 h4
    norm_num at h1 h2 h3 h4; linarith [A.hAlo]
  · have hq : A.q = 0 := by omega
    rw [hq]; have : starBTame 4 0 = 0.347 := by norm_num [starBTame]
    have h1 := A.hP2; rw [hp] at h1
    have h2 := A.hA4hi; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAlo, A.hT4nn]

private theorem agg_r0_deg5 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 5)
    (hne50 : ¬(A.p = 5 ∧ A.q = 0)) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  have hp_le : A.p ≤ 4 := by omega
  interval_cases hp : A.p
  · have hq : A.q = 5 := by omega
    exfalso
    have h1 := A.hA3lo; rw [hp] at h1; have h2 := A.hQ3; rw [hq] at h2
    norm_num at h1 h2; linarith [A.hAhi, A.hThi, A.hT3nn]
  · have hq : A.q = 4 := by omega
    exfalso
    have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
    have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi, A.hThi]
  · have hq : A.q = 3 := by omega
    rw [hq]; have : starBTame 2 3 = 1.2851 := by norm_num [starBTame]
    have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
    have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi]
  · have hq : A.q = 2 := by omega
    rw [hq]; have : starBTame 3 2 = 0.817 := by norm_num [starBTame]
    have h1 := A.hP1; rw [hp] at h1
    have h2 := A.hQ3; have h3 := A.hT4lo; rw [hq] at h2 h3; norm_num at h1 h2 h3; linarith [A.hAhi]
  · have hq : A.q = 1 := by omega
    rw [hq]; have : starBTame 4 1 = 0.366 := by norm_num [starBTame]
    have h1 := A.hP1; rw [hp] at h1
    have h2 := A.hQ3; have h3 := A.hT4lo; rw [hq] at h2 h3; norm_num at h1 h2 h3; linarith [A.hAhi]

private theorem agg_r0_deg6 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 6) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  by_cases hp2 : A.p ≤ 2
  · exfalso
    have hpR : (A.p : ℝ) ≤ 2 := by exact_mod_cast hp2
    have h6R : (A.p : ℝ) + (A.q : ℝ) = 6 := by exact_mod_cast hd
    linarith [A.hAhi, A.hA3lo, A.hA4lo]
  · have hp_lo : 3 ≤ A.p := by omega
    have hp_hi : A.p ≤ 6 := by omega
    interval_cases hp : A.p
    · have hq : A.q = 3 := by omega
      exfalso
      have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
      have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi, A.hThi]
    · have hq : A.q = 2 := by omega
      exfalso
      have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
      have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi, A.hThi]
    · have hq : A.q = 1 := by omega
      rw [hq]; have : starBTame 5 1 = 1.136 := by norm_num [starBTame]
      have h1 := A.hP1; rw [hp] at h1
      have h2 := A.hQ3; have h3 := A.hT4lo; rw [hq] at h2 h3; norm_num at h1 h2 h3; linarith
        [A.hAhi]
    · have hq : A.q = 0 := by omega
      rw [hq]; have : starBTame 6 0 = 0.686 := by norm_num [starBTame]
      have h1 := A.hP1; rw [hp] at h1
      have h2 := A.hA4lo; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAhi, A.hT4nn]

private theorem agg_r0_deg7 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 7) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  by_cases hp5 : A.p ≤ 5
  · exfalso
    have hpR : (A.p : ℝ) ≤ 5 := by exact_mod_cast hp5
    have h7R : (A.p : ℝ) + (A.q : ℝ) = 7 := by exact_mod_cast hd
    linarith [A.hAhi, A.hA3lo, A.hA4lo]
  · have hp67 : A.p = 6 ∨ A.p = 7 := by omega
    rcases hp67 with hp | hp
    · have hq : A.q = 1 := by omega
      exfalso
      have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
      have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi, A.hThi]
    · have hq : A.q = 0 := by omega
      rw [hp, hq]; have : starBTame 7 0 = 1.450 := by norm_num [starBTame]
      have h1 := A.hP1; rw [hp] at h1
      have h2 := A.hA4lo; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAhi, A.hT4nn]

/-! ## Public `StarData k` Wrappers -/

theorem star_deg_le_7 {k : ℕ} (S : StarData k) : k ≤ 7 := by
  obtain ⟨A, _, _, _, hcard, _⟩ := starAggOf S
  have := agg_deg_le_7 A; omega

theorem star_tame12o_deg_le_6 {k : ℕ} (S : StarData k)
    (hr : 1 ≤ (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card) : k ≤ 6 := by
  obtain ⟨A, _, _, hre, hcard, _⟩ := starAggOf S
  have := agg_tame12o_deg_le_6 A (by omega); omega

theorem star_tame12o_deg6_501 {k : ℕ} (S : StarData k)
    (hr : 1 ≤ (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card) (hk : k = 6) :
    (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 5 ∧
    (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 0 ∧
    (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1 := by
  obtain ⟨A, hpe, hqe, hre, hcard, _⟩ := starAggOf S
  obtain ⟨h1, h2, h3⟩ := agg_tame12o_deg6_501 A (by omega) (hcard.trans hk)
  omega

theorem star_adm2_r0 {k : ℕ} (S : StarData k) (hk3 : 3 ≤ k)
    (hr0 : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 0)
    (hne50 : ¬((Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 5 ∧
      (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 0)) :
    starBTame (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card
      (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card ≤ ∑ i : Fin k, S.t i := by
  obtain ⟨A, hpe, hqe, hre, hcard, _, _, hTsum⟩ := starAggOf S
  rw [← hpe, ← hqe, ← hTsum]
  have h7 := agg_deg_le_7 A
  have hrA : A.r = 0 := by omega
  have hdeg_lo : 3 ≤ A.p + A.q := by omega
  have hdeg_hi : A.p + A.q ≤ 7 := by omega
  interval_cases hd : A.p + A.q
  · exact agg_r0_deg3 A hrA hd
  · exact agg_r0_deg4 A hrA hd
  · exact agg_r0_deg5 A hrA hd (by omega)
  · exact agg_r0_deg6 A hrA hd
  · exact agg_r0_deg7 A hrA hd

theorem star_tri_5_0_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 5)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 0)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) :
    (0.6366 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i = 3), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, hT3, _, _⟩ := starAggOf S
  rw [← hT3]
  have h1 := A.hP1; have h2 := A.hA4lo; have h3 := A.hA4hi; have h4 := A.hA5lo
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAhi]

theorem star_l1_tri_2_0_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 2)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 0)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) :
    (0.1736 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i = 3), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, hT3, _, _⟩ := starAggOf S
  rw [← hT3]
  have h1 := A.hP2; have h2 := A.hA4lo; have h3 := A.hA4hi; have h4 := A.hA5hi
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAlo]

theorem star_l1_tq_3_1_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 3)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 1)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) :
    (0.3168 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, _, hTQ, _⟩ := starAggOf S
  rw [← hTQ]
  have h1 := A.hP1; have h2 := A.hQ3; have h3 := A.hT4lo; have h4 := A.hA5lo
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAhi]

theorem star_l1_tq_2_2_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 2)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 2)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) :
    (0.7671 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, _, hTQ, _⟩ := starAggOf S
  rw [← hTQ]
  have h1 := A.hP1; have h2 := A.hQ3; have h3 := A.hT4lo; have h4 := A.hA5lo
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAhi]

theorem star_l1_tq_2_1_2 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 2)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 1)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 2) :
    (0.2667 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, _, hTQ, _⟩ := starAggOf S
  rw [← hTQ]
  have h1 := A.hP1; have h2 := A.hQ3; have h3 := A.hT4lo; have h4 := A.hA5lo
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAhi]

theorem star_l1_false_1_3_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 1)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 3)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) : False := by
  obtain ⟨A, hpe, hqe, hre, _, _, _, _⟩ := starAggOf S
  have h1 := A.hP1; have h2 := A.hA3lo; have h3 := A.hQ3; have h4 := A.hT5lo; have h5 := A.hA5lo
  rw [hpe, hp] at h1 h2; rw [hqe, hq] at h3; rw [hre, hr] at h4 h5
  norm_num at h1 h2 h3 h4 h5; linarith [A.hAhi, A.hThi]

end Kepler.Text.Tame.Tight
end
