/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Text.Fan.AzimBridge
public import LeanPool.Kepler.Text.Local.LocalFan.OrbitKit
public import LeanPool.Kepler.Text.Local.Scs.Defs

/-!
# Polar Perimeter

Kepler/Text/Local/PolarPerimeter.lean — Direct S² polar-polygon proof of
`FAN_PERIMETER_LE_2PI` (Tier-1 Boundary Redesign B4a).
-/

@[expose] public section


namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set

/-! ## Section 0: Minimal Orbit & Perimeter Helpers -/

/-- Sum the spherical arc lengths around the cyclic fan boundary. -/
noncomputable def fanPerimeter (V : Set V3) (_E : Set (Set V3)) (FF : Set (V3 × V3)) : ℝ :=
  let v := Classical.epsilon (fun v : V3 => v ∈ V)
  ∑ i ∈ Finset.range ((FF.ncard - 1 : ℕ) + 1),
    arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v)

theorem LOCAL_FAN_IMP_HEDGE {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) : ∀ v ∈ V, ∃ w, {v, w} ∈ E := fun v hv => by
  obtain ⟨-, -, -, -, -, hee⟩ := h
  have h2 : (ee v E).ncard = 2 := hee v hv
  rcases Set.eq_empty_or_nonempty (ee v E) with h0 | ⟨w, hw⟩
  · simp [h0] at h2
  · exact ⟨w, hw⟩

private theorem s5_period_mul {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (k : ℕ) : f^[k * q] x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hqx, ih]

private theorem s5_period_mod {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hqx' : f^[q] (f^[n % q] x) = f^[n % q] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hqx]
  nth_rw 1 [← Nat.div_add_mod' n q]
  rw [Function.iterate_add_apply, s5_period_mul f hqx']

private theorem s5_period_all {α : Type*} (f : α → α) {x : α} {k : ℕ}
    (hx : f^[k] x = x) (j : ℕ) : f^[k] (f^[j] x) = f^[j] x := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hx]

private theorem s5_orbit_cycle {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ x ∈ V, orbitF_p2 f x = V) {x : α} (hx : x ∈ V) :
    ∃ p : ℕ, 0 < p ∧ f^[p] x = x ∧
      (∀ i j : ℕ, i < j → j < p → f^[i] x ≠ f^[j] x) ∧
      ({f^[n] x | n < p} : Set α) = V ∧ V.ncard = p := by
  classical
  have hmem : ∀ n : ℕ, f^[n] x ∈ V := fun n => horb x hx ▸ ⟨n, rfl⟩
  have hex : ∃ n, 0 < n ∧ f^[n] x = x := by
    obtain ⟨n, hn⟩ := show x ∈ orbitF_p2 f (f x) by rw [horb (f x) (hmem 1)]; exact hx
    exact ⟨n + 1, Nat.succ_pos n, by rw [Function.iterate_succ_apply]; exact hn⟩
  set p := Nat.find hex
  have ⟨hp0, hpx⟩ := Nat.find_spec hex
  have hdis : ∀ i j : ℕ, i < j → j < p → f^[i] x ≠ f^[j] x := by
    intro i j hij hjp hcon
    obtain ⟨t, hxt⟩ := show x ∈ orbitF_p2 f (f^[i] x) by rw [horb _ (hmem i)]; exact hx
    have hfix : f^[j - i] (f^[i] x) = f^[i] x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, hcon]
    have hret : f^[j - i] x = x := by
      rw [← hxt, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfix]
    exact Nat.find_min hex (show j - i < p by omega) ⟨by omega, hret⟩
  have hset : ({f^[n] x | n < p} : Set α) = V := by
    ext y; constructor
    · rintro ⟨n, -, rfl⟩; exact hmem n
    · intro hy; obtain ⟨m, hm⟩ := show y ∈ orbitF_p2 f x by rw [horb x hx]; exact hy
      exact ⟨m % p, Nat.mod_lt _ hp0, (s5_period_mod f hpx m).symm.trans hm⟩
  have hcard : V.ncard = p := by
    have hInj : Set.InjOn (fun n : ℕ => f^[n] x) (Set.Iio p) := fun i hi j hj hcon => by
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd hcon (hdis i j h hj)
      · exact h
      · exact absurd hcon.symm (hdis j i h hi)
    rw [← hset, show ({f^[n] x | n < p} : Set α) = (fun n => f^[n] x) '' Set.Iio p from rfl,
      Set.InjOn.ncard_image hInj, Set.ncard_Iio_nat]
  exact ⟨p, hp0, hpx, hdis, hset, hcard⟩

private theorem s5_iter_rho_mem {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v ∈ V := fun i =>
  WRGCVDR_ORBIT h v hv ▸ ⟨i, rfl⟩

private theorem s5_iter_rho_card {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (rhoNode1_p2 FF)^[V.ncard] v = v := by
  obtain ⟨p, -, hpx, -, -, hcard⟩ := s5_orbit_cycle (fun x hx => WRGCVDR_ORBIT h x hx) hv
  exact hcard ▸ hpx

private theorem s5_vcard_pos {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) : 0 < V.ncard := by
  obtain ⟨p, hp0, -, -, -, hcard⟩ := s5_orbit_cycle (fun x hx => WRGCVDR_ORBIT h x hx) hv
  exact hcard ▸ hp0

private theorem s5_card_ff_v_eq {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) : FF.ncard = V.ncard := by
  have hbij := WRGCVDR_BIJ h
  have hEq := hbij.image_eq
  rw [← hEq, Set.InjOn.ncard_image hbij.injOn]

private theorem s5_localFan_not_empty_ff {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) : FF ≠ ∅ := by
  obtain ⟨_, x, _, hFF, _, _⟩ := h
  exact Set.nonempty_iff_ne_empty.mp ⟨x, hFF ▸ mem_orbitMap_self _ x⟩

private theorem s5_orbit_map_explicit {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v w : V3)
    (hv : v ∈ V) (hw : w ∈ V) :
    ∃ i, i < V.ncard ∧ w = (rhoNode1 FF)^[i] v := by
  have h2 := localFan_p2.of_LocalFan_noIso h hedge
  obtain ⟨p, -, -, -, hset, hcard⟩ := s5_orbit_cycle (fun x hx => WRGCVDR_ORBIT h2 x hx) hv
  obtain ⟨n, hn, hnw⟩ := show w ∈ {(rhoNode1_p2 FF)^[n] v | n < p} from hset ▸ hw
  exact ⟨n, hcard ▸ hn, hnw.symm⟩

private theorem s5_sum_mod_shift {k m : ℕ} (hk : 0 < k) (hmk : m < k) (f : ℕ → ℝ)
    (hper : ∀ j, f (j + k) = f j) :
    ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f i := by
  have hper_mul : ∀ q x, f (x + k * q) = f x := fun q x => by
    induction q with
    | zero => simp
    | succ q ih => rw [show x + k * (q + 1) = (x + k * q) + k by ring, hper, ih]
  have step1 : ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f ((i + m) % k) :=
    Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [← Nat.mod_add_div (i + m) k]
      exact hper_mul _ _
  rw [step1]
  refine Finset.sum_nbij' (fun i => (i + m) % k) (fun j => (j + k - m) % k)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hk))
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hk)) ?_ ?_ (fun _ _ => rfl)
  · intro i hi; simp only [Finset.mem_range] at hi
    rcases Nat.lt_or_ge (i + m) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show i + m + k - m = i + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
    · have hm1 : (i + m) % k = i + m - k := by
        nth_rw 1 [← Nat.sub_add_cancel hge]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, show i + m - k + k - m = i by omega, Nat.mod_eq_of_lt hi]
  · intro j hj; simp only [Finset.mem_range] at hj
    rcases Nat.lt_or_ge j m with hlt | hge
    · have hm1 : (j + k - m) % k = j + k - m := Nat.mod_eq_of_lt (by omega)
      rw [hm1, show j + k - m + m = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hm1 : (j + k - m) % k = j - m := by
        rw [show j + k - m = (j - m) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, show j - m + m = j by omega, Nat.mod_eq_of_lt hj]

theorem FAN_PERIMETER_INVARIANT {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈ V) :
    fanPerimeter V E FF =
      ∑ i ∈ Finset.range ((FF.ncard - 1 : ℕ) + 1),
        arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) := by
  have h2 := localFan_p2.of_LocalFan_noIso h hedge
  have hcard : FF.ncard = V.ncard := s5_card_ff_v_eq h2
  have hv0 : 0 < V.ncard := s5_vcard_pos h2 hv
  have hwV : Classical.epsilon (fun z : V3 => z ∈ V) ∈ V := Classical.epsilon_spec ⟨v, hv⟩
  obtain ⟨m, hmk, hmwe⟩ := s5_orbit_map_explicit h hedge v _ hv hwV
  unfold fanPerimeter; dsimp only
  rw [hmwe, show (FF.ncard - 1 : ℕ) + 1 = V.ncard by rw [hcard]; omega]
  simp only [← Function.iterate_add_apply, Nat.add_right_comm]
  have hK : ∀ n : ℕ, (rhoNode1 FF)^[n + V.ncard] v = (rhoNode1 FF)^[n] v := fun n => by
    rw [Nat.add_comm, Function.iterate_add_apply, s5_period_all (rhoNode1 FF) (s5_iter_rho_card h2
      hv) n]
  exact s5_sum_mod_shift hv0 hmk
    (fun i => arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v))
    fun j => by simp only [hK j, show j + V.ncard + 1 = (j + 1) + V.ncard by ring, hK (j + 1)]

theorem FAN_PERIMETER_INVARIANT_CARD_V {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈
      V) :
    fanPerimeter V E FF =
      ∑ i ∈ Finset.range ((V.ncard - 1 : ℕ) + 1),
        arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) := by
  rw [FAN_PERIMETER_INVARIANT h hedge v hv, s5_card_ff_v_eq (localFan_p2.of_LocalFan_noIso h hedge)]

theorem FAN_PERIMETER {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
    fanPerimeter V E FF = setSum V (fun v : V3 => arcV (0 : V3) v (rhoNode1 FF v)) := by
  have h2 := localFan_p2.of_LocalFan_noIso h hedge
  obtain ⟨d, hdFF⟩ : FF.Nonempty := Set.nonempty_iff_ne_empty.mpr (s5_localFan_not_empty_ff h)
  have hv : d.1 ∈ V := (WRGCVDR_BIJ h2).1 hdFF
  obtain ⟨p, hp0, -, hdis, hcover, hcard⟩ := s5_orbit_cycle (fun z hz => WRGCVDR_ORBIT h2 z hz) hv
  have hVfin : V.Finite := hcover ▸ (Set.finite_Iio p).image (fun n : ℕ => (rhoNode1_p2 FF)^[n] d.1)
  rw [FAN_PERIMETER_INVARIANT_CARD_V h hedge d.1 hv, hcard, show p - 1 + 1 = p by omega]
  simp only [setSum, hVfin, ↓reduceDIte]
  refine Finset.sum_nbij (fun i => (rhoNode1_p2 FF)^[i] d.1)
    (fun i _ => hVfin.mem_toFinset.mpr (s5_iter_rho_mem h2 hv i)) ?_ ?_
    (fun i _ => by rw [Function.iterate_succ_apply']; rfl)
  · intro i hi j hj hcon
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hcon (hdis i j hlt hj)
    · exact heq
    · exact absurd hcon.symm (hdis j i hgt hi)
  · intro b hb
    obtain ⟨n, hn, hnb⟩ := show b ∈ {(rhoNode1_p2 FF)^[n] d.1 | n < p} from
      hcover ▸ hVfin.mem_toFinset.mp hb
    exact ⟨n, Finset.mem_range.mpr hn, hnb⟩

private theorem s5_fan_perimeter_le_2pi_of_card_le {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hcard : V.ncard ≤ 2) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  have h2 := localFan_p2.of_LocalFan_noIso h.1 hed
  obtain ⟨d0, hd0⟩ : FF.Nonempty := Set.nonempty_iff_ne_empty.mpr (s5_localFan_not_empty_ff h.1)
  rw [FAN_PERIMETER_INVARIANT h.1 hed d0.1 ((WRGCVDR_BIJ h2).1 hd0), s5_card_ff_v_eq h2]
  refine (Finset.sum_le_sum fun _ _ => Real.arccos_le_pi _).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range 2)
    (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ _ _ => Real.pi_pos.le)).trans ?_
  simp

end Kepler.Text

namespace Kepler.Text.Local

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set

/-! ## Section 1: 3D Vector Algebra (`dotV`, `crossV`, BAC-CAB, Lagrange) -/

/-- Euclidean dot product of two three-dimensional vectors. -/
noncomputable def dotV (a b : V3) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Oriented cross product of two three-dimensional vectors. -/
noncomputable def crossV (a b : V3) : V3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma v3_ext {a b : V3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i; fin_cases i <;> assumption
private lemma dotV_eq_dotProduct (a b : V3) : (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ) = dotV a b := by
  simp only [dotProduct, Fin.sum_univ_three, dotV, Fin.isValue]
private lemma crossV_eq_crossProduct (a b : V3) :
    ((crossV a b : V3) : Fin 3 → ℝ) = crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) := by
  ext i; fin_cases i <;> simp [crossV, crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
private lemma crossV_apply0 (a b : V3) : crossV a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
private lemma crossV_apply1 (a b : V3) : crossV a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
private lemma crossV_apply2 (a b : V3) : crossV a b 2 = a 0 * b 1 - a 1 * b 0 := rfl
private lemma dotV_comm (a b : V3) : dotV a b = dotV b a := by simp only [dotV]; ring
private lemma dotV_add_left (a b c : V3) : dotV (a + b) c = dotV a c + dotV b c := by
  simp only [dotV, PiLp.add_apply]
  ring
private lemma dotV_add_right (a b c : V3) : dotV a (b + c) = dotV a b + dotV a c := by
  simp only [dotV, PiLp.add_apply]
  ring
private lemma dotV_sub_left (a b c : V3) : dotV (a - b) c = dotV a c - dotV b c := by
  simp only [dotV, PiLp.sub_apply]
  ring
private lemma dotV_sub_right (a b c : V3) : dotV a (b - c) = dotV a b - dotV a c := by
  simp only [dotV, PiLp.sub_apply]
  ring
private lemma dotV_smul_left (t : ℝ) (a b : V3) : dotV (t • a) b = t * dotV a b := by
  simp only [dotV, PiLp.smul_apply, smul_eq_mul]
  ring
private lemma dotV_smul_right (a : V3) (t : ℝ) (b : V3) : dotV a (t • b) = t * dotV a b := by
  simp only [dotV, PiLp.smul_apply, smul_eq_mul]
  ring
private lemma dotV_neg_left (a b : V3) : dotV (-a) b = -dotV a b := by
  simp only [dotV, PiLp.neg_apply]
  ring
private lemma dotV_zero_right (a : V3) : dotV a 0 = 0 := by simp only [dotV, PiLp.zero_apply]; ring
private lemma dotV_self_eq_norm_sq (a : V3) : dotV a a = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, dotV]; simp only [Real.norm_eq_abs, sq_abs,
    Fin.isValue]; ring
private lemma norm_eq_sqrt_dotV (a : V3) : ‖a‖ = Real.sqrt (dotV a a) := by
  rw [dotV_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg a)]
private lemma dotV_self_pos {a : V3} (ha : a ≠ 0) : 0 < dotV a a := by
  rw [dotV_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr ha) 2
private lemma norm_eq_one_iff_dotV (a : V3) : ‖a‖ = 1 ↔ dotV a a = 1 := by
  rw [dotV_self_eq_norm_sq]
  exact ⟨fun h => by rw [h]; norm_num, fun h => by nlinarith [norm_nonneg a]⟩
private lemma norm_inv_smul_unit {a : V3} (ha : a ≠ 0) : ‖‖a‖⁻¹ • a‖ = 1 := by
  have hp := norm_pos_iff.mpr ha; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']
private lemma ne_zero_of_norm_one {a : V3} (ha : ‖a‖ = 1) : a ≠ 0 := fun h => by simp [h] at ha
private lemma smul_inv_cancel_eq {c : ℝ} {x y : V3} (hc : c ≠ 0) (h : c • x = y) : x = c⁻¹ • y := by
  rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
private lemma crossV_zero_left (a : V3) : crossV 0 a = 0 :=
  v3_ext (by simp [crossV_apply0]) (by simp [crossV_apply1]) (by simp [crossV_apply2])
private lemma crossV_anticomm (a b : V3) : crossV a b = -crossV b a := by
  apply v3_ext <;> simp only [crossV_apply0, crossV_apply1, crossV_apply2, PiLp.neg_apply] <;> ring
private lemma crossV_smul_left (t : ℝ) (a b : V3) : crossV (t • a) b = t • crossV a b := by
  apply v3_ext <;>
    simp only [crossV_apply0, crossV_apply1, crossV_apply2, PiLp.smul_apply, smul_eq_mul] <;> ring
private lemma crossV_smul_right (a : V3) (t : ℝ) (b : V3) : crossV a (t • b) = t • crossV a b := by
  rw [crossV_anticomm, crossV_smul_left, crossV_anticomm b a, smul_neg, neg_neg]
private lemma crossV_dot_self_left (a b : V3) : dotV (crossV a b) a = 0 := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]
  ring
private lemma crossV_dot_self_right (a b : V3) : dotV (crossV a b) b = 0 := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]
  ring
private lemma crossV_dot_cycle (a b c : V3) : dotV (crossV a b) c = dotV (crossV b c) a := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]
  ring
private lemma crossV_dot_lagrange (a b c d : V3) : dotV (crossV a b) (crossV c d) = dotV a c * dotV
  b d - dotV a d * dotV b c := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring
private lemma crossV_crossV_left (a b c : V3) : crossV (crossV a b) c = dotV a c • b - dotV b c • a
  :=
  v3_ext (by simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]; ring)
    (by simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; ring)
    (by simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; ring)
private lemma crossV_crossV_shared (a b c : V3) : crossV (crossV a b) (crossV b c) = dotV (crossV a
  b) c • b := by
  rw [crossV_crossV_left, dotV_comm b, crossV_dot_self_left, zero_smul, sub_zero, dotV_comm a, ←
    crossV_dot_cycle]
private lemma det4_id (x y z u : V3) :
    dotV (crossV x z) u • y - dotV (crossV y z) u • x - dotV (crossV x y) u • z = -(dotV (crossV x
      y) z • u) := by
  have h1 := crossV_crossV_left x y (crossV z u)
  rw [dotV_comm x, ← crossV_dot_cycle x z u, dotV_comm y, ← crossV_dot_cycle y z u,
    show crossV (crossV x y) (crossV z u) = dotV (crossV x y) u • z - dotV (crossV x y) z • u by
      rw [crossV_anticomm, crossV_crossV_left, dotV_comm z, dotV_comm u, neg_sub]] at h1; rw [← h1];
        abel
private lemma cramer_expand_3d (a b x : V3) :
    dotV (crossV a b) (crossV a b) • x =
      dotV (crossV a b) x • crossV a b + dotV (crossV x b) (crossV a b) • a + dotV (crossV a x)
        (crossV a b) • b := by
  have h := det4_id a b x (crossV a b); rw [crossV_anticomm b x, dotV_neg_left, neg_smul,
    sub_neg_eq_add] at h
  exact eq_of_sub_eq_zero (by rw [show dotV (crossV a b) (crossV a b) • x - (dotV (crossV a b) x •
    crossV a b +
    dotV (crossV x b) (crossV a b) • a + dotV (crossV a x) (crossV a b) • b) =
    -(dotV (crossV a x) (crossV a b) • b + dotV (crossV x b) (crossV a b) • a -
      dotV (crossV a b) (crossV a b) • x + dotV (crossV a b) x • crossV a b) by abel, h,
        neg_add_cancel, neg_zero])
private lemma parallel_of_perp_pair {a b x : V3} (hab : crossV a b ≠ 0) (ha : dotV x a = 0) (hb :
  dotV x b = 0) :
    x = (dotV (crossV a b) x / dotV (crossV a b) (crossV a b)) • crossV a b := by
  have hc := cramer_expand_3d a b x
  rw [show dotV (crossV x b) (crossV a b) = 0 by rw [crossV_dot_lagrange, ha, hb]; ring,
    show dotV (crossV a x) (crossV a b) = 0 by rw [crossV_dot_lagrange, hb, ha]; ring, zero_smul,
      zero_smul, add_zero, add_zero] at hc
  simpa only [smul_smul, div_eq_inv_mul] using smul_inv_cancel_eq (dotV_self_pos hab).ne' hc
private lemma parallel_of_cross_eq_zero {a b : V3} (ha : a ≠ 0) (h0 : crossV a b = 0) : b = (dotV b
  a / dotV a a) • a := by
  have hcc := crossV_crossV_left a b a; rw [h0, crossV_zero_left] at hcc
  simpa only [smul_smul, div_eq_inv_mul] using smul_inv_cancel_eq (dotV_self_pos ha).ne'
    (sub_eq_zero.mp hcc.symm)
private lemma unit_eq_or_neg_of_smul {u v : V3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {t : ℝ} (h : u = t •
  v) : u = v ∨ u = -v := by
  have h1 := congrArg (‖·‖) h; rw [norm_smul, hu, hv, mul_one, Real.norm_eq_abs] at h1
  rcases (abs_eq zero_le_one).mp h1.symm with rfl | rfl <;> simp [h]
private lemma crossV_parallel_of_perp {u x y : V3} (hu : ‖u‖ = 1) (hx : dotV x u = 0) (hy : dotV y u
  = 0) :
    crossV x y = dotV (crossV x y) u • u := by
  have h0 : crossV u (crossV x y) = 0 := by rw [crossV_anticomm u, crossV_crossV_left, hx, hy]; simp
  simpa only [(norm_eq_one_iff_dotV u).mp hu, div_one] using parallel_of_cross_eq_zero
    (ne_zero_of_norm_one hu) h0
private lemma plane_comb_id {u x y z : V3} (hu : ‖u‖ = 1) (hx : dotV x u = 0) (hy : dotV y u = 0)
  (hz : dotV z u = 0) :
    dotV (crossV x z) u • y = dotV (crossV y z) u • x + dotV (crossV x y) u • z := by
  have h4 := det4_id x y z u
  rw [show dotV (crossV x y) z = 0 by rw [crossV_parallel_of_perp hu hx hy, dotV_smul_left,
    dotV_comm u z, hz, mul_zero], zero_smul, neg_zero] at h4
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h4)

/-! ## Section 2: Elementary `arcV` & `dihV` Identities on `S²` -/

private lemma arcV_zero_eq (a b : V3) : arcV 0 a b = Real.arccos (dotV a b / (‖a‖ * ‖b‖)) := by
  unfold arcV; simp only [sub_zero, WithLp.ofLp_zero, dist_zero_right]; rw [dotV_eq_dotProduct]
private lemma arcV_eq_arccos_dot {a b : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    arcV 0 a b = Real.arccos (dotV a b) := by rw [arcV_zero_eq, ha, hb, mul_one, div_one]
private lemma arcV_comm (a b : V3) : arcV 0 a b = arcV 0 b a := by
  rw [arcV_zero_eq, arcV_zero_eq, dotV_comm a b, mul_comm ‖a‖ ‖b‖]
private lemma arcV_self {a : V3} (ha : a ≠ 0) : arcV 0 a a = 0 := by
  rw [arcV_zero_eq, dotV_self_eq_norm_sq, sq, div_self (mul_ne_zero (norm_ne_zero_iff.mpr ha)
    (norm_ne_zero_iff.mpr ha)), Real.arccos_one]
private lemma arcV_smul_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (a b : V3) :
    arcV 0 (c₁ • a) (c₂ • b) = arcV 0 a b := by
  rw [arcV_zero_eq, arcV_zero_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hc₁, abs_of_pos hc₂, dotV_smul_left, dotV_smul_right]; congr 1; field_simp [hc₁.ne',
      hc₂.ne']
private lemma arcV_neg_left (a b : V3) : arcV 0 (-a) b = Real.pi - arcV 0 a b := by
  rw [arcV_zero_eq, arcV_zero_eq, norm_neg, dotV_neg_left, neg_div, Real.arccos_neg]
private lemma arcV_neg_right (a b : V3) : arcV 0 a (-b) = Real.pi - arcV 0 a b := by
  rw [arcV_comm, arcV_neg_left, arcV_comm]
private lemma dotV_abs_le_one {a b : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : -1 ≤ dotV a b ∧ dotV a b ≤
  1 := by
  have h1 := crossV_dot_lagrange a b a b
  rw [dotV_comm b a, (norm_eq_one_iff_dotV a).mp ha, (norm_eq_one_iff_dotV b).mp hb,
    dotV_self_eq_norm_sq] at h1
  constructor <;> nlinarith [sq_nonneg ‖crossV a b‖]
private lemma cos_arcV_unit {a b : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : Real.cos (arcV 0 a b) = dotV
  a b := by
  rw [arcV_eq_arccos_dot ha hb, Real.cos_arccos (dotV_abs_le_one ha hb).1 (dotV_abs_le_one ha hb).2]
private lemma sin_arcV_unit {a b : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : Real.sin (arcV 0 a b) =
  ‖crossV b a‖ := by
  have h1 : Real.sin (arcV 0 a b) ^ 2 = ‖crossV b a‖ ^ 2 := by
    rw [Real.sin_sq, cos_arcV_unit ha hb, ← dotV_self_eq_norm_sq, crossV_dot_lagrange,
      (norm_eq_one_iff_dotV b).mp hb, (norm_eq_one_iff_dotV a).mp ha, dotV_comm b a]; ring
  have hsn : 0 ≤ Real.sin (arcV 0 a b) := by
    rw [arcV_eq_arccos_dot ha hb]; exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      (Real.arccos_le_pi _)
  nlinarith only [h1, hsn, norm_nonneg (crossV b a)]

private lemma dihV_eq_arcV_crossV {u : V3} (hu : ‖u‖ = 1) (a b : V3) :
    dihV 0 u a b = arcV 0 (crossV u a) (crossV u b) := by
  have hu1 : dotV u u = 1 := (norm_eq_one_iff_dotV u).mp hu
  have hdot : ∀ p q : V3, dotV (p - dotV p u • u) (q - dotV q u • u) = dotV (crossV u p) (crossV u
    q) := fun p q => by
    rw [crossV_dot_lagrange]; simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left,
      dotV_smul_right, hu1, dotV_comm u q]; ring
  have hu1' : (u : Fin 3 → ℝ) ⬝ᵥ (u : Fin 3 → ℝ) = 1 := by rwa [dotV_eq_dotProduct]
  simp only [dihV, sub_zero, hu1', one_smul, dotV_eq_dotProduct]
  rw [arcV_zero_eq, arcV_zero_eq, hdot a b, norm_eq_sqrt_dotV, norm_eq_sqrt_dotV, norm_eq_sqrt_dotV,
    norm_eq_sqrt_dotV, hdot a a, hdot b b]
private lemma dihV_comm_last (u a b : V3) : dihV 0 u a b = dihV 0 u b a := by
  simp only [dihV]
  exact arcV_comm _ _

private lemma arcV_triangle_le {a b c : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    arcV 0 a c ≤ arcV 0 a b + arcV 0 b c := by
  set α := arcV 0 a b; set β := arcV 0 b c; set γ := arcV 0 a c
  have hα0 : 0 ≤ α := Real.arccos_nonneg _; have hβ0 : 0 ≤ β := Real.arccos_nonneg _
  have hγ0 : 0 ≤ γ := Real.arccos_nonneg _; have hγπ : γ ≤ Real.pi := Real.arccos_le_pi _
  by_cases hsum : α + β ≤ Real.pi
  · have hsinβ : Real.sin β = ‖crossV b c‖ := by rw [show β = arcV 0 c b from arcV_comm b c,
    sin_arcV_unit hc hb]
    have hdot : dotV (crossV b a) (crossV b c) = dotV a c - dotV a b * dotV b c := by
      rw [crossV_dot_lagrange, (norm_eq_one_iff_dotV b).mp hb]; ring
    have hcs : -(‖crossV b a‖ * ‖crossV b c‖) ≤ dotV (crossV b a) (crossV b c) := by
      have hsq := crossV_dot_lagrange (crossV b a) (crossV b c) (crossV b a) (crossV b c)
      rw [dotV_self_eq_norm_sq, dotV_self_eq_norm_sq, dotV_self_eq_norm_sq, dotV_comm (crossV b c)]
        at hsq
      by_contra hlt; push Not at hlt
      have hM : 0 ≤ ‖crossV b a‖ * ‖crossV b c‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith only [hsq, sq_nonneg ‖crossV (crossV b a) (crossV b c)‖,
        mul_pos_of_neg_of_neg (by linarith only [hlt] : dotV (crossV b a) (crossV b c) + ‖crossV b
          a‖ * ‖crossV b c‖ < 0)
          (by linarith only [hlt, hM] : dotV (crossV b a) (crossV b c) - ‖crossV b a‖ * ‖crossV b c‖
            < 0)]
    have h1 := Real.arccos_le_arccos (show Real.cos (α + β) ≤ Real.cos γ by
      rw [Real.cos_add, cos_arcV_unit ha hb, cos_arcV_unit hb hc, cos_arcV_unit ha hc, sin_arcV_unit
        ha hb, hsinβ]
      linarith only [hdot, hcs])
    rwa [Real.arccos_cos hγ0 hγπ, Real.arccos_cos (by linarith only [hα0, hβ0]) hsum] at h1
  · linarith only [hγπ, hsum]

private lemma arcV_triangle_perim_le_two_pi {a b c : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ =
  1) :
    arcV 0 a b + arcV 0 b c + arcV 0 c a ≤ 2 * Real.pi := by
  have htri := arcV_triangle_le ha (show ‖-c‖ = 1 by rw [norm_neg, hc]) hb
  rw [arcV_neg_right a c, arcV_neg_left c b, arcV_comm a c, arcV_comm c b] at htri; linarith only
    [htri]

private lemma arcV_add_of_pos_comb_unit {a b c : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hbeq : b = l • a + m • c) : arcV 0 a b + arcV 0 b c = arcV
      0 a c := by
  set θ := arcV 0 a c; set φ := arcV 0 a b
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _; have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _; have hφπ : φ ≤ Real.pi := Real.arccos_le_pi _
  have hcosθ : Real.cos θ = dotV a c := cos_arcV_unit ha hc; have hcosφ : Real.cos φ = dotV a b :=
    cos_arcV_unit ha hb
  have had := (norm_eq_one_iff_dotV a).mp ha; have hcd := (norm_eq_one_iff_dotV c).mp hc
  have hba : Real.cos φ = l + m * Real.cos θ := by
    rw [hcosφ, hbeq, dotV_add_right, dotV_smul_right, dotV_smul_right, had, hcosθ]
    ring
  have hbnorm : l ^ 2 + 2 * l * m * Real.cos θ + m ^ 2 = 1 := by
    have h1 := (norm_eq_one_iff_dotV b).mp hb
    rw [hbeq, dotV_add_left, dotV_add_right, dotV_add_right, dotV_smul_left, dotV_smul_left,
      dotV_smul_left, dotV_smul_left,
      dotV_smul_right, dotV_smul_right, dotV_smul_right, dotV_smul_right, had, hcd, dotV_comm c a, ←
        hcosθ] at h1; linarith only [h1]
  have hsinθ_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hsinφ : Real.sin φ = m * Real.sin θ := by
    have hsq : Real.sin φ ^ 2 = (m * Real.sin θ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [Real.sin_sq, hba]
      nlinarith only [hbnorm, hsc]
    nlinarith only [hsq, Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ, mul_nonneg hm hsinθ_nn]
  have hsin_sub : Real.sin (θ - φ) = l * Real.sin θ := by rw [Real.sin_sub, hba, hsinφ]; ring
  have hcos_sub : Real.cos (θ - φ) = dotV b c := by
    rw [Real.cos_sub, hba, hsinφ, hbeq, dotV_add_left, dotV_smul_left, dotV_smul_left, hcd, ← hcosθ]
    calc Real.cos θ * (l + m * Real.cos θ) + Real.sin θ * (m * Real.sin θ) = l * Real.cos θ + m *
      (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = l * Real.cos θ + m * 1 := by rw [Real.sin_sq_add_cos_sq]
  have hφ_le_θ : φ ≤ θ := by
    by_contra hgt; push Not at hgt
    have hlt : φ - θ < Real.pi := by
      by_contra hge; push Not at hge
      rw [show φ = Real.pi by linarith only [hθ0, hφπ, hge], Real.cos_pi, show θ = 0 by linarith
        only [hθ0, hφπ, hge], Real.cos_zero] at hba
      linarith only [hba, hl, hm]
    have hsn := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hgt]) hlt
    rw [show θ - φ = -(φ - θ) from by ring, Real.sin_neg] at hsin_sub; linarith only [hsn, hsin_sub,
      mul_nonneg hl hsinθ_nn]
  change φ + arcV 0 b c = θ
  rw [arcV_eq_arccos_dot hb hc, ← hcos_sub, Real.arccos_cos (by linarith only [hφ_le_θ]) (by
    linarith only [hθπ, hφ0])]; ring
private lemma arcV_add_of_pos_comb {a b c : V3} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hb : b = lam • a + mu • c) : arcV 0 a b + arcV 0 b
      c = arcV 0 a c := by
  have hna := norm_pos_iff.mpr ha0; have hnb := norm_pos_iff.mpr hb0; have hnc := norm_pos_iff.mpr
    hc0
  rw [← arcV_smul_pos (inv_pos.mpr hna) (inv_pos.mpr hnb) a b, ← arcV_smul_pos (inv_pos.mpr hnb)
    (inv_pos.mpr hnc) b c,
    ← arcV_smul_pos (inv_pos.mpr hna) (inv_pos.mpr hnc) a c]
  refine arcV_add_of_pos_comb_unit (norm_inv_smul_unit ha0) (norm_inv_smul_unit hb0)
    (norm_inv_smul_unit hc0)
    (l := lam * ‖a‖ / ‖b‖) (m := mu * ‖c‖ / ‖b‖) (by positivity) (by positivity) ?_
  simp only [hb, smul_add, smul_smul]; congr 1 <;> (congr 1; field_simp [hna.ne', hnb.ne', hnc.ne'])
private lemma dihV_triangle_sum_ge_pi {a b c : V3} (hdet : dotV (crossV a b) c ≠ 0) :
    Real.pi ≤ dihV 0 a b c + dihV 0 b c a + dihV 0 c a b := by
  have hncop : ¬ Coplanar ({(0 : V3), a, b, c} : Set V3) := fun hcop => hdet <| by
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]; exact (CROSS_DOT_COPLANAR (x := a) (y := b)
      (z := c)).mpr hcop
  have htri := SOL_SOLID_TRIANGLE (v0 := (0 : V3)) (v1 := a) (v2 := b) (v3 := c) (a := dihV 0 a b c)
    (b := dihV 0 b c a) (c := dihV 0 c a b) hncop rfl rfl rfl
  have hsol : 0 ≤ sol (0 : V3) (convexHull ℝ ({(0 : V3), a, b, c} : Set V3)) := by
    unfold sol; split_ifs with hex
    · exact div_nonneg (mul_nonneg zero_le_three MeasureTheory.measureReal_nonneg) (pow_pos
      (Classical.choose_spec hex).1 3).le
    · exact le_rfl
  linarith only [htri, hsol]

/-! ## Section 3: Pure S² Convex Spherical Polygon Perimeter Theorem -/

/-- Normalized cross product giving the oriented normal to the spherical polygon edge. -/
noncomputable def edgeNormal (w : ℕ → V3) (i : ℕ) : V3 :=
  ‖crossV (w i) (w (i + 1))‖⁻¹ • crossV (w i) (w (i + 1))

private structure ConvexSphPoly (k : ℕ) (w : ℕ → V3) : Prop where
  per : ∀ i, w (i + k) = w i
  unit : ∀ i, ‖w i‖ = 1
  cross : ∀ i, crossV (w i) (w (i + 1)) ≠ 0
  noanti : ∀ i j, w i ≠ -w j
  conv : ∀ i j, 0 ≤ dotV (edgeNormal w i) (w j)
  noedge : ∀ i j, i % k ≠ j % k → (i + 1) % k ≠ j % k → ¬ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w j = α • w i +
    β • w (i + 1)
  ncop : ∃ a b, 0 < dotV (edgeNormal w a) (w b)

private lemma edgeNormal_norm {w : ℕ → V3} {i : ℕ} (h : crossV (w i) (w (i + 1)) ≠ 0) : ‖edgeNormal
  w i‖ = 1 := norm_inv_smul_unit h
private lemma crossV_eq_smul_edgeNormal {w : ℕ → V3} {i : ℕ} (h : crossV (w i) (w (i + 1)) ≠ 0) :
    crossV (w i) (w (i + 1)) = ‖crossV (w i) (w (i + 1))‖ • edgeNormal w i := by
  rw [edgeNormal, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
private lemma edgeNormal_dot_left (w : ℕ → V3) (i : ℕ) : dotV (edgeNormal w i) (w i) = 0 := by
  simp only [edgeNormal, dotV_smul_left, crossV_dot_self_left, mul_zero]
private lemma edgeNormal_dot_right (w : ℕ → V3) (i : ℕ) : dotV (edgeNormal w i) (w (i + 1)) = 0 :=
  by
  simp only [edgeNormal, dotV_smul_left, crossV_dot_self_right, mul_zero]
private lemma periodic_add_mul {α : Type*} {k : ℕ} (f : ℕ → α) (hper : ∀ i, f (i + k) = f i) (r q :
  ℕ) : f (r + k * q) = f r := by
  induction q with | zero => simp | succ q ih => rw [show r + k * (q + 1) = (r + k * q) + k from by
    ring, hper, ih]
private lemma periodic_mod {α : Type*} {k : ℕ} (f : ℕ → α) (hper : ∀ i, f (i + k) = f i) (x : ℕ) : f
  (x % k) = f x := by
  conv_rhs => rw [← Nat.mod_add_div x k, periodic_add_mul f hper]
private lemma sum_range_shift {k : ℕ} (hk : 0 < k) (f : ℕ → ℝ) (hper : ∀ i, f (i + k) = f i) (m : ℕ)
  :
    ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f i := by
  induction m with | zero => simp | succ m ih =>
    rw [← ih]; cases k with | zero => omega | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ',
      show f (n + (m + 1)) = f (0 + m) by rw [show n + (m + 1) = m + (n + 1) from by omega, hper,
        zero_add]]
    exact congrArg (· + f (0 + m)) (Finset.sum_congr rfl fun i _ => by rw [show i + (m + 1) = i + 1
      + m from by omega])
private lemma mod_add_ne_self {k i c : ℕ} (hc0 : 0 < c) (hck : c < k) : i % k ≠ (i + c) % k := fun h
  => by
  have h1 : 0 ≡ c [MOD k] := by
    apply Nat.ModEq.add_left_cancel' i
    change (i + 0) % k = (i + c) % k
    simpa using h
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hck] at h1; omega
private lemma mod_ne_of_lt {k a b : ℕ} (ha : a < k) (hb : b < k) (hne : a ≠ b) : a % k ≠ b % k := by
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
private lemma parallel_edgeNormal_eq_or_neg {w : ℕ → V3} {i j : ℕ} (hi : crossV (w i) (w (i + 1)) ≠
  0)
    (hj : crossV (w j) (w (j + 1)) ≠ 0) (h0 : dotV (edgeNormal w i) (w j) = 0) (h1 : dotV
      (edgeNormal w i) (w (j + 1)) = 0) :
    edgeNormal w i = edgeNormal w j ∨ edgeNormal w i = -edgeNormal w j := by
  have hpar := parallel_of_perp_pair hj h0 h1; rw [crossV_eq_smul_edgeNormal hj, smul_smul] at hpar
  exact unit_eq_or_neg_of_smul (edgeNormal_norm hi) (edgeNormal_norm hj) hpar
private lemma dotV_crossV_double_axis {u a b : V3} (hu : ‖u‖ = 1) :
    dotV (crossV (crossV u a) (crossV u b)) u = dotV (crossV a b) u := by
  rw [crossV_crossV_left, dotV_comm u (crossV u b), crossV_dot_self_left, zero_smul, zero_sub,
    dotV_neg_left, dotV_smul_left, (norm_eq_one_iff_dotV u).mp hu, mul_one, dotV_comm a,
      crossV_dot_cycle, crossV_anticomm b a, dotV_neg_left, neg_neg]

private lemma ConvexSphPoly.shift {k : ℕ} {w : ℕ → V3} (P : ConvexSphPoly k w) (hk0 : 0 < k) (r : ℕ)
  :
    ConvexSphPoly k (fun i => w (i + r)) := by
  have hu : ∀ i, edgeNormal (fun j => w (j + r)) i = edgeNormal w (i + r) := fun i => by
    simp only [edgeNormal, show i + 1 + r = (i + r) + 1 from by omega]
  refine ⟨fun i => by rw [show i + k + r = (i + r) + k from by omega, P.per], fun _ => P.unit _,
    fun i => by rw [show i + 1 + r = (i + r) + 1 from by omega]; exact P.cross _,
    fun _ _ => P.noanti _ _, fun _ _ => by rw [hu]; exact P.conv _ _, fun i j h1 h2 => ?_, ?_⟩
  · rw [show i + 1 + r = (i + r) + 1 from by omega]
    exact P.noedge (i + r) (j + r) (fun h => h1 (Nat.ModEq.add_right_cancel' r h))
      (fun h => h2 (Nat.ModEq.add_right_cancel' r (by rwa [show i + r + 1 = (i + 1) + r from by
        omega] at h)))
  · obtain ⟨a, b, hab⟩ := P.ncop
    have hkr : r ≤ k * (r + 1) := le_trans (Nat.le_succ r) (Nat.le_mul_of_pos_left (r + 1) hk0)
    have hsh : ∀ x, w (x + k * (r + 1) - r + r) = w x := fun x => by
      rw [show x + k * (r + 1) - r + r = x + k * (r + 1) from by omega, periodic_add_mul w P.per]
    refine ⟨a + k * (r + 1) - r, b + k * (r + 1) - r, ?_⟩
    rw [hu]; dsimp only [edgeNormal]
    rw [hsh a, hsh b, show a + k * (r + 1) - r + r + 1 = (a + 1) + k * (r + 1) from by omega,
      periodic_add_mul w P.per]; exact hab

private theorem polar_angle_sum_tail {k : ℕ} (hk4 : 4 ≤ k) {u w : ℕ → V3}
    (hu_per : ∀ i, u (i + k) = u i) (hw_per : ∀ i, w (i + k) = w i)
    (hpolar_ang : ∀ i, dihV 0 (u i) (u (i + k - 1)) (u (i + 1)) =
      Real.pi - arcV 0 (w i) (w (i + 1)))
    (hadd_uj : ∀ j, 2 ≤ j → j ≤ k - 2 →
      dihV 0 (u j) (u (j - 1)) (u 0) + dihV 0 (u j) (u 0) (u (j + 1)) =
        Real.pi - arcV 0 (w j) (w (j + 1))) :
    ∑ j ∈ Finset.Ico 1 (k - 1), (dihV 0 (u j) (u (j + 1)) (u 0) +
      dihV 0 (u (j + 1)) (u 0) (u j)) =
      ∑ i ∈ Finset.Ico 1 k, (Real.pi - arcV 0 (w i) (w (i + 1))) := by
  have hS1 : ∑ j ∈ Finset.Ico 1 (k - 1), dihV 0 (u j) (u (j + 1)) (u 0) = dihV 0 (u 1) (u 2) (u 0)
    + ∑ j ∈ Finset.Ico 2 (k - 1), dihV 0 (u j) (u 0) (u (j + 1)) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k - 1)]; exact congrArg _ (Finset.sum_congr
      rfl fun _ _ => dihV_comm_last _ _ _)
  have hshift : ∑ j ∈ Finset.Ico 1 (k - 1), dihV 0 (u (j + 1)) (u 0) (u j) =
      ∑ i ∈ Finset.Ico 2 k, dihV 0 (u i) (u (i - 1)) (u 0) := by
    refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_Ico.mp hj
      exact Finset.mem_Ico.mpr (by omega)
    · intro i hi
      have := Finset.mem_Ico.mp hi
      exact Finset.mem_Ico.mpr (by omega)
    · intro j hj
      omega
    · intro i hi
      have := Finset.mem_Ico.mp hi
      omega
    · intro j hj
      rw [Nat.add_sub_cancel, dihV_comm_last]
  have hS2 : ∑ j ∈ Finset.Ico 1 (k - 1), dihV 0 (u (j + 1)) (u 0) (u j) =
      (∑ j ∈ Finset.Ico 2 (k - 1), dihV 0 (u j) (u (j - 1)) (u 0)) +
        dihV 0 (u (k - 1)) (u (k - 2)) (u 0) := by
    rw [hshift]
    conv_lhs => rw [show k = (k - 1) + 1 from by omega]
    rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k - 1), show k - 1 - 1 = k - 2 from by omega]
  have hmid : (∑ j ∈ Finset.Ico 2 (k - 1), dihV 0 (u j) (u 0) (u (j + 1))) + (∑ j ∈ Finset.Ico 2
    (k - 1), dihV 0 (u j) (u (j - 1)) (u 0)) =
      ∑ j ∈ Finset.Ico 2 (k - 1), (Real.pi - arcV 0 (w j) (w (j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [add_comm]
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
    exact hadd_uj j hj1 (by omega)
  have hbot : dihV 0 (u 1) (u 2) (u 0) = Real.pi - arcV 0 (w 1) (w 2) := by
    rw [dihV_comm_last]
    simpa only [show 1 + k - 1 = 0 + k from by omega, hu_per] using hpolar_ang 1
  have htop : dihV 0 (u (k - 1)) (u (k - 2)) (u 0) = Real.pi - arcV 0 (w (k - 1)) (w k) := by
    have h := hpolar_ang (k - 1)
    rw [show k - 1 + k - 1 = (k - 2) + k from by omega, hu_per, show k - 1 + 1 = 0 + k from by
      omega, hu_per, hw_per] at h; rwa [show w k = w 0 from by simpa using hw_per 0]
  rw [Finset.sum_add_distrib, hS1, hS2, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k)]
  conv_rhs => rw [show k = (k - 1) + 1 from by omega]
  rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k - 1), show k - 1 + 1 = k from by omega]
  linarith only [hmid, hbot, htop]

/-- Strict-convexity fan triangulation from `u 0`. -/
private lemma polar_perim_strict_convex {k : ℕ} (hk4 : 4 ≤ k) {w : ℕ → V3}
    (P : ConvexSphPoly k w) (hnostr : ∀ i, edgeNormal w i ≠ edgeNormal w (i + 1)) :
    ∑ i ∈ Finset.range k, arcV 0 (w i) (w (i + 1)) ≤ 2 * Real.pi := by
  have hk0 : 0 < k := by omega
  set u := edgeNormal w; have hu_norm : ∀ i, ‖u i‖ = 1 := fun i => edgeNormal_norm (P.cross i)
  have hu_per : ∀ i, u (i + k) = u i := fun i => by simp only [u, edgeNormal, P.per, show i + k + 1
    = (i + 1) + k from by omega]
  have hex_pos : ∀ i, ∃ b, 0 < dotV (u i) (w b) := fun i => by
    by_contra hall; push Not at hall
    have hzero : ∀ b, dotV (u i) (w b) = 0 := fun b => le_antisymm (hall b) (P.conv i b)
    obtain ⟨a, b, hab⟩ := P.ncop
    have hz : dotV (edgeNormal w i) (w b) = 0 := hzero b
    rcases parallel_edgeNormal_eq_or_neg (P.cross i) (P.cross a) (hzero a) (hzero (a + 1)) with
      h | h
    · rw [h] at hz
      exact hab.ne' hz
    · rw [h, dotV_neg_left] at hz
      linarith only [hz, hab]
  have hu_ne_neg : ∀ r s, u r ≠ -u s := fun r s h => by
    obtain ⟨b, hb⟩ := hex_pos s; have h1 := P.conv r b; rw [show edgeNormal w r = -u s from h,
      dotV_neg_left] at h1; linarith only [h1, hb]
  have hstrict : ∀ i j, i % k ≠ j % k → (i + 1) % k ≠ j % k → 0 < dotV (u i) (w j) := by
    intro i j hji hji1
    exact (P.conv i j).lt_or_eq.resolve_right fun heq => by
      set ip := i + k - 1
      have h_ip_w0 : dotV (u ip) (w i) = 0 := by
        rw [← P.per i, show i + k = ip + 1 from by omega]
        exact edgeNormal_dot_right w ip
      have h_ip_w1 : 0 < dotV (u ip) (w (i + 1)) := by
        refine (P.conv ip (i + 1)).lt_or_eq.resolve_right fun h0 => ?_
        rcases parallel_edgeNormal_eq_or_neg (P.cross ip) (P.cross i) h_ip_w0 h0.symm with h | h
        · have hn := hnostr ip
          rw [show ip + 1 = i + k from by omega, hu_per] at hn
          exact hn h
        · exact hu_ne_neg ip i h
      have h_in_w0 : 0 < dotV (u (i + 1)) (w i) := by
        refine (P.conv (i + 1) i).lt_or_eq.resolve_right fun h0 => ?_
        exact (parallel_edgeNormal_eq_or_neg (P.cross (i + 1)) (P.cross i) h0.symm
          (edgeNormal_dot_left w (i + 1))).elim (fun h => hnostr i h.symm) (hu_ne_neg (i + 1) i)
      have hcr := cramer_expand_3d (w i) (w (i + 1)) (w j)
      rw [show dotV (crossV (w i) (w (i + 1))) (w j) = 0 by rw [crossV_eq_smul_edgeNormal (P.cross
        i), dotV_smul_left, ← heq, mul_zero],
        zero_smul, zero_add] at hcr
      set D := dotV (crossV (w i) (w (i + 1))) (crossV (w i) (w (i + 1)))
      set α := dotV (crossV (w j) (w (i + 1))) (crossV (w i) (w (i + 1))) / D
      set β := dotV (crossV (w i) (w j)) (crossV (w i) (w (i + 1))) / D
      have hwj : w j = α • w i + β • w (i + 1) := by
        simpa only [α, β, smul_add, smul_smul, div_eq_inv_mul] using smul_inv_cancel_eq
          (dotV_self_pos (P.cross i)).ne' hcr
      exact P.noedge i j hji hji1 ⟨α, β,
        nonneg_of_mul_nonneg_left (by have h1 := P.conv (i + 1) j; rwa [hwj, dotV_add_right,
          dotV_smul_right, dotV_smul_right, edgeNormal_dot_left w (i + 1), mul_zero, add_zero] at
          h1) h_in_w0,
        nonneg_of_mul_nonneg_left (by have h1 := P.conv ip j; rwa [hwj, dotV_add_right,
          dotV_smul_right, dotV_smul_right, h_ip_w0, mul_zero, zero_add] at h1) h_ip_w1, hwj⟩
  have hcross_consec : ∀ i, ∃ c : ℝ, 0 < c ∧ crossV (u i) (u (i + 1)) = c • w (i + 1) := fun i => by
    set s1 := ‖crossV (w i) (w (i + 1))‖; set s2 := ‖crossV (w (i + 1)) (w (i + 2))‖
    have hs1 : 0 < s1 := norm_pos_iff.mpr (P.cross i); have hs2 : 0 < s2 := norm_pos_iff.mpr
      (P.cross (i + 1))
    refine ⟨dotV (u i) (w (i + 2)) / s2, div_pos (hstrict i (i + 2) (mod_add_ne_self (by omega) (by
      omega))
      (by rw [show i + 2 = (i + 1) + 1 from by omega]; exact mod_add_ne_self (by omega) (by omega)))
        hs2, ?_⟩
    rw [show crossV (u i) (u (i + 1)) = (s1⁻¹ * s2⁻¹) • crossV (crossV (w i) (w (i + 1))) (crossV (w
      (i + 1)) (w (i + 2))) by
      simp only [u, edgeNormal, crossV_smul_left, crossV_smul_right, smul_smul, s1, s2]; rw
        [mul_comm],
      crossV_crossV_shared, smul_smul, crossV_eq_smul_edgeNormal (P.cross i), dotV_smul_left]
    congr 1; change s1⁻¹ * s2⁻¹ * (s1 * dotV (u i) (w (i + 2))) = dotV (u i) (w (i + 2)) / s2;
      field_simp [hs1.ne', hs2.ne']
  have hpolar_ang : ∀ i, dihV 0 (u i) (u (i + k - 1)) (u (i + 1)) = Real.pi - arcV 0 (w i) (w (i +
    1)) := fun i => by
    rw [dihV_eq_arcV_crossV (hu_norm i)]
    obtain ⟨c1, hc1, hcr1⟩ := hcross_consec (i + k - 1); rw [show i + k - 1 + 1 = i + k from by
      omega, hu_per, P.per] at hcr1
    obtain ⟨c2, hc2, hcr2⟩ := hcross_consec i
    rw [crossV_anticomm (u i), hcr1, ← smul_neg, hcr2, arcV_smul_pos hc1 hc2, arcV_neg_left]
  have hr_ne : ∀ j, 1 ≤ j → j ≤ k - 1 → crossV (u 0) (u j) ≠ 0 := fun j hj1 hjk h0 => by
    rcases unit_eq_or_neg_of_smul (hu_norm j) (hu_norm 0) (parallel_of_cross_eq_zero
      (ne_zero_of_norm_one (hu_norm 0)) h0) with heq | hneg
    · by_cases hj1' : j = 1
      · subst hj1'; exact hnostr 0 heq.symm
      · have hpos := hstrict 0 j (mod_ne_of_lt hk0 (by omega) (by omega)) (mod_ne_of_lt (by omega)
        (by omega) (by omega))
        have hzero := edgeNormal_dot_left w j; rw [show edgeNormal w j = u 0 from heq] at hzero;
          linarith only [hpos, hzero]
    · exact hu_ne_neg j 0 hneg
  have hadd_uj : ∀ j, 2 ≤ j → j ≤ k - 2 →
      dihV 0 (u j) (u (j - 1)) (u 0) + dihV 0 (u j) (u 0) (u (j + 1)) = Real.pi - arcV 0 (w j) (w (j
        + 1)) := fun j hj2 hjk => by
    rw [← hpolar_ang j, show u (j + k - 1) = u (j - 1) by rw [show j + k - 1 = (j - 1) + k from by
      omega, hu_per],
      dihV_eq_arcV_crossV (hu_norm j), dihV_eq_arcV_crossV (hu_norm j), dihV_eq_arcV_crossV (hu_norm
        j)]
    obtain ⟨c1, hc1, hcr1⟩ := hcross_consec (j - 1); rw [show j - 1 + 1 = j from by omega] at hcr1
    obtain ⟨c2, hc2, hcr2⟩ := hcross_consec j
    have hcr1' : crossV (u j) (u (j - 1)) = c1 • (-w j) := by rw [crossV_anticomm, hcr1, smul_neg]
    set sj := ‖crossV (w j) (w (j + 1))‖; have hsj : 0 < sj := norm_pos_iff.mpr (P.cross j)
    refine arcV_add_of_pos_comb
      (by rw [hcr1']; exact smul_ne_zero hc1.ne' (neg_ne_zero.mpr (ne_zero_of_norm_one (P.unit j))))
      (by rw [crossV_anticomm]; exact neg_ne_zero.mpr (hr_ne j (by omega) (by omega)))
      (by rw [hcr2]; exact smul_ne_zero hc2.ne' (ne_zero_of_norm_one (P.unit (j + 1))))
      (div_nonneg (P.conv 0 (j + 1)) (mul_pos hsj hc1).le) (div_nonneg (P.conv 0 j) (mul_pos hsj
        hc2).le) ?_
    rw [hcr1', hcr2, smul_smul, smul_smul,
      show crossV (u j) (u 0) = sj⁻¹ • (dotV (u 0) (w j) • w (j + 1) - dotV (u 0) (w (j + 1)) • w j)
        from by
        change crossV (sj⁻¹ • crossV (w j) (w (j + 1))) (u 0) = _
        rw [crossV_smul_left, crossV_crossV_left, dotV_comm (w j), dotV_comm (w (j + 1))],
      smul_sub, smul_smul, smul_smul, smul_neg,
      show dotV (u 0) (w (j + 1)) / (sj * c1) * c1 = sj⁻¹ * dotV (u 0) (w (j + 1)) by field_simp
        [hsj.ne', hc1.ne'],
      show dotV (u 0) (w j) / (sj * c2) * c2 = sj⁻¹ * dotV (u 0) (w j) by field_simp [hsj.ne',
        hc2.ne']]; abel
  have h_r1_pos : ∀ j, 2 ≤ j → j ≤ k - 1 → 0 < dotV (crossV (crossV (u 0) (u 1)) (crossV (u 0) (u
    j))) (u 0) := fun j hj2 hjk => by
    rw [dotV_crossV_double_axis (hu_norm 0)]; obtain ⟨c1, hc1, hcr1⟩ := hcross_consec 0
    rw [crossV_dot_cycle, crossV_dot_cycle, hcr1, dotV_smul_left, dotV_comm (w 1)]
    refine mul_pos hc1 (hstrict j 1 (mod_ne_of_lt (by omega) (by omega) (by omega)) ?_)
    by_cases hjk1 : j + 1 < k; · exact mod_ne_of_lt hjk1 (by omega) (by omega)
    · rw [show j + 1 = k from by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 1 < k)]; omega
  have h_consec_pos : ∀ m, 1 ≤ m → m ≤ k - 2 → 0 < dotV (crossV (u m) (u (m + 1))) (u 0) := fun m
    hm1 hmk => by
    obtain ⟨cm, hcm, hcrm⟩ := hcross_consec m; rw [hcrm, dotV_smul_left, dotV_comm (w (m + 1))]
    exact mul_pos hcm (hstrict 0 (m + 1) (mod_ne_of_lt hk0 (by omega) (by omega)) (mod_ne_of_lt (by
      omega) (by omega) (by omega)))
  have hadd_u0 : ∀ m, 1 ≤ m → m ≤ k - 1 → ∑ j ∈ Finset.Ico 1 m, dihV 0 (u 0) (u j) (u (j + 1)) =
    dihV 0 (u 0) (u 1) (u m) := by
    intro m hm1 hmk; induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp only [Finset.Ico_self, Finset.sum_empty]
        rw [dihV_eq_arcV_crossV (hu_norm 0), arcV_self (hr_ne 1 (by omega) (by omega))]
      · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega) (by omega),
          dihV_eq_arcV_crossV (hu_norm 0), dihV_eq_arcV_crossV (hu_norm 0), dihV_eq_arcV_crossV
            (hu_norm 0)]
        by_cases hm1eq : m = 1; · subst hm1eq; rw [arcV_self (hr_ne 1 (by omega) (by omega)),
          zero_add]
        · have hd13 := h_r1_pos (m + 1) (by omega) hmk; have hd12 := h_r1_pos m (by omega) (by
          omega)
          have hd23 : 0 < dotV (crossV (crossV (u 0) (u m)) (crossV (u 0) (u (m + 1)))) (u 0) := by
            rw [dotV_crossV_double_axis (hu_norm 0)]; exact h_consec_pos m (by omega) (by omega)
          have hcomb := plane_comb_id (hu_norm 0) (crossV_dot_self_left (u 0) (u 1))
            (crossV_dot_self_left (u 0) (u m)) (crossV_dot_self_left (u 0) (u (m + 1)))
          exact arcV_add_of_pos_comb (hr_ne 1 (by omega) (by omega)) (hr_ne m (by omega) (by omega))
            (hr_ne (m + 1) (by omega) hmk)
            (div_nonneg hd23.le hd13.le) (div_nonneg hd12.le hd13.le)
            (by
              simpa only [smul_add, smul_smul, div_eq_inv_mul] using
                smul_inv_cancel_eq hd13.ne' hcomb)
  have htri_sum : ((k - 2 : ℕ) : ℝ) * Real.pi ≤ ∑ j ∈ Finset.Ico 1 (k - 1),
      (dihV 0 (u 0) (u j) (u (j + 1)) + dihV 0 (u j) (u (j + 1)) (u 0) + dihV 0 (u (j + 1)) (u 0) (u
        j)) := by
    have hcard : k - 1 - 1 = k - 2 := by omega
    calc ((k - 2 : ℕ) : ℝ) * Real.pi = ∑ _j ∈ Finset.Ico 1 (k - 1), Real.pi := by simp [hcard]
      _ ≤ _ := Finset.sum_le_sum fun j hj => dihV_triangle_sum_ge_pi <| by
        rw [crossV_dot_cycle]
        obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
        exact (h_consec_pos j hj1 (by omega)).ne'
  have hsum_A : ∑ j ∈ Finset.Ico 1 (k - 1), dihV 0 (u 0) (u j) (u (j + 1)) = Real.pi - arcV 0 (w 0)
    (w 1) := by
    rw [hadd_u0 (k - 1) (by omega) le_rfl, dihV_comm_last]; simpa only [show 0 + k - 1 = k - 1 from
      by omega] using hpolar_ang 0
  have hsum_BC := polar_angle_sum_tail hk4 hu_per P.per hpolar_ang hadd_uj
  have hre : ∀ j, dihV 0 (u 0) (u j) (u (j + 1)) + dihV 0 (u j) (u (j + 1)) (u 0) + dihV 0 (u (j +
    1)) (u 0) (u j) =
      dihV 0 (u 0) (u j) (u (j + 1)) + (dihV 0 (u j) (u (j + 1)) (u 0) + dihV 0 (u (j + 1)) (u 0) (u
        j)) := fun _ => add_assoc _ _ _
  simp_rw [hre] at htri_sum
  have htop_sum := Finset.sum_eq_sum_Ico_succ_bot hk0 (f := fun i => Real.pi - arcV 0 (w i) (w (i +
    1)))
  rw [Finset.sum_add_distrib, hsum_A, hsum_BC, ← htop_sum, ← Finset.range_eq_Ico,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at htri_sum
  linarith only [htri_sum]

/-- Straight-vertex reduction step: delete vertex `1` when `edgeNormal w 0 = edgeNormal w 1`. -/
private lemma polar_delete_straight_vertex {k : ℕ} (hk4 : 4 ≤ k) {w : ℕ → V3}
    (P : ConvexSphPoly k w) (hu01 : edgeNormal w 0 = edgeNormal w 1) :
    ∃ wd : ℕ → V3, ConvexSphPoly (k - 1) wd ∧
      ∑ i ∈ Finset.range k, arcV 0 (w i) (w (i + 1)) = ∑ i ∈ Finset.range (k - 1), arcV 0 (wd i) (wd
        (i + 1)) := by
  set k' := k - 1; have hk0 : 0 < k := (by omega); have hk'0 : 0 < k' := (by omega)
  set u0 := edgeNormal w 0; have hu0_norm : ‖u0‖ = 1 := edgeNormal_norm (P.cross 0); have hu0_dot :=
    (norm_eq_one_iff_dotV u0).mp hu0_norm
  set s1 := ‖crossV (w 0) (w 1)‖; set s2 := ‖crossV (w 1) (w 2)‖
  have hs1 : 0 < s1 := norm_pos_iff.mpr (P.cross 0); have hs2 : 0 < s2 := norm_pos_iff.mpr (P.cross
    1)
  have hc01 : crossV (w 0) (w 1) = s1 • u0 := crossV_eq_smul_edgeNormal (P.cross 0)
  have hc12 : crossV (w 1) (w 2) = s2 • u0 := by rw [crossV_eq_smul_edgeNormal (P.cross 1), ← hu01]
  have hw0p : dotV (w 0) u0 = 0 := by rw [dotV_comm]; exact edgeNormal_dot_left w 0
  have hw1p : dotV (w 1) u0 = 0 := by rw [dotV_comm]; exact edgeNormal_dot_right w 0
  have hw2p : dotV (w 2) u0 = 0 := by rw [dotV_comm, hu01]; exact edgeNormal_dot_right w 1
  set s3 := dotV (crossV (w 0) (w 2)) u0; have hc02 : crossV (w 0) (w 2) = s3 • u0 :=
    crossV_parallel_of_perp hu0_norm hw0p hw2p
  have hlin : s3 • w 1 = s2 • w 0 + s1 • w 2 := by
    have h := plane_comb_id hu0_norm hw0p hw1p hw2p; rwa [hc12, hc01, dotV_smul_left,
      dotV_smul_left, hu0_dot, mul_one, mul_one] at h
  have hs3 : 0 < s3 := by
    by_contra hle; push Not at hle; rcases hle.eq_or_lt with hs30 | hs3neg
    · rw [hs30, zero_smul] at hlin
      have h1 : w 2 = (-(s2 / s1)) • w 0 := by
        have heq : s1 • w 2 = (-s2) • w 0 := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hlin.symm
        simpa only [smul_smul, neg_div, div_eq_inv_mul, mul_neg] using
          smul_inv_cancel_eq hs1.ne' heq
      rcases unit_eq_or_neg_of_smul (P.unit 2) (P.unit 0) h1 with heq | hneg
      · rw [heq] at hlin; have h2 : (s2 + s1) • w 0 = 0 := by rw [add_smul]; exact hlin.symm
        exact ne_zero_of_norm_one (P.unit 0) ((smul_eq_zero.mp h2).resolve_left (by linarith only
          [hs1, hs2]))
      · exact P.noanti 2 0 hneg
    · have hcomb0 : s2 • w 0 + (-s3) • w 1 + s1 • w 2 = 0 := by rw [neg_smul, hlin]; abel
      have hall_u : ∀ c, edgeNormal w c = u0 ∨ edgeNormal w c = -u0 := fun c => by
        have hd : dotV (edgeNormal w c) (s2 • w 0 + (-s3) • w 1 + s1 • w 2) = 0 := by rw [hcomb0,
          dotV_zero_right]
        rw [dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_smul_right] at hd
        have hp1 : 0 ≤ (-s3) * dotV (edgeNormal w c) (w 1) := mul_nonneg (by linarith only [hs3neg])
          (P.conv c 1)
        have hp2 : 0 ≤ s1 * dotV (edgeNormal w c) (w 2) := mul_nonneg hs1.le (P.conv c 2)
        have h0c : dotV (edgeNormal w c) (w 0) = 0 := le_antisymm (nonpos_of_mul_nonpos_right (a :=
          s2) (by linarith only [hd, hp1, hp2]) hs2) (P.conv c 0)
        have h1c : dotV (edgeNormal w c) (w 1) = 0 := le_antisymm (nonpos_of_mul_nonpos_right (a :=
          -s3) (by rw [h0c, mul_zero, zero_add] at hd; linarith only [hd, hp2]) (by linarith only
          [hs3neg])) (P.conv c 1)
        exact parallel_edgeNormal_eq_or_neg (P.cross c) (P.cross 0) h0c h1c
      have hall_p : ∀ c, dotV u0 (w c) = 0 := fun c => by
        have hwc := edgeNormal_dot_left w c; rcases hall_u c with h | h; · rwa [h] at hwc
        · rw [h, dotV_neg_left] at hwc; linarith only [hwc]
      obtain ⟨a, b, hab⟩ := P.ncop; rcases hall_u a with h | h
      · rw [h, hall_p b] at hab; linarith only [hab]
      · rw [h, dotV_neg_left, hall_p b] at hab; linarith only [hab]
  have hw1_eq : w 1 = (s2 / s3) • w 0 + (s1 / s3) • w 2 := by
    simpa only [smul_add, smul_smul, div_eq_inv_mul] using smul_inv_cancel_eq hs3.ne' hlin
  set idx : ℕ → ℕ := fun i => if i % k' = 0 then 0 else i % k' + 1
  set wd : ℕ → V3 := fun i => w (idx i)
  have hidx_lt : ∀ i, idx i < k := fun i => by
    dsimp only [idx]
    have := Nat.mod_lt i hk'0
    split_ifs <;> omega
  have hidx_inj : ∀ i j, idx i = idx j → i % k' = j % k' := fun i j h => by
    dsimp only [idx] at h
    split_ifs at h <;> omega
  have hidx0 : idx 0 = 0 := (by simp [idx]); have hidx1 : idx 1 = 2 := (by simp [idx,
    Nat.mod_eq_of_lt (by omega : 1 < k')])
  have hidx_next : ∀ i, i % k' ≠ 0 → idx (i + 1) = (idx i + 1) % k := fun i hi0 => by
    have hlt := Nat.mod_lt i hk'0; dsimp only [idx]; simp only [hi0, ↓reduceIte]
    by_cases hlast : i % k' = k' - 1
    · have hm : (i + 1) % k' = 0 := by rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt (by omega : 1 < k'),
      show k' - 1 + 1 = k' from by omega, Nat.mod_self]
      simp only [hm, ↓reduceIte, hlast, show k' - 1 + 1 + 1 = k from by omega, Nat.mod_self]
    · have hm : (i + 1) % k' = i % k' + 1 := by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 <
      k'), Nat.mod_eq_of_lt (by omega : i % k' + 1 < k')]
      simp only [hm, show i % k' + 1 ≠ 0 from by omega, ↓reduceIte, Nat.mod_eq_of_lt (by omega : i %
        k' + 1 + 1 < k)]
  have hidx_pred : ∀ m, 2 ≤ m → m < k → idx (m - 1) = m := fun m hm2 hmk => by
    have hm : (m - 1) % k' = m - 1 := Nat.mod_eq_of_lt (by omega)
    simp [idx, hm, show m - 1 ≠ 0 from by omega]; omega
  have hwd_edge_at : ∀ i, (i % k' = 0 ∧ wd i = w 0 ∧ wd (i + 1) = w 2) ∨
      (i % k' ≠ 0 ∧ wd i = w (idx i) ∧ wd (i + 1) = w (idx i + 1)) := fun i => by
    by_cases h0 : i % k' = 0
    · have h1 : (i + 1) % k' = 1 := by rw [Nat.add_mod, h0, zero_add, Nat.mod_eq_of_lt (by omega : 1
      < k'), Nat.mod_eq_of_lt (by omega : 1 < k')]
      exact Or.inl ⟨h0, by simp [wd, idx, h0], by simp [wd, idx, h1]⟩
    · exact Or.inr ⟨h0, rfl, by change w (idx (i + 1)) = w (idx i + 1); rw [hidx_next i h0,
      periodic_mod w P.per]⟩
  have hnorm02 : ‖crossV (w 0) (w 2)‖⁻¹ • crossV (w 0) (w 2) = u0 := by
    simp only [hc02, norm_smul, hu0_norm, mul_one, Real.norm_eq_abs, abs_of_pos hs3, smul_smul,
      inv_mul_cancel₀ hs3.ne', one_smul]
  have hwd_u : ∀ i, ∃ t, edgeNormal wd i = edgeNormal w t := fun i =>
    (hwd_edge_at i).elim (fun ⟨_, h1, h2⟩ => ⟨0, by simp only [edgeNormal, h1, h2, hnorm02, u0]⟩)
      (fun ⟨_, h1, h2⟩ => ⟨idx i, by simp only [edgeNormal, h1, h2]⟩)
  have hwd_cross : ∀ i, crossV (wd i) (wd (i + 1)) ≠ 0 := by
    intro i
    rcases hwd_edge_at i with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2, hc02]
      exact smul_ne_zero hs3.ne' (ne_zero_of_norm_one hu0_norm)
    · rw [h1, h2]
      exact P.cross (idx i)
  have hwd_conv : ∀ i j, 0 ≤ dotV (edgeNormal wd i) (wd j) := by
    intro i j
    obtain ⟨t, ht⟩ := hwd_u i
    rw [ht]
    exact P.conv t (idx j)
  refine ⟨wd, ⟨fun i => by simp only [wd, idx, Nat.add_mod_right], fun i => P.unit (idx i),
    hwd_cross, fun i j => P.noanti (idx i) (idx j), hwd_conv, ?_, ?_⟩, ?_⟩
  · intro i j h1 h2 ⟨α, β, hα, hβ, hcomb⟩; dsimp only [wd] at hcomb
    rcases hwd_edge_at i with ⟨hi0, hdi, hdi1⟩ | ⟨hi0, hdi, hdi1⟩
    · rw [show w (idx i) = w 0 from hdi, show w (idx (i + 1)) = w 2 from hdi1] at hcomb
      have hi1_mod : (i + 1) % k' = 1 := by rw [Nat.add_mod, hi0, zero_add, Nat.mod_eq_of_lt (by
        omega : 1 < k'), Nat.mod_eq_of_lt (by omega : 1 < k')]
      have hsj_ge : 3 ≤ idx j := by
        dsimp only [idx]
        simp only [show j % k' ≠ 0 from by omega, ↓reduceIte]
        omega
      by_cases hcmp : β * s2 ≤ α * s1
      · refine P.noedge 0 (idx j) (mod_ne_of_lt hk0 (hidx_lt j) (by omega)) (mod_ne_of_lt (by omega)
        (hidx_lt j) (by omega))
          ⟨α - β * s2 / s1, β * s3 / s1, by rw [sub_nonneg, div_le_iff₀ hs1]; linarith only [hcmp],
            by positivity, ?_⟩
        rw [hw1_eq, smul_add, smul_smul, smul_smul, hcomb, show β * s3 / s1 * (s2 / s3) = β * s2 /
          s1 by field_simp [hs1.ne', hs3.ne'],
          show β * s3 / s1 * (s1 / s3) = β by field_simp [hs1.ne', hs3.ne'], sub_smul]; abel
      · push Not at hcmp
        have hb : 0 ≤ β - α * s1 / s2 := by
          rw [sub_nonneg, div_le_iff₀ hs2]
          linarith only [hcmp]
        refine P.noedge 1 (idx j) (mod_ne_of_lt (by omega) (hidx_lt j) (by omega)) (mod_ne_of_lt (by
          omega) (hidx_lt j) (by omega))
          ⟨α * s3 / s2, β - α * s1 / s2, by positivity, hb, ?_⟩
        rw [hw1_eq, smul_add, smul_smul, smul_smul, hcomb,
          show α * s3 / s2 * (s2 / s3) = α by field_simp [hs2.ne', hs3.ne'],
          show α * s3 / s2 * (s1 / s3) = α * s1 / s2 by field_simp [hs2.ne', hs3.ne'], sub_smul]
        abel
    · rw [show w (idx (i + 1)) = w (idx i + 1) from hdi1] at hcomb
      exact P.noedge (idx i) (idx j) (mod_ne_of_lt (hidx_lt i) (hidx_lt j) fun h => h1 (hidx_inj i j
        h))
        (by rw [← hidx_next i hi0, Nat.mod_eq_of_lt (hidx_lt j)]; exact fun h => h2 (hidx_inj (i +
          1) j h)) ⟨α, β, hα, hβ, hcomb⟩
  · obtain ⟨a, b, hab⟩ := P.ncop; set am := a % k; set bm := b % k
    have ham_lt := Nat.mod_lt a hk0; have hbm_lt := Nat.mod_lt b hk0
    have hua : edgeNormal w a = edgeNormal w am := by
      simp only [edgeNormal]; rw [← periodic_mod w P.per a, ← periodic_mod w P.per (a + 1), ←
        periodic_mod w P.per (am + 1),
        Nat.add_mod a 1 k, Nat.add_mod (a % k) 1 k, Nat.mod_mod]
    have hex_a : ∃ a', edgeNormal wd a' = edgeNormal w a := by
      rw [hua]; by_cases h01 : am = 0 ∨ am = 1
      · refine ⟨0, ?_⟩
        have hu : edgeNormal wd 0 = u0 := by
          simp only [edgeNormal, wd, hidx0, hidx1, hnorm02]
        rw [hu]
        rcases h01 with h | h <;> simp [h, u0, hu01]
      · rcases hwd_edge_at (am - 1) with ⟨h0, -, -⟩ | ⟨-, h2, h3⟩
        · have := Nat.mod_eq_of_lt (a := am - 1) (b := k') (by omega); omega
        · exact ⟨am - 1, by simp only [edgeNormal, h2, h3, hidx_pred am (by omega) ham_lt]⟩
    obtain ⟨a', ha'⟩ := hex_a
    have hab' : 0 < dotV (edgeNormal w a) (w bm) := by simpa only [bm, periodic_mod w P.per b] using
      hab
    by_cases hbm1 : bm = 1
    · rw [hbm1, hw1_eq, dotV_add_right, dotV_smul_right, dotV_smul_right] at hab'
      by_cases h0 : 0 < dotV (edgeNormal w a) (w 0)
      · refine ⟨a', 0, ?_⟩
        rw [ha']
        simpa only [wd, hidx0] using h0
      · push Not at h0
        exact ⟨a', 1, by rw [ha']; simpa only [wd, hidx1] using (pos_of_mul_pos_right
          (by linarith only [hab', mul_nonpos_of_nonneg_of_nonpos (div_pos hs2 hs3).le h0]) (div_pos
            hs1 hs3).le)⟩
    · refine ⟨a', if bm = 0 then 0 else bm - 1, ?_⟩; rw [ha']; split_ifs with hbm0
      · simpa only [wd, hidx0, hbm0] using hab'
      · simpa only [wd, hidx_pred bm (by omega) hbm_lt] using hab'
  · have harc02 := arcV_add_of_pos_comb (ne_zero_of_norm_one (P.unit 0)) (ne_zero_of_norm_one
    (P.unit 1))
      (ne_zero_of_norm_one (P.unit 2)) (div_pos hs2 hs3).le (div_pos hs1 hs3).le hw1_eq
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk0, Finset.sum_eq_sum_Ico_succ_bot (by
      omega : 1 < k),
      ← add_assoc, harc02, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk'0]
    simp only [wd, hidx0, hidx1]
    refine congrArg _ (Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_)
    · intro i hi
      have := Finset.mem_Ico.mp hi
      exact Finset.mem_Ico.mpr (by omega)
    · intro j hj
      have := Finset.mem_Ico.mp hj
      exact Finset.mem_Ico.mpr (by omega)
    · intro i hi
      have := Finset.mem_Ico.mp hi
      omega
    · intro j hj
      omega
    · intro i hi
      obtain ⟨hi2, hik⟩ := Finset.mem_Ico.mp hi
      rcases hwd_edge_at (i - 1) with ⟨h0', -, -⟩ | ⟨-, h2, h3⟩
      · have := Nat.mod_eq_of_lt (a := i - 1) (b := k') (by omega)
        omega
      · change arcV 0 (w i) (w (i + 1)) = arcV 0 (wd (i - 1)) (wd (i - 1 + 1))
        rw [h2, h3, hidx_pred i hi2 hik]

/-- **Main Pure S² Theorem**: any non-coplanar convex spherical `k`-gon (`k ≥ 3`)
with no antipodal vertices and no vertex on another edge has perimeter `≤ 2π`. -/
theorem polar_polygon_perimeter_le_two_pi :
    ∀ k : ℕ, 3 ≤ k →
    ∀ (w : ℕ → V3),
      (∀ i, w (i + k) = w i) →
      (∀ i, ‖w i‖ = 1) →
      (∀ i, crossV (w i) (w (i + 1)) ≠ 0) →
      (∀ i j, w i ≠ -w j) →
      (∀ i j, 0 ≤ dotV (edgeNormal w i) (w j)) →
      (∀ i j, i % k ≠ j % k → (i + 1) % k ≠ j % k →
        ¬ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w j = α • w i + β • w (i + 1)) →
      (∃ a b, 0 < dotV (edgeNormal w a) (w b)) →
      ∑ i ∈ Finset.range k, arcV 0 (w i) (w (i + 1)) ≤ 2 * Real.pi := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk3 w hper hunit hcross hnoanti hconv hnoedge hncop
    have P : ConvexSphPoly k w := ⟨hper, hunit, hcross, hnoanti, hconv, hnoedge, hncop⟩
    by_cases hk3eq : k = 3
    · subst hk3eq; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show w 3 = w 0 from by simpa using hper 0]
      exact arcV_triangle_perim_le_two_pi (hunit 0) (hunit 1) (hunit 2)
    · have hk4 : 4 ≤ k := by omega
      have hk0 : 0 < k := by omega
      by_cases hstr : ∃ r, edgeNormal w r = edgeNormal w (r + 1)
      · obtain ⟨r, hr⟩ := hstr
        have hsum_shift : ∑ i ∈ Finset.range k, arcV 0 (w i) (w (i + 1)) = ∑ i ∈ Finset.range k,
          arcV 0 (w (i + r)) (w (i + 1 + r)) := by
          have hper_f : ∀ i, arcV 0 (w (i + k)) (w (i + k + 1)) = arcV 0 (w i) (w (i + 1)) := fun i
            => by
            rw [hper, show i + k + 1 = (i + 1) + k from by omega, hper]
          simpa only [show ∀ i, i + 1 + r = (i + r) + 1 from fun _ => by omega] using
            (sum_range_shift hk0 (fun i => arcV 0 (w i) (w (i + 1))) hper_f r).symm
        obtain ⟨wd, P', hpeq⟩ := polar_delete_straight_vertex hk4 (P.shift hk0 r)
          (by simp only [edgeNormal, zero_add, show 1 + 1 + r = r + 1 + 1 from by omega,
            Nat.add_comm 1 r]; exact hr)
        rw [hsum_shift, hpeq]
        exact ih (k - 1) (by omega) (by omega) wd P'.per P'.unit P'.cross P'.noanti P'.conv
          P'.noedge P'.ncop
      · push Not at hstr; exact polar_perim_strict_convex hk4 P hstr

/-! ## Section 4: Bridge `ConvexLocalFan V E FF` → `FAN_PERIMETER_LE_2PI` -/

private lemma mem_affGe_pair_zero {v w u : V3} (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (heq : u = α • v + β • w) : u ∈ affGe ({(0 : V3)} : Set V3)
      {v, w} := by
  classical
  have hfin : (({(0 : V3)} : Set V3) ∪ {v, w}).Finite := (Set.finite_singleton 0).union
    ((Set.finite_singleton w).insert v)
  have htf : hfin.toFinset = ({(0 : V3), v, w} : Finset V3) := by ext z; simp; tauto
  refine ⟨fun z => if z = v then α else if z = w then β else 1 - α - β, hfin, ?_,
    by rintro z (rfl | rfl); · simpa using hα
       · simp [hvw.symm, hβ], ?_⟩
  · rw [htf, Finset.sum_insert (by simp [hv0.symm, hw0.symm]), Finset.sum_insert (by simp [hvw]),
    Finset.sum_singleton]; simp [hv0.symm, hw0.symm, hvw.symm, heq]
  · rw [htf, Finset.sum_insert (by simp [hv0.symm, hw0.symm]), Finset.sum_insert (by simp [hvw]),
    Finset.sum_singleton]; simp only [hv0.symm, hw0.symm, hvw.symm, ↓reduceIte]; ring

private lemma mem_affSign_singleton_zero {sgn : ℝ → Prop} {u : V3} (hu0 : u ≠ 0)
    {c : ℝ} (hc : sgn c) : Affsign sgn ({(0 : V3)} : Set V3) {u} (c • u) := by
  classical
  have hfin : (({(0 : V3)} : Set V3) ∪ {u}).Finite := (Set.finite_singleton 0).union
    (Set.finite_singleton u)
  have htf : hfin.toFinset = ({(0 : V3), u} : Finset V3) := by ext z; simp; tauto
  refine ⟨fun z => if z = u then c else 1 - c, hfin, ?_, ?_, ?_⟩
  · rw [htf, Finset.sum_insert (by simp [hu0.symm]), Finset.sum_singleton]; simp [hu0.symm]
  · intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    simpa using hc
  · rw [htf, Finset.sum_insert (by simp [hu0.symm]), Finset.sum_singleton]; simp [hu0.symm]

private lemma affGe_empty_zero_eq {x : V3} (hx : x ∈ affGe ({(0 : V3)} : Set V3) ∅) : x = 0 := by
  obtain ⟨_, hfin, hsum, -, -⟩ := hx
  have htf : hfin.toFinset = ({(0 : V3)} : Finset V3) := by
    ext z
    simp
  rwa [htf, Finset.sum_singleton, smul_zero] at hsum

private lemma localFan_not_collinear_rhoNode {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hlf : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) {v : V3} (hv : v ∈ V) :
    ¬ Collinear3 (0 : V3) v (rhoNode1 FF v) := by
  have h2 := localFan_p2.of_LocalFan_noIso hlf hedge
  obtain ⟨hfan, -, -, -, -, hsubFF, -⟩ := localFan_data hlf
  have he : ({v, rhoNode1 FF v} : Set V3) ∈ E := hsubFF ((LOCAL_FAN_RHO_NODE_PROS h2).1 v hv)
  have hnc := hfan.2.2.2.2.1 {v, rhoNode1 FF v} he
  simpa only [Collinear3, Set.singleton_union] using hnc

private lemma localFan_rhoNode_mem_V {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hlf : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) {v : V3} (hv : v ∈ V) :
    rhoNode1 FF v ∈ V := by
  have h2 := localFan_p2.of_LocalFan_noIso hlf hedge
  obtain ⟨hfan, -, -, -, -, hsubFF, -⟩ := localFan_data hlf
  exact (FAN_in_setOfEdge 0 V E v (rhoNode1 FF v) hfan (hsubFF ((LOCAL_FAN_RHO_NODE_PROS h2).1 v
    hv))).2.1

private lemma convexLocalFan_cross_dot_nonneg {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) {v u : V3}
    (hv : v ∈ V) (hu : u ∈ V) : 0 ≤ dotV (crossV v (rhoNode1 FF v)) u := by
  have h2 := localFan_p2.of_LocalFan_noIso hcl.1 hedge
  have hdFF := (LOCAL_FAN_RHO_NODE_PROS h2).1 v hv
  have hnc1 := localFan_not_collinear_rhoNode hcl.1 hedge hv
  by_cases hcol : Collinear3 (0 : V3) v u
  · have hv0 : v ≠ 0 := fun h0 => by subst h0; exact hnc1 ((collinear_pair ℝ (0 : V3) (rhoNode1 FF
    0)).subset (by intro x hx; simp at hx ⊢; tauto))
    rw [Collinear3, collinear_iff_of_mem (Set.mem_insert (0 : V3) {v, u})] at hcol
    obtain ⟨dir, hdir⟩ := hcol; obtain ⟨r1, hr1⟩ := hdir v (by simp); obtain ⟨r2, hr2⟩ := hdir u (by
      simp)
    simp only [vadd_eq_add, add_zero] at hr1 hr2
    have hr1ne : r1 ≠ 0 := fun h0 => hv0 (by rwa [h0, zero_smul] at hr1)
    rw [show u = (r2 / r1) • v by rw [hr2, hr1, smul_smul, div_mul_cancel₀ _ hr1ne],
      dotV_smul_right, crossV_dot_self_left, mul_zero]
  · obtain ⟨haz_le, hsub⟩ := hcl.2 (v, rhoNode1 FF v) hdFF; obtain ⟨-, -, -, -, -, hee⟩ := hcl.1
    have hgt1 : 1 < (ee v E).ncard := by have := hee v hv; omega
    have huw := hsub hu; simp only [wedgeInFanGe, azimInFan, hgt1, ↓reduceIte] at huw haz_le
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (azim_nonneg 0 v (rhoNode1 FF v) u) (le_trans
      huw.2 haz_le)
    obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := v) (v := rhoNode1 FF v) (w := u) hnc1 hcol
    rw [hsin, ← crossV_eq_crossProduct, dotV_eq_dotProduct] at hsin_nn; exact
      nonneg_of_mul_nonneg_right hsin_nn ht

private lemma fan_no_vertex_on_edge {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {v w u : V3}
    (he : {v, w} ∈ E) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w) (hu : u ∈ V) (huv : u ≠ v) (huw : u
      ≠ w)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (heq : u = α • v + β • w) : False := by
  have hu0 : u ≠ 0 := fun h0 => hfan.2.2.2.1 (h0 ▸ hu)
  have hmem : u ∈ affGe ({(0 : V3)} : Set V3) ({v, w} ∩ {u}) := by
    rw [← hfan.2.2.2.2.2 {v, w} (Or.inl he) {u} (Or.inr ⟨u, hu, rfl⟩)]
    refine ⟨mem_affGe_pair_zero hv0 hw0 hvw hα hβ heq, ?_⟩
    change Affsign _ _ _ u
    simpa only [one_smul] using mem_affSign_singleton_zero (sgn := (0 ≤ ·)) hu0 zero_le_one
  have hinter : ({v, w} : Set V3) ∩ {u} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, hx⟩
    · exact huv hx.symm
    · exact huw hx.symm
  exact hu0 (affGe_empty_zero_eq (hinter ▸ hmem))

private lemma fan_no_same_ray {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {a b : V3}
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) {c : ℝ} (hc : 0 < c) (heq : a = c • b) : False := by
  have ha0 : a ≠ 0 := fun h0 => hfan.2.2.2.1 (h0 ▸ ha)
  have hb0 : b ≠ 0 := fun h0 => hfan.2.2.2.1 (h0 ▸ hb)
  have hmem : a ∈ affGe ({(0 : V3)} : Set V3) ({a} ∩ {b}) := by
    rw [← hfan.2.2.2.2.2 {a} (Or.inr ⟨a, ha, rfl⟩) {b} (Or.inr ⟨b, hb, rfl⟩)]
    constructor
    · change Affsign _ _ _ a
      simpa only [one_smul] using mem_affSign_singleton_zero (sgn := (0 ≤ ·)) ha0 zero_le_one
    · change Affsign _ _ _ a
      rw [heq]
      exact mem_affSign_singleton_zero (sgn := (0 ≤ ·)) hb0 hc.le
  have hinter : ({a} : Set V3) ∩ {b} = ∅ := by
    exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr hab)
  exact ha0 (affGe_empty_zero_eq (hinter ▸ hmem))

private lemma azim_eq_zero_pos_comb {v u1 u2 : V3}
    (h1 : ¬ Collinear3 (0 : V3) v u1) (h2 : ¬ Collinear3 (0 : V3) v u2)
    (hz : azim 0 v u1 u2 = 0) :
    ∃ a b : ℝ, 0 < b ∧ u2 = a • v + b • u1 := by
  have hv0 : (0 : V3) ≠ v := fun h => h1 (collinear3_of_eq h.symm)
  have hu10 : u1 ≠ 0 := fun h => h1 (collinear3_pair_left h)
  have hu1v : u1 ≠ v := fun h => h1 (collinear3_pair_right h)
  have hgt : u2 ∈ affGt ({(0 : V3), v} : Set V3) {u1} := (azim_eq_zero_iff_alt h1 h2).mp hz
  obtain ⟨b, hb, a, heq⟩ := (affGt_pair_iff hv0 hu10 hu1v).mp hgt
  refine ⟨a, b, hb, ?_⟩
  simp only [sub_zero] at heq
  rw [heq, add_comm]

private lemma plane_order_contra {xa ya xb yb : ℝ}
    (ha : xa ^ 2 + ya ^ 2 = 1) (hb : xb ^ 2 + yb ^ 2 = 1)
    (hya : 0 < ya) (hyb : 0 < yb) (hxb : xb < xa) :
    0 < xa * yb - ya * xb := by
  by_contra hle; push Not at hle
  have hsq : xa ^ 2 * (1 - xb ^ 2) - xb ^ 2 * (1 - xa ^ 2) = xa ^ 2 - xb ^ 2 := by ring
  have h1 : xa * yb ≤ ya * xb := by linarith only [hle]
  rcases le_or_gt 0 xa with hxa0 | hxa0
  · rcases le_or_gt 0 xb with hxb0 | hxb0
    · have h2 : (xa * yb) ^ 2 ≤ (ya * xb) ^ 2 := by
        nlinarith only [h1, mul_nonneg hxa0 hyb.le, mul_nonneg hya.le hxb0]
      have e1 : xa ^ 2 * yb ^ 2 = xa ^ 2 * (1 - xb ^ 2) := by
        have := congrArg (xa ^ 2 * ·) (show yb ^ 2 = 1 - xb ^ 2 by linarith only [hb]); linarith
          only [this]
      have e2 : ya ^ 2 * xb ^ 2 = xb ^ 2 * (1 - xa ^ 2) := by
        have := congrArg (xb ^ 2 * ·) (show ya ^ 2 = 1 - xa ^ 2 by linarith only [ha]); linarith
          only [this]
      nlinarith only [h2, e1, e2, hsq, hxb, hxb0]
    · nlinarith only [h1, mul_nonneg hxa0 hyb.le, mul_neg_of_pos_of_neg hya hxb0]
  · have hxb0 : xb < 0 := by linarith only [hxb, hxa0]
    have h2 : (ya * xb) ^ 2 ≤ (xa * yb) ^ 2 := by
      have : -(ya * xb) ≤ -(xa * yb) := by linarith only [h1]
      have : 0 ≤ -(ya * xb) := by nlinarith only [hya, hxb0]
      nlinarith only [‹-(ya * xb) ≤ -(xa * yb)›, ‹0 ≤ -(ya * xb)›]
    have e1 : xa ^ 2 * yb ^ 2 = xa ^ 2 * (1 - xb ^ 2) := by
      have := congrArg (xa ^ 2 * ·) (show yb ^ 2 = 1 - xb ^ 2 by linarith only [hb]); linarith only
        [this]
    have e2 : ya ^ 2 * xb ^ 2 = xb ^ 2 * (1 - xa ^ 2) := by
      have := congrArg (xb ^ 2 * ·) (show ya ^ 2 = 1 - xa ^ 2 by linarith only [ha]); linarith only
        [this]
    nlinarith only [h2, e1, e2, hsq, hxb, hxa0]

private theorem normalized_edge_not_collinear {v w : ℕ → V3}
    (hv_ne0 : ∀ i, v i ≠ 0) (hw_eq : ∀ i, w i = ‖v i‖⁻¹ • v i)
    (hw_cross : ∀ i, crossV (w i) (w (i + 1)) ≠ 0) (m : ℕ) :
    ¬ Collinear3 (0 : V3) (v m) (v (m + 1)) := by
  intro hcol
  rw [Collinear3, collinear_iff_of_mem (Set.mem_insert (0 : V3) {v m, v (m + 1)})] at hcol
  obtain ⟨dir, hdir⟩ := hcol; obtain ⟨r1, hr1⟩ := hdir (v m) (by simp); obtain ⟨r2, hr2⟩ := hdir
    (v (m + 1)) (by simp)
  simp only [vadd_eq_add, add_zero] at hr1 hr2
  have hr1ne : r1 ≠ 0 := fun h0 => hv_ne0 m (by rwa [h0, zero_smul] at hr1)
  have hsm : w (m + 1) = (‖v (m + 1)‖⁻¹ * (r2 / r1) * ‖v m‖) • w m := by
    rw [hw_eq (m + 1), hw_eq m, show v (m + 1) = (r2 / r1) • v m by rw [hr2, hr1, smul_smul,
      div_mul_cancel₀ _ hr1ne], smul_smul, smul_smul]
    congr 1; field_simp [norm_ne_zero_iff.mpr (hv_ne0 m)]
  have hc0 : crossV (w m) (w (m + 1)) = 0 := by
    have hself : crossV (w m) (w m) = 0 := by
      apply v3_ext <;> simp [crossV_apply0, crossV_apply1, crossV_apply2, mul_comm]
    rw [hsm, crossV_smul_right, hself, smul_zero]
  exact hw_cross m hc0

private theorem normalized_directions_not_collinear {v w : ℕ → V3}
    (hv_ne0 : ∀ i, v i ≠ 0) (hw_eq : ∀ i, w i = ‖v i‖⁻¹ • v i)
    (hw_unit : ∀ i, ‖w i‖ = 1) (m j : ℕ)
    (hne : w m ≠ w j) (hneg : w m ≠ -w j) : ¬ Collinear3 (0 : V3) (v m) (v j) := by
  intro hcol
  rw [Collinear3, collinear_iff_of_mem (Set.mem_insert (0 : V3) {v m, v j})] at hcol
  obtain ⟨dir, hdir⟩ := hcol; obtain ⟨r1, hr1⟩ := hdir (v m) (by simp); obtain ⟨r2, hr2⟩ := hdir
    (v j) (by simp)
  simp only [vadd_eq_add, add_zero] at hr1 hr2
  have hr1ne : r1 ≠ 0 := fun h0 => hv_ne0 m (by rwa [h0, zero_smul] at hr1)
  have hsm : w j = (‖v j‖⁻¹ * (r2 / r1) * ‖v m‖) • w m := by
    rw [hw_eq j, hw_eq m, show v j = (r2 / r1) • v m by rw [hr2, hr1, smul_smul, div_mul_cancel₀ _
      hr1ne], smul_smul, smul_smul]
    congr 1; field_simp [norm_ne_zero_iff.mpr (hv_ne0 m)]
  rcases unit_eq_or_neg_of_smul (hw_unit j) (hw_unit m) hsm with h | h
  · exact hne h.symm
  · exact hneg (by rw [h, neg_neg])

/-- Pointed-cone bypass of `CIZMRRH` (`generic`, `circular`, `lunar`, and coplanar cases):
a `ConvexLocalFan` of cardinality `k ≥ 3` whose face azimuths are all strictly `< π`
automatically satisfies `noanti` and `ncop`. -/
private lemma fully_surrounded_face_generic_p3 {k : ℕ} (hk3 : 3 ≤ k) {v w : ℕ → V3}
    (hv_ne0 : ∀ i, v i ≠ 0)
    (hw_per : ∀ i, w (i + k) = w i)
    (hw_eq : ∀ i, w i = ‖v i‖⁻¹ • v i)
    (hw_unit : ∀ i, ‖w i‖ = 1)
    (hw_cross : ∀ i, crossV (w i) (w (i + 1)) ≠ 0)
    (hw_inj : ∀ a b, a % k ≠ b % k → w a ≠ w b)
    (hw_conv : ∀ i j, 0 ≤ dotV (edgeNormal w i) (w j))
    (h_az_lt : ∀ m j, azim 0 (v m) (v (m + 1)) (v j) < Real.pi) :
    (∀ i j, w i ≠ -w j) ∧ (∃ a b, 0 < dotV (edgeNormal w a) (w b)) := by
  have hnc_edge := normalized_edge_not_collinear hv_ne0 hw_eq hw_cross
  have h_nc_of_ne := normalized_directions_not_collinear hv_ne0 hw_eq hw_unit
  have h_az_zero_of_dot_zero : ∀ m j, ¬ Collinear3 (0 : V3) (v m) (v j) →
      dotV (edgeNormal w m) (w j) = 0 → ∃ a b : ℝ, 0 < b ∧ w j = a • w m + b • w (m + 1) := fun m j
        hnc hdot => by
    have hd_v : dotV (crossV (v m) (v (m + 1))) (v j) = 0 := by
      have hscaled : dotV (edgeNormal w m) (w j) =
          (‖crossV (w m) (w (m + 1))‖⁻¹ * (‖v m‖⁻¹ * ‖v (m + 1)‖⁻¹ * ‖v j‖⁻¹)) *
            dotV (crossV (v m) (v (m + 1))) (v j) := by
        simp only [edgeNormal, hw_eq, crossV_smul_left, crossV_smul_right, dotV_smul_left,
          dotV_smul_right]; ring
      rw [hscaled] at hdot
      have := norm_pos_iff.mpr (hw_cross m); have := norm_pos_iff.mpr (hv_ne0 m)
      have := norm_pos_iff.mpr (hv_ne0 (m + 1)); have := norm_pos_iff.mpr (hv_ne0 j)
      exact (mul_eq_zero.mp hdot).resolve_left (by positivity)
    obtain ⟨t, -, hsin⟩ := JBDNJJB (u := v m) (v := v (m + 1)) (w := v j) (hnc_edge m) hnc
    rw [← crossV_eq_crossProduct, dotV_eq_dotProduct, hd_v, mul_zero] at hsin
    have haz0 : azim 0 (v m) (v (m + 1)) (v j) = 0 := by
      by_contra hne
      have hpos : 0 < azim 0 (v m) (v (m + 1)) (v j) := lt_of_le_of_ne (azim_nonneg _ _ _ _)
        (Ne.symm hne)
      linarith only [hsin, Real.sin_pos_of_pos_of_lt_pi hpos (h_az_lt m j)]
    obtain ⟨a, b, hb, hvj⟩ := azim_eq_zero_pos_comb (hnc_edge m) hnc haz0
    refine ⟨a * ‖v m‖ / ‖v j‖, b * ‖v (m + 1)‖ / ‖v j‖,
      div_pos (mul_pos hb (norm_pos_iff.mpr (hv_ne0 (m + 1)))) (norm_pos_iff.mpr (hv_ne0 j)), ?_⟩
    have hm0 := norm_ne_zero_iff.mpr (hv_ne0 m)
    have hm1 := norm_ne_zero_iff.mpr (hv_ne0 (m + 1))
    have hj0 := norm_ne_zero_iff.mpr (hv_ne0 j)
    have hv_eq : ‖v j‖⁻¹ • v j = (a * ‖v m‖ / ‖v j‖) • (‖v m‖⁻¹ • v m) + (b * ‖v (m + 1)‖ / ‖v j‖) •
      (‖v (m + 1)‖⁻¹ • v (m + 1)) := by
      have hsc := congrArg (‖v j‖⁻¹ • ·) hvj
      rw [smul_add, smul_smul, smul_smul] at hsc
      rw [hsc, smul_smul, smul_smul]
      congr 1
      · congr 1; field_simp [hm0, hj0]
      · congr 1; field_simp [hm1, hj0]
    rwa [hw_eq j, hw_eq m, hw_eq (m + 1)]
  have hnoanti : ∀ i j, w i ≠ -w j := fun i j hanti => by
    have hij : i % k ≠ j % k := fun heq => by
      have hw_eq_ij : w i = w j := by rw [← periodic_mod w hw_per i, heq, periodic_mod w hw_per j]
      have h2 := add_eq_zero_iff_eq_neg.mpr (hw_eq_ij ▸ hanti)
      rw [← two_smul ℝ] at h2
      exact ne_zero_of_norm_one (hw_unit j) ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hex_m : ∃ m : ℕ, m % k ≠ i % k ∧ m % k ≠ j % k := by
      by_cases h0 : 0 ≠ i % k ∧ 0 ≠ j % k
      · have hmod : 0 % k = 0 := Nat.zero_mod _
        exact ⟨0, by simpa only [hmod] using h0.1, by simpa only [hmod] using h0.2⟩
      · by_cases h1 : 1 ≠ i % k ∧ 1 ≠ j % k
        · have hmod : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
          exact ⟨1, by simpa only [hmod] using h1.1, by simpa only [hmod] using h1.2⟩
        · refine ⟨2, ?_, ?_⟩ <;> (rw [Nat.mod_eq_of_lt (by omega)]; omega)
    obtain ⟨m, hmi, hmj⟩ := hex_m
    have hnc_i : ¬ Collinear3 (0 : V3) (v m) (v i) :=
      h_nc_of_ne m i (hw_inj m i hmi) (fun h => hw_inj m j hmj (by rw [h, hanti, neg_neg]))
    have hnc_j : ¬ Collinear3 (0 : V3) (v m) (v j) :=
      h_nc_of_ne m j (hw_inj m j hmj) (fun h => hw_inj m i hmi (by rw [hanti, h]))
    have hdi0 : dotV (edgeNormal w m) (w i) = 0 := by
      have h1 := hw_conv m i; have h2 := hw_conv m j
      rw [show w j = -w i by rw [hanti, neg_neg], dotV_comm, dotV_neg_left, dotV_comm] at h2
      linarith only [h1, h2]
    have hdj0 : dotV (edgeNormal w m) (w j) = 0 := by
      rw [show w j = -w i by rw [hanti, neg_neg], dotV_comm, dotV_neg_left, dotV_comm, hdi0,
        neg_zero]
    obtain ⟨ai, bi, hbi, hwi⟩ := h_az_zero_of_dot_zero m i hnc_i hdi0
    obtain ⟨aj, bj, hbj, hwj⟩ := h_az_zero_of_dot_zero m j hnc_j hdj0
    have hsum0 : (ai + aj) • w m + (bi + bj) • w (m + 1) = 0 := by
      calc (ai + aj) • w m + (bi + bj) • w (m + 1)
          = (ai • w m + bi • w (m + 1)) + (aj • w m + bj • w (m + 1)) := by
            rw [add_smul, add_smul]
            abel
        _ = w i + w j := by rw [← hwi, ← hwj]
        _ = 0 := by rw [hanti, neg_add_cancel]
    have hcv := congrArg (crossV (w m)) hsum0
    have hadd : crossV (w m) ((ai + aj) • w m + (bi + bj) • w (m + 1)) = (bi + bj) • crossV (w m) (w
      (m + 1)) :=
      v3_ext
        (by simp only [crossV_apply0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        (by simp only [crossV_apply1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        (by simp only [crossV_apply2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have h0 : crossV (w m) 0 = 0 := v3_ext (by simp [crossV_apply0]) (by simp [crossV_apply1]) (by
      simp [crossV_apply2])
    rw [hadd, h0] at hcv
    exact hw_cross m ((smul_eq_zero.mp hcv).resolve_left (by linarith only [hbi, hbj]))
  have hncop : ∃ a b, 0 < dotV (edgeNormal w a) (w b) := by
    by_contra hall; push Not at hall
    have hzero : ∀ a b, dotV (edgeNormal w a) (w b) = 0 := fun a b => le_antisymm (hall a b)
      (hw_conv a b)
    have hsame_side : ∀ m j, m % k ≠ j % k → 0 < dotV (crossV (w m) (w (m + 1))) (crossV (w m) (w
      j)) := fun m j hmj => by
      obtain ⟨a, b, hb, hwj⟩ := h_az_zero_of_dot_zero m j (h_nc_of_ne m j (hw_inj m j hmj) (hnoanti
        m j)) (hzero m j)
      have hcr : crossV (w m) (w j) = b • crossV (w m) (w (m + 1)) := by
        rw [hwj]; exact v3_ext
          (by simp only [crossV_apply0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          (by simp only [crossV_apply1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          (by simp only [crossV_apply2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [hcr, dotV_smul_right]; exact mul_pos hb (dotV_self_pos (hw_cross m))
    set n := edgeNormal w 0; set e1 := w 0; set e2 := crossV n e1
    have hn1 : ‖n‖ = 1 := edgeNormal_norm (hw_cross 0)
    have he1n : dotV e1 n = 0 := by rw [dotV_comm]; exact edgeNormal_dot_left w 0
    have he1e2 : crossV e1 e2 = n := by
      dsimp only [e2]; rw [crossV_anticomm e1, crossV_crossV_left, dotV_comm n e1, he1n,
        (norm_eq_one_iff_dotV e1).mp (hw_unit 0)]; simp
    have he2n : crossV n e2 = -e1 := by
      dsimp only [e2]; rw [crossV_anticomm n, crossV_crossV_left, (norm_eq_one_iff_dotV n).mp hn1,
        he1n]; simp
    have hrepr : ∀ j, w j = dotV (w j) e1 • e1 + dotV (w j) e2 • e2 := fun j => by
      have hcr := cramer_expand_3d e1 e2 (w j)
      have hdn : dotV n (w j) = 0 := hzero 0 j
      have hc1 : dotV (crossV (w j) e2) n = dotV (w j) e1 := by
        rw [crossV_dot_cycle, crossV_anticomm e2 n, he2n, neg_neg, dotV_comm]
      have hc2 : dotV (crossV e1 (w j)) n = dotV (w j) e2 := by
        simp only [e2, dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring
      have hnn := (norm_eq_one_iff_dotV n).mp hn1
      rw [he1e2, hnn, one_smul, hdn, zero_smul, zero_add, hc1, hc2] at hcr
      exact hcr
    have hnorm2 : ∀ j, dotV (w j) e1 ^ 2 + dotV (w j) e2 ^ 2 = 1 := fun j => by
      have h1 := (norm_eq_one_iff_dotV (w j)).mp (hw_unit j)
      have he2e1 : dotV e2 e1 = 0 := crossV_dot_self_right n e1
      have he2d : dotV e2 e2 = 1 := by
        dsimp only [e2]; rw [crossV_dot_lagrange, (norm_eq_one_iff_dotV n).mp hn1,
          (norm_eq_one_iff_dotV e1).mp (hw_unit 0), dotV_comm n e1, he1n]; ring
      conv_lhs at h1 => rw [hrepr j]
      simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
        (norm_eq_one_iff_dotV e1).mp (hw_unit 0), he2d, he2e1, dotV_comm e1 e2] at h1
      linarith only [h1]
    have hcross_det : ∀ p q, crossV (w p) (w q) = (dotV (w p) e1 * dotV (w q) e2 - dotV (w p) e2 *
      dotV (w q) e1) • n := fun p q => by
      conv_lhs => rw [hrepr p, hrepr q]
      have h1 : crossV (dotV (w p) e1 • e1 + dotV (w p) e2 • e2) (dotV (w q) e1 • e1 + dotV (w q) e2
        • e2) =
          (dotV (w p) e1 * dotV (w q) e2 - dotV (w p) e2 * dotV (w q) e1) • crossV e1 e2 :=
        v3_ext
          (by simp only [crossV_apply0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          (by simp only [crossV_apply1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          (by simp only [crossV_apply2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [h1, he1e2]
    have hy1_pos : 0 < dotV (w 1) e2 := by
      set s0 := ‖crossV (w 0) (w (0 + 1))‖
      have hs0 : 0 < s0 := norm_pos_iff.mpr (hw_cross 0)
      have hc : crossV (w 0) (w (0 + 1)) = s0 • edgeNormal w 0 := crossV_eq_smul_edgeNormal
        (hw_cross 0)
      have hd := congrArg (dotV · n) hc
      rw [show crossV (w 0) (w (0 + 1)) = crossV (w 0) (w 1) from by rw [zero_add], hcross_det 0 1]
        at hd
      have hx0 : dotV (w 0) e1 = 1 := (norm_eq_one_iff_dotV e1).mp (hw_unit 0)
      have hy0 : dotV (w 0) e2 = 0 := by rw [dotV_comm]; exact crossV_dot_self_right n e1
      have hnn : dotV n n = 1 := (norm_eq_one_iff_dotV n).mp hn1
      rw [hx0, hy0, one_mul, zero_mul, sub_zero, dotV_smul_left, dotV_smul_left,
        show edgeNormal w 0 = n from rfl, hnn, mul_one, mul_one] at hd
      linarith only [hd, hs0]
    have hy_pos : ∀ j, 0 % k ≠ j % k → 0 < dotV (w j) e2 := fun j h0j => by
      have hs := hsame_side 0 j h0j
      rw [zero_add, hcross_det 0 1, hcross_det 0 j, dotV_smul_left, dotV_smul_right,
        (norm_eq_one_iff_dotV n).mp hn1, mul_one,
        show dotV (w 0) e1 = 1 from (norm_eq_one_iff_dotV e1).mp (hw_unit 0),
        show dotV (w 0) e2 = 0 from by rw [dotV_comm]; exact crossV_dot_self_right n e1] at hs
      simp only [one_mul, zero_mul, sub_zero] at hs
      exact pos_of_mul_pos_right hs hy1_pos.le
    have h01 : 0 % k ≠ 1 % k := mod_ne_of_lt (by omega) (by omega) (by omega)
    have h02 : 0 % k ≠ 2 % k := mod_ne_of_lt (by omega) (by omega) (by omega)
    have h12 : 1 % k ≠ 2 % k := mod_ne_of_lt (by omega) (by omega) (by omega)
    have hx12_ne : dotV (w 1) e1 ≠ dotV (w 2) e1 := fun hxe => by
      have hy12 : dotV (w 1) e2 = dotV (w 2) e2 := by
        have h1 := hnorm2 1; have h2 := hnorm2 2; rw [hxe] at h1
        have hsq : dotV (w 1) e2 ^ 2 = dotV (w 2) e2 ^ 2 := by linarith only [h1, h2]
        nlinarith only [hsq, hy1_pos, hy_pos 2 h02]
      exact hw_inj 1 2 h12 (by rw [hrepr 1, hrepr 2, hxe, hy12])
    have hcontra : ∀ a b : ℕ, a % k ≠ 0 % k → a % k ≠ b % k → dotV (w b) e1 < dotV (w a) e1 →
        0 < dotV (w a) e2 → 0 < dotV (w b) e2 → False := fun a b ha0 hab hxb hya hyb => by
      have hs0 := hsame_side a 0 ha0
      have hsb := hsame_side a b hab
      rw [hcross_det a (a + 1), hcross_det a 0, dotV_smul_left, dotV_smul_right,
        (norm_eq_one_iff_dotV n).mp hn1, mul_one,
        show dotV (w 0) e1 = 1 from (norm_eq_one_iff_dotV e1).mp (hw_unit 0),
        show dotV (w 0) e2 = 0 from by rw [dotV_comm]; exact crossV_dot_self_right n e1] at hs0
      rw [hcross_det a (a + 1), hcross_det a b, dotV_smul_left, dotV_smul_right,
        (norm_eq_one_iff_dotV n).mp hn1, mul_one] at hsb
      have hdet_b : 0 < dotV (w a) e1 * dotV (w b) e2 - dotV (w a) e2 * dotV (w b) e1 :=
        plane_order_contra (hnorm2 a) (hnorm2 b) hya hyb hxb
      have hdet_0 : dotV (w a) e1 * 0 - dotV (w a) e2 * 1 < 0 := by linarith only [hya]
      nlinarith only [hs0, hsb, hdet_b, hdet_0, sq_nonneg (dotV (w a) e1 * dotV (w (a + 1)) e2 -
        dotV (w a) e2 * dotV (w (a + 1)) e1)]
    rcases lt_or_gt_of_ne hx12_ne with hlt | hgt
    · exact hcontra 2 1 h02.symm h12.symm hlt (hy_pos 2 h02) hy1_pos
    · exact hcontra 1 2 h01.symm h12 hgt hy1_pos (hy_pos 2 h02)
  exact ⟨hnoanti, hncop⟩

/-- **Direct S² Perimeter Bound (pointed-cone bypass)**:
every `ConvexLocalFan V E FF` whose face azimuths are all strictly `< π`
has `fanPerimeter V E FF ≤ 2 * Real.pi`, bypassing the circular/lunar case split. -/
theorem FAN_PERIMETER_LE_2PI_of_fully_surrounded {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 ×
  V3)}
    (hcl : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    (hlt : ∀ x ∈ FF, azimInFan x E < Real.pi) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  by_cases hcard2 : V.ncard ≤ 2
  · exact s5_fan_perimeter_le_2pi_of_card_le hcl hedge hcard2
  have hk3 : 3 ≤ V.ncard := by omega
  have h2 : localFan_p2 V E FF := localFan_p2.of_LocalFan_noIso hcl.1 hedge
  have hfan := hcl.1.1; obtain ⟨-, -, -, -, -, hsubFF, -⟩ := localFan_data hcl.1
  obtain ⟨d0, hd0⟩ : FF.Nonempty := Set.nonempty_iff_ne_empty.mpr (s5_localFan_not_empty_ff hcl.1)
  have hv0V : d0.1 ∈ V := (WRGCVDR_BIJ h2).1 hd0
  set k := V.ncard; have hk0 : 0 < k := by omega
  set v : ℕ → V3 := fun i => (rhoNode1 FF)^[i] d0.1
  have hv_succ : ∀ n, v (n + 1) = rhoNode1 FF (v n) := fun n => Function.iterate_succ_apply' _ n _
  have hv_mem : ∀ i, v i ∈ V := fun i => by
    induction i with
    | zero => exact hv0V
    | succ n ih => rw [hv_succ]; exact localFan_rhoNode_mem_V hcl.1 hedge ih
  have hv_per : ∀ i, v (i + k) = v i := fun i => by
    have h1 : (rhoNode1 FF)^[k] d0.1 = d0.1 := s5_iter_rho_card h2 hv0V
    dsimp only [v]; rw [Function.iterate_add_apply, h1]
  have hVfin : V.Finite := hfan.2.2.1.1
  have hv_ne0 : ∀ i, v i ≠ 0 := fun i h0 => hfan.2.2.2.1 (h0 ▸ hv_mem i)
  have hv_inj : ∀ a b, a % k ≠ b % k → v a ≠ v b := by
    let f : Fin k → {x // x ∈ hVfin.toFinset} := fun i => ⟨v i.1, hVfin.mem_toFinset.mpr (hv_mem
      i.1)⟩
    have hf : Function.Surjective f := by
      rintro ⟨x, hx⟩
      obtain ⟨i, hik, hxi⟩ :=
        s5_orbit_map_explicit hcl.1 hedge d0.1 x hv0V (hVfin.mem_toFinset.mp hx)
      exact ⟨⟨i, hik⟩, Subtype.ext hxi.symm⟩
    have hinj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact Set.ncard_eq_toFinset_card V hVfin⟩).1
    intro a b hne heqv; rw [← periodic_mod v hv_per a, ← periodic_mod v hv_per b] at heqv
    exact hne (congrArg Fin.val (hinj (Subtype.ext heqv : f ⟨a % k, Nat.mod_lt a hk0⟩ = f ⟨b % k,
      Nat.mod_lt b hk0⟩)))
  have hv_edge : ∀ i, {v i, v (i + 1)} ∈ E := fun i => by
    rw [hv_succ]
    exact hsubFF ((LOCAL_FAN_RHO_NODE_PROS h2).1 (v i) (hv_mem i))
  set w : ℕ → V3 := fun i => ‖v i‖⁻¹ • v i
  have hw_inj : ∀ a b, a % k ≠ b % k → w a ≠ w b := fun a b hne heqw =>
    fan_no_same_ray hfan (hv_mem a) (hv_mem b) (hv_inj a b hne)
      (div_pos (norm_pos_iff.mpr (hv_ne0 a)) (norm_pos_iff.mpr (hv_ne0 b)))
      (by have h := congrArg (‖v a‖ • ·) heqw
          simp only [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv_ne0 a)), one_smul] at h
          simpa only [div_eq_mul_inv] using h)
  have hw_cross : ∀ i, crossV (w i) (w (i + 1)) ≠ 0 := fun i h0 => by
    have hcv : crossV (v i) (v (i + 1)) = 0 := (smul_eq_zero.mp (by
      rwa [show crossV (w i) (w (i + 1)) = (‖v i‖⁻¹ * ‖v (i + 1)‖⁻¹) • crossV (v i) (v (i + 1)) by
        simp only [w, crossV_smul_left, crossV_smul_right, smul_smul]; rw [mul_comm]] at
        h0)).resolve_left
      (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne0 i))) (inv_ne_zero
        (norm_ne_zero_iff.mpr (hv_ne0 (i + 1)))))
    have hnc : ¬ Collinear ℝ ({(0 : V3), v i, v (i + 1)} : Set V3) := by
      rw [hv_succ]
      exact localFan_not_collinear_rhoNode hcl.1 hedge (hv_mem i)
    apply hnc
    rw [collinear_iff_of_mem (Set.mem_insert (0 : V3) {v i, v (i + 1)})]; refine ⟨v i, fun p hp =>
      ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp; rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨dotV (v (i + 1)) (v i) / dotV (v i) (v i), ?_⟩
      rw [vadd_eq_add, add_zero]
      exact parallel_of_cross_eq_zero (hv_ne0 i) hcv
  have hw_conv : ∀ i j, 0 ≤ dotV (edgeNormal w i) (w j) := fun i j => by
    have h2' : dotV (crossV (w i) (w (i + 1))) (w j) = (‖v i‖⁻¹ * ‖v (i + 1)‖⁻¹ * ‖v j‖⁻¹) * dotV
      (crossV (v i) (v (i + 1))) (v j) := by
      simp only [w, crossV_smul_left, crossV_smul_right, dotV_smul_left, dotV_smul_right]; ring
    simp only [edgeNormal, dotV_smul_left, h2', hv_succ]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg (by positivity)
      (convexLocalFan_cross_dot_nonneg hcl hedge (hv_mem i) (hv_mem j)))
  have hw_noedge : ∀ i j, i % k ≠ j % k → (i + 1) % k ≠ j % k →
      ¬ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w j = α • w i + β • w (i + 1) := fun i j h1 h2 ⟨α, β, hα, hβ,
        heq⟩ => by
    have heq_v : v j = (α * ‖v j‖ / ‖v i‖) • v i + (β * ‖v j‖ / ‖v (i + 1)‖) • v (i + 1) := by
      have h := congrArg (‖v j‖ • ·) heq; simp only [w, smul_add, smul_smul, mul_inv_cancel₀
        (norm_ne_zero_iff.mpr (hv_ne0 j)), one_smul] at h
      conv_lhs => rw [h]
      congr 1 <;> (congr 1; ring)
    exact fan_no_vertex_on_edge hfan (hv_edge i) (hv_ne0 i) (hv_ne0 (i + 1)) (hv_inj i (i + 1)
      (mod_add_ne_self (by omega) (by omega)))
      (hv_mem j) (hv_inj j i h1.symm) (hv_inj j (i + 1) h2.symm) (by positivity) (by positivity)
        heq_v
  have h_az_lt : ∀ m j, azim 0 (v m) (v (m + 1)) (v j) < Real.pi := fun m j => by
    have hdFF : (v m, v (m + 1)) ∈ FF := by
      rw [hv_succ]
      exact (LOCAL_FAN_RHO_NODE_PROS h2).1 (v m) (hv_mem m)
    obtain ⟨-, -, -, -, -, hee⟩ := hcl.1
    have hgt1 : 1 < (ee (v m) E).ncard := by have := hee (v m) (hv_mem m); omega
    have huw := (hcl.2 _ hdFF).2 (hv_mem j)
    have hlt' := hlt _ hdFF
    simp only [wedgeInFanGe, azimInFan, hgt1, ↓reduceIte] at huw hlt'
    exact lt_of_le_of_lt huw.2 hlt'
  obtain ⟨hw_noanti, hncop⟩ := fully_surrounded_face_generic_p3 hk3 hv_ne0
    (fun i => by simp [hv_per]) (fun _ => rfl)
    (fun i => norm_inv_smul_unit (hv_ne0 i)) hw_cross hw_inj hw_conv h_az_lt
  rw [FAN_PERIMETER_INVARIANT_CARD_V hcl.1 hedge d0.1 hv0V, show k - 1 + 1 = k from by omega,
    Finset.sum_congr rfl fun i _ => (arcV_smul_pos (inv_pos.mpr (norm_pos_iff.mpr (hv_ne0 i)))
      (inv_pos.mpr (norm_pos_iff.mpr (hv_ne0 (i + 1)))) (v i) (v (i + 1))).symm]
  exact polar_polygon_perimeter_le_two_pi k hk3 w (fun i => by simp [w, hv_per]) (fun i =>
    norm_inv_smul_unit (hv_ne0 i)) hw_cross hw_noanti hw_conv hw_noedge hncop

end Kepler.Text.Local
