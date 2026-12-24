/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Clusters.Packing
public import LeanPool.OrdinaryChowla.Lift.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Prod

/-! # Coprime geometry of clusters

Three facts are used in the covering and movement arguments. Two
common neighbours of different labels certify proximity. A failed
transport determines its first label uniquely. A cluster through
a marked label has a simultaneous root with a sharp error.
-/

@[expose] public section
noncomputable section

/-! ## Geometry of labelled real points

The diameter test uses the unnormalized locations pX and real
representatives of phases modulo one. Its two inequalities are
exactly the location and frequency bounds of §A.24.
-/

section

open Finset Chowla.Lift
namespace Chowla.Clusters

/-- Separated positions with phases and a dyadic band of prime dilations. -/
structure Frame (α : Type*) where
  /-- Degree governing the prime powers in a phase comparison. -/
  d : ℕ
  /-- Lower endpoint of the prime band. -/
  Q : ℝ
  /-- Reciprocal scale for measuring phase error. -/
  H : ℝ
  /-- Prime dilation factors between `Q` and `2Q`. -/
  P : Finset ℕ
  /-- Real position of each vertex. -/
  X : α → ℝ
  /-- Real phase attached to each vertex. -/
  φ : α → ℝ
  hQ : 1 ≤ Q
  hH : 0 < H
  prime : ∀ p ∈ P, p.Prime
  band : ∀ p ∈ P, Q ≤ p ∧ (p : ℝ) ≤ 2 * Q
  sep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|

/-- Maximum number of positions of one label in a window of radius CQ. -/
def width (C : ℝ) : ℕ := ⌊2 * C⌋₊ + 1

lemma width_mono {C D : ℝ} (h : C ≤ D) : width C ≤ width D :=
  Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1

lemma width_pos (C : ℝ) : 0 < width C := Nat.succ_pos _

namespace Frame

variable {α : Type*} (F : Frame α)

/-- Position after multiplication by the prime label. -/
def loc (z : Pt α) : ℝ := z.2 * F.X z.1

/-- Joint constraint on the distance between dilates and the phase error modulo one. -/
def D (C : ℝ) (u v : Pt α) : Prop :=
  |F.loc u - F.loc v| ≤ C * F.Q ∧
  Near ((v.2 : ℝ) ^ F.d * F.φ u.1 - (u.2 : ℝ) ^ F.d * F.φ v.1) (C / F.H)

/-- Points have allowed second coordinates and are pairwise close at scale `C`. -/
def Cluster (C : ℝ) (S : Finset (Pt α)) : Prop :=
  (∀ z ∈ S, z.2 ∈ F.P) ∧ (∀ u ∈ S, ∀ v ∈ S, F.D C u v)

/-- A common dilation of the radius for joining and for transport. -/
def grow (C : ℝ) : ℝ := 6 * (2 : ℝ) ^ F.d * C

/-- Explicit smallness sufficient for all coprimality arguments at radius C. -/
def Small (C : ℝ) : Prop :=
  2 * (2 * F.Q) ^ F.d * (3 * (2 * F.Q) ^ F.d * (C / F.H)) < 1

lemma Qpos : 0 < F.Q := lt_of_lt_of_le zero_lt_one F.hQ

lemma label_pos {p : ℕ} (hp : p ∈ F.P) : (0 : ℝ) < p :=
  F.Qpos.trans_le (F.band p hp).1

lemma grow_ge {C : ℝ} (hC : 0 ≤ C) : 6 * C ≤ F.grow C := by
  have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := F.d)
  exact mul_le_mul_of_nonneg_right (by linarith) hC

lemma le_grow {C : ℝ} (hC : 0 ≤ C) : C ≤ F.grow C :=
  le_trans (by linarith : C ≤ 6 * C) (F.grow_ge hC)

lemma grow_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ F.grow C := hC.trans (F.le_grow hC)

lemma small_mono {C R : ℝ} (h : C ≤ R) (hs : F.Small R) : F.Small C := by
  have hq := F.Qpos
  have hh := F.hH
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hh.le) (by positivity))
    (by positivity)) hs

lemma symm {C : ℝ} {u v : Pt α} (h : F.D C u v) : F.D C v u := by
  refine ⟨by rw [abs_sub_comm]; exact h.1, ?_⟩
  simpa only [neg_sub] using h.2.neg

lemma D_mono {C R : ℝ} {u v : Pt α} (h : F.D C u v) (hle : C ≤ R) : F.D R u v :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hle F.Qpos.le),
    h.2.mono (div_le_div_of_nonneg_right hle F.hH.le)⟩

lemma cluster_mono {C : ℝ} {S T : Finset (Pt α)} (h : F.Cluster C S) (ht : T ⊆ S) :
    F.Cluster C T :=
  ⟨fun z hz => h.1 z (ht hz), fun u hu v hv => h.2 u (ht hu) v (ht hv)⟩

variable {C : ℝ}

lemma card_loc (S : Finset α) {p : ℕ} (hp : p ∈ F.P) (a : ℝ)
    (h : ∀ x ∈ S, |(p : ℝ) * F.X x - a| ≤ C * F.Q) :
    S.card ≤ width C := by
  let f (x : α) := F.X x - a / p + C
  have hi (x) (hx : x ∈ S) : 0 ≤ f x ∧ f x ≤ 2 * C := by
    have hc := (abs_nonneg _).trans (h x hx)
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hc F.Qpos
    have hm := (h x hx).trans (mul_le_mul_of_nonneg_left (F.band p hp).1 hC)
    have hxx : |F.X x - a / p| ≤ C := by
      apply le_of_mul_le_mul_left _ (F.label_pos hp)
      rw [← abs_of_pos (F.label_pos hp), ← abs_mul, abs_of_pos (F.label_pos hp),
        mul_sub, mul_div_cancel₀ _ (F.label_pos hp).ne', mul_comm (p : ℝ) C]
      exact hm
    obtain ⟨hl, hu⟩ := abs_le.mp hxx
    unfold f
    constructor <;> linarith
  rw [← card_range (width C)]
  apply card_le_card_of_injOn (fun x => ⌊f x⌋₊)
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hi x hx).2))
  · intro x hx y hy he
    change ⌊f x⌋₊ = ⌊f y⌋₊ at he
    have hl := Nat.floor_le (hi x hx).1
    have hu := Nat.lt_floor_add_one (f x)
    rw [he] at hl hu
    have hv := Nat.floor_le (hi y hy).1
    have hw := Nat.lt_floor_add_one (f y)
    by_contra hne
    apply (F.sep x y hne).not_gt
    have heq : F.X x - F.X y = f x - f y := by unfold f; ring
    rw [heq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma thin_loc (S : Finset (Pt α)) (a : ℝ)
    (hl : ∀ z ∈ S, z.2 ∈ F.P) (h : ∀ z ∈ S, |F.loc z - a| ≤ C * F.Q) :
    Thin S (width C) := by
  classical
  intro p
  by_cases hp : p ∈ F.P
  · let T := S.filter fun z => z.2 = p
    have hi : Set.InjOn Prod.fst (T : Set (Pt α)) := by
      intro z hz w hw he
      exact Prod.ext he ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    rw [← card_image_of_injOn hi]
    apply F.card_loc _ hp a
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    rw [← (mem_filter.mp hz).2]
    exact h z (mem_filter.mp hz).1
  · have he : S.filter (fun z => z.2 = p) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      exact hp ((mem_filter.mp hz).2 ▸ hl z (mem_filter.mp hz).1)
    simp [he]

lemma thin_cluster {S : Finset (Pt α)} (hc : F.Cluster C S) : Thin S (width C) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · intro p
    simp
  exact F.thin_loc S (F.loc z) hc.1 fun u hu => (hc.2 u hu z hz).1

variable [Fintype α]

/-- All points with an allowed second coordinate. -/
def pool : Finset (Pt α) := univ ×ˢ F.P

@[simp] lemma mem_pool {z : Pt α} : z ∈ F.pool ↔ z.2 ∈ F.P := by simp [pool]

@[simp] lemma card_pool : F.pool.card = Fintype.card α * F.P.card := by simp [pool]

/-- Points whose locations lie within `C * F.Q` of `a`. -/
def window (C a : ℝ) : Finset (Pt α) :=
  F.pool.filter fun z => |F.loc z - a| ≤ C * F.Q

@[simp] lemma mem_window {z : Pt α} {a : ℝ} :
    z ∈ F.window C a ↔ z.2 ∈ F.P ∧ |F.loc z - a| ≤ C * F.Q := by
  simp [window]

lemma card_window (C a : ℝ) :
    (F.window C a).card ≤ width C * F.P.card := by
  have hl : ∀ z ∈ F.window C a, z.2 ∈ F.P := fun _ h => (F.mem_window.mp h).1
  have ht := F.thin_loc (F.window C a) a hl (fun _ h => (F.mem_window.mp h).2)
  exact card_le_mul_card_image_of_maps_to (f := Prod.snd) hl _ (fun p _ => ht p)

end Frame
end Chowla.Clusters

end

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ} {p q r s : ℕ}

/-- Upper bound on the multiplier from a single prime label. -/
def scale : ℝ := (2 * F.Q) ^ F.d

/-- Error allowance for comparing locations at radius `C`. -/
def err (C : ℝ) : ℝ := 3 * F.scale * (C / F.H)

lemma scale_ge : 1 ≤ F.scale :=
  one_le_pow₀ (by linarith [F.hQ] : 1 ≤ 2 * F.Q)

lemma power_le (hp : p ∈ F.P) : (p : ℝ) ^ F.d ≤ F.scale :=
  pow_le_pow_left₀ (Nat.cast_nonneg p) (F.band p hp).2 F.d

lemma power_ge (hp : p ∈ F.P) : F.Q ^ F.d ≤ (p : ℝ) ^ F.d :=
  pow_le_pow_left₀ F.Qpos.le (F.band p hp).1 F.d

lemma pow_pair (hp : p ∈ F.P) (hq : q ∈ F.P) (hne : p ≠ q) :
    Nat.Coprime (p ^ F.d) (q ^ F.d) :=
  (((Nat.coprime_primes (F.prime p hp) (F.prime q hq)).mpr hne).pow_left _).pow_right _

lemma err_le (hp : p ∈ F.P) (hC : 0 ≤ C) : F.err C / (p : ℝ) ^ F.d ≤ F.grow C / F.H := by
  have hH := F.hH
  have hp' := F.label_pos hp
  have hQ := F.Qpos
  apply (div_le_iff₀ (pow_pos hp' F.d)).mpr
  calc
    _ = (3 * (2 : ℝ) ^ F.d * C / F.H) * F.Q ^ F.d := by
      unfold err scale
      rw [mul_pow]
      ring
    _ ≤ _ := by
      unfold grow
      apply mul_le_mul _ (F.power_ge hp) (by positivity) (by positivity)
      apply div_le_div_of_nonneg_right _ hH.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hC

/-- Compatibility with a second accurate congruence rules out a wrong branch. -/
lemma unzoom {a ε η : ℝ} (hp : p ∈ F.P) (hq : q ∈ F.P) (hne : p ≠ q)
    (hs : F.Small C) (hε : ε ≤ F.err C) (hη : η ≤ F.err C)
    (h : Near ((p : ℝ) ^ F.d * a) ε) (h' : Near ((q : ℝ) ^ F.d * a) η) :
    Near a (ε / (p : ℝ) ^ F.d) := by
  have hsm : (q : ℝ) ^ F.d * ε + (p : ℝ) ^ F.d * η < 1 := by
    calc
      _ ≤ F.scale * F.err C + F.scale * F.err C := by
        have hh := zero_le_one.trans F.scale_ge
        exact add_le_add (mul_le_mul (F.power_le hq) hε h.nonneg hh)
          (mul_le_mul (F.power_le hp) hη h'.nonneg hh)
      _ = 2 * F.scale * F.err C := by ring
      _ < _ := hs
  have hp' : 0 < p ^ F.d := pow_pos (F.prime p hp).pos _
  rw [← Nat.cast_pow] at h ⊢
  rw [← Nat.cast_pow] at h'
  exact Near.coprime hp' (F.pow_pair hp hq hne) h h' (by simpa only [Nat.cast_pow] using hsm)

lemma cancel {a : ℝ} (hp : p ∈ F.P) (hq : q ∈ F.P) (hne : p ≠ q)
    (hs : F.Small C) (hC : 0 ≤ C)
    (h : Near ((p : ℝ) ^ F.d * a) (F.err C))
    (h' : Near ((q : ℝ) ^ F.d * a) (F.err C)) :
    Near a (F.grow C / F.H) :=
  (F.unzoom hp hq hne hs le_rfl le_rfl h h').mono (F.err_le hp hC)

lemma one_common {u v a : Pt α} (hu : u.2 ∈ F.P) (hv : v.2 ∈ F.P)
    (hua : F.D C u a) (hva : F.D C v a) :
    Near ((a.2 : ℝ) ^ F.d * ((v.2 : ℝ) ^ F.d * F.φ u.1 - (u.2 : ℝ) ^ F.d * F.φ v.1))
      (F.err C) := by
  have he := (hua.2.pow_mul v.2 F.d).sub (hva.2.pow_mul u.2 F.d)
  convert he.mono (η := F.err C) ?_ using 1
  · ring
  · unfold err
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hua.2.nonneg
    linarith [F.power_le hu, F.power_le hv, F.scale_ge]

/-- Two different common labels force a small unscaled phase discrepancy. -/
theorem common {u v a b : Pt α} (hs : F.Small C) (hC : 0 ≤ C)
    (hu : u.2 ∈ F.P) (hv : v.2 ∈ F.P) (ha : a.2 ∈ F.P) (hb : b.2 ∈ F.P)
    (hne : a.2 ≠ b.2) (hua : F.D C u a) (hva : F.D C v a)
    (hub : F.D C u b) (hvb : F.D C v b) : F.D (F.grow C) u v := by
  refine ⟨?_, F.cancel ha hb hne hs hC (F.one_common hu hv hua hva)
    (F.one_common hu hv hub hvb)⟩
  apply (abs_sub_le _ (F.loc a) _).trans
  apply (add_le_add hua.1 (F.symm hva).1).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [F.grow_ge hC]) F.Qpos.le

/-- Merging strongly intersecting clusters. -/
theorem between {S T : Finset (Pt α)} {u v : Pt α}
    (hs : F.Small C) (hC : 0 ≤ C) (hS : F.Cluster C S) (hT : F.Cluster C T)
    (h : Strong S T) (hu : u ∈ S) (hv : v ∈ T) : F.D (F.grow C) u v := by
  obtain ⟨a, ha, ha', b, hb, hb', hne⟩ := strong_iff.mp h
  exact F.common hs hC (hS.1 u hu) (hT.1 v hv) (hS.1 a ha) (hS.1 b hb) hne
    (hS.2 u hu a ha) (hT.2 v hv a ha') (hS.2 u hu b hb) (hT.2 v hv b hb')

/-- Choosing a lift of one phase using a coprime label. -/
lemma first_root {x y : α} (hp : p ∈ F.P) (hq : q ∈ F.P) (hne : p ≠ q)
    (hxy : F.D C (x, p) (y, q)) :
    ∃ β : ℝ, Near ((p : ℝ) ^ F.d * β - F.φ x) 0 ∧
      Near ((q : ℝ) ^ F.d * β - F.φ y) ((C / F.H) / (p : ℝ) ^ F.d) := by
  obtain ⟨k, hk⟩ := hxy.2
  change |(q : ℝ) ^ F.d * F.φ x - (p : ℝ) ^ F.d * F.φ y - k| ≤ C / F.H at hk
  let m := q ^ F.d
  let n := p ^ F.d
  let a := m.gcdA n * k
  let b := m.gcdB n * k
  have hab : (q : ℝ) ^ F.d * a + (p : ℝ) ^ F.d * b = k := by
    have hbez : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, (F.pow_pair hq hp hne.symm).gcd_eq_one, Nat.cast_one]
    have hk' : (m : ℤ) * a + (n : ℤ) * b = k := by
      unfold a b
      linear_combination k * hbez
    have he : (m : ℝ) * a + (n : ℝ) * b = k := by exact_mod_cast hk'
    simpa only [m, n, Nat.cast_pow] using he
  let β := (F.φ x - a) / (p : ℝ) ^ F.d
  have hpos := pow_pos (F.label_pos hp) F.d
  have hb : (p : ℝ) ^ F.d * β = F.φ x - a := mul_div_cancel₀ _ hpos.ne'
  refine ⟨β, Near.of_eq (-a) (by rw [Int.cast_neg, hb]; ring), b, ?_⟩
  rw [le_div_iff₀' hpos, ← abs_of_pos hpos, ← abs_mul]
  have he : (p : ℝ) ^ F.d * ((q : ℝ) ^ F.d * β - F.φ y - b) =
      (q : ℝ) ^ F.d * F.φ x - (p : ℝ) ^ F.d * F.φ y - k := by
    linear_combination (q : ℝ) ^ F.d * hb - hab
  rw [he]
  exact hk

lemma error_aux (hp : p ∈ F.P) (hr : r ∈ F.P) (hC : 0 ≤ C) :
    (r : ℝ) ^ F.d * ((C / F.H) / (p : ℝ) ^ F.d) + C / F.H ≤ F.err C := by
  have hε := div_nonneg hC F.hH.le
  have hpow : 1 ≤ (p : ℝ) ^ F.d := one_le_pow₀ (F.hQ.trans (F.band p hp).1)
  have h := mul_le_mul (F.power_le hr) (div_le_self hε hpow)
    (div_nonneg hε (zero_le_one.trans hpow)) (zero_le_one.trans F.scale_ge)
  refine (add_le_add_left h _).trans ?_
  unfold err
  nlinarith only [hε, mul_le_mul_of_nonneg_right F.scale_ge hε]

/-- A root chosen at the marked point serves the entire cluster. -/
theorem root {S : Finset (Pt α)} {x : α}
    (hs : F.Small C) (hc : F.Cluster C S) (hx : (x, p) ∈ S) (hstrong : Strong S S) :
    ∃ β : ℝ, Near ((p : ℝ) ^ F.d * β - F.φ x) 0 ∧
      ∀ z ∈ S, Near ((z.2 : ℝ) ^ F.d * β - F.φ z.1) (C / (F.H * F.Q ^ F.d)) := by
  obtain ⟨u, hu, _, v, hv, _, huv⟩ := strong_iff.mp hstrong
  have hother : ∃ w ∈ S, p ≠ w.2 := by
    by_cases he : p = u.2
    · exact ⟨v, hv, he ▸ huv⟩
    · exact ⟨u, hu, he⟩
  obtain ⟨⟨y, q⟩, hy, hpq⟩ := hother
  have hp := hc.1 (x, p) hx
  have hq := hc.1 (y, q) hy
  obtain ⟨β, hβ, hβ'⟩ := F.first_root hp hq hpq (hc.2 _ hx _ hy)
  refine ⟨β, hβ, ?_⟩
  intro z hz
  have hpz := hc.2 (x, p) hx z hz
  have hqz := hc.2 (y, q) hy z hz
  have hC := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hpz.1) F.Qpos
  let a := (z.2 : ℝ) ^ F.d * β - F.φ z.1
  have h1 : Near ((p : ℝ) ^ F.d * a) (C / F.H) := by
    have ht := (hβ.pow_mul z.2 F.d).add hpz.2
    rw [mul_zero, zero_add] at ht
    convert ht using 1
    unfold a
    dsimp only
    ring
  have h2 : Near ((q : ℝ) ^ F.d * a) (F.err C) := by
    have ht := (hβ'.pow_mul z.2 F.d).add hqz.2
    convert ht.mono (F.error_aux hp (hc.1 z hz) hC) using 1
    unfold a
    dsimp only
    ring
  have he : C / F.H ≤ F.err C := by
    unfold err
    exact le_mul_of_one_le_left h1.nonneg (by linarith [F.scale_ge])
  refine (F.unzoom hp hq hpq hs he le_rfl h1 h2).mono ?_
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left h1.nonneg (pow_pos F.Qpos _) (F.power_ge hp)

end Chowla.Clusters.Frame
