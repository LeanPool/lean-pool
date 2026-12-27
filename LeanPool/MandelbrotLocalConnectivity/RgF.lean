/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgE
public import LeanPool.MandelbrotLocalConnectivity.RgS
public import LeanPool.MandelbrotLocalConnectivity.RgD

/-! # Nested satellite levels, VI: `NestEx`

**`nestEx : Nc.NestEx`**: a chain of satellite levels around `c` gives a `Nc.Nest`. So the fields
of `Nc.Nest` do not contradict each other. Numbering: the petal `i` is `f^i(K₀)`, `0 ≤ i < n N`;
the cusp of the flower `j` is `f^{j-1}(y N)`; the ray `i` has the angle `2^{i-1} t_N`.
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Rg
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co Kn)
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (An InA SepA Chain Cen Pt fl)

lemma fl_natCast {p q : ℕ} (k : ℕ) :
    fl (p := p) (q := q) (k : ZMod (q * p)) = (k : ZMod p) := by unfold fl; exact map_natCast _ k

lemma fl_val {p q : ℕ} [NeZero p] [NeZero q] (i : Pt p q) : fl i = (i.val : ZMod p) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val i]
  exact fl_natCast _

/-- the angles `2^a t` are different mod 1 for `a` in one period -/
lemma pow_inj {n a b : ℕ} {t : ℝ} {k : ℤ} (hn : 0 < n) (h : PerAng n t)
    (e : 2 ^ a * t = 2 ^ b * t + k) : a % n = b % n :=
  by
  obtain ⟨m, hm⟩ := LitRen.fix_mul h.1 a
  have ha : a ≤ n * a := Nat.le_mul_of_pos_left a hn
  have h1 : (2 : ℝ) ^ (n * a) = 2 ^ (n * a - a) * 2 ^ a := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨j, hj⟩ := LitRen.PerAng.dvd h hn (n := n * a - a + b) ⟨m - 2 ^ (n * a - a) * k, by
        push_cast
        rw [pow_add]
        rw [h1] at hm
        linear_combination hm - (2 : ℝ) ^ (n * a - a) * e⟩
  have h2 : a + n * j = b + n * a := by omega
  have h3 := congrArg (· % n) h2
  simpa using h3

variable {c : ℂ} {M : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {y y' : ℕ → ℂ} {K : ℕ → Set ℂ} {p q : ℕ}
  [NeZero p] [NeZero q]

omit [NeZero p] in
/-- equal cusps -/
lemma Nst.cast_iff (S : Nst c (M + 1) n t t' y y' K) (hp : p = n M) (a b : ℕ) :
    (f c)^[a] (y (M + 1)) = (f c)^[b] (y (M + 1)) ↔ (a : ZMod p) = b := by
  rw [S.eq_iff (Nat.lt_succ_self M), ← hp, ZMod.natCast_eq_natCast_iff']

private lemma opposite_petals_intersection {c : ℂ} {p q : ℕ}
    {petal : Pt p q → Set ℂ} {cusp : ZMod p → ℂ}
    (hpre : ∀ i, f c ⁻¹' petal (i + 1) = petal i ∪ {z | -z ∈ petal i})
    (hmeet : ∀ i j, i ≠ j → ∀ z ∈ petal i, z ∈ petal j → z = cusp (fl i) ∧ z = cusp (fl j))
    (hinj : ∀ i, i ≠ 0 → InjOn (f c) (petal i))
    (h0n : ∀ i, i ≠ 0 → (0 : ℂ) ∉ petal i) (hw0 : ∀ j, cusp j ≠ 0)
    (hamem : ∀ i, cusp (fl i) ∈ petal i) (ha_inj : Function.Injective cusp)
    (hacyc : ∀ j, f c (cusp j) = cusp (j + 1))
    (i j : Pt p q) (hi : i ≠ 0) (z : ℂ) (hz : z ∈ petal j) (hz' : -z ∈ petal i) :
    z = -cusp 0 := by
  by_cases hij : i = j
  · subst hij
    have h1 := hinj i hi hz' hz (f_neg z)
    have h2 : z = 0 := by linear_combination -(1 / 2 : ℂ) * h1
    exact absurd (h2 ▸ hz) (h0n i hi)
  · have h1 : f c z ∈ petal (i + 1) := (hpre i).ge (Or.inr hz')
    have h2 : f c z ∈ petal (j + 1) := (hpre j).ge (Or.inl hz)
    obtain ⟨h3, h4⟩ := hmeet (i + 1) (j + 1) (fun h => hij (add_right_cancel h)) _ h1 h2
    have hfl : ∀ i : Pt p q, fl (i + 1) = fl i + 1 := fun i => by unfold fl; rw [map_add,
        map_one]
    rw [hfl, ← hacyc] at h3 h4
    -- `z = - a (fl i)`
    have h5 : z = -cusp (fl i) := by
      rcases f_sq.1 h3 with h | h
      · exfalso
        have h6 : z ∈ petal i := h ▸ hamem i
        have h7 := hinj i hi hz' h6 (f_neg z)
        have h8 : z = 0 := by linear_combination -(1 / 2 : ℂ) * h7
        exact hw0 _ (h ▸ h8)
      · exact h
    have h6 : z = -cusp (fl j) := by
      rcases f_sq.1 h4 with h | h
      · -- then `a (fl j) = - a (fl i)`, two points of one cycle with the same image
        exfalso
        have h7 : fl i + 1 = fl j + 1 := ha_inj (by rw [← hacyc, ← hacyc, ← h3, ← h4])
        have h8 : fl i = fl j := add_right_cancel h7
        rw [← h8, h5] at h
        exact hw0 _ (by linear_combination -(1 / 2 : ℂ) * h)
      · exact h
    have hj : j = 0 := by
      by_contra hj
      have h7 := hinj j hj hz (hamem j) (by rw [h4])
      rw [h6] at h7
      exact hw0 _ (by linear_combination -(1 / 2 : ℂ) * h7)
    have hzero : fl (0 : Pt p q) = 0 := by unfold fl; exact map_zero _
    rw [h6, hj, hzero]

private lemma center_ray_preimages {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ}
    {y y' : ℕ → ℂ} {K : ℕ → Set ℂ} {g : ℂ → ℝ}
    (S : Nst c N n t t' y y' K) (X : Dyn (Rb c) (fill c) (f c) g)
    (hz_inj : InjOn (f c) (Cen c N y)) (hz_ne : ∀ z ∈ Cen c N y, z ≠ 0) :
    ∀ z ∈ Cen c N y, ∀ x, Ld (Rb c) x z →
      ((∃ u ∈ Cen c N y, Ld (Rb c) (x / 2) u) ↔
        ¬ ∃ u ∈ Cen c N y, Ld (Rb c) (x / 2 + 1 / 2) u) := by
  intro z hz x hx
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Cen c N y, f c v = z := by
    obtain ⟨k, h1, h2, i, rfl⟩ := hz
    have L' := S.lv k h1 h2.le
    refine ⟨_, ⟨k, h1, h2, i + (n k - 1), rfl⟩, ?_⟩
    rw [← Function.iterate_succ_apply' (f c), show (i + (n k - 1)).succ =
        i + n k by have := L'.hn; omega, ← iter_add, L'.fix]
  -- one of the two rays lands at `v`
  have hz0 : Ld (Rb c) (x / 2) v ∨ Ld (Rb c) (x / 2 + 1 / 2) v := by
    obtain ⟨k, h1, h2, i, rfl⟩ := hv
    have L' := S.lv k h1 h2.le
    rw [← hv', ← Function.iterate_succ_apply' (f c), Nat.succ_eq_add_one, Nat.add_comm] at hx
    obtain ⟨θ, h3, l, hl⟩ := L'.A.O.prev L'.dyn hx
    rw [pow_one] at hl
    rcases Int.even_or_odd l with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · left
      have := L'.dyn.ld_add (-a) h3
      rwa [show θ + ((-a : ℤ) : ℝ) = x / 2 by push_cast at hl ⊢; linarith] at this
    · right
      have := L'.dyn.ld_add (-a) h3
      rwa [show θ + ((-a : ℤ) : ℝ) = x / 2 + 1 / 2 by push_cast at hl ⊢; linarith] at this
  constructor
  · rintro ⟨u, hu, hu'⟩ ⟨u', h1, h2⟩
    have h3 := X.ld_neg hu'
    obtain rfl : u' = -u := tendsto_nhds_unique h2 h3
    have h4 := hz_inj h1 hu (f_neg u)
    exact hz_ne u hu (by linear_combination -(1 / 2 : ℂ) * h4)
  · intro h
    rcases hz0 with h1 | h1
    · exact ⟨v, hv, h1⟩
    · exact absurd ⟨v, hv, h1⟩ h

private lemma centers_finite {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ}
    {y y' : ℕ → ℂ} {K : ℕ → Set ℂ} (S : Nst c N n t t' y y' K) :
    (Cen c N y).Finite := by
  refine ((Finset.range N ×ˢ Finset.range (n N)).finite_toSet.image fun u : ℕ × ℕ
      => (f c)^[u.2] (y u.1)).subset ?_
  rintro _ ⟨k, h1, h2, i, rfl⟩
  have L' := S.lv k h1 h2.le
  refine ⟨(k, i % n k), by simp only [Finset.coe_product, mem_prod,
      Finset.coe_range, mem_Iio]; exact ⟨h2, (Nat.mod_lt _ L'.hn).trans (S.mono h2 le_rfl)⟩, ?_⟩
  have h3 : Function.IsPeriodicPt (f c) (n k) (y k) := L'.fix
  exact h3.iterate_mod_apply i

private lemma centers_injective {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ}
    {y y' : ℕ → ℂ} {K : ℕ → Set ℂ} (S : Nst c N n t t' y y' K) :
    InjOn (f c) (Cen c N y) := by
  rintro _ ⟨k, h1, h2, i, rfl⟩ _ ⟨k', h1', h2', i', rfl⟩ h
  rw [← Function.iterate_succ_apply' (f c), ← Function.iterate_succ_apply' (f c)] at h
  have L₁ := S.lv k h1 h2.le
  have L₂ := S.lv k' h1' h2'.le
  rcases lt_trichotomy k k' with h3 | rfl | h3
  · exact absurd h.symm (L₁.orb_ne L₂ (S.mono h3 h2'.le) _ _)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [S.eq_iff (by omega)] at h ⊢
    exact Nat.ModEq.add_right_cancel' 1 h
  · exact absurd h (L₂.orb_ne L₁ (S.mono h3 h2.le) _ _)

private lemma center_landing_angles_finite {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ}
    {y y' : ℕ → ℂ} {K : ℕ → Set ℂ} (S : Nst c N n t t' y y' K) :
    ∀ z ∈ Cen c N y, ((fun x : ℝ => Int.fract x) '' An (Rb c) z).Finite := by
  rintro _ ⟨k, h1, h2, i, rfl⟩
  refine ((Finset.range (n k)).finite_toSet.image fun j : ℕ => Int.fract (2 ^ j * t k)).subset
      ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, h3, ⟨l, hl⟩, -⟩ := (S.lv k h1 h2.le).rays (S.sat k h1 h2.le) hx
  exact ⟨j, by simpa using h3, by simp only; rw [hl, Int.fract_add_intCast]⟩

private lemma centers_disjoint_from_returning_petals {c : ℂ} {N : ℕ} {n : ℕ → ℕ}
    {t t' : ℕ → ℝ} {y y' : ℕ → ℂ} {K : ℕ → Set ℂ} {ι : Type*} {petal : ι → Set ℂ}
    (S : Nst c N n t t' y y' K) (hN : 1 ≤ N)
    (hreach : ∀ i z, z ∈ petal i → ∃ e, (f c)^[e] z ∈ K N) :
    ∀ z ∈ Cen c N y, ∀ i, z ∉ petal i := by
  let L := S.lv N hN le_rfl
  rintro _ ⟨k, h1, h2, l, rfl⟩ i hi
  obtain ⟨e, he⟩ := hreach i _ hi
  rw [iter_add] at he
  obtain ⟨α, Q⟩ := L.Q
  have h3 := he; rw [L.kf] at h3
  have L' := S.lv k h1 h2.le
  rcases L.dyn.closure_K L.A.C Q h3.1 (h3.2 0) with h4 | h4 | h4
  · exact S.no_orb h1 h2.le le_rfl _ (L.sub h4)
  · exact L'.orb_ne L (S.mono h2 le_rfl) 0 _ h4.symm
  · exact S.no_end h1 h2.le le_rfl _ (l := 0) L.hn h4

theorem nestEx : Nc.NestEx := fun c N n t t' ρ y C p q _ _ hp hm => by
  obtain ⟨y', K, S⟩ := exists_nst C
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := C.pos; omega⟩
  rw [Nat.add_sub_cancel] at hp
  have L := S.lv (M + 1) (by omega) le_rfl
  have T := exists_pet (C.po M (by omega)) (C.mem M (by omega)).1 (C.mem M (by omega)).2 L
  rw [congrArg (Kn c) hm]
  obtain ⟨A1, A2, A3, A4⟩ := nestAng c _ n t t' ρ y C
  have X := L.dyn
  have hn : 0 < n (M + 1) := L.hn
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hval : ∀ i : Pt p q, i.val < n (M + 1) := fun i => by rw [← hm]; exact ZMod.val_lt i
  set w := y (M + 1) with hw
  set m := n (M + 1) with hmd
  have hpm : ((m : ℕ) : ZMod p) = 0 := by rw [← hm]; push_cast; simp
  have hm1 : ((m - 1 : ℕ) : ZMod p) = -1 := by
    have : ((m - 1 + 1 : ℕ) : ZMod p) = 0 := by rw [Nat.sub_add_cancel hn]; exact hpm
    push_cast at this; exact eq_neg_of_add_eq_zero_left this
  have hwK : w ∈ K (M + 1) := L.I.ymem
  have hβ : (f c)^[m - 1] w ∈ Kn c m := by rw [L.kn]; exact mem_image_of_mem _ hwK
  -- the cusp of the petal `i`
  have ha : ∀ i : Pt p q, (f c)^[(fl i - 1).val] w = (f c)^[i.val] ((f c)^[m - 1] w) := fun i => by
    rw [iter_add, S.cast_iff hp, ZMod.natCast_zmod_val, fl_val]; push_cast; rw [hm1]; ring
  have ha_inj : ∀ j j' : ZMod p, (f c)^[(j - 1).val] w = (f c)^[(j' - 1).val] w → j = j' :=
      fun j j' h => by
    rw [S.cast_iff hp, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
    exact sub_left_injective h
  have hacyc : ∀ j : ZMod p, f c ((f c)^[(j - 1).val] w) = (f c)^[(j + 1 - 1).val] w := fun j => by
    rw [← Function.iterate_succ_apply' (f c), S.cast_iff hp]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hamem : ∀ i : Pt p q, (f c)^[(fl i - 1).val] w ∈ (f c)^[i.val] '' Kn c m :=
      fun i => by rw [ha]; exact mem_image_of_mem _ hβ
  -- the next petal
  have hvs : ∀ i : Pt p q, (i + 1).val = (i.val + 1) % m := fun i => by
    have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod (q * p)) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast]; exact congrArg _ hm
  have hsucc : ∀ i : Pt p q, (f c)^[(i + 1).val] '' Kn c m = f c '' ((f c)^[i.val] '' Kn c m) :=
      fun i => by
    rw [← image_comp, ← Function.iterate_succ']
    have h1 := hvs i
    rcases Nat.lt_or_ge (i.val + 1) m with h | h
    · rw [h1, Nat.mod_eq_of_lt h]
    · have h2 : i.val + 1 = m := by have := hval i; omega
      rw [h1, Nat.succ_eq_add_one, h2, Nat.mod_self, T.cyc, Function.iterate_zero, image_id]
  have hmeet : ∀ i j : Pt p q, i ≠ j → ∀ z ∈ (f c)^[i.val] '' Kn c m, z ∈ (f c)^[j.val]
      '' Kn c m → z = (f c)^[(fl i - 1).val] w ∧ z = (f c)^[(fl j - 1).val] w := fun i j hij z h1
      h2 => by
    rw [ha, ha]
    rcases lt_or_gt_of_ne (fun h => hij (ZMod.val_injective _ h) : i.val ≠ j.val) with h | h
    · exact T.meet _ _ h (hval j) z h1 h2
    · exact (T.meet _ _ h (hval i) z h2 h1).symm
  have hpre : ∀ i : Pt p q, f c ⁻¹' ((f c)^[(i + 1).val] '' Kn c m) = (f c)^[i.val]
      '' Kn c m ∪ {z | -z ∈ (f c)^[i.val] '' Kn c m} := fun i => by
    rw [hsucc]; ext z; constructor
    · rintro ⟨u, hu, e⟩
      rcases f_sq.1 e with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr hu
    · rintro (h | h)
      · exact ⟨z, h, rfl⟩
      · exact ⟨-z, h, f_neg z⟩
  have hw0 : ∀ i, (f c)^[i] w ≠ 0 := L.A.O.ne
  have hval0 : ∀ i : Pt p q, i ≠ 0 → 0 < i.val := fun i hi => Nat.pos_of_ne_zero fun h => hi
      ((ZMod.val_eq_zero i).1 h)
  have hinj : ∀ i : Pt p q, i ≠ 0 → InjOn (f c) ((f c)^[i.val] '' Kn c m) := fun i hi => T.inj_f
      (hval0 i hi) (hval i)
  have h0K : (0 : ℂ) ∈ (f c)^[(0 : Pt p q).val] '' Kn c m :=
    by rw [ZMod.val_zero, Function.iterate_zero, image_id]; exact T.zero
  have h0n : ∀ i : Pt p q, i ≠ 0 → (0 : ℂ) ∉ (f c)^[i.val] '' Kn c m := fun i hi h => hw0 _ (hmeet
      i 0 hi 0 h h0K).1.symm
  -- a petal reaches `K`
  have hreach : ∀ (i : Pt p q) (z : ℂ), z ∈ (f c)^[i.val] '' Kn c m → ∃ e, (f c)^[e] z ∈ K (M + 1)
      := by
    rintro i _ ⟨u, hu, rfl⟩
    refine ⟨m - i.val + 1, ?_⟩
    rw [iter_add, show m - i.val + 1 + i.val = 1 + m by have := hval i; omega, ← iter_add, ← T.img]
    exact ⟨_, by have := mem_image_of_mem (f c)^[m] hu; rwa [T.cyc] at this, rfl⟩
  have hang : ∀ (i : Pt p q), Ld (Rb c) (2 ^ (i.val + (m - 1)) * t (M + 1)) ((f c)^[(fl i -
      1).val] w) := fun i => by
    rw [ha, iter_add]; exact L.ld_u _
  have hz_off := centers_disjoint_from_returning_petals S (by omega) hreach
  -- centers: injectivity
  have hz_inj := centers_injective S
  have hz_map : MapsTo (f c) (Cen c (M + 1) y) (Cen c (M + 1) y) := by
    rintro _ ⟨k, h1, h2, i, rfl⟩
    exact ⟨k, h1, h2, i + 1, (Function.iterate_succ_apply' _ _ _).symm⟩
  have hz_ne : ∀ z ∈ Cen c (M + 1) y, z ≠ 0 := by
    rintro _ ⟨k, h1, h2, i, rfl⟩; exact (S.lv k h1 h2.le).A.O.ne i
  have hall : ∀ x (j : ZMod p), Ld (Rb c) x ((f c)^[(j - 1).val] w) → ∃ i : Pt p q, fl i =
      j ∧ ∃ k : ℤ, x = 2 ^ (i.val + (m - 1)) * t (M + 1) + k := fun x j hx => by
    obtain ⟨j', -, ⟨k, hk⟩, h2⟩ := L.rays (S.sat _ (by omega) le_rfl) hx
    have hv : ((j' + 1 : ℕ) : Pt p q).val = (j' + 1) % m := by rw [ZMod.val_natCast, hm]
    refine ⟨((j' + 1 : ℕ) : ZMod (q * p)), ha_inj _ _ ?_, ?_⟩
    · rw [← h2, S.cast_iff hp, ZMod.natCast_zmod_val, fl_natCast]; push_cast; ring
    · obtain ⟨k', hk'⟩ := pow_eq_mod L.A.C.perAng (i := j') (j := ((j' + 1 : ℕ) : Pt p q).val + (m
        - 1)) (by
        rw [hv, Nat.mod_add_mod, show j' + 1 + (m - 1) = j' + m by omega, Nat.add_mod_right])
      exact ⟨k' + k, by rw [hk, hk']; push_cast; ring⟩
  refine ⟨fun i => 2 ^ (i.val + (m - 1)) * t (M + 1), ?_⟩
  exact {
    dyn := ⟨_, X⟩
    cpt := fun i => T.cpt_i _
    conn := fun i => T.conn_i _
    sub := fun i => by
      rintro _ ⟨z, hz, rfl⟩
      rw [L.kn] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      exact X.mem_iter (X.mem_iter (L.I.sub hu) _) _
    crit := h0K
    pre := hpre
    sym := fun z hz => by
      simp only [ZMod.val_zero, Function.iterate_zero, image_id] at hz ⊢; exact T.neg hz
    touch := fun i j hij h => by
      refine Subset.antisymm (fun z hz => (hmeet i j hij z hz.1 hz.2).1) ?_
      rintro _ rfl
      exact ⟨hamem i, by have := hamem j; rwa [← h] at this⟩
    disj := fun i j h => disjoint_left.2 fun z h1 h2 => by
      obtain ⟨h3, h4⟩ := hmeet i j (fun e => h (by rw [e])) z h1 h2
      exact h (ha_inj _ _ (h3.symm.trans h4))
    mem := hamem
    fan := opposite_petals_intersection hpre hmeet hinj h0n
      (fun j => hw0 (j - 1).val) hamem ha_inj hacyc
    cut := fun i => by
      simp only [ha]; exact T.cut_i hn L.kn hwK L.fix (hval i)
    cyc := hacyc
    land := hang
    dbl := fun i => by
      have h1 : ((i + 1).val + (m - 1)) % m = (i.val + (m - 1) + 1) % m := by
        rw [hvs, Nat.mod_add_mod]; congr 1; ring
      obtain ⟨k, hk⟩ := pow_eq_mod L.A.C.perAng h1
      exact ⟨k, by rw [hk, pow_succ]; ring⟩
    ang_inj := fun i j k h => by
      have h1 := pow_inj hn L.A.C.perAng h
      have h2 : i.val % m = j.val % m := Nat.ModEq.add_right_cancel' (m - 1) h1
      rw [Nat.mod_eq_of_lt (hval i), Nat.mod_eq_of_lt (hval j)] at h2
      exact ZMod.val_injective _ h2
    sur := L.A.sur
    full := fun i => T.full_i (hval i)
    all := hall
    z_fin := centers_finite S
    z_sub := by rintro _ ⟨k, h1, h2, i, rfl⟩; exact S.y_fill h1 h2.le i
    z_map := hz_map
    z_off := hz_off
    z_ang := center_landing_angles_finite S
    z_one := center_ray_preimages S X hz_inj hz_ne
    sepF := fun i j hij => A2 _ _ fun h => hij (ha_inj i j h)
    sepZ := fun z hz z' hz' h => by
      obtain ⟨l, hl⟩ := A3 z hz z' hz' h
      refine ⟨(l : ZMod p) + 1, ?_⟩
      have e : (f c)^[((l : ZMod p) + 1 - 1).val] w = (f c)^[l] w :=
          by rw [S.cast_iff hp, ZMod.natCast_zmod_val]; ring
      rw [e]; exact hl
    char := fun h2 => by
      have hM : M ≠ 0 := by rintro rfl; rw [S.zero] at hp; omega
      obtain ⟨h3, h4⟩ := A4 (by omega)
      rw [Nat.add_sub_cancel] at h3 h4
      have L' := S.lv M (by omega) (by omega)
      refine ⟨y M, ⟨M, by omega, by omega, 0, rfl⟩, t M, t' M, L'.A.C.land, L'.A.C.land',
          L'.A.C.lt, by linarith [L'.A.C.pos, L'.A.C.lt_one], ?_, h4⟩
      have e : (f c)^[((1 : ZMod p) - 1).val] w = w := by rw [sub_self, ZMod.val_zero]; rfl
      rw [e]; exact h3
    one := fun h => by
      have hM : M = 0 := by
        by_contra h0
        have h1 : n 0 < n M := S.mono (Nat.pos_of_ne_zero h0) (by omega)
        rw [S.zero] at h1; omega
      subst hM
      exact eq_empty_of_forall_notMem fun z ⟨k, h1, h2, _⟩ => by omega
    sect := fun i j hij e z hz hne u hu hne' h => by
      -- the strip of the petal `i`
      have hs : ∀ i : Pt p q, (i.val + (m - 1)) % m < m ∧ (f c)^[(i.val + (m - 1)) % m] w =
          (f c)^[(fl i - 1).val] w ∧ (f c)^[i.val] '' Kn c m = (f c)^[(i.val + (m - 1)) % m]
          '' K (M + 1) := fun i => by
        have h1 := hval i
        refine ⟨Nat.mod_lt _ hn, ?_, ?_⟩
        · have h3 : Function.IsPeriodicPt (f c) m w := L.fix
          rw [h3.iterate_mod_apply, ha, iter_add]
        · rcases Nat.eq_zero_or_pos i.val with h0 | h0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Function.iterate_zero,
              image_id]; exact L.kn
          · rw [show i.val + (m - 1) = i.val - 1 + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), ← T.succ, Nat.sub_add_cancel h0]
      obtain ⟨a1, a2, a3⟩ := hs i
      obtain ⟨b1, b2, b3⟩ := hs j
      rw [a3] at hz; rw [b3] at hu
      refine L.sect a1 b1 (fun h => hij ?_) (by rw [a2, b2, e]) hz (by rw [a2]; exact hne)
          hu (by rw [a2]; exact hne') isPreconnected_connectedComponentIn
          (mem_connectedComponentIn ?_) h fun θ hθ => ?_
      · have h2 : i.val % m = j.val % m := Nat.ModEq.add_right_cancel' (m - 1) h
        rw [Nat.mod_eq_of_lt (hval i), Nat.mod_eq_of_lt (hval j)] at h2
        exact ZMod.val_injective _ h2
      · by_contra h0
        rw [connectedComponentIn_eq_empty h0] at h; exact h
      · rw [a2] at hθ ⊢
        obtain ⟨l, hl, k, rfl⟩ := hall θ _ hθ
        rw [X.ry_add]
        exact disjoint_left.2 fun v hv hv' => connectedComponentIn_subset _ _ hv (mem_iUnion₂.2
            ⟨l, hl, hv'⟩) }

end MLC.Rg
