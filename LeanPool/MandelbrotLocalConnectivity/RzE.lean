/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RzD

/-! # `Re.Deliver`, V: accesses in the first part of a sector; the paths `dd'` in the sheets

* `exists_fst`: for each level a number `fs N` so that the access `κ + n (N + 1) * fs N` of the
  level `N + 1` comes along the FIRST ray of the petal `κ` (`pr = κ`). The access `κ` itself need
  not: for the sector `(5/7, 6/7)` of the limb `2/3` the ray `5/7` is in the last part of `(0,
  1)`;
* `dd'_form`: `dd'` is `f^(k-1)` of a path in the sheet `Bus.shd`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Pt MLC.Rg MLC.Bus
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.PBw (Lnd cat Pth)
open MLC.Prim (fill)
open MLC.Re (rev far i0 i1 Orb pt)

noncomputable section
namespace MLC.Rz

/-- the orbit of a deeper angle meets the first part of the sector -/
theorem deep_first {n m : ℕ} {t t' s s' : ℝ} (hn : 1 ≤ n) (h1 : t' - t < 1)
    (hp : ∃ z : ℤ, 2 ^ n * t' = t' + z) (D : Tn.Deep n t t' m s s') :
    ∃ (i : ℕ) (k : ℤ), 2 ^ (n * i) * s + k ∈ Ioo t (t + (t' - t) / 2 ^ n) :=
  by
  by_contra! hno
  have hlt : t < t' := D.mem.1.trans D.mem.2
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  choose k hk using fun i => (D.arc i)
  have hk : ∀ i, 2 ^ (n * i) * s + k i ∈ Ioo (t' - (t' - t) / 2 ^ n) t' := fun i =>
    (hk i).resolve_left (hno i _)
  obtain ⟨z, hz⟩ := hp
  set u : ℕ → ℝ := fun i => t' - (2 ^ (n * i) * s + k i) with hu
  have u1 : ∀ i, 0 < u i ∧ 2 ^ n * u i < t' - t := fun i =>
    by
    have := hk i
    refine ⟨sub_pos.2 this.2, ?_⟩
    have h3 : u i < (t' - t) / 2 ^ n := by simp only [hu]; linarith [this.1]
    rwa [lt_div_iff₀ h2, mul_comm] at h3
  have hs : ∀ i, u (i + 1) = 2 ^ n * u i := fun i =>
    by
    have e : 2 ^ n * u i - u (i + 1) = ((z - 2 ^ n * k i + k (i + 1) : ℤ) : ℝ) := by
      simp only [hu]; push_cast; rw [mul_add n i 1, mul_one, pow_add]; linear_combination hz
    have a1 := u1 i; have a2 := u1 (i + 1)
    have a3 : u (i + 1) < 1 :=
      by
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      nlinarith [a2.1, a2.2]
    have a4 : 0 < 2 ^ n * u i := mul_pos h2 a1.1
    have b1 : (-1 : ℝ) < ((z - 2 ^ n * k i + k (i + 1) : ℤ) : ℝ) := by rw [← e]; linarith
    have b2 : ((z - 2 ^ n * k i + k (i + 1) : ℤ) : ℝ) < 1 := by
      rw [← e]
      linarith [a2.1, a1.2]
    have b3 : z - 2 ^ n * k i + k (i + 1) = 0 := by
      have c1 : (-1 : ℤ) < z - 2 ^ n * k i + k (i + 1) := by exact_mod_cast b1
      have c2 : z - 2 ^ n * k i + k (i + 1) < (1 : ℤ) := by exact_mod_cast b2
      omega
    rw [b3] at e; push_cast at e; linarith
  have hge : ∀ i, 2 ^ i * u 0 ≤ u i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hs, pow_succ]
      have : (2 : ℝ) ≤ 2 ^ n := by
        calc
          (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
      nlinarith [(u1 i).1, mul_nonneg (sub_nonneg.2 this) (u1 i).1.le]
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / u 0) (one_lt_two : (1 : ℝ) < 2)
  have h3 := hge i
  rw [div_lt_iff₀ (u1 0).1] at hi
  have h4 := u1 i
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  nlinarith [h4.1, h4.2]

section acc
variable {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {Kf : ℕ → Set ℂ}
  {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} (C : ∀ N, 1 ≤ N → Chain c N n t t' ρ y)
  (L : Lvs c n t t' ρ y y' Kf) (A : Acc n t t' pr τ e x a)
include C L A

theorem fst_one (N : ℕ) : ∃ (i : ℕ) (X : ℝ), (0 < X ∧ X < w₁ n N t t') ∧ ∀ κ ∈ Icc 1 (n (N + 1)),
    κ + n (N + 1) * i ∈ Icc 1 (n (N + 2)) ∧ ptl (n (N + 1)) (κ + n (N + 1) * i) =
    κ ∧ pr N (κ + n (N + 1) * i) = κ ∧ τ N (κ + n (N + 1) * i) = t (N + 1) ∧ e N (κ + n (N + 1)
    * i) = 1 ∧ x N (κ + n (N + 1) * i) = X := by
  have C2 := C (N + 2) (by omega)
  have C3 := C (N + 3) (by omega)
  have L₁ := L.lv (N + 1) (by omega)
  have L₂ := L.lv (N + 2) (by omega)
  have hn : 1 ≤ n (N + 1) := L₁.hn
  have hw : t (N + 1) < t' (N + 1) ∧ t' (N + 1) - t (N + 1) < 1 := ⟨L₁.A.C.lt, by linarith
      [L₁.A.C.pos, L₁.A.C.lt_one]⟩
  obtain ⟨q₂, hq⟩ : ∃ q₂, n (N + 2) = n (N + 1) * q₂ := (C3.lt (N + 1) (by omega)).2
  have q0 : 0 < q₂ := Nat.pos_of_ne_zero fun h => by have := L₂.hn; rw [hq, h] at this; omega
  obtain ⟨i₀, k₀, h0⟩ := deep_first hn hw.2 L₁.A.C.per' (L₁.isDeep L₂ (L.lt (N + 1)))
  obtain ⟨z₁, hz₁⟩ := pow_ang (t_per (N := N + 1) C3) (a := n (N + 1) * i₀) (b := n (N + 1)
      * (i₀ % q₂)) (by
    rw [show n (N + 1 + 1) = n (N + 1) * q₂ from hq]; exact Nat.ModEq.mul_left' _ (Nat.mod_modEq _
        _).symm)
  have hi : i₀ % q₂ < q₂ := Nat.mod_lt _ q0
  generalize i₀ % q₂ = i at hi hz₁
  rw [show N + 1 + 1 = N + 2 from rfl] at hz₁
  rw [hz₁] at h0
  set X := 2 ^ (n (N + 1) * i) * t (N + 2) + (z₁ + k₀) - t (N + 1) with hX
  have X0 : 0 < X ∧ X < (t' (N + 1) - t (N + 1)) / 2 ^ n (N + 1) := ⟨by linarith [h0.1],
      by linarith [h0.2]⟩
  refine ⟨i, X, X0, fun κ hκ => ?_⟩
  have hl : κ + n (N + 1) * i ∈ Icc 1 (n (N + 2)) := ⟨by have := hκ.1; omega, by
    have h1 := hκ.2
    calc κ + n (N + 1) * i ≤ n (N + 1) * (i + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ _ := by rw [hq]; exact Nat.mul_le_mul_left _ hi⟩
  have hp : ptl (n (N + 1)) (κ + n (N + 1) * i) = κ := by
    rw [ptl, show κ + n (N + 1) * i - 1 = κ - 1 + n (N + 1) * i by have := hκ.1; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hκ.1; have := hκ.2; omega)]
    have := hκ.1; omega
  generalize hlam : κ + n (N + 1) * i = lam at hl hp
  obtain ⟨x0, x1⟩ := A.dist N lam hl
  obtain ⟨z₂, h2⟩ := A.base N lam hl
  obtain ⟨z₃, h3⟩ := A.eq (N + 1) lam hl
  have h4 := A.next N lam hl
  rw [hp] at h2 h4
  -- the two descriptions of the access
  have key : 2 ^ (κ - 1) * (τ N lam + e N lam * x N lam) = 2 ^ (κ - 1) * (t (N + 1) + X)
      + ((z₃ - z₂ - 2 ^ (κ - 1) * (z₁ + k₀) : ℤ) : ℝ) := by
    have h5 : (2 : ℝ) ^ (lam - 1) = 2 ^ (κ - 1) * 2 ^ (n (N + 1) * i) :=
        by rw [← pow_add]; congr 1; have := hκ.1; omega
    rw [show N + 1 + 1 = N + 2 from rfl] at h3
    push_cast; rw [hX]; linear_combination h3 - h2 - h4 + t (N + 2) * h5
  have hh : (0 : ℝ) < 1 := one_pos
  have p2 : Rb c (t (N + 1) + X) 1 ∈ Sec' (Rb c) (n (N + 1)) (y (N + 1)) (y' (N + 1)) (t (N + 1))
      (t' (N + 1)) := by
    have := L₁.near (i := 0) X0.1 (by rw [pow_zero, one_mul]; exact X0.2) hh
    simpa [Sp] using this
  -- `f^(κ-1)` is injective on the sector
  have uq : ∀ θ, Rb c θ 1 ∈ Sec' (Rb c) (n (N + 1)) (y (N + 1)) (y' (N + 1)) (t (N + 1))
      (t' (N + 1)) → θ = τ N lam + e N lam * x N lam → ∃ z : ℤ, t (N + 1) + X = θ + z :=
      fun θ p1 hθ => by
    obtain ⟨Φ, b, ε, Nn, Z⟩ := L₁.X
    have h6 := Z.inj_i (i := κ - 1) (by have := hκ.1; have := hκ.2; omega) (subset_closure p1)
        (subset_closure p2) (by
      rw [L₁.dyn.step_iter _ _ _ hh, L₁.dyn.step_iter _ _ _ hh, hθ, key, L₁.dyn.add _ _ (by
          positivity)])
    exact ((L₁.dyn.inj _ _ _ _ hh hh).1 h6).2
  have h7 : (t' (N + 1) - t (N + 1)) / 2 ^ n (N + 1) ≤ (t' (N + 1) - t (N + 1)) / 2 := by
    refine div_le_div_of_nonneg_left (by linarith) two_pos ?_
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ _ := pow_le_pow_right₀ one_le_two hn
  have h8 : x N lam < (t' (N + 1) - t (N + 1)) / 2 ^ n (N + 1) := x1
  have hd : τ N lam = t (N + 1) ∧ e N lam = 1 := by
    rcases A.dir N lam hl with h | ⟨h, h'⟩
    · exact h
    exfalso
    obtain ⟨z, hz⟩ := uq (t' (N + 1) - x N lam) (by
      have := L₁.near' (i := 0) x0 (by rw [pow_zero, one_mul]; exact x1) hh
      simpa [Sp] using this) (by rw [h, h']; ring)
    have b1 : (-1 : ℝ) < z := by linarith [X0.1]
    have b2 : (z : ℝ) < 0 := by linarith [X0.2]
    have c1 : (-1 : ℤ) < z := by exact_mod_cast b1
    have c2 : z < (0 : ℤ) := by exact_mod_cast b2
    omega
  have hxX : x N lam = X := by
    obtain ⟨z, hz⟩ := uq (t (N + 1) + x N lam) (by
      have := L₁.near (i := 0) x0 (by rw [pow_zero, one_mul]; exact x1) hh
      simpa [Sp] using this) (by rw [hd.1, hd.2]; ring)
    have b1 : (-1 : ℝ) < z := by linarith [X0.1]
    have b2 : (z : ℝ) < 1 := by linarith [X0.2]
    have c1 : (-1 : ℤ) < z := by exact_mod_cast b1
    have c2 : z < (1 : ℤ) := by exact_mod_cast b2
    have c3 : z = 0 := by omega
    rw [c3] at hz; push_cast at hz; linarith
  refine ⟨hl, hp, ?_, hd.1, hd.2, hxX⟩
  have hm := (A.mem N lam hl).1
  obtain ⟨z₄, h9⟩ := A.eq N _ hm
  rw [hd.1, h9] at h2
  have h10 := pow_inj (k := z₂ - z₄) hn L₁.A.C.perAng (show 2 ^ (pr N lam - 1) * t (N + 1) =
      2 ^ (κ - 1) * t (N + 1) + ((z₂ - z₄ : ℤ) : ℝ) by push_cast; linarith)
  rw [Nat.mod_eq_of_lt (by have := hm.1; have := hm.2; omega), Nat.mod_eq_of_lt (by
      have := hκ.1; have := hκ.2; omega)] at h10
  have := hm.1; have := hκ.1; omega

/-- **an access along the first ray, for each petal** -/
theorem exists_fst :
    ∃ (fs : ℕ → ℕ) (xs : ℕ → ℝ),
      ∀ N,
        (0 < xs N ∧ xs N < w₁ n N t t') ∧
          ∀ κ ∈ Icc 1 (n (N + 1)),
            κ + n (N + 1) * fs N ∈ Icc 1 (n (N + 2)) ∧
              ptl (n (N + 1)) (κ + n (N + 1) * fs N) = κ ∧
                pr N (κ + n (N + 1) * fs N) = κ ∧
                  τ N (κ + n (N + 1) * fs N) = t (N + 1) ∧
                    e N (κ + n (N + 1) * fs N) = 1 ∧ x N (κ + n (N + 1) * fs N) = xs N :=
  by
  choose fs xs h using fst_one C L A
  exact ⟨fs, xs, h⟩

/-- the parameter in the sheet -/
def zX (X s : ℝ) : ℝ := X * max 0 (min 1 (4 * s - 2))
/-- The vertical coordinate of the path through the rectangle. -/
def zV (H s : ℝ) : ℝ := H / 2 * min (min (2 * s) 1) (4 - 4 * s)

omit C L A in
lemma z_kr {w H X s : ℝ} (hH : 0 < H) (hX : X ∈ Ico 0 w) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((zX X s : ℝ) : ℂ) + (zV H s : ℝ) * I ∈ Kr w H :=
  by
  have h1 : 0 ≤ max 0 (min 1 (4 * s - 2)) := le_max_left _ _
  have h2 : max 0 (min 1 (4 * s - 2)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h3 : 0 < min (min (2 * s) 1) (4 - 4 * s) :=
    lt_min (lt_min (by linarith [hs.1]) one_pos) (by linarith [hs.2])
  have h4 : min (min (2 * s) 1) (4 - 4 * s) ≤ 1 :=
    (min_le_left _ _).trans (min_le_right _ _)
  exact
    kr_mem ⟨mul_nonneg hX.1 h1, by unfold zX; nlinarith [hX.1, hX.2]⟩
      ⟨mul_pos (half_pos hH) h3, by unfold zV; nlinarith⟩

omit C in
/-- **`dd'` in the sheet** -/
theorem dd'_form {N lam : ℕ} (h : lam ∈ Icc 1 (n (N + 2))) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    dd' c n y pr a N lam s =
      (f c)^[ptl (n (N + 1)) lam - 1]
        (shd c (τ N lam) (e N lam) ((zX (x N lam) s : ℝ) + (zV (H₁ n N) s : ℝ) * I)) :=
  by
  have X := (L.lv 1 le_rfl).dyn
  have hH : 0 < H₁ n N := H₁_pos
  obtain ⟨z, hz⟩ := A.base N lam h
  have hx := A.next N lam h
  set k := ptl (n (N + 1)) lam - 1
  have hv : 0 < zV (H₁ n N) s :=
    mul_pos (half_pos hH)
      (lt_min (lt_min (by linarith [hs.1]) one_pos) (by linarith [hs.2]))
  rw [shd_at, X.step_iter _ _ _ hv]
    -- the angle
  have ea :
    ∀ v, 2 ^ k * (τ N lam + e N lam * v) + z = a N (pr N lam) + 2 ^ k * (e N lam * v) :=
    fun v => by rw [hz]; ring
  rw [← X.add _ z (by positivity), ea]
  have eh : hh n N lam = 2 ^ k * (H₁ n N / 2) := rfl
  have hh0 := hh_pos (n := n) N lam
  simp only [dd', PBw.cat, rev, dn]
  split_ifs with b b'
  · have e1 : zX (x N lam) s = 0 := by
      rw [zX, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
    have e2 : zV (H₁ n N) s = H₁ n N / 2 * (2 * s) := by
      rw [zV, min_eq_left (by linarith : 2 * s ≤ 1), min_eq_left (by linarith)]
    rw [e1, e2, rl_pos (mul_pos (by linarith [hs.1]) hh0), eh]; congr 1 <;> ring
  · have e1 : zX (x N lam) s = x N lam * (4 * s - 2) := by
      rw [zX, min_eq_right (by linarith), max_eq_right (by linarith)]
    have e2 : zV (H₁ n N) s = H₁ n N / 2 := by
      rw [zV, min_eq_right (by linarith : (1 : ℝ) ≤ 2 * s), min_eq_left (by linarith),
        mul_one]
    rw [e1, e2]; simp only [sgm, far, hx, eh]; congr 1 <;> ring
  · have e1 : zX (x N lam) s = x N lam := by
      rw [zX, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    have e2 : zV (H₁ n N) s = H₁ n N / 2 * (4 - 4 * s) := by
      rw [zV, min_eq_right (by linarith : (1 : ℝ) ≤ 2 * s), min_eq_right (by linarith)]
    rw [e1, e2, rl_pos (mul_pos (by linarith [hs.2]) hh0), hx, eh]; congr 1; ring

end acc
end MLC.Rz
