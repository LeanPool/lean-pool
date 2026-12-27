/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StarRotA

/-!
# Sectors at a repelling fixed point: the dynamics

`Dyn r K P g`: a map `P` that doubles the angles and the potentials of the external rays `r`. For
a fixed point `y` of `P^n` at which `P^n` is injective:
* `Dyn.local_fixed`: if `u` near `y` and `P^n(u)` lie in one sector of the star at `y`, one ray at
  `y` is fixed by `P^n`;
* `Dyn.order`: `P` keeps the cyclic order of the rays that land at one point;
* `Dyn.rot`: then all rays at `y` are fixed.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.StarRot

/--
a map that doubles the angles and the potentials of the external rays outside `K`; `g` is the
potential
-/
structure Dyn (r : ℝ → ℝ → ℂ) (K : Set ℂ) (P : ℂ → ℂ) (g : ℂ → ℝ) : Prop extends
    Ex r K where
  step : ∀ θ t, 0 < t → P (r θ t) = r (2 * θ) (2 * t)
  neg : ∀ θ t, 0 < t → r (θ + 1 / 2) t = -r θ t
  Pc : Continuous P
  gc : Continuous g
  gr : ∀ θ t, 0 < t → g (r θ t) = t
  gK : ∀ w ∈ K, g w = 0
  PK : ∀ w ∈ K, P w ∈ K
  nK : ∀ w ∈ K, -w ∈ K

namespace Dyn
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g) {y : ℂ} {n : ℕ}
include X

lemma step_iter (j : ℕ) (θ t : ℝ) (ht : 0 < t) : P^[j] (r θ t) = r (2 ^ j * θ) (2 ^ j * t) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, X.step _ _ (by positivity)]; congr 1 <;> ring

lemma ld_step {θ : ℝ} (h : Ld r θ y) : Ld r (2 * θ) (P y) := by
  have h1 : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => t / 2) (𝓝 0) (𝓝 (0 / 2)) := (continuous_id.div_const 2).tendsto 0
      rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using half_pos (mem_Ioi.1 ht)
  refine Tendsto.congr' ?_ (((X.Pc.tendsto y).comp h).comp h1)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := X.step θ (t / 2) (half_pos (mem_Ioi.1 ht))
  simp only [Function.comp]; rw [this]; congr 1; ring

lemma ld_iter {θ : ℝ} (h : Ld r θ y) (j : ℕ) : Ld r (2 ^ j * θ) (P^[j] y) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Function.iterate_succ_apply']; have := X.ld_step ih; rwa [← mul_assoc,
      ← pow_succ'] at this

lemma ld_neg {θ : ℝ} (h : Ld r θ y) : Ld r (θ + 1 / 2) (-y) := by
  refine Tendsto.congr' ?_ (Tendsto.neg h)
  filter_upwards [self_mem_nhdsWithin] with t ht using (X.neg θ t ht).symm

omit X in
lemma ld_unique {θ : ℝ} {y' : ℂ} (h : Ld r θ y) (h' : Ld r θ y') : y = y' :=
  tendsto_nhds_unique h h'

lemma mem_iter (h : y ∈ K) (j : ℕ) : P^[j] y ∈ K := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact X.PK _ ih

lemma ray_ne (hy : y ∈ K) (θ t : ℝ) (ht : 0 < t) : r θ t ≠ y := fun h => X.esc θ t ht (h ▸ hy)

/-- rays that land at different points of `K` are disjoint -/
lemma ry_disj {θ θ' : ℝ} {y' : ℂ} (hy : y ∈ K) (hy' : y' ∈ K) (h : Ld r θ y)
    (h' : Ld r θ' y') (hne : y ≠ y') : Disjoint (ry r y θ) (ry r y' θ') :=
  by
  refine disjoint_left.2 ?_
  rintro z (rfl | ⟨t, ht, rfl⟩) (h2 | ⟨t', ht', h2⟩)
  · exact hne h2
  · exact X.ray_ne hy θ' t' ht' h2
  · exact X.ray_ne hy' θ t ht h2
  · obtain ⟨-, k, hk⟩ := (X.inj _ _ _ _ ht' ht).1 h2
    exact hne (ld_unique h (by rw [hk]; exact X.ld_add k h'))

/--
Rays at `y` and at `-y` do not cross: three rays at `y ≠ 0` do not have all their gaps shorter
than half a turn.
-/
lemma gaps (hJ : Fib.Janiszewski) (hy : y ∈ K) (h0 : y ≠ 0) {α β γ : ℝ} (ha : Ld r α y)
    (hb : Ld r β y) (hc : Ld r γ y) (h1 : β < α + 1 / 2) (h2 : γ < β + 1 / 2)
    (h3 : α + 1 / 2 < γ) (_ : α < β) : False :=
  by
  have hne : y ≠ -y := fun h =>
    h0
      (by
        have h4 : (2 : ℂ) * y = 0 := by linear_combination h
        exact (mul_eq_zero.1 h4).resolve_left two_ne_zero)
  have hn := X.nK y hy
  have ha' := X.ld_neg ha; have hb' := X.ld_neg hb
  have one_pos' : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 one_pos
  refine
    X.sep hJ (A := β) (B := γ) (α := α + 1 / 2) (β := β + 1 / 2) (s := 1) (s' := 1) hb hc
      (X.ray_ne hy) (by linarith) (by linarith) ⟨h1, h3⟩ ⟨h2, by linarith⟩ one_pos one_pos
      (C := ry r (-y) (α + 1 / 2) ∪ ry r (-y) (β + 1 / 2))
      (IsPreconnected.union (-y) (Or.inl rfl) (Or.inl rfl) (X.ry_conn ha') (X.ry_conn hb'))
      (Or.inl (Or.inr ⟨1, one_pos', rfl⟩)) (Or.inr (Or.inr ⟨1, one_pos', rfl⟩)) ?_
  rintro z (hz | hz) (hz' | hz')
  exacts [disjoint_left.1 (X.ry_disj hy hn hb ha' hne) hz' hz,
    disjoint_left.1 (X.ry_disj hy hn hc ha' hne) hz' hz,
    disjoint_left.1 (X.ry_disj hy hn hb hb' hne) hz' hz,
    disjoint_left.1 (X.ry_disj hy hn hc hb' hne) hz' hz]

/-- **`P` keeps the cyclic order of the rays at `y ≠ 0`.** -/
theorem order (hJ : Fib.Janiszewski) (hy : y ∈ K) (h0 : y ≠ 0) {α β γ : ℝ} (ha : Ld r α y)
    (hb : Ld r β y) (hc : Ld r γ y) (h : Int.fract (β - α) < Int.fract (γ - α)) :
    Int.fract (2 * β - 2 * α) < Int.fract (2 * γ - 2 * α) :=
  by
  have hne : y ≠ -y := fun h =>
    h0
      (by
        have h4 : (2 : ℂ) * y = 0 := by linear_combination h
        exact (mul_eq_zero.1 h4).resolve_left two_ne_zero)
        -- no two rays at `y` differ by half a turn
  have half : ∀ θ θ', Ld r θ y → Ld r θ' y → θ' ≠ θ + 1 / 2 := fun θ θ' h h' e =>
    hne (ld_unique h' (e ▸ X.ld_neg h))
  set x := Int.fract (β - α) with hx
  set z := Int.fract (γ - α) with hz
  have hb' : Ld r (α + x) y := by
    have := X.ld_add (-⌊β - α⌋) hb
    rwa [show β + ((-⌊β - α⌋ : ℤ) : ℝ) = α + x by rw [hx, Int.fract]; push_cast; ring] at this
  have hc' : Ld r (α + z) y := by
    have := X.ld_add (-⌊γ - α⌋) hc
    rwa [show γ + ((-⌊γ - α⌋ : ℤ) : ℝ) = α + z by rw [hz, Int.fract]; push_cast; ring] at
      this
  have x0 : 0 ≤ x := Int.fract_nonneg _
  have z1 : z < 1 := Int.fract_lt_one _
  have ex : Int.fract (2 * β - 2 * α) = Int.fract (2 * x) := by
    rw [show 2 * β - 2 * α = 2 * x + ((2 * ⌊β - α⌋ : ℤ) : ℝ) by
        rw [hx, Int.fract]
        push_cast
        ring,
      Int.fract_add_intCast]
  have ez : Int.fract (2 * γ - 2 * α) = Int.fract (2 * z) := by
    rw [show 2 * γ - 2 * α = 2 * z + ((2 * ⌊γ - α⌋ : ℤ) : ℝ) by
        rw [hz, Int.fract]
        push_cast
        ring,
      Int.fract_add_intCast]
  have lo : ∀ v : ℝ, 0 ≤ v → v < 1 / 2 → Int.fract (2 * v) = 2 * v := fun v h1 h2 =>
    Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have hi : ∀ v : ℝ, 1 / 2 ≤ v → v < 1 → Int.fract (2 * v) = 2 * v - 1 := fun v h1 h2 => by
    rw [← Int.fract_sub_one]; exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  rw [ex, ez]
  rcases lt_or_ge z (1 / 2) with h1 | h1
  · rw [lo x x0 (h.trans h1), lo z (x0.trans h.le) h1]; linarith
  · rw [hi z h1 z1]
    rcases le_or_gt (1 / 2) x with h2 | h2
    · rw [hi x h2 (h.trans z1)]; linarith
    · rw [lo x x0 h2]
      have h3 : z ≠ 1 / 2 := fun e => half _ _ ha hc' (by rw [e])
      have h4 : 1 / 2 < z := lt_of_le_of_ne h1 h3.symm
      rcases x0.eq_or_lt with h5 | h5
      · rw [← h5]; linarith
      · by_contra! h6
        have h7 : z ≠ x + 1 / 2 := fun e => half _ _ hb' hc' (by rw [e]; ring)
        have h8 : z < x + 1 / 2 := lt_of_le_of_ne (by linarith) h7
        exact
          X.gaps hJ hy h0 ha hb' hc' (by linarith) (by linarith) (by linarith) (by linarith)

theorem order_iter (hJ : Fib.Janiszewski) (hy : y ∈ K) {m : ℕ} (h0 : ∀ j < m, P^[j] y ≠ 0)
    {α β γ : ℝ} (ha : Ld r α y) (hb : Ld r β y) (hc : Ld r γ y)
    (h : Int.fract (β - α) < Int.fract (γ - α)) :
    Int.fract (2 ^ m * β - 2 ^ m * α) < Int.fract (2 ^ m * γ - 2 ^ m * α) := by
  induction m with
  | zero => simpa using h
  | succ m
    ih =>
    have :=
      X.order hJ (X.mem_iter hy m) (h0 m (Nat.lt_succ_self m)) (X.ld_iter ha m)
        (X.ld_iter hb m) (X.ld_iter hc m)
        (ih fun j hj => h0 j (hj.trans (Nat.lt_succ_self m)))
    simpa only [← mul_assoc, ← pow_succ'] using this

/-- **If one ray at `y` is fixed by `P^n`, and all are periodic, then all are fixed.** -/
theorem all_fixed (hJ : Fib.Janiszewski) (hy : y ∈ K) (hn : P^[n] y = y) (h0 : ∀ j < n, P^[j]
    y ≠ 0) (hper : ∀ θ, Ld r θ y → ∃ m : ℕ, 0 < m ∧ ∃ a : ℤ, 2 ^ m * θ - θ = a)
    {α : ℝ} (ha : Ld r α y) (hα : ∃ k : ℤ, 2 ^ n * α = α + k) {θ : ℝ} (hθ : Ld r θ y) : ∃ k : ℤ,
        2 ^ n * θ = θ + k := by
  obtain ⟨k, hk⟩ := hα
  let x : ℝ → ℝ := fun θ => Int.fract (θ - α)
  have hl : ∀ θ, Ld r θ y → Ld r (2 ^ n * θ) y := fun θ h => by have := X.ld_iter h n; rwa [hn]
      at this
  have hx : ∀ θ, Int.fract (2 ^ n * θ - 2 ^ n * α) = x (2 ^ n * θ) := fun θ => by
    rw [hk, show 2 ^ n * θ - (α + k) = 2 ^ n * θ - α - (k : ℝ) by ring, Int.fract_sub_intCast]
  have mono : ∀ θ θ', Ld r θ y → Ld r θ' y → x θ < x θ' → x (2 ^ n * θ) < x (2 ^ n * θ') :=
      fun θ θ' h h' hlt => by
    rw [← hx, ← hx]; exact X.order_iter hJ hy h0 ha h h' hlt
  let q : ℕ → ℝ := fun j => (2 ^ n) ^ j * θ
  have qs : ∀ j, q (j + 1) = 2 ^ n * q j := fun j => by simp only [q]; ring
  have ql : ∀ j, Ld r (q j) y := fun j => by
    induction j with
    | zero => simpa [q] using hθ
    | succ j ih => rw [qs]; exact hl _ ih
  have q0 : q 0 = θ := by simp [q]
  obtain ⟨m, hm, a, h1⟩ := hper θ hθ
  -- `x` is periodic along the orbit
  have hp : ∀ j : ℕ, ∃ b : ℤ, (2 ^ m) ^ j * θ = θ + b := fun j => by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨a + 2 ^ m * b, by rw [pow_succ', mul_assoc, hb]; push_cast; linear_combination h1⟩
  have hqm : x (q m) = x θ := by
    obtain ⟨b, hb⟩ := hp n
    simp only [q, x]
    rw [← pow_mul, mul_comm n m, pow_mul, hb, show θ + b - α = θ - α + (b : ℝ) by ring,
        Int.fract_add_intCast]
  have heq : x (q 1) = x (q 0) := by
    rcases lt_trichotomy (x (q 0)) (x (q 1)) with h | h | h
    · have h2 : ∀ j, x (q j) < x (q (j + 1)) := fun j => by
        induction j with
        | zero => exact h
        | succ j ih => rw [qs j, qs (j + 1)]; exact mono _ _ (ql _) (ql _) ih
      have h3 := strictMono_nat_of_lt_succ (f := fun j => x (q j)) h2 hm
      simp only [q0, hqm] at h3; exact absurd h3 (lt_irrefl _)
    · exact h.symm
    · have h2 : ∀ j, x (q (j + 1)) < x (q j) := fun j => by
        induction j with
        | zero => exact h
        | succ j ih => rw [qs j, qs (j + 1)]; exact mono _ _ (ql _) (ql _) ih
      have h3 := strictAnti_nat_of_succ_lt (f := fun j => x (q j)) h2 hm
      simp only [q0, hqm] at h3; exact absurd h3 (lt_irrefl _)
  rw [q0, show q 1 = 2 ^ n * θ by simp [q]] at heq
  obtain ⟨b, hb⟩ := Int.fract_eq_fract.1 heq
  exact ⟨b, by linarith⟩

/-- the star at `y`: the rays that land at `y`, with `y` -/
def _root_.MLC.StarRot.St (r : ℝ → ℝ → ℂ) (y : ℂ) : Set ℂ :=
  {w | w = y ∨ ∃ θ t, 0 < t ∧ Ld r θ y ∧ w = r θ t}

omit X in
lemma ry_sub {θ : ℝ} (h : Ld r θ y) : ry r y θ ⊆ St r y := by
  rintro z (rfl | ⟨t, ht, rfl⟩)
  exacts [Or.inl rfl, Or.inr ⟨θ, t, ht, h, rfl⟩]

/--
**If `u` near `y` and `P^n(u)` lie in one sector at `y`, then `P^n` fixes a ray at `y`.** -/
theorem local_fixed (hJ : Fib.Janiszewski) (hy : y ∈ K) (hn : P^[n] y = y)
    (hinj : ∃ U ∈ 𝓝 y, InjOn P^[n] U) {θ₀ : ℝ} (hθ₀ : Ld r θ₀ y)
    (hper : ∃ m : ℕ, 0 < m ∧ ∃ a : ℤ, 2 ^ m * θ₀ - θ₀ = a) :
    ∃ N ∈ 𝓝 y,
      ∀ u ∈ N,
        u ∈ K →
          u ≠ y →
            P^[n] u ∈ connectedComponentIn (St r y)ᶜ u →
              ∃ θ, Ld r θ y ∧ ∃ k : ℤ, 2 ^ n * θ = θ + k :=
  by
  obtain ⟨m, hm, a, h1⟩ := hper
  obtain ⟨U, hU, hinj⟩ := hinj
  have hPc : Continuous P^[n] := X.Pc.iterate n
  let q : ℕ → ℝ := fun j => (2 ^ n) ^ j * θ₀
  have qs : ∀ j, q (j + 1) = 2 ^ n * q j := fun j => by simp only [q]; ring
  have ql : ∀ j, Ld r (q j) y := fun j => by
    induction j with
    | zero => simpa [q] using hθ₀
    | succ j ih => rw [qs]; have := X.ld_iter ih n; rwa [hn] at this
  have hp : ∀ j : ℕ, ∃ b : ℤ, (2 ^ m) ^ j * θ₀ = θ₀ + b := fun j => by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      exact
        ⟨a + 2 ^ m * b, by rw [pow_succ', mul_assoc, hb]; push_cast; linear_combination h1⟩
          -- the orbit of `θ₀` is periodic
  have qm : ∀ j, ∃ b : ℤ, q (j + m) = q j + b := fun j =>
    by
    obtain ⟨b, hb⟩ := hp n
    refine ⟨(2 ^ n) ^ j * b, ?_⟩
    simp only [q]
    rw [pow_add, mul_assoc, ← pow_mul 2 n m, mul_comm n m, pow_mul 2 m n, hb]; push_cast;
    ring
  let S : Set ℂ := ⋃ j ∈ Finset.range m, ry r y (q j)
  have hS : IsClosed S := isClosed_biUnion_finset fun j _ => X.ry_closed (ql j)
  have hSq : ∀ j, ry r y (q j) ⊆ S := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases lt_or_ge j m with h | h
      · exact
          subset_biUnion_of_mem (u := fun j => ry r y (q j))
            (Finset.mem_coe.2 (Finset.mem_range.2 h))
      · obtain ⟨b, hb⟩ := qm (j - m)
        rw [Nat.sub_add_cancel h] at hb
        rw [hb, X.ry_add]; exact ih _ (by omega)
  have hSs : S ⊆ St r y := iUnion₂_subset fun j _ => ry_sub (ql j)
  have hyS : y ∈ S := hSq 0 (Or.inl rfl)
  let G : Set ℂ := P^[n] ⁻¹' S
  have hG : IsClosed G := hS.preimage hPc
  have hSG : ∀ j, ry r y (q j) ⊆ G := fun j =>
    by
    rintro z (rfl | ⟨t, ht, rfl⟩)
    · change P^[n] z ∈ S; rw [hn]; exact hyS
    · change P^[n] (r (q j) t) ∈ S
      rw [X.step_iter n _ _ ht, ← qs]
      have ht' : (0 : ℝ) < t := ht
      exact hSq (j + 1) (Or.inr ⟨2 ^ n * t, show (0 : ℝ) < 2 ^ n * t by positivity, rfl⟩)
  have hSG' : S ⊆ G := iUnion₂_subset fun j _ => hSG j
  let Θ : Set ℝ :=
    {θ | ∃ j, ∃ b : ℤ, θ = q j + b}
      -- near `y` the set `G` consists of rays at `y`
  have hloc : ∀ᶠ h in 𝓝 y, h ∈ G → h ≠ y → ∃ θ ∈ Θ, ∃ t, 0 < t ∧ h = r θ t :=
    by
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range m, r (q (j + (m - 1))) t ∈ U :=
      (Filter.eventually_all_finset _).2 fun j _ => (ql _).eventually hU
    obtain ⟨δ, hδ, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    have hδ' : (0 : ℝ) < δ := hδ
    have h4 : ∀ᶠ h in 𝓝 y, g (P^[n] h) < 2 ^ n * δ :=
      by
      refine ((X.gc.comp hPc).tendsto y).eventually (gt_mem_nhds ?_)
      simp only [Function.comp, hn, X.gK y hy]; positivity
    filter_upwards [hU, h4] with h h5 h6 h7 h8
    obtain ⟨j, hj, h9⟩ := mem_iUnion₂.1 (show P^[n] h ∈ S from h7)
    rcases h9 with h9 | ⟨t, ht, h9⟩
    · exact absurd (hinj h5 (mem_of_mem_nhds hU) (h9.trans hn.symm)) h8
    · have ht' : (0 : ℝ) < t := ht
      rw [← h9, X.gr _ _ ht'] at h6
      have h10 : t / 2 ^ n ∈ Ioo 0 δ :=
        ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
      refine
        ⟨q (j + (m - 1)), ⟨j + (m - 1), 0, by simp⟩, t / 2 ^ n, h10.1,
          hinj h5 (h3 h10 j hj) ?_⟩
      obtain ⟨b, hb⟩ := qm j
      rw [X.step_iter n _ _ h10.1, ← qs, show j + (m - 1) + 1 = j + m by omega, hb,
        mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), X.add _ _ ht', ← h9]
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 hloc
  refine ⟨ball y ρ, ball_mem_nhds y hρ, fun u hu huK huy hcu => ?_⟩
  have huG : u ∉ G := fun h => by
    obtain ⟨θ, -, t, ht, h3⟩ := h2 u hu h huy
    exact X.esc θ t ht (h3 ▸ huK)
  have hΘl : ∀ θ ∈ Θ, Ld r θ y := by rintro _ ⟨j, b, rfl⟩; exact X.ld_add b (ql j)
  have hΘS : ∀ θ ∈ Θ, ry r y θ ⊆ S := by rintro _ ⟨j, b, rfl⟩; rw [X.ry_add]; exact hSq j
  obtain ⟨T, hT⟩ := X.inf (ball y ρ) isBounded_ball
  obtain ⟨θ, hθ, h3⟩ :=
    X.near hG (ρ := ρ) (Θ := Θ) (fun h h3 h4 h5 => h2 h h4 h3 h5)
      (fun θ hθ t ht => hSG' (hΘS θ hθ (Or.inr ⟨t, ht, rfl⟩))) (θ₀ := θ₀)
      ⟨0, 0, by simp [q]⟩ hθ₀
      ⟨max T 1, by positivity, hT _ _ (le_max_left _ _) (by positivity)⟩ hu huG huy
  refine ⟨θ, hΘl θ hθ, ?_⟩
  by_contra! hne
  have hθ' : 2 ^ n * θ ∈ Θ := by
    obtain ⟨j, b, rfl⟩ := hθ
    exact ⟨j + 1, 2 ^ n * b, by rw [qs]; push_cast; ring⟩
  obtain ⟨ε, hε, h4⟩ := X.sep_near hJ (hΘl θ hθ) (hΘl _ hθ') (X.ray_ne hy) hne
  obtain ⟨δ, t, hδ, hδε, ht, h5⟩ := h3 (ε / 2 ^ n) (by positivity)
  have hp1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hstar : u ∈ (St r y)ᶜ := by
    by_contra h; rw [connectedComponentIn_eq_empty h] at hcu; exact hcu
  have h6 : |2 ^ n * δ| < ε := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)];
    rwa [lt_div_iff₀' (by positivity)] at hδε
  have huC : u ∈ connectedComponentIn Gᶜ u := mem_connectedComponentIn huG
  refine
    h4 δ (2 ^ n * δ) (hδε.trans_le (div_le_self hε.le hp1)) h6
      (by have := mul_self_pos.2 hδ; nlinarith [mul_pos (lt_of_lt_of_le one_pos hp1) this])
      t (2 ^ n * t) ht (by positivity)
      (connectedComponentIn Gᶜ u ∪ connectedComponentIn (St r y)ᶜ u ∪
        P^[n] '' connectedComponentIn Gᶜ u)
      (IsPreconnected.union (P^[n] u) (Or.inr hcu) ⟨u, huC, rfl⟩
        (IsPreconnected.union u huC (mem_connectedComponentIn hstar)
          isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn)
        (isPreconnected_connectedComponentIn.image _ hPc.continuousOn))
      (Or.inl (Or.inl h5)) (Or.inr ⟨_, h5, by rw [X.step_iter n _ _ ht]; congr 1; ring⟩) ?_
  have h7 : ry r y θ ∪ ry r y (2 ^ n * θ) ⊆ S := union_subset (hΘS θ hθ) (hΘS _ hθ')
  rintro z ((hz | hz) | ⟨z, hz, rfl⟩) hz'
  · exact connectedComponentIn_subset _ _ hz (hSG' (h7 hz'))
  · exact connectedComponentIn_subset _ _ hz (hSs (h7 hz'))
  · exact connectedComponentIn_subset _ _ hz (h7 hz')

/--
**[Jas26a, proof of Lemma A.3]**: if `u` near `y` and `P^n(u)` lie in one sector at `y`, then
`P^n` fixes all rays at `y`.
-/
theorem rot (hJ : Fib.Janiszewski) (hy : y ∈ K) (hn : P^[n] y = y)
    (hinj : ∃ U ∈ 𝓝 y, InjOn P^[n] U) (h0 : ∀ j < n, P^[j] y ≠ 0)
    (hper : ∀ θ, Ld r θ y → ∃ m : ℕ, 0 < m ∧ ∃ a : ℤ, 2 ^ m * θ - θ = a) :
    ∃ N ∈ 𝓝 y,
      ∀ u ∈ N,
        u ∈ K →
          u ≠ y →
            P^[n] u ∈ connectedComponentIn (St r y)ᶜ u →
              ∀ θ, Ld r θ y → ∃ k : ℤ, 2 ^ n * θ = θ + k :=
  by
  by_cases h : ∃ θ₀, Ld r θ₀ y
  · obtain ⟨θ₀, h1⟩ := h
    obtain ⟨N, hN, h2⟩ := X.local_fixed hJ hy hn hinj h1 (hper θ₀ h1)
    refine ⟨N, hN, fun u hu huK huy hcu θ hθ => ?_⟩
    obtain ⟨α, h3, h4⟩ := h2 u hu huK huy hcu
    exact X.all_fixed hJ hy hn h0 hper h3 h4 hθ
  · exact ⟨univ, univ_mem, fun u _ _ _ _ θ hθ => absurd ⟨θ, hθ⟩ h⟩

end Dyn
end MLC.StarRot
