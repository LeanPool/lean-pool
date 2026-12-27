/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StarRotB

/-! # The critical value sector and the second fixed point in it

Second part of the proof of `Lit.LitRen` (notes-review/LitRen-proof.md, 3.5), for an abstract
system of rays `StarRot.Dyn`. Two rays of angles `t < t'` land at `y = P^n(y)` and bound the
sector `Sec`. Two more rays, of angles `t + ℓ/2^n` and
`t' - ℓ/2^n`, `ℓ = t' - t`, land at `y' ≠ y`, and `Sec'` is the region between the two pairs. Let
`α ≠ y` be a fixed point of `P^n` in the closure of `Sec'`.
* `Dyn.noray`: no ray fixed by `P^n` lands at `α`;
* `Dyn.off`: `P^i(α)` is not in `Sec` for `0 < i < n`;
* `Dyn.uniq`: if two such sectors contain a common point `c`, and the points `α` are on one orbit,
  then the sectors are equal. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.StarRot

/-- the sector between two rays that land at `y` -/
def Sec (r : ℝ → ℝ → ℂ) (y : ℂ) (t t' : ℝ) : Set ℂ :=
  connectedComponentIn (ry r y t ∪ ry r y t')ᶜ (r ((t + t') / 2) 1)

/--
the region between the pair of rays `t, t'` at `y` and the pair `t + ℓ/2^n, t' - ℓ/2^n` at `y'`
-/
def Sec' (r : ℝ → ℝ → ℂ) (n : ℕ) (y y' : ℂ) (t t' : ℝ) : Set ℂ :=
  connectedComponentIn
    (ry r y t ∪ ry r y t' ∪
        (ry r y' (t + (t' - t) / 2 ^ n) ∪ ry r y' (t' - (t' - t) / 2 ^ n)))ᶜ
    (r (t + (t' - t) / 2 ^ (n + 1)) 1)

/--
`(t, t')` bounds the critical value sector of the orbit of `y`: no ray at `y` is inside, no other
point of the orbit is inside, `c` is inside; `n` is the exact period of the angles
-/
structure Crit (r : ℝ → ℝ → ℂ) (K : Set ℂ) (P : ℂ → ℂ) (n : ℕ) (c y : ℂ) (t t' : ℝ) :
    Prop where
  hn : 0 < n
  pos : 0 < t
  lt : t < t'
  lt_one : t' < 1
  mem : y ∈ K
  fix : P^[n] y = y
  per : ∃ m : ℤ, 2 ^ n * t = t + m
  per' : ∃ m : ℤ, 2 ^ n * t' = t' + m
  exact : ∀ k, 0 < k → k < n → ∀ m : ℤ, 2 ^ k * t ≠ t + m
  land : Ld r t y
  land' : Ld r t' y
  none : ∀ θ ∈ Ioo t t', ¬Ld r θ y
  crit : c ∈ Sec r y t t'
  orb : ∀ i, P^[i] y ≠ y → P^[i] y ∉ Sec r y t t'

/-- the second pair of rays, and the second fixed point -/
structure Pull (r : ℝ → ℝ → ℂ) (K : Set ℂ) (P : ℂ → ℂ) (n : ℕ) (y y' α : ℂ) (t t' : ℝ) : Prop where
  mem' : y' ∈ K
  ne : y' ≠ y
  map' : P^[n] y' = y
  land : Ld r (t + (t' - t) / 2 ^ n) y'
  land' : Ld r (t' - (t' - t) / 2 ^ n) y'
  maps : MapsTo P^[n] (Sec' r n y y' t t') (Sec r y t t')
  αK : α ∈ K
  αfix : P^[n] α = α
  αne : α ≠ y
  αmem : α ∈ closure (Sec' r n y y' t t')

lemma comp_sub {A : Set ℂ} {x : ℂ} (_hx : x ∈ A) {C : Set ℂ}
    (hC : IsPreconnected C) (hCA : C ⊆ A) {w : ℂ} (hw : w ∈ C)
    (hw' : w ∈ connectedComponentIn A x) : C ⊆ connectedComponentIn A x := by
  rw [connectedComponentIn_eq hw']; exact hC.subset_connectedComponentIn hw hCA

/--
an interval of length `ℓ/2^n < 2^-n` next to an angle fixed by `2^n` contains no other fixed angle
-/
lemma arith {n : ℕ} {t ℓ θ : ℝ} {m m' : ℤ} (hn : 0 < n) (hℓ : ℓ < 1) (h : 2 ^ n * t = t + m)
    (h' : 2 ^ n * θ = θ + m') :
    (θ ∈ Ioo t (t + ℓ / 2 ^ n) → False) ∧ (θ ∈ Ioo (t - ℓ / 2 ^ n) t → False) :=
  by
  have h2 : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hn
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  have e : (2 ^ n - 1) * (θ - t) = ((m' - m : ℤ) : ℝ) := by push_cast; linear_combination h' - h
  have key : ∀ x : ℝ, 0 < x → x < ℓ / 2 ^ n → ∀ k : ℤ, (2 ^ n - 1) * x ≠ k :=
    fun x hx hx' k hk => by
    rw [lt_div_iff₀ h3] at hx'
    have h4 : (0 : ℝ) < k := by rw [← hk]; exact mul_pos (by linarith) hx
    have h5 : (k : ℝ) < 1 := by rw [← hk]; nlinarith
    have : (0 : ℤ) < k := by exact_mod_cast h4
    have : k < (1 : ℤ) := by exact_mod_cast h5
    omega
  exact
    ⟨fun hθ => key (θ - t) (by linarith [hθ.1]) (by linarith [hθ.2]) _ e, fun hθ =>
      key (t - θ) (by linarith [hθ.2]) (by linarith [hθ.1]) (m - m')
        (by push_cast at e ⊢; linarith)⟩

namespace Dyn
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g)
  {y y' α c : ℂ} {n : ℕ} {t t' : ℝ}

lemma in01 {k : ℤ} {θ a b : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (ha : 0 < a) (hb : b < 1)
    (h : θ + k ∈ Ioo a b) : θ ∈ Ioo a b :=
  by
  have h2 : (-1 : ℝ) < k := by linarith [h.1]
  have h3 : (k : ℝ) < 1 := by linarith [h.2]
  have : (-1 : ℤ) < k := by exact_mod_cast h2
  have : k < (1 : ℤ) := by exact_mod_cast h3
  obtain rfl : k = 0 := by omega
  simpa using h

lemma num (C : Crit r K P n c y t t') :
    0 < (t' - t) / 2 ^ (n + 1) ∧
      (t' - t) / 2 ^ (n + 1) < (t' - t) / 2 ^ n ∧
        2 * ((t' - t) / 2 ^ n) ≤ t' - t ∧ 0 < (t' - t) / 2 ^ n :=
  by
  have h1 := C.lt
  have h2 : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) C.hn
  have h3 : 0 < (t' - t) / 2 ^ n := div_pos (by linarith) (by positivity)
  have h4 : (t' - t) / 2 ^ (n + 1) = (t' - t) / 2 ^ n / 2 := by rw [pow_succ]; field_simp
  refine ⟨by rw [h4]; linarith, by rw [h4]; linarith, ?_, h3⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith

include X

lemma ray_mem_ry (hy : y ∈ K) {θ θ' u : ℝ} (hu : 0 < u) (h : r θ u ∈ ry r y θ') :
    ∃ k : ℤ, θ' = θ + k := by
  rcases h with h | ⟨v, hv, h⟩
  · exact absurd h (X.ray_ne hy θ u hu)
  · exact ((X.inj θ θ' u v hu hv).1 h.symm).2

lemma box_conn (a b : ℝ) : IsPreconnected ((fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo a b ×ˢ Ioi 0)) :=
  X.pre (isPreconnected_Ioo.prod isPreconnected_Ioi) (prod_mono (subset_univ _) Subset.rfl)

lemma mem_K_ry {w : ℂ} {θ : ℝ} (hw : w ∈ K) (h : w ∈ ry r y θ) : w = y := by
  rcases h with h | ⟨u, hu, h⟩
  · exact h
  · exact absurd hw (h ▸ X.esc θ u hu)

lemma map_ry {θ : ℝ} (i : ℕ) {w : ℂ} (h : w ∈ ry r y θ) : P^[i] w ∈ ry r (P^[i] y) (2 ^ i * θ) := by
  rcases h with rfl | ⟨u, hu, rfl⟩
  · exact Or.inl rfl
  · have hu' : 0 < u := hu
    exact Or.inr ⟨2 ^ i * u, mem_Ioi.2 (by positivity), (X.step_iter i θ u hu').symm⟩

/-! ### One pair of rays -/

lemma avoid (hy : y ∈ K) (h1 : t' < t + 1) {θ u : ℝ} (hθ : θ ∈ Ioo t t') (hu : 0 < u) :
    r θ u ∈ (ry r y t ∪ ry r y t')ᶜ :=
  by
  have key : ∀ {a b : ℝ}, 0 < b - a → b - a < 1 → ∀ k : ℤ, b - a ≠ k := fun h2 h3 k e =>
    by
    rw [e] at h2 h3
    have : (0 : ℤ) < k := by exact_mod_cast h2
    have : k < (1 : ℤ) := by exact_mod_cast h3
    omega
  rintro (h | h)
  · obtain ⟨k, hk⟩ := X.ray_mem_ry hy hu h
    exact
      key (a := t) (b := θ) (by linarith [hθ.1]) (by linarith [hθ.2]) (-k)
        (by push_cast; linarith)
  · obtain ⟨k, hk⟩ := X.ray_mem_ry hy hu h
    exact key (a := θ) (b := t') (by linarith [hθ.2]) (by linarith [hθ.1]) k (by linarith)

lemma mem_sec (hy : y ∈ K) (h0 : t < t') (h1 : t' < t + 1) {θ u : ℝ} (hθ : θ ∈ Ioo t t')
    (hu : 0 < u) : r θ u ∈ Sec r y t t' :=
  by
  refine
    (X.box_conn t t').subset_connectedComponentIn
      ⟨((t + t') / 2, 1),
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, mem_Ioi.2 one_pos⟩, rfl⟩
      ?_ ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩
  rintro _ ⟨q, hq, rfl⟩; exact X.avoid hy h1 hq.1 hq.2

/-- a point of the sector on a ray has its angle in the arc -/
lemma angle_sec (hJ : Fib.Janiszewski) (hy : y ∈ K) (h0 : t < t') (h1 : t' < t + 1)
    (hl : Ld r t y) (hl' : Ld r t' y) {θ u : ℝ} (hu : 0 < u) (h : r θ u ∈ Sec r y t t') :
    ∃ k : ℤ, θ + k ∈ Ioo t t' := by
  let k : ℤ := -⌊θ - t⌋
  have a1 : t ≤ θ + k := by have := Int.floor_le (θ - t); simp only [k]; push_cast; linarith
  have a2 : θ + k < t + 1 := by
    have := Int.lt_floor_add_one (θ - t)
    simp only [k]
    push_cast
    linarith
  have h' : r (θ + k) u ∈ Sec r y t t' := by rwa [X.add _ _ hu]
  have hno := connectedComponentIn_subset _ _ h'
  refine ⟨k, lt_of_le_of_ne a1 fun e => hno (Or.inl (Or.inr ⟨u, hu, by rw [e]⟩)), ?_⟩
  by_contra! h2
  have h3 : t' ≠ θ + k := fun e => hno (Or.inr (Or.inr ⟨u, hu, by rw [e]⟩))
  exact
    X.sep hJ hl hl' (X.ray_ne hy) h0 h1 (α := (t + t') / 2) (β := θ + k)
      ⟨by linarith, by linarith⟩ ⟨lt_of_le_of_ne h2 h3, a2⟩ one_pos hu
      isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (X.avoid hy h1 ⟨by linarith, by linarith⟩ one_pos)) h'
      (connectedComponentIn_subset _ _)

lemma pair_conn (hl : Ld r t y) (hl' : Ld r t' y) : IsPreconnected (ry r y t ∪ ry r y t') :=
  IsPreconnected.union y (Or.inl rfl) (Or.inl rfl) (X.ry_conn hl) (X.ry_conn hl')

/--
a ray with its landing point `w ∉ Sec` does not meet the sector, nor a ray at `y` outside of the arc
-/
lemma ry_sec (hJ : Fib.Janiszewski) (hy : y ∈ K) (h0 : t < t') (h1 : t' < t + 1)
    (hl : Ld r t y) (hl' : Ld r t' y) {w : ℂ} (hw : w ∈ K) (hws : w ∉ Sec r y t t') {θ : ℝ}
    (hθ : Ld r θ w) (hno : w = y → ∀ x ∈ Ioo t t', ¬Ld r x y) :
    Disjoint (ry r w θ) (Sec r y t t') :=
  by
  rw [disjoint_left]
  intro x hx hxs
  by_cases hwy : w = y
  · subst hwy
    rcases hx with rfl | ⟨u, hu, rfl⟩
    · exact hws hxs
    · obtain ⟨k, hk⟩ := X.angle_sec hJ hy h0 h1 hl hl' hu hxs
      exact hno rfl _ hk (X.ld_add k hθ)
  · have h2 : ry r w θ ⊆ (ry r y t ∪ ry r y t')ᶜ := fun v hv =>
      by
      rintro (h3 | h3)
      · exact disjoint_left.1 (X.ry_disj hw hy hθ hl hwy) hv h3
      · exact disjoint_left.1 (X.ry_disj hw hy hθ hl' hwy) hv h3
    have h3 :=
      comp_sub (X.avoid hy h1 ⟨by linarith, by linarith⟩ one_pos) (X.ry_conn hθ) h2 hx hxs
    exact hws (h3 (Or.inl rfl))

/-! ### The region `Sec'` -/

/-- the four rays -/
lemma avoid' (C : Crit r K P n c y t t') (Q : Pull r K P n y y' α t t') {θ u : ℝ}
    (hθ : θ ∈ Ioo t (t + (t' - t) / 2 ^ n)) (hu : 0 < u) :
    r θ u ∈
      (ry r y t ∪ ry r y t' ∪
          (ry r y' (t + (t' - t) / 2 ^ n) ∪ ry r y' (t' - (t' - t) / 2 ^ n)))ᶜ :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := num C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have key : ∀ {a b : ℝ}, 0 < b - a → b - a < 1 → ∀ k : ℤ, b - a ≠ k := fun h2 h3 k e =>
    by
    rw [e] at h2 h3
    have : (0 : ℤ) < k := by exact_mod_cast h2
    have : k < (1 : ℤ) := by exact_mod_cast h3
    omega
  rintro (h | h | h)
  · exact X.avoid C.mem (by linarith) ⟨hθ.1, by linarith [hθ.2]⟩ hu h
  · obtain ⟨k, hk⟩ := X.ray_mem_ry Q.mem' hu h
    exact
      key (a := θ) (b := t + (t' - t) / 2 ^ n) (by linarith [hθ.2]) (by linarith [hθ.1]) k
        (by linarith)
  · obtain ⟨k, hk⟩ := X.ray_mem_ry Q.mem' hu h
    by_cases h5 : θ < t' - (t' - t) / 2 ^ n
    · exact
        key (a := θ) (b := t' - (t' - t) / 2 ^ n) (by linarith) (by linarith [hθ.1]) k
          (by linarith)
    · linarith [hθ.2]

lemma mid_mem (C : Crit r K P n c y t t') (Q : Pull r K P n y y' α t t') :
    r (t + (t' - t) / 2 ^ (n + 1)) 1 ∈
      (ry r y t ∪ ry r y t' ∪
          (ry r y' (t + (t' - t) / 2 ^ n) ∪ ry r y' (t' - (t' - t) / 2 ^ n)))ᶜ :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := num C
  exact X.avoid' C Q ⟨by linarith, by linarith⟩ one_pos

lemma mem_sec' (C : Crit r K P n c y t t') (Q : Pull r K P n y y' α t t') {θ u : ℝ}
    (hθ : θ ∈ Ioo t (t + (t' - t) / 2 ^ n)) (hu : 0 < u) : r θ u ∈ Sec' r n y y' t t' :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := num C
  refine
    (X.box_conn t (t + (t' - t) / 2 ^ n)).subset_connectedComponentIn
      ⟨(t + (t' - t) / 2 ^ (n + 1), 1),
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, mem_Ioi.2 one_pos⟩, rfl⟩
      ?_ ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩
  rintro _ ⟨q, hq, rfl⟩; exact X.avoid' C Q hq.1 hq.2

lemma sec'_sub (C : Crit r K P n c y t t') (Q : Pull r K P n y y' α t t') :
    Sec' r n y y' t t' ⊆ Sec r y t t' :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := num C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  refine
    comp_sub (X.avoid C.mem (by linarith) ⟨by linarith, by linarith⟩ one_pos)
      isPreconnected_connectedComponentIn (fun w hw => ?_)
      (mem_connectedComponentIn (X.mid_mem C Q))
      (X.mem_sec C.mem C.lt (by linarith) ⟨by linarith, by linarith⟩ one_pos)
  exact fun h => connectedComponentIn_subset _ _ hw (Or.inl h)

lemma angle_sec' (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t')
    (Q : Pull r K P n y y' α t t') {θ u : ℝ} (hu : 0 < u) (h : r θ u ∈ Sec' r n y y' t t') :
    ∃ k : ℤ,
      θ + k ∈ Ioo t (t + (t' - t) / 2 ^ n) ∨ θ + k ∈ Ioo (t' - (t' - t) / 2 ^ n) t' :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := num C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  obtain ⟨k, hk⟩ :=
    X.angle_sec hJ C.mem C.lt (by linarith) C.land C.land' hu (X.sec'_sub C Q h)
  refine ⟨k, ?_⟩
  have h' : r (θ + k) u ∈ Sec' r n y y' t t' := by rwa [X.add _ _ hu]
  have hno := connectedComponentIn_subset _ _ h'
  have e1 : θ + k ≠ t + (t' - t) / 2 ^ n := fun e =>
    hno (Or.inr (Or.inl (Or.inr ⟨u, hu, by rw [e]⟩)))
  have e2 : θ + k ≠ t' - (t' - t) / 2 ^ n := fun e =>
    hno (Or.inr (Or.inr (Or.inr ⟨u, hu, by rw [e]⟩)))
  by_contra! h2
  have h3 : t + (t' - t) / 2 ^ n < θ + k :=
    lt_of_le_of_ne (by by_contra! h4; exact h2.1 ⟨hk.1, h4⟩) e1.symm
  have h4 : θ + k < t' - (t' - t) / 2 ^ n :=
    lt_of_le_of_ne (by by_contra! h4; exact h2.2 ⟨h4, hk.2⟩) e2
  have h5 : r (t + (t' - t) / 2 ^ (n + 1) + (1 : ℤ)) 1 ∈ Sec' r n y y' t t' := by
    rw [X.add _ _ one_pos]; exact mem_connectedComponentIn (X.mid_mem C Q)
  push_cast at h5
  exact
    X.sep hJ Q.land Q.land' (X.ray_ne Q.mem') (by linarith) (by linarith) (α := θ + k) (β :=
      t + (t' - t) / 2 ^ (n + 1) + 1) ⟨h3, h4⟩ ⟨by linarith, by linarith⟩ hu one_pos
      isPreconnected_connectedComponentIn h' h5 fun w hw h6 =>
      connectedComponentIn_subset _ _ hw (Or.inr h6)

/-- no angle in the two arcs of `Sec'` is fixed by `2^n` -/
lemma no_fixed (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t')
    (Q : Pull r K P n y y' α t t') {θ u : ℝ} (hu : 0 < u)
    (h : r θ u ∈ Sec' r n y y' t t') {m : ℤ} (hm : 2 ^ n * θ = θ + m) : False :=
  by
  obtain ⟨k, hk⟩ := X.angle_sec' hJ C Q hu h
  obtain ⟨a, ha⟩ := C.per; obtain ⟨b, hb⟩ := C.per'
  have hm' : 2 ^ n * (θ + k) = θ + k + ((m + (2 ^ n - 1) * k : ℤ) : ℝ) := by
    push_cast; linear_combination hm
  have p1 := C.pos; have p3 := C.lt_one
  rcases hk with hk | hk
  · exact (arith C.hn (ℓ := t' - t) (by linarith) ha hm').1 hk
  · exact (arith C.hn (ℓ := t' - t) (by linarith) hb hm').2 hk

/-- `Sec'` is closed up to the four rays -/
lemma closure_sec' (C : Crit r K P n c y t t') (Q : Pull r K P n y y' α t t') {w : ℂ}
    (hw : w ∈ closure (Sec' r n y y' t t'))
    (hw' :
      w ∉
        ry r y t ∪ ry r y t' ∪
          (ry r y' (t + (t' - t) / 2 ^ n) ∪ ry r y' (t' - (t' - t) / 2 ^ n))) :
    w ∈ Sec' r n y y' t t' :=
  by
  have hcl :
    IsClosed
      (ry r y t ∪ ry r y t' ∪
        (ry r y' (t + (t' - t) / 2 ^ n) ∪ ry r y' (t' - (t' - t) / 2 ^ n))) :=
    ((X.ry_closed C.land).union (X.ry_closed C.land')).union
      ((X.ry_closed Q.land).union (X.ry_closed Q.land'))
  have h1 :=
    mem_connectedComponentIn (F :=
      (ry r y t ∪ ry r y t' ∪
          (ry r y' (t + (t' - t) / 2 ^ n) ∪ ry r y' (t' - (t' - t) / 2 ^ n)))ᶜ)
      hw'
  have h2 := hcl.isOpen_compl.connectedComponentIn (x := w)
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hw _ h2 h1
  exact
    comp_sub (X.mid_mem C Q) isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hv hv' h1

lemma α_mem (C : Crit r K P n c y t t') (Q : Pull r K P n y y' α t t') :
    α ∈ Sec' r n y y' t t' :=
  by
  have h1 : α ≠ y' := fun h => Q.αne (by rw [← Q.αfix, h, Q.map'])
  refine X.closure_sec' C Q Q.αmem ?_
  rintro ((h | h) | h | h)
  exacts [Q.αne (X.mem_K_ry Q.αK h), Q.αne (X.mem_K_ry Q.αK h), h1 (X.mem_K_ry Q.αK h),
    h1 (X.mem_K_ry Q.αK h)]

/-- **No ray fixed by `P^n` lands at `α`.** -/
theorem noray (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t')
    (Q : Pull r K P n y y' α t t') {θ : ℝ} {m : ℤ} (hm : 2 ^ n * θ = θ + m) : ¬Ld r θ α :=
  by
  intro hθ
  have h1 : α ≠ y' := fun h => Q.αne (by rw [← Q.αfix, h, Q.map'])
  have h2 : ry r α θ ⊆ Sec' r n y y' t t' :=
    by
    refine
      comp_sub (X.mid_mem C Q) (X.ry_conn hθ) (fun w hw => ?_) (Or.inl rfl) (X.α_mem C Q)
    rintro ((h | h) | h | h)
    · exact disjoint_left.1 (X.ry_disj Q.αK C.mem hθ C.land Q.αne) hw h
    · exact disjoint_left.1 (X.ry_disj Q.αK C.mem hθ C.land' Q.αne) hw h
    · exact disjoint_left.1 (X.ry_disj Q.αK Q.mem' hθ Q.land h1) hw h
    · exact disjoint_left.1 (X.ry_disj Q.αK Q.mem' hθ Q.land' h1) hw h
  exact X.no_fixed hJ C Q one_pos (h2 (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)) hm

/-- rays that land on the orbit of `y` do not meet the sector -/
lemma orbit_ry (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t') (i : ℕ) {θ : ℝ}
    (hθ : Ld r θ (P^[i] y)) : Disjoint (ry r (P^[i] y) θ) (Sec r y t t') :=
  by
  have p1 := C.pos; have p3 := C.lt_one
  by_cases h : P^[i] y = y
  · refine
      X.ry_sec hJ C.mem C.lt (by linarith) C.land C.land' (X.mem_iter C.mem i) ?_ hθ
        fun _ => C.none
    rw [h]; exact fun h2 => connectedComponentIn_subset _ _ h2 (Or.inl (Or.inl rfl))
  · exact
      X.ry_sec hJ C.mem C.lt (by linarith) C.land C.land' (X.mem_iter C.mem i) (C.orb i h)
        hθ fun h' => absurd h' h

/-- **The orbit of `α` meets the sector only in `α`.** -/
theorem off (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t')
    (Q : Pull r K P n y y' α t t') {i : ℕ} (hi : 0 < i) (hin : i < n) :
    P^[i] α ∉ Sec r y t t' := by
  intro hα
  obtain ⟨n1, n2, n3, n4⟩ := num C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have hsub : P^[i] '' Sec' r n y y' t t' ⊆ Sec r y t t' :=
    by
    refine
      comp_sub (X.avoid C.mem (by linarith) ⟨by linarith, by linarith⟩ one_pos)
        (isPreconnected_connectedComponentIn.image _ (X.Pc.iterate i).continuousOn) ?_
        ⟨α, X.α_mem C Q, rfl⟩ hα
    rintro _ ⟨w, hw, rfl⟩ h
    have h1 := Q.maps hw
    have e : P^[n - i] (P^[i] w) = P^[n] w := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hin.le]
    rw [← e] at h1
    rcases h with h | h
    · exact disjoint_left.1 (X.orbit_ry hJ C (n - i) (X.ld_iter C.land _)) (X.map_ry _ h) h1
    · exact
        disjoint_left.1 (X.orbit_ry hJ C (n - i) (X.ld_iter C.land' _)) (X.map_ry _ h) h1
  have ray :
    ∀ ε : ℝ,
      0 < ε → ε < (t' - t) / 2 ^ n → r (2 ^ i * (t + ε)) (2 ^ i * 1) ∈ Sec r y t t' :=
    fun ε h1 h2 => by
      rw [← X.step_iter i _ _ one_pos]
      exact
      hsub
        ⟨_, X.mem_sec' C Q ⟨by linarith, by linarith⟩ one_pos, rfl⟩
          -- the angle `2^i t`, moved to `[t, t+1)`
  let k : ℤ := -⌊2 ^ i * t - t⌋
  have a1 : t ≤ 2 ^ i * t + k := by
    have := Int.floor_le (2 ^ i * t - t)
    simp only [k]
    push_cast
    linarith
  have a2 : 2 ^ i * t + k < t + 1 := by
    have := Int.lt_floor_add_one (2 ^ i * t - t)
    simp only [k]; push_cast; linarith
  have a3 : t ≠ 2 ^ i * t + k := fun h => C.exact i hi hin (-k) (by push_cast; linarith)
  have pi : (0 : ℝ) < 2 ^ i := by positivity
  rcases lt_or_ge (2 ^ i * t + k) t' with h | h
  · have h1 := X.mem_sec C.mem C.lt (by linarith) (u := 1) ⟨lt_of_le_of_ne a1 a3, h⟩ one_pos
    rw [X.add _ _ one_pos] at h1
    exact
      disjoint_left.1 (X.orbit_ry hJ C i (X.ld_iter C.land i))
        (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩) h1
  · set ε := min ((t' - t) / 2 ^ n) ((t + 1 - (2 ^ i * t + k)) / 2 ^ i) / 2 with hε
    have hm : 0 < min ((t' - t) / 2 ^ n) ((t + 1 - (2 ^ i * t + k)) / 2 ^ i) :=
      lt_min n4 (div_pos (by linarith) pi)
    have e1 : 0 < ε := by rw [hε]; linarith
    have e2 : ε < (t' - t) / 2 ^ n := by
      have := min_le_left ((t' - t) / 2 ^ n) ((t + 1 - (2 ^ i * t + k)) / 2 ^ i); rw [hε];
      linarith
    have e3 : 2 ^ i * ε < t + 1 - (2 ^ i * t + k) :=
      by
      have h5 : ε < (t + 1 - (2 ^ i * t + k)) / 2 ^ i := by
        have := min_le_right ((t' - t) / 2 ^ n) ((t + 1 - (2 ^ i * t + k)) / 2 ^ i);
        rw [hε]; linarith
      rw [lt_div_iff₀ pi] at h5; linarith
    obtain ⟨j, hj⟩ :=
      X.angle_sec hJ C.mem C.lt (by linarith) C.land C.land' (by positivity) (ray ε e1 e2)
    have e4 : 0 < 2 ^ i * ε := by positivity
    have h6 : ((k - j : ℤ) : ℝ) > 0 := by push_cast; linarith [hj.2]
    have h7 : ((k - j : ℤ) : ℝ) < 1 := by push_cast; linarith [hj.1]
    have : (0 : ℤ) < k - j := by exact_mod_cast h6
    have : k - j < (1 : ℤ) := by exact_mod_cast h7
    omega

/-! ### Two sectors -/

/-- the case that `y₂` is in the sector of `y` -/
lemma nest {y₂ y₂' α₂ : ℂ} {s s' : ℝ} (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t')
    (Q : Pull r K P n y y' α t t') (C₂ : Crit r K P n c y₂ s s') (Q₂ : Pull r K P n y₂ y₂' α₂ s s')
    (hne : y₂ ≠ y) (h : y₂ ∈ Sec r y t t') (hα : ∃ k, P^[k] α = α₂) : False := by
  obtain ⟨n1, n2, n3, n4⟩ := num C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have q1 := C₂.pos; have q2 := C₂.lt; have q3 := C₂.lt_one
  have o1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 one_pos
  have m1 := X.avoid (t := t) (t' := t') C.mem (by linarith) (θ := (t + t') / 2) ⟨by linarith,
      by linarith⟩ one_pos
  have m2 := X.avoid (t := s) (t' := s') C₂.mem (by linarith) (θ := (s + s') / 2) ⟨by linarith,
      by linarith⟩ one_pos
  have hdis : Disjoint (ry r y₂ s ∪ ry r y₂ s') (ry r y t ∪ ry r y t') := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨X.ry_disj C₂.mem C.mem C₂.land C.land hne, X.ry_disj C₂.mem C.mem C₂.land C.land'
        hne⟩, X.ry_disj C₂.mem C.mem C₂.land' C.land hne, X.ry_disj C₂.mem C.mem C₂.land' C.land'
        hne⟩
  -- the rays at `y₂` are in the sector of `y`
  have h1 : ry r y₂ s ∪ ry r y₂ s' ⊆ Sec r y t t' := comp_sub m1 (X.pair_conn C₂.land C₂.land')
      (fun w hw h2 => disjoint_left.1 hdis hw h2) (Or.inl (Or.inl rfl)) h
  have hs : s ∈ Ioo t t' := by
    obtain ⟨k, hk⟩ := X.angle_sec hJ C.mem C.lt (by linarith) C.land C.land' one_pos (h1 (Or.inl
        (Or.inr ⟨1, o1, rfl⟩)))
    exact in01 q1 (by linarith) p1 p3 hk
  -- the rays at `y` are not in the sector of `y₂`
  have h2 : Disjoint (ry r y t ∪ ry r y t') (Sec r y₂ s s') := by
    rw [disjoint_left]
    intro w hw hw'
    have h3 := comp_sub m2 (X.pair_conn C.land C.land') (fun w hw h2 => disjoint_left.1 hdis h2
        hw) hw hw'
    obtain ⟨k, hk⟩ := X.angle_sec hJ C₂.mem C₂.lt (by linarith) C₂.land C₂.land' one_pos (h3
        (Or.inl (Or.inr ⟨1, o1, rfl⟩)))
    have := in01 p1 (by linarith) q1 q3 hk
    linarith [this.1, hs.1]
  have h3 : Sec r y₂ s s' ⊆ Sec r y t t' := comp_sub m1 isPreconnected_connectedComponentIn (fun w
      hw h4 => disjoint_left.1 h2 h4 hw) C₂.crit C.crit
  have h4 : α₂ ∈ Sec r y₂ s s' := X.sec'_sub C₂ Q₂ (X.α_mem C₂ Q₂)
  -- so `α₂ = α`
  obtain ⟨k, hk⟩ := hα
  have h5 : α₂ = α := by
    have e : P^[k % n] α = α₂ := by rw [Function.IsPeriodicPt.iterate_mod_apply (show
        Function.IsPeriodicPt P n α from Q.αfix)]; exact hk
    rcases Nat.eq_zero_or_pos (k % n) with h6 | h6
    · rw [h6] at e; exact e.symm
    · exact absurd (h3 h4) (e ▸ X.off hJ C Q h6 (Nat.mod_lt _ C.hn))
  -- the rays at `y₂` do not enter `Sec'`
  have h6 : Disjoint (ry r y₂ s ∪ ry r y₂ s') (Sec' r n y y' t t') := by
    rw [disjoint_left]
    intro w hw hw'
    have hy2 : y₂ ≠ y' := fun e => hne (by rw [← C₂.fix, e, Q.map'])
    have h7 := comp_sub (X.mid_mem C Q) (X.pair_conn C₂.land C₂.land') (fun w hw h8 => by
      rcases h8 with h8 | h8 | h8
      · exact disjoint_left.1 hdis hw h8
      · rcases hw with hw | hw
        exacts [disjoint_left.1 (X.ry_disj C₂.mem Q.mem' C₂.land Q.land hy2) hw h8,
            disjoint_left.1 (X.ry_disj C₂.mem Q.mem' C₂.land' Q.land hy2) hw h8]
      · rcases hw with hw | hw
        exacts [disjoint_left.1 (X.ry_disj C₂.mem Q.mem' C₂.land Q.land' hy2) hw h8,
            disjoint_left.1 (X.ry_disj C₂.mem Q.mem' C₂.land' Q.land' hy2) hw h8]) hw hw'
    obtain ⟨m, hm⟩ := C₂.per
    exact X.no_fixed hJ C Q one_pos (h7 (Or.inl (Or.inr ⟨1, o1, rfl⟩))) hm
  have h7 : Sec' r n y y' t t' ⊆ Sec r y₂ s s' := comp_sub m2 isPreconnected_connectedComponentIn
      (fun w hw h8 => disjoint_left.1 h6 h8 hw) (X.α_mem C Q) (h5 ▸ h4)
  -- an angle between `t` and `s`
  set ε := min ((t' - t) / 2 ^ n) (s - t) / 2 with hε
  have hm : 0 < min ((t' - t) / 2 ^ n) (s - t) := lt_min n4 (by linarith [hs.1])
  have e1 : 0 < ε := by rw [hε]; linarith
  have e2 : ε < (t' - t) / 2 ^ n := by
    have := min_le_left ((t' - t) / 2 ^ n) (s - t)
    rw [hε]
    linarith
  have e3 : ε < s - t := by have := min_le_right ((t' - t) / 2 ^ n) (s - t); rw [hε]; linarith
  obtain ⟨j, hj⟩ := X.angle_sec hJ C₂.mem C₂.lt (by linarith) C₂.land C₂.land' one_pos (h7
      (X.mem_sec' C Q (θ := t + ε) ⟨by linarith, by linarith⟩ one_pos))
  have := in01 (θ := t + ε) (by linarith) (by linarith [hs.2]) q1 q3 hj
  linarith [this.1]

/-- nested sectors: the left angles are ordered -/
lemma sec_le (hJ : Fib.Janiszewski) {a a' b b' : ℝ} {x x₂ : ℂ} (hx : x ∈ K) (a1 : 0 < a)
    (a2 : a < a') (a3 : a' < 1) (hx₂ : x₂ ∈ K) (b1 : 0 < b) (b2 : b < b') (b3 : b' < 1)
    (l : Ld r b x₂) (l' : Ld r b' x₂) (hsub : Sec r x a a' ⊆ Sec r x₂ b b') : b ≤ a :=
  by
  by_contra! h4
  have h6 : min ((b + a) / 2) ((a + a') / 2) ∈ Ioo a a' :=
    ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨k, hk⟩ :=
    X.angle_sec hJ hx₂ b2 (by linarith) l l' one_pos
      (hsub (X.mem_sec hx a2 (by linarith) h6 one_pos))
  have h7 := in01 (by linarith [h6.1]) (by linarith [h6.2]) b1 b3 hk
  have := min_le_left ((b + a) / 2) ((a + a') / 2)
  linarith [h7.1]

/-- a critical sector is contained in another one whose base point it does not contain -/
lemma sec_sub {y₂ : ℂ} {s s' : ℝ} (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t')
    (C₂ : Crit r K P n c y₂ s s') (h : y₂ ∉ Sec r y t t') : Sec r y t t' ⊆ Sec r y₂ s s' :=
  by
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have q1 := C₂.pos; have q2 := C₂.lt; have q3 := C₂.lt_one
  refine
    comp_sub
      (X.avoid C₂.mem (by linarith) (θ := (s + s') / 2) ⟨by linarith, by linarith⟩ one_pos)
      isPreconnected_connectedComponentIn (fun w hw h2 => ?_) C.crit C₂.crit
  rcases h2 with h2 | h2
  · exact
      disjoint_left.1
        (X.ry_sec hJ C.mem C.lt (by linarith) C.land C.land' C₂.mem h C₂.land fun _ =>
          C.none)
        h2 hw
  · exact
      disjoint_left.1
        (X.ry_sec hJ C.mem C.lt (by linarith) C.land C.land' C₂.mem h C₂.land' fun _ =>
          C.none)
        h2 hw

/--
**Uniqueness.** Two critical value sectors whose second fixed points are on one orbit are equal.
-/
theorem uniq {y₂ y₂' α₂ : ℂ} {s s' : ℝ} (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t')
    (Q : Pull r K P n y y' α t t') (C₂ : Crit r K P n c y₂ s s')
    (Q₂ : Pull r K P n y₂ y₂' α₂ s s') (hα : ∃ k, P^[k] α = α₂) (hα' : ∃ k, P^[k] α₂ = α) :
    t = s := by
  by_cases h : y₂ ∈ Sec r y t t'
  · exact
      (X.nest hJ C Q C₂ Q₂ (fun e => connectedComponentIn_subset _ _ h (Or.inl (Or.inl e)))
          h hα).elim
  by_cases h' : y ∈ Sec r y₂ s s'
  · exact
      (X.nest hJ C₂ Q₂ C Q (fun e => connectedComponentIn_subset _ _ h' (Or.inl (Or.inl e)))
          h' hα').elim
  exact
    le_antisymm
      (X.sec_le hJ C₂.mem C₂.pos C₂.lt C₂.lt_one C.mem C.pos C.lt C.lt_one C.land C.land'
        (X.sec_sub hJ C₂ C h'))
      (X.sec_le hJ C.mem C.pos C.lt C.lt_one C₂.mem C₂.pos C₂.lt C₂.lt_one C₂.land C₂.land'
        (X.sec_sub hJ C C₂ h))

end Dyn
end MLC.StarRot
