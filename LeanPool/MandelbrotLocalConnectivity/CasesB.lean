/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CasesA
public import LeanPool.MandelbrotLocalConnectivity.LitRenF
public import LeanPool.MandelbrotLocalConnectivity.RenRedA

/-! # `LitRen.Mil00bP.cases` proved: [Mil00b, Lemma 2.7]

`Mil00bR`: `Mil00bQ` without `cases`; `Mil00bR.full`. The proof uses `RaysLand` (periodic rays
land at repelling or parabolic points, and only periodic rays land there) and `StarRot.Orb`
(CasesA). It uses no field of `Mil00bQ`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.StarRot
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (cut)
open MLC.FinOrb (Gr)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c : ℂ}

lemma SameOrb.trans {a b d : ℝ} (h : SameOrb a b) (h' : SameOrb b d) : SameOrb a d := by
  obtain ⟨i, m, rfl⟩ := h; obtain ⟨j, m', rfl⟩ := h'
  exact ⟨j + i, 2 ^ j * m + m', by push_cast; ring⟩

/-- equal angles mod 1 -/
lemma fr_zero {a b : ℝ} : ¬ 0 < Int.fract (b - a) ↔ ∃ m : ℤ, b = a + m := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := fr_ex (b - a)
    exact ⟨k, by rw [le_antisymm (not_lt.1 h) (Int.fract_nonneg _)] at hk; linarith⟩
  · rintro ⟨m, rfl⟩ h
    rw [add_sub_cancel_left, Int.fract_intCast] at h; exact lt_irrefl _ h

/-- **[Mil00b, Lemma 2.7]**, for a point `z` with `f^n(z) = z`, `0` not on its orbit, all rays on
the orbit fixed by `2^n`. -/
theorem cases_dyn {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g)
    (hJ : Fib.Janiszewski) {z : ℂ} {n p : ℕ} (hn : 0 < n) (hz : z ∈ K) (hfix : P^[n] z = z)
    (h0 : ∀ i, P^[i] z ≠ 0)
    (hfx : ∀ i θ, Ld r θ (P^[i] z) → ∃ m : ℤ, 2 ^ n * θ = θ + m) (hp : P^[p] z = z) {θ : ℝ}
        (hθ : Ld r θ z) :
    ((∀ x, Ld r x z → ∃ m : ℤ, 2 ^ p * x = x + m) ∧ ∀ x₁ x₂ x₃, Ld r x₁ z → Ld r x₂ z → Ld r x₃ z
        → (∃ m : ℤ, x₁ = x₂ + m) ∨ (∃ m : ℤ, x₂ = x₃ + m) ∨ ∃ m : ℤ, x₁ = x₃ + m) ∨
    ∀ x, Ld r x z → SameOrb θ x := by
  by_cases h2 : ∃ θ', Ld r θ' z ∧ 0 < Int.fract (θ' - θ)
  swap
  · refine Or.inr fun x hx => ?_
    obtain ⟨m, hm⟩ := fr_zero.1 fun h => h2 ⟨x, hx, h⟩
    exact ⟨0, m, by simpa using hm⟩
  obtain ⟨θ', hθ', hpos⟩ := h2
  have hmod : ∀ i, P^[i] z = P^[i % n] z := fun i => by
    conv_lhs => rw [← Nat.mod_add_div i n, Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed hfix]
  -- two rays at each point
  have two : ∀ i α, Ld r α (P^[i] z) → ∃ β, Ld r β (P^[i] z) ∧ 0 < Int.fract (β - α) :=
      fun i α hα => by
    by_contra! hcon
    obtain ⟨m, hm⟩ := fr_zero.1 (not_lt.2 (hcon _ (X.ld_iter hθ i)))
    obtain ⟨m', hm'⟩ := fr_zero.1 (not_lt.2 (hcon _ (X.ld_iter hθ' i)))
    have h3 := X.order_iter hJ hz (m := i) (fun j _ => h0 j)
      hθ hθ hθ' (by rw [sub_self, Int.fract_zero]; exact hpos)
    rw [sub_self, Int.fract_zero] at h3
    exact fr_zero.2 ⟨m' - m, by rw [hm, hm']; push_cast; ring⟩ h3
  -- a shortest pair
  let A : Set ℝ := insert 0 (Fx n)
  have hA : A.Finite := (Fx_card hn).1.insert 0
  let S : Set (ℕ × ℝ × ℝ) := {v | v.1 < n ∧ (v.2.1 ∈ A ∧ v.2.2 ∈ A) ∧ Ld r v.2.1 (P^[v.1] z)
      ∧ Ld r v.2.2 (P^[v.1] z) ∧ 0 < Int.fract (v.2.2 - v.2.1)}
  have hS : S.Finite := ((finite_lt_nat n).prod (hA.prod hA)).subset fun v hv => ⟨hv.1, hv.2.1⟩
  have red : ∀ i α, Ld r α (P^[i] z) → Int.fract α ∈ A ∧ Ld r (Int.fract α) (P^[i % n] z) :=
      fun i α h => by
    obtain ⟨k, hk⟩ := fr_ex α
    have h3 : Ld r (Int.fract α) (P^[i] z) := by
      have := X.ld_add (-k) h
      rwa [show α + ((-k : ℤ) : ℝ) = Int.fract α by push_cast; linarith] at this
    refine ⟨?_, hmod i ▸ h3⟩
    rcases (Int.fract_nonneg α).lt_or_eq with h4 | h4
    · exact Or.inr ⟨h4, Int.fract_lt_one _, hfx i _ h3⟩
    · exact Or.inl h4.symm
  have fr2 : ∀ α β : ℝ, Int.fract (Int.fract β - Int.fract α) = Int.fract (β - α) := fun α β => by
    obtain ⟨k, hk⟩ := fr_ex α; obtain ⟨j, hj⟩ := fr_ex β
    exact fr_congr ⟨k - j, by push_cast; linarith⟩
  have memS : ∀ i α β, Ld r α (P^[i] z) → Ld r β (P^[i] z) → 0 < Int.fract (β - α) → (i % n,
      Int.fract α, Int.fract β) ∈ S := fun i α β ha hb h =>
    ⟨Nat.mod_lt _ hn, ⟨(red i α ha).1, (red i β hb).1⟩, (red i α ha).2, (red i β hb).2,
        by change 0 < Int.fract (Int.fract β - Int.fract α); rw [fr2]; exact h⟩
  obtain ⟨⟨i₀, t, t'⟩, ⟨-, -, ht, ht', htt⟩, hmin⟩ := Set.exists_min_image S (fun v => Int.fract
      (v.2.2 - v.2.1)) hS ⟨_, memS 0 θ θ' hθ hθ' hpos⟩
  dsimp only at ht ht' htt hmin
  set y := P^[i₀] z with hy
  have hyi : ∀ i, P^[i] y = P^[i + i₀] z := fun i => (Function.iterate_add_apply _ _ _ _).symm
  have O : Orb r K P n y t t' :=
    { hn := hn
      mem := X.mem_iter hz i₀
      fix := by rw [hy, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
          hfix]
      ne := fun i => by rw [hyi]; exact h0 _
      fx := fun i α h => hfx (i + i₀) α (hyi i ▸ h)
      land := ht
      land' := ht'
      pos := htt
      min := fun i α β ha hb h => by
        have := hmin _ (memS (i + i₀) α β (hyi i ▸ ha) (hyi i ▸ hb) h)
        dsimp only at this
        rwa [fr2] at this
      two := fun i α h => by rw [hyi] at h ⊢; exact two _ α h }
  have hpt : ∃ m : ℤ, 2 ^ n * t = t + m := hfx i₀ t ht
  have hpt' : ∃ m : ℤ, 2 ^ n * t' = t' + m := hfx i₀ t' ht'
  -- from `y` back to `z`
  have fwd : ∀ x, Ld r x z → Ld r (2 ^ i₀ * x) y := fun x hx => X.ld_iter hx i₀
  by_cases hs : SameOrb t t' ∨ SameOrb t' t
  · have hs' : SameOrb t t' := hs.elim id (orb_symm hn hpt')
    obtain ⟨k, hk⟩ := hs'
    refine Or.inr fun x hx => ?_
    have h3 := O.all X hJ hk (fwd θ hθ)
    have h4 := O.all X hJ hk (fwd x hx)
    have h5 : SameOrb θ (2 ^ i₀ * θ) := ⟨i₀, 0, by simp⟩
    have h6 : SameOrb x (2 ^ i₀ * x) := ⟨i₀, 0, by simp⟩
    exact ((h5.trans (orb_symm hn hpt h3)).trans h4).trans (orb_symm hn (hfx 0 x hx) h6)
  · -- two rays at `y`, both fixed by `2^p`
    have h3 : ∀ s, Ld r s y → (∃ m : ℤ, s = t + m) ∨ ∃ m : ℤ, s = t' + m := fun s hsy => by
      by_contra! hcon
      refine hs (O.three X hJ hsy ?_ ?_)
      · exact not_not.1 fun h => by
          obtain ⟨m, hm⟩ := fr_zero.1 h
          exact hcon.1 m hm
      · exact not_not.1 fun h => by
          obtain ⟨m, hm⟩ := fr_zero.1 h
          exact hcon.2 m hm
    have hpy : P^[p] y = y := by rw [hy, ← Function.iterate_add_apply, Nat.add_comm,
        Function.iterate_add_apply, hp]
    have hper : ∀ s, Ld r s y → ∃ m : ℤ, 2 ^ p * s = s + m := by
      have ht2 : ∃ m : ℤ, 2 ^ p * t = t + m := by
        have h4 := X.ld_iter ht p
        rw [hpy] at h4
        rcases h3 _ h4 with h5 | ⟨m, h5⟩
        · exact h5
        · exact absurd (Or.inl ⟨p, -m, by push_cast; linarith⟩) hs
      have ht2' : ∃ m : ℤ, 2 ^ p * t' = t' + m := by
        have h4 := X.ld_iter ht' p
        rw [hpy] at h4
        rcases h3 _ h4 with ⟨m, h5⟩ | h5
        · exact absurd (Or.inr ⟨p, -m, by push_cast; linarith⟩) hs
        · exact h5
      intro s hsy
      rcases h3 s hsy with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · obtain ⟨a, ha⟩ := ht2; exact ⟨a + 2 ^ p * m - m, by push_cast; linear_combination ha⟩
      · obtain ⟨a, ha⟩ := ht2'; exact ⟨a + 2 ^ p * m - m, by push_cast; linear_combination ha⟩
    -- `x = 2^e 2^{i₀} x` mod 1, `e = n i₀ - i₀`
    have hle : i₀ ≤ n * i₀ := Nat.le_mul_of_pos_left i₀ hn
    have bk : ∀ x, Ld r x z → ∃ m : ℤ, 2 ^ (n * i₀ - i₀) * (2 ^ i₀ * x) = x + m := fun x hx => by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]; exact fix_mul (hfx 0 x hx) i₀
    set e := n * i₀ - i₀
    have inj : ∀ x x', Ld r x z → Ld r x' z → (∃ m : ℤ, 2 ^ i₀ * x = 2 ^ i₀ * x' + m) → ∃ m : ℤ,
        x = x' + m := fun x x' hx hx' ⟨m, hm⟩ => by
      obtain ⟨a, ha⟩ := bk x hx; obtain ⟨b, hb⟩ := bk x' hx'
      exact ⟨2 ^ e * m + b - a, by push_cast; linear_combination (2 : ℝ) ^ e * hm + hb - ha⟩
    refine Or.inl ⟨fun x hx => ?_, fun x₁ x₂ x₃ a1 a2 a3 => ?_⟩
    · obtain ⟨m, hm⟩ := hper _ (fwd x hx)
      obtain ⟨a, ha⟩ := bk x hx
      exact ⟨2 ^ e * m + a - 2 ^ p * a, by push_cast; linear_combination (2 : ℝ) ^ e * hm + ha -
          (2 : ℝ) ^ p * ha⟩
    · have pig : ∀ {u v w : ℝ}, (∃ m : ℤ, u = w + m) → (∃ m : ℤ, v = w + m) → ∃ m : ℤ, u =
        v + m := fun ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨m - m', by push_cast; linarith⟩
      rcases h3 _ (fwd x₁ a1) with b1 | b1 <;> rcases h3 _ (fwd x₂ a2) with b2 | b2 <;> rcases h3
          _ (fwd x₃ a3) with b3 | b3
      · exact Or.inl (inj _ _ a1 a2 (pig b1 b2))
      · exact Or.inl (inj _ _ a1 a2 (pig b1 b2))
      · exact Or.inr (Or.inr (inj _ _ a1 a3 (pig b1 b3)))
      · exact Or.inr (Or.inl (inj _ _ a2 a3 (pig b2 b3)))
      · exact Or.inr (Or.inl (inj _ _ a2 a3 (pig b2 b3)))
      · exact Or.inr (Or.inr (inj _ _ a1 a3 (pig b1 b3)))
      · exact Or.inl (inj _ _ a1 a2 (pig b1 b2))
      · exact Or.inl (inj _ _ a1 a2 (pig b1 b2))

/-- **The field `cases` of `Mil00bP`** ([Mil00b, Lemma 2.7]) -/
theorem cases_of (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) :
    ∀ c ∈ M, ∀ (z : ℂ) (p : ℕ) (θ : ℝ), 0 < p → Function.minimalPeriod (f c) z = p → (∃ n,
        0 < n ∧ PerAng n θ) → Lands R c θ z →
    ((∀ x, Lands R c x z → ∃ m : ℤ, 2 ^ p * x = x + m) ∧ ∀ x₁ x₂ x₃, Lands R c x₁ z → Lands R c x₂
        z → Lands R c x₃ z → (∃ m : ℤ, x₁ = x₂ + m) ∨ (∃ m : ℤ, x₂ = x₃ + m) ∨ ∃ m : ℤ, x₁ =
        x₃ + m) ∨
    ∀ x, Lands R c x z → SameOrb θ x := by
  rintro c hc z p θ - hp ⟨n, hn, ⟨m, hm⟩, -⟩ hθ
  have X := dyn hR hY hRY hc
  have hRL' := hRL Y (ParamFacts.ext_of_boe hY) c (Gr_fill (zero_fill hc))
  -- the points of the orbit are repelling or parabolic
  have pt : ∀ i, (f c)^[n] ((f c)^[i] z) = (f c)^[i] z ∧ (1 < ‖deriv (f c)^[n] ((f c)^[i]
      z)‖ ∨ ∃ q : ℕ, 0 < q ∧ deriv (f c)^[n] ((f c)^[i] z) ^ q = 1) := fun i => by
    obtain ⟨w, h1, h2, h3⟩ := (hRL' (2 ^ i * θ)).1 n hn ⟨2 ^ i * m,
        by push_cast; linear_combination (2 : ℝ) ^ i * hm⟩
    obtain rfl : w = (f c)^[i] z := tendsto_nhds_unique h1 (lands_iff hRY hc (X.ld_iter hθ i))
    exact ⟨h2, h3⟩
  have hne : ∀ i, (f c)^[i] z ≠ 0 := fun i => by
    refine orbit_ne (a := c) (n := n) (y := (f c)^[i] z) (fun h => ?_) 0 hn
    rcases (pt i).2 with h1 | ⟨q, hq, h1⟩
    · rw [h, norm_zero] at h1; linarith
    · rw [h, zero_pow hq.ne'] at h1; exact zero_ne_one h1
  -- `z` is in the filled Julia set
  have hzK : z ∈ fill c := by
    by_contra h
    have h3 := Gr_pos h
    have h4 : Tendsto (fun s : ℝ => Gr c (R c θ s)) (𝓝[>] 0) (𝓝 (Gr c z)) := (X.gc.tendsto _).comp
        hθ
    have h5 := tendsto_nhds_unique h4 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs using (X.gr θ s hs).symm))
    exact h3.ne' h5
  refine cases_dyn X hJ hn hzK (pt 0).1 hne (fun i x hx => ?_) (hp ▸
      Function.iterate_minimalPeriod) hθ
  refine X.all_fixed hJ (X.mem_iter hzK i) (pt i).1 (fun j _ => ?_) (fun x' hx' => (hRL'
      x').2 _ n hn (pt i).1 (pt i).2 (lands_iff hRY hc hx')) (X.ld_iter hθ i) ⟨2 ^ i * m,
      by push_cast; linear_combination (2 : ℝ) ^ i * hm⟩ hx
  rw [← Function.iterate_add_apply]; exact hne _

-- names for `Mil00bR`
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (cut)

/--
**[Mil00b], the parts on orbit portraits that are used for `LitRen`, without the ray period and
Lemma 2.7.** `Mil00bQ` without its field `cases`, which is proved (`Mil00bR.full`). ALL FIELDS ARE
PROVED where used (`LitRen.Mil00bS.full`), for `c ∈ M`. `Crit (R c) (fill c) (f c) n c y t t'`
says that the rays `t < t'` in `(0, 1)`, of exact period `n`, bound the critical value sector,
based at `y`.
-/
structure Mil00bR (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  /--
  **Theorem 1.1**: "Let `O` be an orbit of period `p ≥ 1` for `f = f_c`. If there are `v ≥ 2`
  dynamic rays landing at each point of `O`, then there is one and only one sector `S₁` based at
  some point `z₁ ∈ O` which contains the critical value `c = f(0)`, and whose
    closure contains no point other than `z₁` of the orbit `O`." The angles: "let `0 < t₋ < t₊ <
    1` be the angles of the two dynamic rays which bound the critical value sector" (before
    Theorem 1.2); all angles of the portrait have the same period [Lemma 2.3(3)].
  -/
  sector :
    ∀ c ∈ M,
      ∀ (z : ℂ) (n p : ℕ) (θ θ' : ℝ),
        0 < n →
          0 < p →
            (f c)^[p] z = z →
              PerAng n θ →
                Lands R c θ z →
                  Lands R c θ' z →
                    (∀ m : ℤ, θ' ≠ θ + m) →
                      ∃ (j : ℕ) (t t' : ℝ), Crit (R c) (fill c) (f c) n c ((f c)^[j] z) t t'
  /--
  **Lemma 8.1**: "The dynamic rays of angle `t₁' = t₋ + ℓ/2^n` and `t₂' = t₊ - ℓ/2^n` land at a
  common point `z' ≠ z₁` in `S ∩ f^{-n}(z₁)`. Let `S' ⊂ S` be the region bounded by `∂S` together
  with these two rays and their common landing point. Then the map `f^n` carries `S'` onto `S` by
  a
    proper map of degree two, with critical value equal to the critical value `f(0) = c`." After
    it, for `z₁` repelling, with a thickened sector `T ⊃ S ∪ D_ε`, `U = T ∩ {G_K < 1}`: "`U'` is
    compactly contained in `U`, and `f_c^n` carries `U'` onto `U` by a proper map of degree two.
    In other words,
    `f_c^n|U'` is a quadratic-like map. Evidently the forward orbit of a point `z ∈ U'` under
    `f_c^n` is contained in `U'` if and only if `z` belongs to the small filled Julia set `K'`",
    and `K'` consists of "all `z` in the closure of `S'` such that the entire forward orbit of `z`
    under `f^n` is
    bounded and contained in" this closure. `U ⊇ closure S ∩ K(f_c)`, since `T` contains `S ∪ D_ε`
    and the two rays. The quadratic-like map is written with Riemann maps, as everywhere in this
    project (`QE`); `e` is its critical point.
  -/
  pull :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' →
          1 < ‖deriv (f c)^[n] y‖ →
            ∃ y' ∈ fill c,
              y' ≠ y ∧
                (f c)^[n] y' = y ∧
                  Lands R c (t + (t' - t) / 2 ^ n) y' ∧
                    Lands R c (t' - (t' - t) / 2 ^ n) y' ∧
                      MapsTo (f c)^[n] (Sec' (R c) n y y' t t') (Sec (R c) y t t') ∧
                        ∃ (U' U : Set ℂ) (e : ℂ),
                          QE (f c)^[n] U' U e ∧
                            (f c)^[n] e = c ∧
                              closure (Sec (R c) y t t') ∩ fill c ⊆ U ∧
                                Kf (f c)^[n] U' =
                                  {z |
                                    z ∈ fill c ∧
                                      ∀ k : ℕ,
                                        ((f c)^[n])^[k] z ∈
                                          closure (Sec' (R c) n y y' t t')}
  /--
  **Theorem 1.2** for a repelling orbit: "The two corresponding parameter rays land at a single
  point `r_P` of the parameter plane. These rays, together with their landing point, cut the plane
  into two open subsets `W_P` and `ℂ ∖ closure W_P` with the following property: A quadratic map
  `f_c` has a repelling
    orbit with portrait `P` if and only if `c ∈ W_P`, and has a parabolic orbit with portrait `P`
    if and only if `c = r_P`"; and "`c = 0` … does not belong to any wake `W_P` with `P ≠ {{0}}`"
    (proof of Corollary 1.3).
  -/
  wake :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' →
          1 < ‖deriv (f c)^[n] y‖ →
            ∃ r,
              Portrait Φ n t t' r ∧
                c ∉ cut Φ t t' r ∧ c ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0
  /--
  **Theorem 1.4**: "If `c` is any parabolic point in `M`, then the portrait `P = P(O)` of its
  parabolic orbit is a non-trivial portrait. That is, if we exclude the special case `c = 1/4`,
  then at least two `K`-rays must land on each parabolic orbit point." Here for the multiplier `1`
  and the
    period `n ≥ 2` (for `c = 1/4` the parabolic point is fixed). -/
  nontrivial :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ),
        2 ≤ n →
          Function.minimalPeriod (f c) y = n →
            deriv (f c)^[n] y = 1 →
              ∃ θ θ' : ℝ, Lands R c θ y ∧ Lands R c θ' y ∧ ∀ m : ℤ, θ' ≠ θ + m
  /--
  **Theorem 1.2** for a parabolic orbit: "A quadratic map `f_c` … has a parabolic orbit with
  portrait `P` if and only if `c = r_P`", where `r_P` is the common landing point of the parameter
  rays `t₋`, `t₊`. Here for the multiplier `1`.
  -/
  root :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' → deriv (f c)^[n] y = 1 → Portrait Φ n t t' c

/-- `Mil00bQ` with its field `cases` proved -/
theorem Mil00bR.full (P : Mil00bR Φ R) (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R)
    (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) : Mil00bQ Φ R :=
  ⟨P.sector, cases_of hJ hR hY hRY hRL, P.pull, P.wake, P.nontrivial, P.root⟩

end MLC.LitRen
