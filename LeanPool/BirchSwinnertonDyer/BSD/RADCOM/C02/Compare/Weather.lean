/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Wind
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Hit

/-!
# Day convex movement and extrapolation

Factor ward estimates as
* convexity of the three affine paths (at the given Day samples);
* Dawn bounds on c and hit paths by center stamps.
-/

public section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

/-- Convexity properties on day `g` of the cost of pouches under badges moving along affine paths.
-/
structure Weather (v : FinPlace F) (g : Day D.S v.1) : Prop where
  stamps {ξ I : Type} [Finite ξ] [Nonempty ξ] [Fintype I]
    {Y : I → Type} (x : ∀ i, ξ → Y i) (b d : I → Base) (z : Pouch D v.1 ξ) :
    ConvexTab fun t => tab g (z + ∑ i, badge D v.1 (b i + t • d i) (x i))
  move_double {ξ β : Type} [Finite ξ] [Nonempty ξ]
    (o d e : Base) (x : ξ → β) (z : Pouch D v.1 ξ) :
    ConvexTab fun t => tab g (z + double D v.1 o d e x 1 t)
  move_thump {ξ : Type} [Finite ξ] [Nonempty ξ]
    (q : Charge.Card F) (x : ξ → q.X) (o d : Base) (z : Pouch D v.1 ξ) :
    ConvexTab fun t => tab g (z + thump D v q x o d 1 t)

/-- Interface asserting that every day of a gala satisfies `Weather`. -/
class WeatherAPI : Prop where
  day {F : NF} {M A} {c : Camp F M A} (G : Gala c) (v j) :
    Weather v.val (G.day v j)

/-- Interface for price identities and bounds relating the `double` pouch to badges. -/
class DoubleAPI : Prop where
  price {D : Deck} {p : Nat.Primes} (g : Day D.S p) (ξ : Type) [Finite ξ] [Nonempty ξ] (o d e :
    Base)
    {s k : ℝ} (_hs : 0 < s) (_hk : 0 < k) :
    tab g (double D p o d e (@id ξ) s k + badge D p (s • o) id) = 0
  copy (D : Deck) (p : Nat.Primes) (ξ : Type) [Finite ξ] [Nonempty ξ] (o d e : Base)
    {k : ℝ} (_hk : 0 < k) :
    double D p o d e (@id ξ) 1 k ≤ badge D p o id

private lemma fade {f : ℝ → EReal} (h : ConvexTab f) {k} (hk : k ∈ Set.Ioc (0 : ℝ) 1)
    (B : ℝ) (hi : ∀ t > 0, f t ≤ f k + B) :
    f 1 ≤ f k := by
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hlt
  apply hb'.not_ge
  have ht : Tendsto (fun s : ℝ => (↑(b + s*B) : EReal)) (𝓝[>] 0) (𝓝 b) := by
    apply EReal.tendsto_coe.mpr
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) _).mul_const B).const_add b
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  let t := k + (1-k)/s
  have ht : 0 < t := add_pos_of_pos_of_nonneg hk.1 (div_nonneg (by linarith [hk.2]) hs.1.le)
  have hti : f t ≤ ↑(b+B) := by
    rw [EReal.coe_add]
    exact (hi t ht).trans (add_le_add hb.le le_rfl)
  convert h.le hb.le hti hs using 1
  · congr 1
    dsimp [t]
    field_simp [hs.1.ne']
    ring
  · congr 1
    ring

lemma fade_day [Finite ξ] (g : Day D.S p) (x : ℝ → Pouch D p ξ)
    (move : ∀ z, ConvexTab fun t => tab g (z + x t))
    {k} (hk : k ∈ Set.Ioc (0 : ℝ) 1) (B : ℝ)
    (hi : ∀ t > 0, x t ≤ x k + cash B) :
    Discount g (x 1) (x k) where
  le z := fade (move z) hk B fun t ht => by
    rw [← tab_cash, add_assoc]
    exact (tab g).monotone (add_le_add_right (hi t ht) _)

lemma thump_ctrl (v : FinPlace F) {q : Charge.Card F} (hq : q.Good)
    (x : ξ → q.X) (o d : Base) (hd : ‖d‖ = q.H) {t : ℝ} (ht : 0 < t) :
    badge D v.1 ((1:ℝ) • o) x ≤ thump D v q x o d 1 t ∧
    thump D v q x o d 1 t ≤ badge D v.1 ((1:ℝ) • o) x + cash (1 * q.Δ) := by
  have h : Scene.Step (D.a.site ((1:ℝ) • (o + t • d))) (D.a.site ((1:ℝ) • o)) (1*t*q.H) := by
    rw [← hd, ← Play.hit_dist zero_le_one ht.le o]
    exact .apt ..
  simpa only [thump, punch, ← stash_stamp, ← stash_cash, ← map_add, stash_le]
    using hq.dusk_ctrl v x (mul_nonneg zero_le_one ht.le) zero_le_one h

end OAI.NumberTheory.BSD.RADCOM.CT
