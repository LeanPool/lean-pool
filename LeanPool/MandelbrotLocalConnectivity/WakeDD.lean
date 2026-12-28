/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WakeDC
public import LeanPool.MandelbrotLocalConnectivity.PullF

/-!
# The wake theorem for all parameters, IV: the field `wake`

* `pair_of`: the two angles of a critical value sector satisfy the conditions `Pair`;
* `wake_of`: **[Mil00b, Theorem 1.2] for a repelling orbit**, as it is used in `LitRen`
  (`LitRen.Mil00bT.wake`).
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.WakeD
open MLC.FinOrb MLC.RecordWire MLC.DynR
open MLC.Crossing (rayG cut)
open MLC.StarRot (Ex Ld ry Crit)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

variable {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c y : ℂ} {n : ℕ} {t t' : ℝ}

/-- **The angles of a critical value sector.** -/
theorem pair_of (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R) (hY : Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) (hc : c ∈ M) (C : Crit (R c) (fill c) (f c) n c y t t') :
    Pair n t t' := by
  have X := StarRot.dyn hR hY hRY hc
  have key : ∀ θ, Ld (R c) θ y → ∀ (i : ℕ) (m : ℤ), 2 ^ i * θ + m ∉ Ioo t t' :=
    fun θ h1 i m h =>
    by
    have h2 : Ld (R c) (2 ^ i * θ + m) ((f c)^[i] y) := X.ld_add m (X.ld_iter h1 i)
    exact
      disjoint_left.1 (X.orbit_ry hJ C i h2) (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
        (X.mem_sec C.mem C.lt (by linarith [C.pos, C.lt_one]) h one_pos)
  refine
    ⟨C.hn, C.pos, C.lt, C.lt_one, C.per, C.per', key t C.land, key t' C.land', fun m h =>
      ?_⟩
  have O := LitRen.orb_same hJ hR hY hRY hRL hc C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have h1 : Int.fract (2 ^ (n - 1) * t' - 2 ^ (n - 1) * t) = (t' - t) / 2 := by
    rw [← mul_sub, h, Int.fract_add_intCast, Int.fract_eq_self]; constructor <;> linarith
  have h2 : Int.fract (t' - t) = t' - t := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have h3 :=
    O.min (n - 1) _ _ (X.ld_iter C.land _) (X.ld_iter C.land' _) (by rw [h1]; linarith)
  rw [h1, h2] at h3; linarith

/-- the parameter of a critical value sector at a repelling point is one of `To` -/
lemma to_of (hY : Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = rayG (fun w => Y w c) θ t) (hc : c ∈ M)
    (C : Crit (R c) (fill c) (f c) n c y t t') (hrep : 1 < ‖deriv (f c)^[n] y‖) :
    c ∈ To Y n t t' :=
  ⟨def_conn hY (Gr_eq_zero hc) t, def_conn hY (Gr_eq_zero hc) t', y,
    (lands_M hY hRY hc).2 C.land, (lands_M hY hRY hc).2 C.land', hrep⟩

/-- the landing point of the two parameter rays is the root of a portrait -/
lemma portrait_of {r : ℂ} (P : Pair n t t')
    (hex : ∀ k, 0 < k → k < n → ∀ m : ℤ, 2 ^ k * t ≠ t + m) (hr : r ∈ M)
    (h : Fib.PLands Φ t r) (h' : Fib.PLands Φ t' r)
    (hw : ∃ w, (f r)^[n] w = w ∧ deriv (f r)^[n] w = 1) : Fib.Portrait Φ n t t' r :=
  by
  refine ⟨?_, P.pos, P.lt, P.lt_one, P.per, P.per', hex, hr, h, h', fun hA => ?_⟩
  · by_contra! h2
    have h1 := P.hn
    obtain rfl : n = 1 := by omega
    obtain ⟨m, hm⟩ := P.per
    exact noint (x := t) P.pos (P.lt.trans P.lt_one) m (by rw [pow_one] at hm; linarith)
  · obtain ⟨w, h1, h2⟩ := hw
    have := hA n P.hn w h1
    rw [h2, norm_one] at this; exact lt_irrefl _ this

/-- **[Mil00b, Theorem 1.2] for a repelling orbit**: the field `wake` of `LitRen.Mil00bT`.
-/
theorem wake_of (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R) (hY : Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) (hΦ : Crossing.ExtMap Φ)
    (dh : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) :
    ∀ c ∈ M,
      ∀ (n : ℕ) (y : ℂ) (t t' : ℝ),
        Crit (R c) (fill c) (f c) n c y t t' →
          1 < ‖deriv (f c)^[n] y‖ →
            ∃ r,
              Fib.Portrait Φ n t t' r ∧
                c ∉ cut Φ t t' r ∧ c ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0 :=
  by
  intro c hc n y t t' C hrep
  have P := pair_of hJ hR hY hRY hRL hc C
  obtain ⟨r, hr, h1, h2, ⟨w, -, h3⟩, h4, h5, -⟩ :=
    core hY hΦ dh hJ P (to_of hY hRY hc C hrep)
  exact ⟨r, portrait_of P C.exact hr h1 h2 ⟨w, h3⟩, h4, h5⟩

end MLC.WakeD
