/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverF
public import LeanPool.MandelbrotLocalConnectivity.TnBB
public import LeanPool.MandelbrotLocalConnectivity.TnCB

/-! # The tuning data, package M, III: `InCopy`

Paper proof: `notes-review/TunPackages-proof.md`, M6. If `0` has exact period `p ≥ 2` under `f_c`,
then `c` lies in the copy of a portrait of period `p` and is not its root (`inCopy`).
No quadratic-like restriction is needed: no ray lands at `c`, so `c` is on the orbit of the second
fixed point of a critical value sector (`Hyps.exists_sector`); the multiplier there is `0`, so it
is the critical point of the restriction, and
its image is `c`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb MLC.Centers
open MLC.Tun (Po Co)
open MLC.Prim (fill)
open MLC.Btt (Phi Rb Yb)

variable {p : ℕ} {c : ℂ}

/-- the multiplier vanishes on the orbit of a periodic critical point -/
lemma mult_zero (hp : 0 < p) (h0 : (f c)^[p] 0 = 0) (i : ℕ) :
    deriv (f c)^[p] ((f c)^[i] 0) = 0 :=
  by
  rw [mult_shift hp h0 i]
  by_contra h
  exact orbit_ne (a := c) h 0 hp rfl

/-- a map with a periodic critical point has no other cycle that is not repelling -/
lemma simple_center (hp : 0 < p) (h0 : (f c)^[p] 0 = 0) : Simple c p := fun z hz h1 =>
  by
  by_cases h : ∃ i, (f c)^[i] 0 = z
  · obtain ⟨i, rfl⟩ := h
    rw [mult_zero hp h0] at h1; exact zero_ne_one h1
  · push Not at h
    have h2 : 1 < ‖deriv (f c)^[p] z‖ :=
      AMap.repellingP hp hp h0 ⟨0, by
        simp only [Nat.add_zero, Function.iterate_mul, Function.iterate_fixed h0]
        exact tendsto_const_nhds⟩
        hz h
    rw [h1, norm_one] at h2; exact lt_irrefl _ h2

theorem inCopy : Tun.InCopy := fun c p hper hp2 => by
  have hp : 0 < p := by omega
  have h0 : (f c)^[p] 0 = 0 := by rw [← hper]; exact Function.iterate_minimalPeriod
  have hf0 : f c 0 = c := by simp [f]
  have hi0 : (0 : ℂ) ∈ intK c := CoverFacts.attr_intK hp h0 (by
    have := mult_zero hp h0 0; rw [Function.iterate_zero_apply]
    at this; rw [this, norm_zero]; exact one_pos)
  have hc : c ∈ M := Btt.mem_M_of_Gr (interior_subset hi0)
  have hs := simple_center hp h0
  have hcp : Function.minimalPeriod (f c) c = p := by
    have h1 := Function.minimalPeriod_apply (f := f c) (x := (0 : ℂ)) (Function.mk_mem_periodicPts
        hp h0)
    rw [hf0] at h1; exact h1.trans hper
  have hci : c ∈ intK c := by have h2 := f_intK hi0; rwa [hf0] at h2
  obtain ⟨t, α, i, ⟨y, t', y', U', U, e, D⟩, hi⟩ := hyps.exists_sector hc hp2 hs hcp fun θ _ h =>
      not_int hc h hci
  have C := D.crit; have Q := D.pull
  -- `α` is on the orbit of `0`, so it is the critical point of the restriction, and `α = c`
  have hα : α = (f c)^[p * i - i + 1] 0 := by
    have h1 := back (i := i) hp Q.αfix
    rw [← hi] at h1
    rw [Function.iterate_succ_apply, hf0, h1]
  have h1 : α = e := D.ql.crit (Pseudo.f_iter_diff c p) D.αmem (by rw [hα]; exact mult_zero hp h0 _)
  have h2 : α = c := by rw [← Q.αfix, h1]; exact D.val
  subst h2
  obtain ⟨r, P, w1, w2⟩ := hyps.port.wake α hc p y t t' C D.rep
  have hw := mem_wake P w1 w2
  have hr : α ≠ r := fun h => root_not P (h ▸ hw)
  refine ⟨t, t', r, P, (co_iff P hc hr).2 ⟨hw, fun k => ?_⟩, hr⟩
  have h3 : Thurston.z α (k * p + 1) = α := by
    change (f α)^[k * p + 1] 0 = _
    rw [Function.iterate_succ_apply, hf0, Nat.mul_comm, Function.iterate_mul,
        Function.iterate_fixed Q.αfix]
  rw [h3, (s4_eq D).1]
  exact subset_closure ((itf.dyn hc).α_mem C Q)

end MLC.Tn
