/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnOA

/-! # The tuning data, package O, II: the roots of the letters

Paper proof: `notes-review/TunPackages-proof.md`, O2.
* `parent`: a parabolic parameter whose cycle has period `p ≥ 2` and multiplier `≠ 1` is in a copy
  of period `p`;
* `sat_root`: the root of a maximal satellite portrait of period `n` is `cardioid l`, `l` a
  primitive `n`-th root of unity;
* `prim_root`: the root of a primitive portrait is not on the closed main cardioid. -/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb MLC.Centers
open MLC.Tun (Po Co HRes q4 Tuned Kn)
open MLC.Prim (fill)
open MLC.Pseudo (Lands)
open MLC.Btt (Phi Rb Yb)

variable {n m p q : ℕ} {t t' s s' : ℝ} {r u c y l : ℂ}

/-- the portrait of a critical value sector that contains the orbit of the critical value -/
lemma co_of_data {y y' α e : ℂ} {U' U : Set ℂ} (hc : c ∈ M)
    (D : Data Rb c p y t t' y' α U' U e)
    (h : ∀ k : ℕ, ((f c)^[p])^[k] c ∈ closure (Sec' (Rb c) p y y' t t')) :
    ∃ r, Po p t t' r ∧ c ∈ Co p t t' r :=
  by
  obtain ⟨r, P, w1, w2⟩ := hyps.port.wake c hc p y t t' D.crit D.rep
  have hw := mem_wake P w1 w2
  refine ⟨r, P, (co_iff P hc fun h => root_not P (h ▸ hw)).2 ⟨hw, fun k => ?_⟩⟩
  have h3 : Thurston.z c (k * p + 1) = ((f c)^[p])^[k] c :=
    by
    change (f c)^[k * p + 1] 0 = _
    rw [Function.iterate_succ_apply, show f c 0 = c by simp [f], Nat.mul_comm,
      Function.iterate_mul]
  rw [h3, (s4_eq D).1]; exact h k

theorem parent (P : Po n t t' r) (hy : IsCycle r p y l) (hl : IsPrimitiveRoot l q) (e : p * q = n)
    (C : Crit (Rb r) (fill r) (f r) n r y t t') (hd : deriv (f r)^[n] y = 1) (hp : 2 ≤ p)
    (hq : 2 ≤ q) :
    ∃ s s' u, Po p s s' u ∧ r ∈ Co p s s' u := by
  have hr := P.root_mem
  have hp0 := hy.pos
  have hn := C.hn
  have X := itf.dyn hr
  have hpn : p < n := by rw [← e]; nlinarith
  have hl1 : ‖l‖ = 1 := hl.norm'_eq_one (by omega)
  have hs : Simple r p := fun z hz h1 => by
    obtain ⟨i, rfl⟩ := RootMap.oneCycle Flw.flower r y l p q hy (by omega) hl z p hp0 hz (by rw
        [h1, norm_one])
    rw [mult_shift hp0 hy.fix, hy.mult] at h1
    exact hl.ne_one (by omega) h1
  have hno : ∀ θ : ℝ, (∃ m : ℤ, 2 ^ p * θ = θ + m) → ¬ Lands Rb r θ y := fun θ ⟨m, hm⟩ hθ => by
    have h1 : ∃ m : ℤ, 2 ^ p * t = t + m := by
      rcases cases_of itf.jan itf.rays itf.boe itf.eq itf.land r hr y p t hp0 hy.per ⟨n, hn,
          C.perAng⟩ C.land with ⟨h2, -⟩ | h2
      · exact h2 t C.land
      · obtain ⟨j, k, hk⟩ := orb_symm hn C.per (h2 θ hθ)
        exact ⟨2 ^ j * m + 2 ^ p * k - k, by push_cast; linear_combination (2 ^ p - 1 : ℝ)
            * hk + (2 : ℝ) ^ j * hm⟩
    obtain ⟨k, hk⟩ := h1
    exact C.exact p hp0 hpn k hk
  obtain ⟨s, α, i, ⟨y₂, s', y', U', U, e', D⟩, hi⟩ := hyps.exists_sector hr hp hs hy.per hno
  have C₂ := D.crit; have Q := D.pull
  obtain ⟨B, b⟩ := exists_basin' hr hy (by omega) hl e hd C
  have hne : y ≠ y₂ := fun h => by
    have h1 := D.rep
    rw [← h, hy.mult, hl1] at h1; exact lt_irrefl _ h1
  have hint : ∀ z ∈ intK r, z ∈ fill r ∧ z ≠ y₂ := fun z hz => ⟨int_fill hz, fun h => not_int hr
      C₂.land (h ▸ hz)⟩
  have hyS : y ∈ Sec (Rb r) y₂ s s' := by
    refine in_sec hr C₂ (b.conn.subset_closure (subset_insert _ _) (insert_subset b.clos
        subset_closure)) ?_ (mem_insert_of_mem _ b.mem) C₂.crit (mem_insert _ _)
    rintro z (rfl | hz)
    exacts [⟨C.mem, hne⟩, hint z (b.int hz)]
  have hα : y = α := by
    have h1 : Function.IsPeriodicPt (f r) p α := Q.αfix
    rw [← h1.iterate_mod_apply] at hi
    by_contra h2
    refine X.off itf.jan C₂ Q (i := i % p) (Nat.pos_of_ne_zero fun h => h2 (by rw [hi, h]; rfl))
        (Nat.mod_lt _ hp0) ?_
    rw [← hi]; exact hyS
  -- the images of the basin stay in the restriction
  set A : ℕ → Set ℂ := fun k => insert y ((f r)^[p * k] '' B)
  have hfy : ∀ k, (f r)^[p * k] y = y := fun k => by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hy.fix k
  have hint' : ∀ k, ∀ z ∈ B, (f r)^[k] z ∈ intK r := fun k z hz => by
    induction k with
    | zero => exact b.int hz
    | succ k ih => rw [Function.iterate_succ_apply']; exact f_intK ih
  have hAc : ∀ k, IsPreconnected (A k) := fun k => by
    have hc : Continuous (f r)^[p * k] := (Pseudo.f_iter_diff r _).continuous
    have h1 := map_mem_closure hc b.clos (mapsTo_image _ _)
    rw [hfy] at h1
    exact (b.conn.image _ hc.continuousOn).subset_closure (subset_insert _ _) (insert_subset h1
        subset_closure)
  have hAK : ∀ k, ∀ z ∈ A k, z ∈ fill r ∧ z ≠ y₂ := by
    rintro k z (rfl | ⟨w, hw, rfl⟩)
    exacts [⟨C.mem, hne⟩, hint _ (hint' _ w hw)]
  have hAU : ∀ k, A k ⊆ U := fun k z hz => D.sub ⟨subset_closure (in_sec hr C₂ (hAc k) (hAK k)
      (mem_insert _ _) hyS hz), (hAK k z hz).1⟩
  have hA' : ∀ k, A k ⊆ U' := fun k => by
    refine D.ql.conn (Pseudo.f_iter_diff r p).continuous (hAc k) ?_ ⟨y, mem_insert _ _, hα ▸ D.αmem⟩
    rintro z (rfl | ⟨w, hw, rfl⟩)
    · rw [hy.fix]; exact hAU 0 (mem_insert _ _)
    · refine hAU (k + 1) (mem_insert_of_mem _ ⟨w, hw, ?_⟩)
      rw [← Function.iterate_add_apply]; congr 1; ring
  have hK : r ∈ Kf (f r)^[p] U' := fun k => hA' k (mem_insert_of_mem _ ⟨r, b.mem,
      by rw [Function.iterate_mul]⟩)
  rw [D.Kf] at hK
  obtain ⟨u, P₂, h⟩ := co_of_data hr D hK.2
  exact ⟨s, s', u, P₂, h⟩

/-- **the root of a maximal satellite portrait** -/
theorem sat_root (P : Po n t t' r) (hm : Max n t t' r) (hs : SameOrb t t') :
    ∃ l : ℂ, IsPrimitiveRoot l n ∧ r = Chart.cardioid l :=
  by
  obtain ⟨p, q, y, l, hy, hl, hq, e, C, hd⟩ := root_data P
  have hn := C.hn
  have hp0 := hy.pos
  have hq2 : 2 ≤ q := by
    by_contra h
    obtain rfl : q = 1 := by omega
    rw [Nat.mul_one] at e
    exact not_same (itf.dyn P.root_mem) C (by rw [← e]; exact hy.per) hs
  have hp1 : p = 1 := by
    by_contra h
    obtain ⟨s, s', u, P₂, h1⟩ := parent P hy hl e C hd (by omega) hq2
    obtain ⟨-, h2, -⟩ :=
      nest _ _ _ _ _ _ _ _ P₂ P ⟨r, h1, P.root_mem, Or.inl rfl⟩
        (by rw [← e]; exact Nat.le_mul_of_pos_right p hq)
    have h3 := hm _ _ _ _ P₂ h2
    nlinarith
  subst hp1
  rw [Nat.one_mul] at e; subst e
  refine ⟨l, hl, ?_⟩
  have h1 : f r y = y := hy.fix
  have h2 : 2 * y = l := by have := hy.mult; rw [Function.iterate_one,
    (hasDerivAt_f _ _).deriv] at this; exact this
  rw [← h2]
  simp only [Chart.cardioid]
  have h1 : y ^ 2 + r = y := h1
  linear_combination h1

/-- a non-repelling fixed point of a root is on the cycle of `root_data` -/
lemma root_cycle (hy : IsCycle r p y l) (hl : IsPrimitiveRoot l q) (hq : 0 < q) {z : ℂ}
    (hz : f r z = z) (h : ‖deriv (f r) z‖ ≤ 1) : p = 1 ∧ ‖deriv (f r) z‖ = 1 :=
  by
  obtain ⟨i, rfl⟩ :=
    RootMap.oneCycle Flw.flower r y l p q hy hq hl z 1 one_pos hz (by simpa using h)
  have h1 : Function.minimalPeriod (f r) ((f r)^[i] y) = p := by
    rw [Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hy.pos hy.fix),
      hy.per]
  have h2 : p = 1 := by rw [← h1]; exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 hz
  subst h2
  refine ⟨rfl, ?_⟩
  have h3 := mult_shift one_pos hy.fix i
  rw [hy.mult, Function.iterate_one] at h3
  rw [h3]; exact hl.norm'_eq_one hq.ne'

/-- **the root of a primitive portrait** -/
theorem prim_root (P : Po n t t' r) (hs : ¬SameOrb t t') : r ∉ closure Card :=
  by
  intro h
  rw [PrimCopy.card_eq] at h
  have h1 : r ∈ Chart.cardioid '' closedBall 0 1 :=
    by
    refine
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image ?_).isClosed h
    unfold Chart.cardioid; fun_prop
  obtain ⟨μ, hμ, rfl⟩ := h1
  obtain ⟨y, hy, -⟩ := prim_data P hs
  have h2 := cardioid_cycle μ
  have h3 := h2.mult
  rw [Function.iterate_one] at h3
  have h4 :=
    root_cycle hy IsPrimitiveRoot.one one_pos (z := μ / 2) h2.fix
      (by rw [h3]; exact mem_closedBall_zero_iff.1 hμ)
  have := P.two_le; omega

/-- no root of a portrait is in the main cardioid -/
lemma root_card (P : Po n t t' r) : r ∉ Card := by
  rintro ⟨z, hz, h⟩
  obtain ⟨p, q, y, l, hy, hl, hq, -⟩ := root_data P
  exact absurd (root_cycle hy hl hq hz h.le).2 h.ne

/-- `1/4` is not a root -/
lemma root_quarter (P : Po n t t' r) : r ≠ 1 / 4 :=
  by
  rintro rfl
  obtain ⟨p, q, y, l, hy, hl, hq, e, -⟩ := root_data P
  obtain ⟨i, hi⟩ :=
    RootMap.oneCycle Flw.flower _ y l p q hy hq hl (1 / 2) 1 one_pos
      RootMap.isCycle_quarter.fix (by rw [RootMap.isCycle_quarter.mult, norm_one])
  have h1 := RootMap.isCycle_quarter.per
  rw [hi, Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hy.pos hy.fix),
    hy.per] at h1
  subst h1
  have h2 := mult_shift one_pos hy.fix i
  rw [← hi, RootMap.isCycle_quarter.mult, hy.mult] at h2
  have h3 := (hl.pow_eq_one_iff_dvd 1).1 (by rw [← h2, one_pow])
  have := P.two_le; have := Nat.le_of_dvd one_pos h3; omega

/-- **no copy meets the main cardioid or contains `1/4`** -/
theorem co_card (P : Po n t t' r) (hc : c ∈ Co n t t' r) : c ∉ Card ∧ c ≠ 1 / 4 := by
  by_cases hr : c = r
  · rw [hr]; exact ⟨root_card P, root_quarter P⟩
  · refine ⟨?_, ne_quarter P hc hr⟩
    rintro ⟨z, hz, h⟩
    have h1 := Fbr.ren_repels (renorm_off P hc hr) one_pos P.two_le (x := z) hz
    rw [Function.iterate_one] at h1; exact lt_asymm h h1

end MLC.Tn
