/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Move
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Slice
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Accounts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota.Consequences

/-!
# Accounting on contacts, and limits

A contact family with disjoint supports allows charging gains against
individual contact bills, then adding. This gives the basic inequalities
for the forcing argument. Here we isolate the asymptotic steps of that
argument.

* If contacts with a fixed list of anchors give local inclusions from
  a fixed cut X into a moving Y through durations whose coefficients
  sum past the light threshold, then the generic gap X to Y vanishes
  in the limit.
* If some interpolation target can be forced on cloud contacts by such
  moving cuts (or any with vanishing gap), then X generically lies in
  that target.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Zonal] {A : W.C.Ob} {E : Curve} {X Y : W.G.Cut}
variable {ι : Type} [Fintype ι]

/-- Account against a family of contacts, pairwise disjoint. -/
theorem pay_many (hx : W.Reg A X) (hy : W.Reg A Y)
    (S : GoodSet) (P Q : ι → E.Point KB) (c : ι → ℝ)
    (hd : ∀ p ∈ S, ∀ (v : Abs (some p)) i, 0 < E.contact v (P i - Q i) →
      ∀ j, j ≠ i → E.contact v (P j - Q j) = 0)
    (hc : ∀ i, 0 < c i → ∀ᶠ F in atTop, ∀ p ∈ S,
      ∀ (s : Sector F (some p)) l, 0 < l → E.contact s.lift (P i - Q i) = l →
        Claim A X Y s (c i * l)) :
    ∑ i, c i * (fee S (P i) (Q i)).deg ≤ loss A X Y := by
  classical
  suffices (∑ i, c i • fee S (P i) (Q i)).deg ≤ loss A X Y by simpa
  apply Accounts.pay hx hy
  have ht : ∀ᶠ F in atTop, ∀ i, 0 < c i → ∀ p ∈ S,
      ∀ (s : Sector F (some p)) l, 0 < l → E.contact s.lift (P i - Q i) = l →
        Claim A X Y s (c i * l) :=
    eventually_all.mpr fun i => eventually_imp_distrib_left.mpr (hc i)
  filter_upwards [ht] with F h r s
  simp only [Bill.sum_apply, Bill.smul_apply, smul_eq_mul]
  cases r with
  | none => simp [fee_none]
  | some p =>
    by_cases hp : p ∈ S
    · simp_rw [fee_prime, ite_eq_left hp]
      intro hpos
      obtain ⟨i,hi⟩ : ∃ i, 0 < c i * E.contact s.lift (P i - Q i) := by
        by_contra! hn
        exact hpos.not_ge (Finset.sum_nonpos fun i _ => hn i)
      have hp' := pos_of_mul_pos_left hi (E.contact_nonneg ..)
      have hl := pos_of_mul_pos_right hi hp'.le
      rw [Fintype.sum_eq_single i (fun j hj =>
        by rw [hd p hp s.lift i hl j hj, mul_zero])]
      exact h i hp' p hp s _ hl rfl
    · simp [fee_prime,hp]

theorem pay (hx : W.Reg A X) (hy : W.Reg A Y)
    (S : GoodSet) (P Q : E.Point KB) (c : ℝ)
    (hc : 0 < c → ∀ᶠ F in atTop, ∀ p ∈ S,
      ∀ (s : Sector F (some p)) l, 0 < l → E.contact s.lift (P - Q) = l →
        Claim A X Y s (c * l)) :
    c * (fee S P Q).deg ≤ loss A X Y := by
  simpa using pay_many hx hy S (fun _ : Unit => P) (fun _ => Q)
    (fun _ => c) (fun _ _ _ _ _ _ h => (h (Subsingleton.elim ..)).elim)
    (fun _ => hc)

theorem cost_floor (ha : W.Bundle A) :
    ∃ c, ∀ X, W.Reg A X → c ≤ W.qdeg A X := by
  obtain ⟨c,h⟩ := Coh.Metric.bdd ha
  exact ⟨W.d A - c, fun _ hx => sub_le_sub le_rfl (h hx)⟩

/-- Forcing by interpolation on contacts of diverging total mass. -/
theorem cloud_forces (hx : W.Reg A X) (hy : W.Reg A Y)
    (Ps : GoodSet) (k : ℕ) {R : E.Point KB} (hr : R ∈ E.labels)
    {t d : ℝ} (ht : 0 < t) (htd : t ≤ d)
    (M : E.Point KB → W.G.Cut) (hm : ∀ P ∈ E.labels, W.Reg A (M P))
    (hg : ∀ m : Move E, Tendsto (fun n => gap X (M (m.point n))) highFilter (𝓝 0))
    (hc : ∀ (P : Fin k → E.Point KB), (∀ i, P i ∈ E.labels) →
      ∀ p ∈ Ps, ∀ (F : NF) (s : Sector F (some p)) l,
        R ∈ E.rational F → (∀ i, P i ∈ E.rational F) → 0 < l → Cloud R P s.lift l →
        (⟨some p,F,s,d*l⟩ : Slice W).Force A (t*l) (M ∘ P) Y) :
    X ≤ Y := by
  obtain ⟨m,S,a,hS,hfee,hc'⟩ := cloud Ps k hr
  let P n i := (m i).point n
  have hp n i : P n i ∈ E.labels := (m i).mem n
  let c n := t * gap X Y - d * ∑ i, gap X (M (P n i))
  have hbound n : c n * (fee S (a n) 0).deg ≤ loss A X Y := by
    apply pay hx hy
    intro _
    have hev : ∀ᶠ F in atTop, ∀ i, P n i ∈ E.rational F :=
      eventually_all.mpr fun i => eventually_rational _
    filter_upwards [eventually_rational R, hev] with F hr' hp' p hs s l hl he
    rw [sub_zero] at he
    have hi := Accounts.force (Z := ⟨some p,F,s,d*l⟩) (M := M ∘ P n) hx hy
      (fun i => hm _ (hp n i)) (mul_pos ht hl) (mul_le_mul_of_nonneg_right htd hl.le)
      (hc _ (hp n) _ (hS hs) _ _ _ hr' hp' hl (hc' _ _ hs _ _ hl he))
    dsimp only [Function.comp] at hi
    exact hi.mono (le_of_eq (by dsimp [c]; ring))
  have clim : Tendsto c highFilter (𝓝 (t * gap X Y)) := by
    have hs := tendsto_finsetSum Finset.univ fun i _ => hg (m i)
    simpa using (tendsto_const_nhds (x := t * gap X Y)).sub (hs.const_mul d)
  by_contra h
  have hpos := (gap_nonneg X Y).lt_of_ne' (mt gap_eq_zero.mp h)
  have hdiv := clim.pos_mul_atTop (mul_pos ht hpos) hfee
  obtain ⟨n, hn⟩ := (hdiv.eventually (eventually_gt_atTop (loss A X Y))).exists
  exact hn.not_ge (hbound n)

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
