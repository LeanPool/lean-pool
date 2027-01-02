/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.WholeSphere

/-!
# Preserving initial terms and indices while raising the degree
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

/-- Replace the mode at frequency `n` by a wave of phase zero. -/
def extend (n : ℕ) (M : Data) : Data := fun j x =>
  if j = n then rot n 0 x else M j x

lemma extend_band {p : ℕ} (H : Band p M) (pn : p < n) :
    Band n (extend n M) := by
  constructor
  · intro j
    by_cases h : j = n
    · subst j
      exact ⟨1, 0, by norm_num, fun t => by simp [extend]⟩
    rw [show extend n M j = M j by funext t; simp [extend, h]]
    exact H.waves _
  · intro t; simp [extend, show (0 : ℕ) ≠ n by omega, H.start]
  intro j hj t
  simp [extend, hj.ne', H.stop j (by omega)]

lemma top_active (n : ℕ) (M : Data) : ∃ t, extend n M n t ≠ 0 := by
  exact ⟨0, by simp [extend, rot]⟩

lemma extend_initial {C : ℂ} (e : Initial M l C) (ln : l < n) : Initial (extend n M) l C :=
  ⟨fun i hi x => by simp [extend, (hi.trans ln).ne, e.1 i hi],
    fun t => by simp [extend, ln.ne, e.2]⟩

lemma extend_index {p : ℕ} {V : ℝ → ℝ → ℝ} (hk : k > 0) (H : Band p M) (pn : p < n)
    (J : Jets k l B V M) (I0 : Index k V D) : Index k (series n (extend n M)) D := by
  classical
  have K := extend_band H pn
  have hf (x) (hx : sn k x = 0) : ∃ i, First M x i := by
    have e : ∃ i, M i x ≠ 0 := by
      by_contra! h
      obtain ⟨r, ⟨⟨_, per⟩, hw⟩, hr⟩ :=
        ((J.regular.and I0).and (J.detects _ hx h)).exists
      exact trace_nonzero hk per hw _ hx hr
    exact ⟨Nat.find e, Nat.find_spec e, fun _ hi => not_not.mp (Nat.find_min e hi)⟩
  let G := series n (extend n M)
  have both : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, sn k x = 0 →
      Function.Periodic (V r) (2 * π) → 0 < V r x * G r x := by
    apply finite_rays hk
    · intro r x m h per
      have q := (regular K r).2
      unfold G
      rw [←zsmul_eq_mul, per.zsmul m _, q.zsmul m _]
      exact h per
    intro x hx
    obtain ⟨i, hi⟩ := hf x hx
    have ip : i ≤ p := le_of_not_gt fun h => hi.1 (H.stop i h x)
    have E : extend n M i x = M i x := by simp [extend, show i ≠ n by omega]
    have fi : First (extend n M) x i := by
      refine ⟨E.trans_ne hi.1, fun j hj => ?_⟩
      simp [extend, show j ≠ n by omega, hi.2 j hj]
    have z := K.first fi
    rw [E] at z
    have h := (J.firstLimit x hx i hi).mul z
    filter_upwards [h.eventually (eventually_gt_nhds (mul_self_pos.mpr hi.1)), self_mem_nhdsWithin]
      with r hr rp _
    change 0 < V r x / r ^ i * (G r x / r ^ i) at hr
    rw [div_mul_div_comm] at hr
    exact (div_pos_iff_of_pos_right (mul_self_pos.mpr (pow_pos (show 0 < r from rp) _).ne')).mp hr
  filter_upwards [both, J.regular, I0, self_mem_nhdsWithin] with r h v hw rp
  have cv : Loop (V r) := ⟨v.1, by simpa using v.2 0⟩
  have cg : Loop (G r) := ⟨(regular K r).1, by simpa using (regular K r).2 0⟩
  apply (replaceY (Loop.mul (F:=fun _ => r ^ k) ⟨continuous_const, rfl⟩ (sn_loop k)) cv cg ?_).mp hw
  intro t ht
  exact h t ((mul_eq_zero.mp ht).resolve_left (pow_pos (show 0 < r from rp) _).ne') v.2

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
