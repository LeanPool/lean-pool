/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnAB

/-! # The tuning data, package A, III: `ResOff` and `NotQuarter`

Paper proof: `notes-review/TunPackages-proof.md`, A6 to A8. `resOff : Tun.ResOff` and `notQuarter
: Tun.NotQuarter`: at a parameter of a small copy, other than the root, `f_c^n` has a
quadratic-like restriction with critical point `0`, with connected `K`,
and with a repelling fixed point `β` that does not cut `K`; the sets `f^i(K)` are disjoint
(primitive roots)
or meet only on the orbit of `β` (satellite roots). It is not hybrid equivalent to `z² + 1/4`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot
open MLC.Tun (Po Co HRes q4)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

variable {n : ℕ} {t t' : ℝ} {r c : ℂ}

/-- the restriction at `0` with its base point `β`, over the critical value sector -/
structure Zero (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' α : ℂ) (U' W : Set ℂ) (e : ℂ) (β : ℂ) : Prop where
  D : ∃ U, Data Btt.Rb c n y t t' y' α U' U e
  ql : ∃ V, QL (f c)^[n] W V
  pre : Kf (f c)^[n] W = f c ⁻¹' Kf (f c)^[n] U'
  val : c ∈ Kf (f c)^[n] U'
  β_eq : β = (f c)^[n - 1] y

namespace Zero
variable {y y' α β e : ℂ} {U' W : Set ℂ} (Z : Zero c n t t' y y' α U' W e β)
include Z

lemma hn : 0 < n := by obtain ⟨U, D⟩ := Z.D; exact D.crit.hn
lemma top : ∃ V, TopQL c n W V := by obtain ⟨V, h⟩ := Z.ql; exact ⟨V, topQL h⟩
lemma zero : (0 : ℂ) ∈ Kf (f c)^[n] W := by rw [Z.pre]; change f c 0 ∈ Kf (f c)^[n] U'; simpa [f]
    using Z.val
lemma conn : IsConnected (Kf (f c)^[n] W) :=
  by
  obtain ⟨V, h⟩ := Z.ql
  exact
    ⟨⟨0, Z.zero⟩,
      McL.QE.conn h (Pseudo.f_iter_diff c n).continuous (Pseudo.isOpenMap_iter c n) Z.zero⟩

lemma fy : (f c)^[n] y = y := by obtain ⟨U, D⟩ := Z.D; exact D.crit.fix
lemma ymem : y ∈ Kf (f c)^[n] U' := by obtain ⟨U, D⟩ := Z.D; exact QE.fix_mem D.ymem D.crit.fix
lemma fβ : f c β = y := by
  rw [Z.β_eq, ← Function.iterate_succ_apply' (f c),
    show (n - 1).succ = n by have := Z.hn; omega, Z.fy]
lemma βmem : β ∈ Kf (f c)^[n] W := by rw [Z.pre]; change f c β ∈ Kf (f c)^[n] U'; rw [Z.fβ]; exact
    Z.ymem
lemma βfix : (f c)^[n] β = β := by rw [Z.β_eq, comm_iter, Z.fy]
lemma βrep : 1 < ‖deriv (f c)^[n] β‖ := by
  obtain ⟨U, D⟩ := Z.D
  rw [Z.β_eq, mult_shift Z.hn Z.fy]; exact D.rep

/-- `β` does not cut `K` -/
lemma βconn : IsConnected (Kf (f c)^[n] W \ { β }) :=
  by
  obtain ⟨U, D⟩ := Z.D
  obtain ⟨V, hV⟩ := Z.top
  have X := hyps.dyn (mem_M_of Z.hn hV Z.zero)
  obtain ⟨b, -, -, h1, h2⟩ := hyps.one_point Str.strExists Z.hn hV Z.conn
  obtain ⟨m, hm⟩ := D.crit.per
  rw [h2 (2 ^ (n - 1) * t)
      ⟨2 ^ (n - 1) * m, by push_cast; linear_combination (2 : ℝ) ^ (n - 1) * hm⟩ β Z.βmem
      (by rw [Z.β_eq]; exact X.ld_iter D.crit.land (n - 1))]
  exact h1

/-- the fixed points of `f^n` in `K'` on the orbit of `y` or `α` -/
lemma fixed {x : ℂ} (hx : x ∈ Kf (f c)^[n] U') (hf : (f c)^[n] x = x) : x = y ∨ x = α := by
  obtain ⟨U, D⟩ := Z.D; exact D.two x (hx 0) hf

lemma y_ne (k : ℕ) : (f c)^[k] y ≠ α := fun h =>
  by
  obtain ⟨U, D⟩ := Z.D
  obtain ⟨V, hV⟩ := Z.top
  have X := hyps.dyn (mem_M_of Z.hn hV Z.zero)
  obtain ⟨m, hm⟩ := D.crit.per
  refine
    X.noray hyps.jan D.crit D.pull (θ := 2 ^ k * t) (m := 2 ^ k * m)
      (by push_cast; linear_combination (2 : ℝ) ^ k * hm) ?_
  rw [← h]; exact X.ld_iter D.crit.land k

/-- `α` is in no other set -/
lemma α_not {m : ℕ} (h0 : 0 < m) (h1 : m < n) : α ∉ (f c)^[m] '' Kf (f c)^[n] U' := by
  rintro ⟨x, hx, e⟩
  obtain ⟨U, D⟩ := Z.D
  obtain ⟨V, hV⟩ := Z.top
  have X := hyps.dyn (mem_M_of Z.hn hV Z.zero)
  have h2 : (f c)^[n - m] α ∈ Kf (f c)^[n] U' := by rw [← e, split_iter h1.le]; exact Kf_maps hx
  rcases Z.fixed h2 (by rw [comm_iter, D.pull.αfix]) with h | h
  · refine Z.y_ne m ?_
    rw [← h, ← Function.iterate_add_apply, Nat.add_sub_cancel' h1.le, D.pull.αfix]
  · refine X.off hyps.jan D.crit D.pull (i := n - m) (by omega) (by omega) ?_
    rw [h]; exact X.sec'_sub D.crit D.pull (X.α_mem D.crit D.pull)

/-- a fixed `y` in another set has a smaller period -/
lemma y_in {m : ℕ} (h1 : m < n) (h : y ∈ (f c)^[m] '' Kf (f c)^[n] U') : (f c)^[m] y = y := by
  obtain ⟨x, hx, e⟩ := h
  have h2 : (f c)^[n - m] y ∈ Kf (f c)^[n] U' := by rw [← e, split_iter h1.le]; exact Kf_maps hx
  have h3 := (Z.fixed h2 (by rw [comm_iter, Z.fy])).resolve_right (Z.y_ne _)
  rw [← h3, ← Function.iterate_add_apply, Nat.add_sub_cancel' h1.le, Z.fy, h3]

/-- one round from `f^i(K)` to `K'` -/
lemma round {i : ℕ} (hi : i < n) {z : ℂ} (hz : z ∈ (f c)^[i] '' Kf (f c)^[n] W) (j : ℕ) :
    (f c)^[n - i + 1 + j] z ∈ (f c)^[j] '' Kf (f c)^[n] U' :=
  by
  obtain ⟨u, hu, rfl⟩ := hz
  have h1 := Kf_maps hu
  rw [Z.pre] at h1
  refine ⟨_, h1, ?_⟩
  rw [← Function.iterate_succ_apply' (f c), ← Function.iterate_add_apply, ←
    Function.iterate_add_apply]
  congr 1; omega

/-- **The sets `f^i(K)` meet only on the orbit of `β`.** -/
theorem meet {i k : ℕ} (hik : i < k) (hk : k < n) {z : ℂ} (h1 : z ∈ (f c)^[i] '' Kf (f c)^[n] W)
    (h2 : z ∈ (f c)^[k] '' Kf (f c)^[n] W) :
    (f c)^[k - i] y = y ∧ z = (f c)^[i] β ∧ z = (f c)^[k] β := by
  have hn := Z.hn
  obtain ⟨V, hV⟩ := Z.top
  have to_k : ∀ {x : ℂ}, x ∈ (f c)^[k] '' Kf (f c)^[n] W → (f c)^[n - i + 1] x ∈ (f c)^[k - i]
      '' Kf (f c)^[n] U' := fun {x} hx => by
    have := Z.round hk hx (k - i)
    rwa [show n - k + 1 + (k - i) = n - i + 1 by omega] at this
  have hne : (f c)^[i] '' Kf (f c)^[n] W ≠ (f c)^[k] '' Kf (f c)^[n] W := fun e => by
    obtain ⟨U, D⟩ := Z.D
    -- `α = f(u)`, `u = f^n(v)`
    obtain ⟨u, hu⟩ : ∃ u, f c u = α := by
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (α - c) two_pos
      exact ⟨u, by change u ^ 2 + c = α; rw [hu]; ring⟩
    have hu' : u ∈ Kf (f c)^[n] W := by
      rw [Z.pre]
      change f c u ∈ Kf (f c)^[n] U'
      rw [hu]
      exact QE.fix_mem D.αmem D.pull.αfix
    obtain ⟨v, hv, rfl⟩ := K_surj hyps.riem hn hV hu'
    have h3 := to_k (e ▸ mem_image_of_mem (f c)^[i] hv)
    rw [← Function.iterate_add_apply, show n - i + 1 + i = n + 1 by omega,
        Function.iterate_succ_apply', hu] at h3
    exact Z.α_not (by omega) (by omega) h3
  have hz := (McL.almost c n W V hn hV Z.conn i k (by omega) hk.le hne z ⟨h1, h2⟩).1
  have w1 : (f c)^[n - i + 1] z ∈ Kf (f c)^[n] U' := by simpa using Z.round (hik.trans hk) h1 0
  have w2 := to_k h2
  have w3 : (f c)^[n - i + 1] z = y := (Z.fixed w1 (by rw [comm_iter, hz])).resolve_right fun h =>
      Z.α_not (by omega) (by omega) (h ▸ w2)
  rw [w3] at w2
  have h3 := Z.y_in (by omega) w2
  have h4 : z = (f c)^[i] β := by
    rw [Z.β_eq, ← w3, ← Function.iterate_add_apply, ← Function.iterate_add_apply, show i + (n - 1)
        + (n - i + 1) = n + n by omega, Function.iterate_add_apply, hz, hz]
  refine ⟨h3, h4, ?_⟩
  rw [h4, Z.β_eq, comm_iter (p := k), comm_iter (p := i), show k = i + (k - i) by omega,
      Function.iterate_add_apply, h3]

/-- in the primitive case `y` has period `n` -/
lemma same_of {m : ℕ} (h0 : 0 < m) (h1 : m < n) (h : (f c)^[m] y = y) : SameOrb t t' :=
  by
  obtain ⟨U, D⟩ := Z.D
  have I := MilS.itf
  obtain ⟨V, hV⟩ := Z.top
  have hp : Function.IsPeriodicPt (f c) m y := h
  have hp0 := hp.minimalPeriod_pos h0
  rcases
    cases_of I.jan I.rays I.boe I.eq I.land c (mem_M_of Z.hn hV Z.zero) y _ t hp0 rfl
      ⟨n, Z.hn, D.crit.perAng⟩ D.crit.land with
    ⟨h2, -⟩ | h2
  · obtain ⟨m', h3⟩ := h2 t D.crit.land
    exact absurd h3 (D.crit.exact _ hp0 ((hp.minimalPeriod_le h0).trans_lt h1) m')
  · exact h2 t' D.crit.land'

theorem dis (h : ¬SameOrb t t') : Dis c n W := fun i k hik hk =>
  disjoint_left.2 fun _ h1 h2 => h (Z.same_of (by omega) (by omega) (Z.meet hik hk h1 h2).1)

theorem bet (h : SameOrb t t') : Bet c n W β :=
  by
  refine ⟨Z.βmem, Z.βfix, Z.βconn, fun i k hik hk z hz => (Z.meet hik hk hz.1 hz.2).2, ?_⟩
  obtain ⟨U, D⟩ := Z.D
  obtain ⟨V, hV⟩ := Z.top
  have hn := Z.hn
  have hp : Function.IsPeriodicPt (f c) n y := Z.fy
  have h1 : Function.minimalPeriod (f c) y < n :=
    lt_of_le_of_ne (hp.minimalPeriod_le hn) fun h2 =>
      not_same (hyps.dyn (mem_M_of hn hV Z.zero)) D.crit h2 h
  refine
    ⟨0, _, hp.minimalPeriod_pos hn, h1,
      not_disjoint_iff.2 ⟨β, by simpa using Z.βmem, β, Z.βmem, ?_⟩⟩
  rw [Z.β_eq, comm_iter, Function.iterate_minimalPeriod]

end Zero

/-- **The restriction exists over the copy.** -/
theorem exists_zero (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) :
    ∃ y y' α U' W e β, Zero c n t t' y y' α U' W e β :=
  by
  obtain ⟨y, C, hrep⟩ := sector P hc.1 (copy_wake P hc hr)
  obtain ⟨y', α, U', U, e, D⟩ := exists_data hc.1 C hrep
  have hcK : c ∈ Kf (f c)^[n] U' := by
    rw [D.Kf]
    refine ⟨by simpa [f] using Prim.fill_iter (w := 0) hc.1 1, fun k => ?_⟩
    have h1 := (hc.2.resolve_left hr).2.2 k
    have h2 : ((f c)^[n])^[k] c = Thurston.z c (k * n + 1) := by
      rw [Thurston.z, Function.iterate_succ_apply, ← Function.iterate_mul,
        Nat.mul_comm n k];
      simp [f]
    rw [h2]
    exact closure_mono (hyps.piece_sub hc.1 C D.pull.mem' D.pull.land D.pull.land') h1
  obtain ⟨h1, h2, -⟩ := pull_zero C.hn D.ql D.val (hcK 0)
  exact ⟨y, y', α, U', _, e, _, ⟨U, D⟩, ⟨_, h1⟩, h2, hcK, rfl⟩

/-- **Package A, first part.** -/
theorem resOff : Tun.ResOff := fun n t t' r P c hc hr => by
  obtain ⟨y, y', α, U', W, e, β, Z⟩ := exists_zero P hc hr
  obtain ⟨V, hV⟩ := Z.ql
  exact ⟨W, V, β, hV, Z.zero, Z.conn, Z.βmem, Z.βfix, Z.βrep, Z.βconn, Z.dis, Z.bet⟩

/-- **Package A, second part.** -/
theorem notQuarter : Tun.NotQuarter := fun n t t' r P c hc hr ⟨U, V, hQ, hC⟩ => by
  obtain ⟨W, V', β, h1, h2, h3, h4, h5, h6, -⟩ := resOff n t t' r P c hc hr
  have e := McL.mcM71 n c U V W V' (npos P) hQ h1 hC.1 hC.2.1 h2
  obtain ⟨a, ha, b, hb, fa, fb, hall, hab, -⟩ := QE.fix (e := 0) h1 (Pseudo.f_iter_diff c n)
  have hd : deriv (f c)^[n] β ≠ 1 := fun h => by rw [h, norm_one] at h6; exact lt_irrefl _ h6
  have hne : a ≠ b := fun h => by
    rcases hall β (h4 0) h5 with h' | h'
    · exact hd (h' ▸ hab h)
    · exact hd (by rw [h', ← h]; exact hab h)
  obtain ⟨N, h, -, -, hN, -, hi, -, -, hcj, -⟩ := hC.2.2
  have key : ∀ x ∈ W, (f c)^[n] x = x → x ∈ N ∧ h x = 1 / 2 := fun x hx hf => by
    have hxN : x ∈ N := hN (e ▸ QE.fix_mem hx hf)
    have h7 := hcj x hxN (by rw [hf]; exact hxN)
    rw [hf] at h7
    have h7 : h x = h x ^ 2 + 1 / 4 := h7
    have h8 : (h x - 1 / 2) ^ 2 = 0 := by linear_combination -h7
    exact ⟨hxN, sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h8)⟩
  exact hne (hi (key a ha fa).1 (key b hb fb).1 ((key a ha fa).2.trans (key b hb fb).2.symm))

end MLC.Tn
