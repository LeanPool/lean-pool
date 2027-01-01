/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnBB

/-! # The tuning data, package B, III: `ResRoot`

Paper proof: `notes-review/TunPackages-proof.md`, B4 to B7.
* `pull_para`: the quadratic-like restriction at the critical value sector of a primitive root;
* `exists_root`: its lift to the critical point `0`; `0` is in the filled Julia set;
* `quarter_of`: a restriction with a fixed point of multiplier `1` has the class `1/4`;
* `dis_root`: the small sets are disjoint;
* **`resRoot : Tun.ResRoot`**. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.FinOrb MLC.Centers
open MLC.Tun (Po Co)
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {n : ℕ} {t t' : ℝ} {r y c : ℂ} {U V : Set ℂ}

/-- the data of the pull-back construction, for any critical value sector -/
theorem dat_of (hc : c ∈ M) (C : Crit (Rb c) (fill c) (f c) n c y t t') :
    ∃ y₃ y₄, Dat (Rb c) (fill c) (Gr c) c n y t t' y₃ y₄ :=
  by
  have I := MilS.itf
  have hR := I.rays; have hY := I.boe; have hRY := I.eq
  have X := dyn hR hY hRY hc
  have p : (2 : ℝ) ^ n ≠ 0 := by positivity
  obtain ⟨m, hm⟩ := C.per; obtain ⟨m', hm'⟩ := C.per'
  obtain ⟨y₃, l₃⟩ :=
    hR.land c hc (t + (t' - t) / 2 ^ n) n n C.hn
      ⟨m' + 2 ^ n * m - m,
        by
        have e : (2 : ℝ) ^ n * (t + (t' - t) / 2 ^ n) = t' + m := by
          rw [mul_add, hm, mul_div_cancel₀ _ p]; ring
        rw [pow_add, mul_assoc, e, mul_add, hm']; push_cast; ring⟩
  obtain ⟨y₄, l₄⟩ :=
    hR.land c hc (t' - (t' - t) / 2 ^ n) n n C.hn
      ⟨m + 2 ^ n * m' - m',
        by
        have e : (2 : ℝ) ^ n * (t' - (t' - t) / 2 ^ n) = t + m' := by
          rw [mul_sub, hm', mul_div_cancel₀ _ p]; ring
        rw [pow_add, mul_assoc, e, mul_add, hm]; push_cast; ring⟩
  have hcK : c ∈ fill c := by have := X.PK 0 (zero_fill hc); simpa [f] using this
  exact
    ⟨y₃, y₄, X, I.jan, orb_same I.jan hR hY hRY I.land hc C, C, hcK, fun w hw =>
      by
      obtain ⟨x, s, hs, e⟩ :=
        RayL.boe_sur
          (ArmTen.ext_boettcher (ParamFacts.ext_of_boe hY) (Gr_fill (zero_fill hc))) w
          (Gr_pos hw).ne'
      exact ⟨x, s, hs, by rw [hRY c hc _ _ hs]; exact e⟩, MFacts.fill_cpt c, Gr_far c, l₃,
      l₄⟩

/-- **The restriction at the critical value sector of a primitive root.** -/
theorem pull_para (hr : r ∈ M) (hy : IsCycle r n y 1)
    (C : Crit (Rb r) (fill r) (f r) n r y t t') :
    ∃ (U' U : Set ℂ) (e : ℂ),
      QE (f r)^[n] U' U e ∧
        (f r)^[n] e = r ∧ y ∈ U' ∧ closure (Sec (Rb r) y t t') ∩ fill r ⊆ U :=
  by
  obtain ⟨y₃, y₄, A⟩ := dat_of hr C
  obtain ⟨ρ, hρ, h1⟩ := away hr hy C
  obtain ⟨e, -, U', U, e', h2, h3, h4, h5⟩ := pull_weak A hyps.riem hρ h1
  subst e
  have h6 : y ∈ Kf (f r)^[n] U' := by rw [h5]; exact ⟨C.mem,
    fun k => by rw [Function.iterate_fixed C.fix]; exact A.y_clos.1⟩
  exact ⟨U', U, e', h2, h3, h6 0, h4⟩

/-- **The restriction at `0`.** -/
theorem exists_root (hr : r ∈ M) (hy : IsCycle r n y 1)
    (C : Crit (Rb r) (fill r) (f r) n r y t t') :
    ∃ W V, QL (f r)^[n] W V ∧ (0 : ℂ) ∈ Kf (f r)^[n] W ∧ (f r)^[n - 1] y ∈ Kf (f r)^[n] W :=
  by
  obtain ⟨D, B⟩ := exists_basin hr hy C
  obtain ⟨U', U, e, h1, h2, h3, h4⟩ := pull_para hr hy C
  have hF := (Pseudo.f_iter_diff r n).continuous
  have hDU : ∀ z ∈ insert y D, z ∈ U :=
    by
    rintro z (rfl | hz)
    · exact h4 ⟨closure_mono B.sec B.clos, C.mem⟩
    · exact h4 ⟨subset_closure (B.sec hz), int_fill (B.int hz)⟩
  have hDm : ∀ z ∈ insert y D, (f r)^[n] z ∈ insert y D :=
    by
    rintro z (rfl | hz)
    · rw [C.fix]; exact mem_insert _ _
    · exact mem_insert_of_mem _ (B.maps hz)
  have h5 : insert y D ⊆ U' :=
    (B.conn.subset_closure (subset_insert _ _)
          (insert_subset B.clos subset_closure)).subset_of_closure_inter_subset
      (McL.QE.opU h1) ⟨y, mem_insert _ _, h3⟩ fun z hz =>
      LitRen.QE.closed h1 hF hz.1 (hDU _ (hDm z hz.2))
  have h6 : r ∈ Kf (f r)^[n] U' := fun k =>
    h5
      (by
        induction k with
        | zero => exact mem_insert_of_mem _ B.mem
        | succ k ih => rw [Function.iterate_succ_apply']; exact hDm _ ih)
  obtain ⟨a1, a2, -⟩ := pull_zero C.hn h1 h2 (h6 0)
  refine ⟨_, _, a1, ?_, ?_⟩
  · rw [a2]; change f r 0 ∈ Kf (f r)^[n] U'; simpa [f] using h6
  · rw [a2]; change f r ((f r)^[n - 1] y) ∈ Kf (f r)^[n] U'
    rw [← Function.iterate_succ_apply' (f r), show (n - 1).succ = n by have := C.hn; omega,
      C.fix]
    exact QE.fix_mem h3 C.fix

/-- a fixed point of multiplier `1` is the only fixed point -/
lemma one_fix (hQ : QL (f c)^[n] U V) {β : ℂ} (hβ : β ∈ U) (hf : (f c)^[n] β = β)
    (hd : deriv (f c)^[n] β = 1) {x : ℂ} (hx : x ∈ U) (hx' : (f c)^[n] x = x) : x = β :=
  by
  obtain ⟨a, -, b, -, -, -, hall, -, hab⟩ := QE.fix (e := 0) hQ (Pseudo.f_iter_diff c n)
  have h1 : a = b := by
    by_contra hne
    obtain ⟨h2, h3⟩ := hab hne
    rcases hall β hβ hf with e | e
    · exact h2 (e ▸ hd)
    · exact h3 (e ▸ hd)
  have e1 : ∀ z ∈ U, (f c)^[n] z = z → z = a := fun z hz hz' =>
    (hall z hz hz').elim id fun e => e.trans h1.symm
  rw [e1 x hx hx', e1 β hβ hf]

/-- **The class of a restriction with a fixed point of multiplier `1`.** -/
theorem quarter_of (hQ : QL (f c)^[n] U V) (h0 : (0 : ℂ) ∈ Kf (f c)^[n] U) (hK : IsConnected (Kf
    (f c)^[n] U)) {β : ℂ} (hβ : β ∈ U) (hf : (f c)^[n] β = β) (hd : deriv (f c)^[n] β = 1) :
    Cls (1 / 4) (f c)^[n] U := by
  obtain ⟨y₀, hy⟩ := Str.strExists _ U V hQ h0 hK
  have hy' := hy
  obtain ⟨N, h, -, -, hN, -, hi, -, -, hcj, him, -⟩ := hy
  -- every fixed point of `f_{y₀}` is the image of `β`
  have key : ∀ w : ℂ, f y₀ w = w → w = h β := fun w hw => by
    have h1 : w ∈ {z | Bornology.IsBounded (range fun n : ℕ => (f y₀)^[n] z)} := by
      refine (Bornology.isBounded_singleton (x := w)).subset ?_
      rintro _ ⟨k, rfl⟩; exact Function.iterate_fixed hw k
    rw [← him] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    have h2 : (f c)^[n] x ∈ Kf (f c)^[n] U := Kf_maps hx
    have h3 := hi (hN h2) (hN hx) ((hcj x (hN hx) (hN h2)).trans hw)
    exact congrArg h (one_fix hQ hβ hf hd (hx 0) h3)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * (y₀ : ℂ)) two_pos
  have e1 := key ((1 + s) / 2) (by
    change ((1 + s) / 2) ^ 2 + (y₀ : ℂ) = _
    linear_combination hs / 4)
  have e2 := key ((1 - s) / 2) (by
    change ((1 - s) / 2) ^ 2 + (y₀ : ℂ) = _
    linear_combination hs / 4)
  have e3 : s = 0 := by linear_combination e1 - e2
  have e4 : (y₀ : ℂ) = 1 / 4 := by rw [e3] at hs; linear_combination hs / 4
  exact ⟨h0, hK, e4 ▸ hy'⟩

/-- **The small sets are disjoint** if the fixed point has exact period `n` and multiplier `1`. -/
theorem dis_root (hQ : QL (f c)^[n] U V) (hK : IsConnected (Kf (f c)^[n] U)) {β : ℂ}
    (hβ : β ∈ Kf (f c)^[n] U) (hb : IsCycle c n β 1) : LitRen.Dis c n U := by
  have hn := hb.pos
  have hT := topQL hQ
  intro i k hik hk
  -- a fixed point in `K` is `β`
  have one : ∀ x ∈ Kf (f c)^[n] U, (f c)^[n] x = x → x = β := fun x hx h => one_fix hQ (hβ 0)
      hb.fix hb.mult (hx 0) h
  by_contra hd
  obtain ⟨z, h1, h2⟩ := not_disjoint_iff.1 hd
  by_cases e : (f c)^[i] '' Kf (f c)^[n] U = (f c)^[k] '' Kf (f c)^[n] U
  · have h3 : (f c)^[k] β ∈ (f c)^[i] '' Kf (f c)^[n] U := e ▸ mem_image_of_mem _ hβ
    obtain ⟨x, hx, hx'⟩ := h3
    have h4 : (f c)^[n - i + k] β ∈ Kf (f c)^[n] U := by
      rw [Function.iterate_add_apply, ← hx', ← Function.iterate_add_apply, Nat.sub_add_cancel (by
          omega)]; exact Kf_maps hx
    have h5 := one _ h4 (by rw [comm_iter, hb.fix])
    rw [show n - i + k = k - i + n by omega, Function.iterate_add_apply, hb.fix] at h5
    have h6 : Function.IsPeriodicPt (f c) (k - i) β := h5
    have := h6.minimalPeriod_le (by omega)
    rw [hb.per] at this; omega
  · obtain ⟨h3, h4⟩ := McL.almost c n U V hn hT hK i k (by omega) hk.le e z ⟨h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := h1
    have h5 : (f c)^[n - i] ((f c)^[i] x) ∈ Kf (f c)^[n] U := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact Kf_maps hx
    have h6 := one _ h5 (by rw [comm_iter, h3])
    rw [← mult_shift hn h3 (n - i), h6, hb.mult, norm_one] at h4
    exact lt_irrefl _ h4

/-- **Package B.** -/
theorem resRoot : Tun.ResRoot := fun n t t' r P hs =>
  by
  obtain ⟨y, hy, C⟩ := prim_data P hs
  have hn := C.hn
  obtain ⟨W, V, h1, h2, h3⟩ := exists_root P.root_mem hy C
  have hK : IsConnected (Kf (f r)^[n] W) :=
    ⟨⟨0, h2⟩,
      McL.QE.conn h1 (Pseudo.f_iter_diff r n).continuous (Pseudo.isOpenMap_iter r n) h2⟩
  have hb : IsCycle r n ((f r)^[n - 1] y) 1 :=
    by
    have h4 := hy.hasDerivAt one_ne_zero (hy.mem (n - 1))
    exact
      ⟨hn, by
        rw [Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hn C.fix)];
        exact hy.per, h4.deriv⟩
  exact ⟨W, V, h1, quarter_of h1 h2 hK (h3 0) hb.fix hb.mult, dis_root h1 hK h3 hb⟩

end MLC.Tn
