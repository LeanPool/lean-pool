/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.McLG
public import LeanPool.MandelbrotLocalConnectivity.PbT
public import LeanPool.MandelbrotLocalConnectivity.TnFG

/-! # Tools for the pull-back argument (`Tun.PullBack`), XIV: the sectors `f^i(S')`

Proof: `notes-review/PullBack-proof.md`, 1.1. `S'` is the region between the pairs, `f_c^n : S' →
S`.
* `orb_off`: `f^i(S')` does not meet `S` for `0 < i < n`; `orb_disj`: the regions `f^i(S')`, `0 ≤
  i < n`, are pairwise disjoint;
* `clos_inj`, `clos_surj`: **`f^{n-1}` maps `SBar'` bijectively onto `f⁻¹(SBar)`**; `exists_inv`:
  with a continuous inverse. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

lemma proper_iter (c : ℂ) (k : ℕ) : IsProperMap (f c)^[k] := by
  induction k with
  | zero => exact isProperMap_id
  | succ k ih => rw [Function.iterate_succ']; exact (Height.isProperMap_f c).comp ih

namespace Ctx
variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}
  (X : Ctx c n y t t' y' K Φ b ε N)
include X

/-- **`f^i(S')` is outside of `S`** -/
theorem orb_off {i : ℕ} (h0 : 0 < i) (hi : i < n) {z : ℂ}
    (hz : z ∈ Sec' (Rb c) n y y' t t') : (f c)^[i] z ∉ Sec (Rb c) y t t' := fun h =>
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  obtain ⟨m1, m2, -, -⟩ := Dyn.num X.A.C
  have A := X.A
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have hs : ∀ w, (f c)^[n - i] ((f c)^[i] w) = (f c)^[n] w := fun w => by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]
  have h1 : (f c)^[i] '' Sec' (Rb c) n y y' t t' ⊆ Sec (Rb c) y t t' :=
    by
    refine
      comp_sub
        (Dat.not_pair
          (A.X.mem_sec A.C.mem n2 (by linarith) (θ := (t + t') / 2)
            ⟨by linarith, by linarith⟩ one_pos))
        (isPreconnected_connectedComponentIn.image _ (f_cont c i).continuousOn) ?_
        (mem_image_of_mem _ hz) h
    rintro _ ⟨w, hw, rfl⟩ hw'
    have hg := X.maps hw
    rw [← hs] at hg
    rcases hw' with h2 | h2
    · exact
        disjoint_left.1 (A.X.orbit_ry A.hJ A.C (n - i) (A.X.ld_iter A.C.land _))
          (A.X.map_ry _ h2) hg
    · exact
        disjoint_left.1 (A.X.orbit_ry A.hJ A.C (n - i) (A.X.ld_iter A.C.land' _))
          (A.X.map_ry _ h2) hg
  have h2 :=
    h1
      (mem_image_of_mem _
        (A.mem_sec' (θ := t + (t' - t) / 2 ^ (n + 1)) (u := 1) ⟨by linarith, by linarith⟩
          one_pos))
  rw [A.X.step_iter _ _ _ one_pos, mul_add] at h2
  refine
    A.off₃ (k := i) (i := n - i) (by omega) h0 (by omega) (x :=
      2 ^ i * ((t' - t) / 2 ^ (n + 1))) (by positivity) ?_ (by positivity) h2
  have e : (2 : ℝ) ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add]; congr 1; omega
  have h3 : (2 : ℝ) ^ i * ((t' - t) / 2 ^ n) = (t' - t) / 2 ^ (n - i) := by rw [e]; field_simp
  rw [← h3]; exact mul_le_mul_of_nonneg_left m2.le p.le

/-- **The regions `f^i(S')` are disjoint.** -/
theorem orb_disj {i j : ℕ} (hij : i < j) (hj : j < n) {z w : ℂ}
    (hz : z ∈ Sec' (Rb c) n y y' t t') (hw : w ∈ Sec' (Rb c) n y y' t t') :
    (f c)^[i] z ≠ (f c)^[j] w := fun h =>
  by
  have h1 := congrArg (f c)^[n - j] h
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hj.le] at h1
  exact X.orb_off (i := n - j + i) (by omega) (by omega) hz (by rw [h1]; exact X.maps hw)

lemma orb_ne0 {i : ℕ} (hi : i + 1 < n) {z : ℂ} (hz : z ∈ Sec' (Rb c) n y y' t t') :
    (f c)^[i] z ≠ 0 := fun h =>
  by
  refine X.orb_off (i := i + 1) (by omega) hi hz ?_
  rw [Function.iterate_succ_apply', h]
  have := X.A.C.crit; simpa [f] using this

lemma d_ne {z : ℂ} (hz : z ∈ Sec' (Rb c) n y y' t t') : deriv (f c)^[n - 1] z ≠ 0 :=
  Pseudo.deriv_iter_ne c _ _ fun i hi => X.orb_ne0 (by omega) hz

omit X in
lemma f_pred (hn : 0 < n) (z : ℂ) : f c ((f c)^[n - 1] z) = (f c)^[n] z := by
  rw [← Function.iterate_succ_apply' (f c), show (n - 1).succ = n by omega]

lemma clos_in {z : ℂ} (h : z ∈ closure (Sec' (Rb c) n y y' t t'))
    (hg : (f c)^[n] z ∈ Sec (Rb c) y t t') : z ∈ Sec' (Rb c) n y y' t t' :=
  (X.clos' h).resolve_right fun h1 => Dat.not_pair hg (X.A.four_map h1)

/-- the preimage of the sector under `f` is connected -/
lemma pre_conn : IsPreconnected (f c ⁻¹' Sec (Rb c) y t t') :=
  by
  have hfc : Continuous (f c) := by unfold f; fun_prop
  have hV : IsOpen (f c ⁻¹' Sec (Rb c) y t t') := X.A.secO.preimage hfc
  have h0 : (0 : ℂ) ∈ f c ⁻¹' Sec (Rb c) y t t' := by have := X.A.C.crit; simpa [f] using this
  have key :
    ∀ v ∈ f c ⁻¹' Sec (Rb c) y t t',
      v ∈ connectedComponentIn (f c ⁻¹' Sec (Rb c) y t t') 0 :=
    fun v hv =>
    by
    set W := connectedComponentIn (f c ⁻¹' Sec (Rb c) y t t') v with hW
    have h1 : Sec (Rb c) y t t' ⊆ f c '' W :=
      by
      refine
        McL.onto_of_proper hfc (by simpa using Pseudo.isOpenMap_iter c 1)
          hV.connectedComponentIn ⟨v, mem_connectedComponentIn hv⟩
          (fun w hw => (connectedComponentIn_subset _ _ hw : w ∈ f c ⁻¹' Sec (Rb c) y t t'))
          X.A.secO isPreconnected_connectedComponentIn fun A hA hAc => ?_
      have e : W ∩ f c ⁻¹' A = closure W ∩ f c ⁻¹' A :=
        Subset.antisymm (inter_subset_inter_left _ subset_closure) fun w hw =>
          ⟨McL.comp_rel_closed hw.1 (hA hw.2), hw.2⟩
      rw [e];
      exact ((Height.isProperMap_f c).isCompact_preimage hAc).inter_left isClosed_closure
    obtain ⟨w, hw, hw'⟩ := h1 X.A.C.crit
    have hw0 : w = 0 :=
      by
      have : w ^ 2 = 0 := by have h2 : w ^ 2 + c = c := hw'; linear_combination h2
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [hw0] at hw
    rw [← connectedComponentIn_eq hw]; exact mem_connectedComponentIn hv
  have e : f c ⁻¹' Sec (Rb c) y t t' = connectedComponentIn (f c ⁻¹' Sec (Rb c) y t t') 0 :=
    Subset.antisymm key (connectedComponentIn_subset _ _)
  rw [e]; exact isPreconnected_connectedComponentIn

/-- `f^{n-1}` maps `S'` onto the preimage of `S` -/
lemma sec_surj : f c ⁻¹' Sec (Rb c) y t t' ⊆ (f c)^[n - 1] '' Sec' (Rb c) n y y' t t' :=
  by
  have hfc : Continuous (f c) := by unfold f; fun_prop
  have hn := X.A.C.hn
  refine
    McL.onto_of_proper (f_cont c (n - 1)) (Pseudo.isOpenMap_iter c (n - 1)) X.sec'_open
      ⟨_, mem_connectedComponentIn X.A.mid_mem⟩ (fun w hw => ?_) (X.A.secO.preimage hfc)
      X.pre_conn fun A hA hAc => ?_
  · change f c ((f c)^[n - 1] w) ∈ Sec (Rb c) y t t'
    rw [f_pred hn]; exact X.maps hw
  · have e :
      Sec' (Rb c) n y y' t t' ∩ (f c)^[n - 1] ⁻¹' A =
        closure (Sec' (Rb c) n y y' t t') ∩ (f c)^[n - 1] ⁻¹' A :=
      Subset.antisymm (inter_subset_inter_left _ subset_closure) fun w hw =>
        ⟨X.clos_in hw.1
            (by
              have h1 : f c ((f c)^[n - 1] w) ∈ Sec (Rb c) y t t' := hA hw.2
              rwa [f_pred hn] at h1),
          hw.2⟩
    rw [e];
    exact ((proper_iter c (n - 1)).isCompact_preimage hAc).inter_left isClosed_closure

/-- **`f^{n-1}` is injective on `S'`.** -/
theorem sec_inj : InjOn (f c)^[n - 1] (Sec' (Rb c) n y y' t t') := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  obtain ⟨m1, m2, -, -⟩ := Dyn.num X.A.C
  have A := X.A
  have hn := A.C.hn
  set q := (f c)^[n - 1] with hq
  have hqc : Continuous q := f_cont c (n - 1)
  set E := {z | z ∈ Sec' (Rb c) n y y' t t' ∧ ∃ z' ∈ Sec' (Rb c) n y y' t t', z' ≠ z ∧ q z' = q z}
      with hE
  by_contra hcon
  have hne : E.Nonempty := by
    simp only [InjOn, not_forall] at hcon
    obtain ⟨a, ha, b, hb, h1, h2⟩ := hcon
    exact ⟨a, ha, b, hb, fun e => h2 e.symm, h1.symm⟩
  have hEo : IsOpen E := isOpen_iff_mem_nhds.2 fun z hz => by
    obtain ⟨hz, z', hz', h1, h2⟩ := hz
    obtain ⟨U, V, hU, hV, hzU, hzV, hUV⟩ := t2_separation h1
    have h3 : q '' (Sec' (Rb c) n y y' t t' ∩ U) ∈ 𝓝 (q z) := by
      rw [← h2]; exact (Pseudo.isOpenMap_iter c (n - 1)).image_mem_nhds (inter_mem
          (X.sec'_open.mem_nhds hz') (hU.mem_nhds hzU))
    filter_upwards [X.sec'_open.mem_nhds hz, hV.mem_nhds hzV, hqc.continuousAt.preimage_mem_nhds
        h3] with w g1 g2 g3
    obtain ⟨w', ⟨g4, g5⟩, g6⟩ := g3
    exact ⟨g1, w', g4, fun e => disjoint_left.1 hUV g5 (e ▸ g2), g6⟩
  have hall : Sec' (Rb c) n y y' t t' ⊆ E := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hEo (by
        obtain ⟨z, hz⟩ := hne; exact ⟨z, hz.1, hz⟩) fun z hz => ?_
    obtain ⟨U, hU, hzU, hUi⟩ := TnF.inj_near (Pseudo.f_iter_diff c (n - 1)) (X.d_ne hz.2)
    have hcl : IsClosed (q '' (closure (Sec' (Rb c) n y y' t t') ∩ Uᶜ)) := (proper_iter c (n -
        1)).isClosedMap _ (isClosed_closure.inter hU.isClosed_compl)
    have h1 : q z ∈ closure (q '' (closure (Sec' (Rb c) n y y' t t') ∩ Uᶜ)) := by
      refine mem_closure_iff_nhds.2 fun O hO => ?_
      obtain ⟨w, ⟨g1, g2⟩, g3, w', g4, g5, g6⟩ := mem_closure_iff_nhds.1 hz.1 _ (inter_mem
          (hqc.continuousAt.preimage_mem_nhds hO) (hU.mem_nhds hzU))
      exact ⟨q w, g1, w', ⟨subset_closure g4, fun h => g5 (hUi h g2 g6)⟩, g6⟩
    rw [hcl.closure_eq] at h1
    obtain ⟨z', ⟨h2, h3⟩, h4⟩ := h1
    have h5 : (f c)^[n] z' = (f c)^[n] z := by
      rw [← f_pred hn, ← f_pred hn]
      exact congrArg (f c) h4
    exact ⟨hz.2, z', X.clos_in h2 (by rw [h5]; exact X.maps hz.2), fun e => h3 (e ▸ hzU), h4⟩
  -- a point of a ray
  have p : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have pn : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have pn' : (2 : ℝ) ^ (n + 1) = 4 * 2 ^ (n - 1) := by rw [pow_succ, pn]; ring
  set θ := t + (t' - t) / 2 ^ (n + 1) with hθ
  obtain ⟨-, z', hz', h1, h2⟩ := hall (A.mem_sec' (θ := θ) (u := 1) ⟨by linarith, by linarith⟩
      one_pos)
  have h2 : (f c)^[n - 1] z' = (f c)^[n - 1] (Rb c θ 1) := h2
  have hK : z' ∉ fill c := fun h => by
    have h3 := A.X.mem_iter h (n - 1)
    rw [h2, A.X.step_iter _ _ _ one_pos] at h3
    exact A.X.esc _ _ (by positivity) h3
  obtain ⟨θ', u, hu, rfl⟩ := A.sur z' hK
  rw [A.X.step_iter _ _ _ hu, A.X.step_iter _ _ _ one_pos] at h2
  obtain ⟨e1, j, e2⟩ := (A.X.inj _ _ _ _ (by positivity) (by positivity)).1 h2
  have hu1 : u = 1 := mul_left_cancel₀ p.ne' e1
  subst hu1
  obtain ⟨k, hk⟩ := A.angle_sec' hu hz'
  have q1 : (t' - t) / 2 ^ (n + 1) * 2 ^ (n - 1) = (t' - t) / 4 := by rw [pn']; field_simp
  have q2 : (t' - t) / 2 ^ n * 2 ^ (n - 1) = (t' - t) / 2 := by rw [pn]; field_simp
  obtain ⟨jk, hjk⟩ : ∃ i : ℤ, (i : ℝ) = 2 ^ (n - 1) * k := ⟨2 ^ (n - 1) * k, by push_cast; ring⟩
  rcases hk with hk | hk
  · have r1 := mul_lt_mul_of_pos_right hk.1 p
    have r2 := mul_lt_mul_of_pos_right hk.2 p
    have h3 : θ' + k = θ := by
      have h4 : ((jk : ℝ) - j) = (θ' + k - θ) * 2 ^ (n - 1) := by rw [hjk]; linear_combination e2
      have h5 : (θ' + k - θ) * 2 ^ (n - 1) < 1 := by rw [hθ]; nlinarith
      have h6 : -1 < (θ' + k - θ) * 2 ^ (n - 1) := by rw [hθ]; nlinarith
      have h7 := int_abs (k := jk - j) (by push_cast; linarith) (by push_cast; linarith)
      have h8 : (θ' + k - θ) * 2 ^ (n - 1) = 0 := by rw [← h4]; exact_mod_cast h7
      linarith [(mul_eq_zero.1 h8).resolve_right p.ne']
    exact h1 (by rw [← h3, A.X.add _ _ hu])
  · have r1 := mul_lt_mul_of_pos_right hk.1 p
    have r2 := mul_lt_mul_of_pos_right hk.2 p
    obtain ⟨m, hm⟩ := A.C.per; obtain ⟨m', hm'⟩ := A.C.per'
    -- twice the angles
    have h4 : 2 * ((θ' + k) * 2 ^ (n - 1)) = t + (t' - t) / 2 + m - 2 * j + 2 * jk := by
      rw [hjk]
      have e3 : 2 ^ (n - 1) * θ = t / 2 + m / 2 + (t' - t) / 4 := by
        rw [hθ, mul_add]; rw [pn] at hm; linear_combination hm / 2 + q1
      linear_combination (-2 : ℝ) * e2 + 2 * e3
    have h5 : (m - 2 * j + 2 * jk - m' : ℤ) = 0 := by
      refine int_abs ?_ ?_ <;> push_cast <;> rw [pn] at hm' <;> nlinarith
    have h6 : (m : ℝ) - 2 * j + 2 * jk - m' = 0 := by exact_mod_cast h5
    refine A.ne_ang (k := n - 1) (i := 1) (by omega) one_pos (jk - j) ?_
    push_cast
    rw [pn] at hm hm'
    linear_combination hm' / 2 - hm / 2 - h6 / 2

/-- **`f^{n-1}` is injective on the closed region.** -/
theorem clos_inj : InjOn (f c)^[n - 1] (closure (Sec' (Rb c) n y y' t t')) := fun z hz w hw h => by
  have A := X.A
  have hn := A.C.hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  have hy' := A.land_K A.l₃
  have hg : (f c)^[n] z = (f c)^[n] w := by rw [← f_pred hn, ← f_pred hn, h]
  by_cases hS : (f c)^[n] z ∈ Sec (Rb c) y t t'
  · exact X.sec_inj (X.clos_in hz hS) (X.clos_in hw (by rw [← hg]; exact hS)) h
  have hz4 := (X.clos' hz).resolve_left fun h1 => hS (X.maps h1)
  have hw4 := (X.clos' hw).resolve_left fun h1 => hS (by rw [hg]; exact X.maps h1)
  -- the points as points of rays
  have par : ∀ {z : ℂ}, z ∈ ry (Rb c) y t ∪ ry (Rb c) y t' ∪ (ry (Rb c) y' (t + (t' - t) / 2 ^ n)
      ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n)) → ∃ x θ, ((x = y ∧ (θ = t ∨ θ = t')) ∨ (x =
      y' ∧ (θ = t + (t' - t) / 2 ^ n ∨ θ = t' - (t' - t) / 2 ^ n))) ∧
      x ∈ fill c ∧ Ld (Rb c) θ x ∧ (z = x ∨ ∃ u, 0 < u ∧ z = Rb c θ u) := fun {z} h => by
    rcases h with (h | h) | h | h
    exacts [⟨y, t, by simp, A.C.mem, A.C.land, h.imp id fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩, ⟨y,
        t', by simp, A.C.mem, A.C.land', h.imp id fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩,
      ⟨y', _, Or.inr ⟨rfl, Or.inl rfl⟩, hy', A.l₃, h.imp id fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩,
          ⟨y', _, Or.inr ⟨rfl, Or.inr rfl⟩, hy', A.l₄, h.imp id fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩]
  have hyy : (f c)^[n - 1] y' ≠ (f c)^[n - 1] y := A.ne₃ (k := n - 1) (i := 1) (by omega) one_pos
  obtain ⟨x, θ, a1, a2, a3, a4⟩ := par hz4
  obtain ⟨x', θ', b1, b2, b3, b4⟩ := par hw4
  have hxx : (f c)^[n - 1] x = (f c)^[n - 1] x' → x = x' := fun e => by
    rcases a1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases b1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [rfl, absurd e.symm hyy, absurd e hyy, rfl]
  rcases a4 with rfl | ⟨u, hu, rfl⟩
  · rcases b4 with rfl | ⟨v, hv, rfl⟩
    · exact hxx h
    · exfalso
      have h1 := A.X.mem_iter a2 (n - 1)
      rw [h, A.X.step_iter _ _ _ hv] at h1
      exact A.X.esc _ _ (by positivity) h1
  · rcases b4 with rfl | ⟨v, hv, rfl⟩
    · exfalso
      have h1 := A.X.mem_iter b2 (n - 1)
      rw [← h, A.X.step_iter _ _ _ hu] at h1
      exact A.X.esc _ _ (by positivity) h1
    · have p : (0 : ℝ) < 2 ^ (n - 1) := by positivity
      rw [A.X.step_iter _ _ _ hu, A.X.step_iter _ _ _ hv] at h
      obtain ⟨e1, j, e2⟩ := (A.X.inj _ _ _ _ (by positivity) (by positivity)).1 h
      have huv : u = v := mul_left_cancel₀ p.ne' e1
      subst huv
      -- the landing points agree
      have l1 := A.X.ld_iter a3 (n - 1)
      have l2 := A.X.ld_iter b3 (n - 1)
      rw [e2] at l2
      have hx := hxx (tendsto_nhds_unique l1 (by
        have := A.X.ld_add (-j) l2
        push_cast at this; rwa [add_neg_cancel_right] at this))
      subst hx
      obtain ⟨m, hm⟩ := A.C.per; obtain ⟨m', hm'⟩ := A.C.per'
      have pn : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      have p0 : (2 : ℝ) ^ n ≠ 0 := by positivity
      have e3 : 2 ^ n * θ' = 2 ^ n * θ + (2 * j : ℤ) := by rw [pn]; push_cast; linear_combination 2
        * e2
      have m3 : 2 ^ n * (t + (t' - t) / 2 ^ n) = t' + m :=
        by rw [mul_add, hm, mul_div_cancel₀ _ p0]; ring
      have m4 : 2 ^ n * (t' - (t' - t) / 2 ^ n) = t + m' :=
        by rw [mul_sub, hm', mul_div_cancel₀ _ p0]; ring
      have no : ∀ i : ℤ, t' - t ≠ i := fun i hi => by
        have := int_abs (k := i) (by linarith) (by linarith)
        rw [this, Int.cast_zero] at hi; linarith
      have hθ : θ = θ' := by
        rcases a1 with ⟨rfl, a1⟩ | ⟨rfl, a1⟩
        · rcases b1 with ⟨-, b1⟩ | ⟨e, -⟩
          · rcases a1 with rfl | rfl <;> rcases b1 with rfl | rfl
            · rfl
            · rw [hm, hm'] at e3; exact absurd (by push_cast at e3 ⊢; linarith) (no (2 * j + m -
                m'))
            · rw [hm, hm'] at e3; exact absurd (by push_cast at e3 ⊢; linarith) (no (m - m' - 2 *
                j))
            · rfl
          · exact absurd e.symm A.ne
        · rcases b1 with ⟨e, -⟩ | ⟨-, b1⟩
          · exact absurd e A.ne
          · rcases a1 with rfl | rfl <;> rcases b1 with rfl | rfl
            · rfl
            · rw [m3, m4] at e3; exact absurd (by push_cast at e3 ⊢; linarith) (no (m' - m - 2 * j))
            · rw [m3, m4] at e3; exact absurd (by push_cast at e3 ⊢; linarith) (no (2 * j + m' - m))
            · rfl
      rw [hθ]

/-- `f^{n-1}` maps the closed region onto the preimage of the closed sector -/
theorem clos_surj {v : ℂ} (hv : f c v ∈ closure (Sec (Rb c) y t t')) :
    ∃ z ∈ closure (Sec' (Rb c) n y y' t t'), (f c)^[n - 1] z = v :=
  by
  have hfc : Continuous (f c) := by unfold f; fun_prop
  have h1 : v ∈ closure (f c ⁻¹' Sec (Rb c) y t t') := by
    rw [←
      (show IsOpenMap (f c) by
            simpa using Pseudo.isOpenMap_iter c 1).preimage_closure_eq_closure_preimage
        hfc];
    exact hv
  have h2 : IsClosed ((f c)^[n - 1] '' closure (Sec' (Rb c) n y y' t t')) :=
    (proper_iter c (n - 1)).isClosedMap _ isClosed_closure
  exact closure_minimal (X.sec_surj.trans (image_mono subset_closure)) h2 h1

/-- **The inverse of `f^{n-1}` on the closed region.** -/
theorem exists_inv :
    ∃ σ : ℂ → ℂ,
      ContinuousOn σ (f c ⁻¹' closure (Sec (Rb c) y t t')) ∧
        (∀ v,
            f c v ∈ closure (Sec (Rb c) y t t') →
              σ v ∈ closure (Sec' (Rb c) n y y' t t') ∧ (f c)^[n - 1] (σ v) = v) ∧
          ∀ z ∈ closure (Sec' (Rb c) n y y' t t'), σ ((f c)^[n - 1] z) = z :=
  by
  have hn := X.A.C.hn
  set q := (f c)^[n - 1] with hq
  set D := closure (Sec' (Rb c) n y y' t t') with hD
  have h1 :
    ∀ v,
      f c v ∈ closure (Sec (Rb c) y t t') →
        Function.invFunOn q D v ∈ D ∧ q (Function.invFunOn q D v) = v :=
    fun v hv => by
    have h2 := X.clos_surj hv
    exact ⟨Function.invFunOn_mem h2, Function.invFunOn_eq h2⟩
  have h2 : ∀ z ∈ D, Function.invFunOn q D (q z) = z := fun z hz =>
    X.clos_inj.leftInvOn_invFunOn hz
  refine
    ⟨Function.invFunOn q D,
      continuousOn_iff_isClosed.2 fun C hC =>
        ⟨q '' (D ∩ C), (proper_iter c (n - 1)).isClosedMap _ (isClosed_closure.inter hC),
          ?_⟩,
      h1, h2⟩
  ext v; constructor
  · rintro ⟨h3, h4⟩; exact ⟨⟨_, ⟨(h1 v h4).1, h3⟩, (h1 v h4).2⟩, h4⟩
  · rintro ⟨⟨z, hz, rfl⟩, h4⟩; exact ⟨by rw [mem_preimage, h2 z hz.1]; exact hz.2, h4⟩

end Ctx
end MLC.Pb
