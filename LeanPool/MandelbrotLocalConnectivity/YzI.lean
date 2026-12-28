/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzG
public import LeanPool.MandelbrotLocalConnectivity.YzH

/-! # The times (`ExTimes`)

Paper proof: `notes-review/Yoccoz-proof.md`, section 7.
* `Pz.tab`: the critical orbit satisfies the tableau rules;
* `Pz.desc`: `f^k` on the critical value ring of a descendant: unbranched, with degree at most
  `2^{generation - 1}`;
* `Pz.times_rec`, `Pz.times_non`: the recurrent and the nonrecurrent case;
* `exTimes : ExTimes`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.Tn MLC.Lit MLC.HC
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/-- the number of points over a finite set with fibers of at most `m` points -/
lemma encard_fib {X Y : Type*} {A : Set X} {B : Set Y} {φ : X → Y} (hm : MapsTo φ A B)
    {m N : ℕ} (hB : B.encard ≤ N) (h : ∀ b ∈ B, {x ∈ A | φ x = b}.encard ≤ m) :
    A.encard ≤ (N * m : ℕ) := by
  classical
  have hBf : B.Finite := finite_of_encard_le_coe hB
  have hAf : A.Finite :=
    (hBf.biUnion fun b hb => finite_of_encard_le_coe (h b hb)).subset fun x hx =>
      mem_iUnion₂.2 ⟨φ x, hm hx, hx, rfl⟩
  rw [hAf.encard_eq_coe_toFinset_card]
  rw [hBf.encard_eq_coe_toFinset_card] at hB
  have hB' : hBf.toFinset.card ≤ N := by exact_mod_cast hB
  have h1 :=
    Finset.card_le_mul_card_image_of_maps_to (s := hAf.toFinset) (t := hBf.toFinset) (f :=
      φ) (fun x hx => by simp only [Finite.mem_toFinset] at hx ⊢; exact hm hx) m fun b hb =>
      by
      have h2 := h b (hBf.mem_toFinset.1 hb)
      have h3 : {x ∈ A | φ x = b} = (hAf.toFinset.filter fun x => φ x = b : Finset X) := by
        ext x; simp
      rw [h3, encard_coe_eq_coe_finsetCard] at h2
      exact_mod_cast h2
  have h2 : hAf.toFinset.card ≤ N * m :=
    h1.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hB')
  exact_mod_cast h2

/-- an orbit that converges to a repelling fixed point of `f_c` reaches it -/
lemma rep_reach {c α : ℂ} (hα : f c α = α) (hr : 1 < ‖deriv (f c) α‖) {w : ℕ → ℂ}
    (hw : ∀ i, w (i + 1) = f c (w i)) (h : Tendsto w atTop (𝓝 α)) : ∃ i, w i = α :=
  by
  by_contra! hne
  have hd : deriv (f c) α = α + α :=
    by
    have h5 := (hasDerivAt_pow 2 α).add_const c
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h5
    have : HasDerivAt (f c) (2 * α) α := h5
    rw [this.deriv]; ring
  rw [hd] at hr
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((h.add_const α).norm.eventually (lt_mem_nhds hr))
  have h1 : ∀ k, ‖w n - α‖ ≤ ‖w (n + k) - α‖ := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine ih.trans ?_
      have h2 : w (n + (k + 1)) - α = (w (n + k) - α) * (w (n + k) + α) :=
        by
        rw [← Nat.add_assoc, hw]
        have h3 : α ^ 2 + c = α := hα
        change w (n + k) ^ 2 + c - α = _
        linear_combination h3
      rw [h2, norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) (hn (n + k) (by omega)).le
  have h3 : Tendsto (fun k => ‖w (n + k) - α‖) atTop (𝓝 0) :=
    by
    have := (h.comp (tendsto_add_atTop_nat n)).sub_const α |>.norm
    rw [sub_self, norm_zero] at this
    refine this.congr fun k => by simp [Nat.add_comm]
  exact absurd (ge_of_tendsto' h3 h1) (not_le.2 (norm_pos_iff.2 (sub_ne_zero.2 (hne n))))

variable {Θ : Finset ℝ} {c α : ℂ} {n k : ℕ}

namespace Pz
variable (Z : Pz Θ c α)
include Z
variable {x y : ℂ}

/-- one step of the lift of an inner piece -/
lemma lift_step (hx : x ∈ fill c) (ho : ∀ n, (f c)^[n] x ≠ α) (hy : y ∈ P Θ (n + 1) c x)
    (hy' : f c y ∈ P Θ (n + 1) c (f c x))
    (h : (0 : ℂ) ∈ P Θ (n + 1) c x → (0 : ℂ) ∈ P Θ (n + 2) c x) : y ∈ P Θ (n + 2) c x :=
  by
  rw [← Z.P_image hx (Z.orb_off hx ho 0 (n + 2))] at hy'
  obtain ⟨u, hu, hu'⟩ := hy'
  by_cases h0 : (0 : ℂ) ∈ P Θ (n + 1) c x
  · have h1 := h h0
    have h2 : f c y ∈ P Θ (n + 1) c c :=
      by
      have h3 := (Z.P_crit hx (Z.orb_off hx ho 0 (n + 2))).1 h1
      rw [← hu', P_same h3, ← Z.P_image hx (Z.orb_off hx ho 0 (n + 2))];
      exact mem_image_of_mem _ hu
    have h4 : f c 0 = c := by
      simp [f]
        -- the piece is symmetric
    have h5 : ∀ v ∈ P Θ (n + 2) c x, -v ∈ P Θ (n + 2) c x := fun v hv =>
      by
      have h6 : Neg.neg '' P Θ (n + 2) c x ⊆ P Θ (n + 2) c 0 :=
        by
        refine
          (isPreconnected_connectedComponentIn.image _
                continuous_neg.continuousOn).subset_connectedComponentIn
            ⟨0, h1, neg_zero⟩ ?_
        rintro _ ⟨v, hv, rfl⟩ h2
        refine connectedComponentIn_subset _ _ hv ?_
        have : f c (-v) = f c v := by simp [f]
        change (f c)^[n + 2] v ∈ G0 Θ c
        rw [Function.iterate_succ_apply, ← this, ← Function.iterate_succ_apply]; exact h2
      rw [P_same h1] at h6
      exact h6 (mem_image_of_mem _ hv)
    rcases f_pm hu' with h6 | h6
    · exact h6 ▸ hu
    · have := h5 u hu; rwa [h6, neg_neg] at this
  · rw [←
      Z.P_inj hx (Z.orb_off hx ho 0 (n + 1)) h0 (Z.P_anti hx (Nat.le_succ _) hu) hy hu'];
    exact hu

/-- the lift of an inner piece along an unbranched ring -/
lemma lift_iter (hx : x ∈ fill c) (ho : ∀ n, (f c)^[n] x ≠ α) (i : ℕ)
    (hy : y ∈ P Θ (n + i) c x) (hy' : (f c)^[i] y ∈ P Θ (n + 1) c ((f c)^[i] x))
    (h :
      ∀ j < i,
        (0 : ℂ) ∈ P Θ (n + (i - j)) c ((f c)^[j] x) →
          (0 : ℂ) ∈ P Θ (n + (i - j) + 1) c ((f c)^[j] x)) :
    y ∈ P Θ (n + i + 1) c x := by
  induction i generalizing x y with
  | zero => exact hy'
  | succ i
    ih =>
    have h1 : f c y ∈ P Θ (n + i) c (f c x) :=
      by rw [← Z.P_image hx (Z.orb_off hx ho 0 _)]; exact mem_image_of_mem _ hy
    have h2 :=
      ih (x := f c x) (y := f c y) (by simpa using Prim.fill_iter hx 1)
        (fun n => by rw [← Function.iterate_succ_apply]; exact ho _) h1 hy' fun j hj => by
        have := h (j + 1) (by omega);
        rwa [Nat.add_sub_add_right, Function.iterate_succ_apply] at this
    exact Z.lift_step hx ho hy h2 (h 0 (by omega))

/-- **the tableau of the critical orbit** -/
theorem tab (ho : ∀ n, (f c)^[n] 0 ≠ α) (hr : ∀ n, ∃ i, 0 < i ∧ (f c)^[i] 0 ∈ P Θ n c 0)
    (hp : ∀ i, 0 < i → ∃ n, (f c)^[i] 0 ∉ P Θ n c 0) :
    Tab fun i n => (f c)^[i] 0 ∈ P Θ n c 0 :=
  by
  have h0 := Z.zero_fill
  have hcopy :
    ∀ {i j n : ℕ},
      (f c)^[i] 0 ∈ P Θ (n + j) c 0 → P Θ n c ((f c)^[i + j] 0) = P Θ n c ((f c)^[j] 0) :=
    fun {i j n} h =>
    by
    have h1 :=
      Z.img_iter (Prim.fill_iter h0 i)
        (fun n => by rw [← Function.iterate_add_apply]; exact ho _) j n
    rw [P_same h, Z.img_iter h0 ho, ← Function.iterate_add_apply, Nat.add_comm] at h1
    exact h1.symm
  have hm : ∀ i n, (f c)^[i] 0 ∈ P Θ n c ((f c)^[i] 0) := fun i n =>
    P_mem (Z.orb_off h0 ho i n)
  refine
    ⟨fun n => hm 0 n, fun h => (Z.P_anti h0 h ·), fun {i j n} h => ?_,
      fun {i k n} hC h1 h2 h3 => h2 ?_, hr, hp⟩
  · have e : ∀ i, (f c)^[i] 0 ∈ P Θ n c 0 ↔ (0 : ℂ) ∈ P Θ n c ((f c)^[i] 0) := fun i =>
      ⟨P_symm (hm 0 n), P_symm (hm i n)⟩
    change (f c)^[i + j] 0 ∈ P Θ n c 0 ↔ (f c)^[j] 0 ∈ P Θ n c 0
    rw [e, e, hcopy h]
  · refine Z.lift_iter h0 ho k h1 ?_ fun j hj h4 => ?_
    · rw [← Function.iterate_add_apply, Nat.add_comm k i, P_same hC.2.1]; exact h3
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hm 0 _
      · have := hC.2.2 j hj0 hj
        rw [show n + k - j = n + (k - j) by omega] at this
        exact absurd (P_symm (hm _ _) h4) this

/-- **descendants**: the critical ring of depth `n₀ + l`, generation `g` -/
theorem desc (ho : ∀ n, (f c)^[n] 0 ≠ α) (T : Tab fun i n => (f c)^[i] 0 ∈ P Θ n c 0) {n₀ g m : ℕ}
    (h : Dsc (fun i n => (f c)^[i] 0 ∈ P Θ n c 0) n₀ g m) :
    ∃ l, m = n₀ + l ∧ (f c)^[l] 0 ∈ P Θ (n₀ + 1) c 0 ∧ (∀ j < l, (f c)^[j] 0 ∈ P Θ (m - j)
        c 0 → (f c)^[j] 0 ∈ P Θ (m - j + 1) c 0) ∧
      (∀ y, {x ∈ P Θ m c 0 | (f c)^[l] x = y}.encard ≤ (2 ^ g : ℕ)) ∧
      ∀ k, l = k + 1 → ∀ y, {x ∈ P Θ (n₀ + k) c c | (f c)^[k] x = y}.encard ≤ (2 ^ (g - 1) : ℕ) :=
          by
  have h0 := Z.zero_fill
  have hcf : c ∈ fill c := by simpa [f] using Prim.fill_iter h0 1
  have hoc : ∀ n, (f c)^[n] c ≠ α := fun n => by rw [w_succ]; exact ho _
  induction h with
  | zero =>
    refine ⟨0, rfl, T.zero _, fun j hj => by omega, fun y => ?_, fun k hk => by omega⟩
    refine le_trans (encard_le_encard (t := {y}) ?_) (by simp)
    rintro x ⟨-, hx⟩; exact hx
  | @succ g m k h1 hC ih =>
    obtain ⟨l, rfl, h2, h3, h4, -⟩ := ih
    have hk := hC.1
    -- over the critical value
    have key : ∀ y, {x ∈ P Θ (n₀ + (l + k - 1)) c c | (f c)^[l + k - 1] x = y}.encard ≤ (2 ^ g :
        ℕ) := fun y => by
      have h5 : InjOn (f c)^[k - 1] (P Θ (n₀ + l + (k - 1)) c c) := Z.inj_iter hcf hoc _ _ fun j
          hj h => by
        rw [w_succ] at h
        have := hC.2.2 (j + 1) (by omega) (by omega)
        rw [show n₀ + l + k - (j + 1) = n₀ + l + (k - 1 - j) by omega] at this
        exact this (P_symm (P_mem (Z.orb_off h0 ho _ _)) h)
      rw [show n₀ + (l + k - 1) = n₀ + l + (k - 1) by omega, show l + k - 1 = l + (k - 1) by omega]
      have h7 : InjOn (f c)^[k - 1] {x ∈ P Θ (n₀ + l + (k - 1)) c c | (f c)^[l + (k - 1)] x = y}
          := h5.mono (sep_subset _ _)
      rw [← h7.encard_image]
      refine le_trans (encard_le_encard ?_) (h4 y)
      rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      refine ⟨?_, by rw [← hx', Function.iterate_add_apply]⟩
      have h6 := mem_image_of_mem (f c)^[k - 1] hx
      rw [Z.img_iter hcf hoc, w_succ, show k - 1 + 1 = k by omega, P_same (T.anti (Nat.le_succ _)
          hC.2.1)] at h6
      exact h6
    refine ⟨l + k, by omega, ?_, fun j hj h5 => ?_, fun y => ?_, fun k' hk' y => ?_⟩
    · have h5 := (T.copy (i := k) (j := l) (n := n₀ + 1)
      (by rw [show n₀ + 1 + l = n₀ + l + 1 by omega]; exact hC.2.1)).2 h2
      rw [Nat.add_comm l k]; exact h5
    · rcases lt_or_ge j k with h6 | h6
      · rcases Nat.eq_zero_or_pos j with rfl | h7
        · exact T.zero _
        · exact absurd h5 (hC.2.2 j h7 h6)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h6
        have e1 := T.copy (i := k) (j := i) (n := n₀ + l - i) (T.anti (by omega) hC.2.1)
        have e2 := T.copy (i := k) (j := i) (n := n₀ + l - i + 1) (T.anti (by omega) hC.2.1)
        rw [show n₀ + l + k - (k + i) = n₀ + l - i by omega] at h5 ⊢
        exact e2.2 (h3 i (by omega) (e1.1 h5))
    · rw [pow_succ]
      refine encard_fib (φ := f c) (B := {x ∈ P Θ (n₀ + (l + k - 1)) c c | (f c)^[l + k - 1] x =
          y}) ?_ (key y) fun b _ => ?_
      · rintro x ⟨hx, hx'⟩
        refine ⟨?_, by rw [← hx', ← Function.iterate_succ_apply (f c), show (l + k - 1).succ =
            l + k by omega]⟩
        rw [← mem_preimage, Z.pre_crit ho, show n₀ + (l + k - 1) + 1 = n₀ + l + k by omega]; exact
            hx
      · by_cases hb : ∃ x, f c x = b
        · obtain ⟨x, rfl⟩ := hb
          refine le_trans (encard_le_encard (t := {x, -x}) ?_) ((encard_insert_le _ _).trans (by
              rw [encard_singleton]; norm_num))
          rintro v ⟨-, hv⟩; exact f_pm hv
        · have : {x ∈ {x ∈ P Θ (n₀ + l + k) c 0 | (f c)^[l + k] x = y} | f c x = b} = ∅ :=
            eq_empty_of_forall_notMem fun x hx => hb ⟨x, hx.2⟩
          rw [this]; simp
    · obtain rfl : k' = l + k - 1 := by omega
      exact key y

/-- **recurrent case** -/
theorem times_rec (ho : ∀ n, (f c)^[n] 0 ≠ α) (hren : ∀ p, ¬Renorm c p)
    (hr : ∀ n, ∃ i, 0 < i ∧ (f c)^[i] 0 ∈ P Θ n c 0) :
    ∃ n r w w' S N, Times Θ c n r w w' S N := by
  classical
  have h0 := Z.zero_fill
  have hcf : c ∈ fill c := by simpa [f] using Prim.fill_iter h0 1
  have hoc : ∀ n, (f c)^[n] c ≠ α := fun n => by rw [w_succ]; exact ho _
  have T :=
    Z.tab ho hr fun i hi => by
      by_contra! h
      obtain ⟨p, hp⟩ := Z.per_ren ho hi h
      exact hren p hp
  obtain ⟨n₀, hn⟩ := Z.exists_ring hren ho
  set S := {k | ∃ g, Dsc (fun i n => (f c)^[i] 0 ∈ P Θ n c 0) n₀ (g + 1) (n₀ + k + 1)} with
    hS
  let N : ℕ → ℕ := fun k => if h : k ∈ S then 2 ^ h.choose else 1
  have hN :
    ∀ g k, Dsc (fun i n => (f c)^[i] 0 ∈ P Θ n c 0) n₀ (g + 1) (n₀ + k + 1) → N k = 2 ^ g :=
    fun g k h => by
    have h1 : k ∈ S := ⟨g, h⟩
    have h2 : N k = 2 ^ h1.choose := dite_eq_left h1
    rw [h2, Nat.succ_injective (T.gen h1.choose_spec h)]
  have hd :
    ∀ k ∈ S,
      ∃ g,
        N k = 2 ^ g ∧
          (f c)^[k + 1] 0 ∈ P Θ (n₀ + 1) c 0 ∧
            (∀ j < k + 1,
                (f c)^[j] 0 ∈ P Θ (n₀ + k + 1 - j) c 0 →
                  (f c)^[j] 0 ∈ P Θ (n₀ + k + 1 - j + 1) c 0) ∧
              ∀ y, {x ∈ P Θ (n₀ + k) c c | (f c)^[k] x = y}.encard ≤ (2 ^ g : ℕ) :=
    fun k ⟨g, hg⟩ => by
    obtain ⟨l, e, h1, h2, -, h3⟩ := Z.desc ho T hg
    obtain rfl : l = k + 1 := by omega
    exact ⟨g, hN g k hg, h1, h2, h3 k rfl⟩
  refine
    ⟨n₀, 1, 0, 0, S, N, hn, fun k hk => ?_, fun k hk i hi => ?_, fun k hk y _ => ?_,
      fun k _ k' _ h => h, T.div n₀ hN, fun k _ i hi => by omega⟩
  · obtain ⟨g, -, h1, -⟩ := hd k hk; rw [w_succ]; exact h1
  · obtain ⟨g, -, -, h2, -⟩ := hd k hk
    rintro ⟨x, ⟨hx, hx'⟩, hx0⟩
    have h3 :
      ∀ j ≤ i,
        (0 : ℂ) ∈ P Θ (n₀ + k - i + (i - j)) c ((f c)^[j] c) →
          (0 : ℂ) ∈ P Θ (n₀ + k - i + (i - j) + 1) c ((f c)^[j] c) :=
      fun j hj h => by
      rw [w_succ] at h ⊢
      have h4 := h2 (j + 1) (by omega)
      rw [show n₀ + k + 1 - (j + 1) = n₀ + k - i + (i - j) by omega] at h4
      exact
        P_symm (P_mem (Z.orb_off h0 ho 0 _)) (h4 (P_symm (P_mem (Z.orb_off h0 ho _ _)) h))
    have h5 : n₀ + k = n₀ + k - i + i := by omega
    rw [show n₀ + 1 + k = n₀ + k - i + i + 1 by omega] at hx'
    rw [h5] at hx
    refine hx' (Z.lift_iter hcf hoc i hx ?_ fun j hj => h3 j hj.le)
    have h6 := h3 i le_rfl
    rw [Nat.sub_self, Nat.add_zero] at h6
    rw [hx0]
    refine h6 ?_
    rw [← hx0, ← Z.img_iter hcf hoc]; exact mem_image_of_mem _ hx
  · obtain ⟨g, h1, -, -, h2⟩ := hd k hk; rw [h1]; exact h2 y

/-- **nonrecurrent case** -/
theorem times_non (ho : ∀ n, (f c)^[n] 0 ≠ α) (hren : ∀ p, ¬ Renorm c p) {N : ℕ} (hN : ∀ i,
    0 < i → (f c)^[i] 0 ∉ P Θ N c 0) : ∃ n r w w' S N, Times Θ c n r w w' S N := by
  classical
  have h0 := Z.zero_fill
  have hcf : c ∈ fill c := by simpa [f] using Prim.fill_iter h0 1
  have hoc : ∀ n, (f c)^[n] c ≠ α := fun n => by rw [w_succ]; exact ho _
  have hw : ∀ i, (f c)^[i] 0 ∈ fill c := fun i => Prim.fill_iter h0 i
  have hon : ∀ i n, (f c)^[n] ((f c)^[i] 0) ≠ α :=
    fun i n => by rw [← Function.iterate_add_apply]; exact ho _
  have hm : ∀ i n, (f c)^[i] 0 ∈ P Θ n c ((f c)^[i] 0) := fun i n => P_mem (Z.orb_off h0 ho i n)
  -- a depth at which infinitely many rings are nondegenerate
  obtain ⟨r, hr0, hr⟩ : ∃ r, 0 < r ∧ {i | closure (P Θ (N + r) c ((f c)^[i] 0)) ⊆ P Θ N c ((f
      c)^[i] 0)}.Infinite := by
    by_contra! hcon
    obtain ⟨k₀, hk₀⟩ := Z.exists_off hren
    have h1 : Tendsto (fun i => (f c)^[i] 0) atTop (𝓝 α) := by
      refine tendsto_def.2 fun O hO => ?_
      obtain ⟨M, hM⟩ := Z.star_shrinks hk₀ hO
      have h2 := hcon (M + 1) (Nat.succ_pos _)
      obtain ⟨b, hb⟩ := h2.bddAbove
      filter_upwards [eventually_gt_atTop (b + N)] with i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = N + j := ⟨i - N, by omega⟩
      have h3 := Z.touch_iter (Nat.succ_pos M) (hw j) (hon j) (N := N) fun h => absurd (hb h)
          (by omega)
      rw [← Function.iterate_add_apply] at h3
      exact hM (M + 1) (Nat.le_succ M) (subset_closure h3)
    obtain ⟨i, hi⟩ := rep_reach Z.fix Z.rep (fun i => Function.iterate_succ_apply' _ _ _) h1
    exact ho i hi
  -- one piece that is hit infinitely often
  obtain ⟨i₀, hi₀, hI⟩ : ∃ i₀, closure (P Θ (N + r) c ((f c)^[i₀] 0)) ⊆ P Θ N c ((f c)^[i₀] 0)
      ∧ {i | (f c)^[i] 0 ∈ P Θ (N + r) c ((f c)^[i₀] 0)}.Infinite := by
    by_contra! hcon
    refine hr (Set.Finite.of_finite_fibers (fun i => P Θ (N + r) c ((f c)^[i] 0))
        ((Z.fin_pieces (N + r)).subset (t := (fun i => P Θ (N + r) c ((f c)^[i] 0))
        '' {i | closure (P Θ (N + r) c ((f c)^[i] 0)) ⊆ P Θ N c ((f c)^[i] 0)}) ?_) fun Q hQ => ?_)
    · rintro _ ⟨i, -, rfl⟩; exact ⟨_, hw i, Z.orb_off h0 ho i _, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := hQ
      refine (hcon i hi).subset ?_
      rintro j ⟨-, hj⟩
      have hj : P Θ (N + r) c ((f c)^[j] 0) = P Θ (N + r) c ((f c)^[i] 0) := hj
      change _ ∈ _
      rw [← hj]; exact hm j _
  -- a sparse sequence of times
  have hJ : ∀ b, ∃ k, b ≤ k ∧ (f c)^[k + 1] 0 ∈ P Θ (N + r) c ((f c)^[i₀] 0) := fun b => by
    obtain ⟨i, hi, hbi⟩ := hI.exists_gt b
    exact ⟨i - 1, by omega, by rw [show i - 1 + 1 = i by omega]; exact hi⟩
  choose g hg1 hg2 using hJ
  let φ : ℕ → ℕ := fun n => Nat.rec (g r) (fun _ p => g (p + r)) n
  have hφs : ∀ n, φ n + r ≤ φ (n + 1) := fun n => hg1 _
  have hbig : ∀ i, i + 1 < r → i ≤ φ 0 := fun i hi => by have : r ≤ φ 0 := hg1 r; omega
  have hφm : StrictMono φ := strictMono_nat_of_lt_succ fun n => by have := hφs n; omega
  have hφ2 : ∀ n, (f c)^[φ n + 1] 0 ∈ P Θ (N + r) c ((f c)^[i₀] 0) :=
      fun n => by cases n <;> exact hg2 _
  have hno : ∀ j s, N ≤ s → (0 : ℂ) ∉ P Θ s c ((f c)^[j] c) := fun j s hs h => by
    rw [w_succ] at h
    exact hN (j + 1) (Nat.succ_pos _) (Z.P_anti h0 hs (P_symm (hm _ _) h))
  refine ⟨N, r, (f c)^[i₀] 0, (f c)^[i₀] 0, range φ, fun _ => 1, hi₀, ?_, fun k _ i hi => ?_,
      fun k _ y _ => ?_, ?_, fun h => ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; rw [w_succ]; exact hφ2 n
  · rintro ⟨x, ⟨hx, -⟩, hx0⟩
    refine hno i (N + k - i) (by omega) ?_
    rw [← hx0, ← Z.img_iter hcf hoc, show N + k - i + i = N + k by omega]; exact mem_image_of_mem
        _ hx
  · have h5 : InjOn (f c)^[k] (P Θ (N + k) c c) := Z.inj_iter hcf hoc _ _ fun j hj => hno j _ (by
      omega)
    rw [Nat.cast_one, encard_le_one_iff]
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact h5 ha hb (ha'.trans hb'.symm)
  · rintro _ ⟨n, rfl⟩ _ ⟨n', rfl⟩ h
    have h1 : n + 1 ≤ n' := hφm.lt_iff_lt.1 h
    exact (hφs n).trans (hφm.monotone h1)
  · have : Infinite (range φ) := (infinite_range_of_injective hφm.injective).to_subtype
    simp [summable_const_iff] at h
  · rintro _ ⟨m, rfl⟩ i hi ⟨x, hx, hx0⟩
    have h1 : i ≤ φ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · exact hbig i hi
      · have h2 := hφs (m - 1); rw [Nat.sub_add_cancel h0] at h2; omega
    refine hno i (N + φ m - i) (by omega) ?_
    rw [← hx0, ← Z.img_iter hcf hoc, show N + φ m - i + i = N + φ m by omega]; exact
        mem_image_of_mem _ hx

end Pz

/-- **the target `ExTimes`** -/
theorem exTimes : ExTimes := fun {Θ W α d} B hd hm hr => by
  have Z := B.pz hd hm.1
  have ho := B.orb_ne hd hm
  by_cases h : ∀ n, ∃ i, 0 < i ∧ (f d)^[i] 0 ∈ P Θ n d 0
  · exact Z.times_rec ho hr h
  · push Not at h
    obtain ⟨N, hN⟩ := h
    exact Z.times_non ho hr hN

end MLC.Yoc
