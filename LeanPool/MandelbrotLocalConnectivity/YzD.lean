/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzC
public import LeanPool.MandelbrotLocalConnectivity.TnAC
public import LeanPool.MandelbrotLocalConnectivity.TnCA

/-! # The satellite case, and `Star`

Paper proof: `notes-review/Yoccoz-proof.md`, 3.2.
* `renorm_of_zero`: the restriction over the critical value sector is a renormalization;
* `Pz.sat_ren`: **if the critical value is in all stars at `α`, `f_c` is renormalizable**;
* `star : Star`: the star lemma of `YzItf`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.Tn
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

variable {Θ : Finset ℝ} {c α : ℂ} {n k : ℕ}

lemma renorm_of_zero {t t' : ℝ} {y y' a e β : ℂ} {U' W : Set ℂ} (hn : 1 < n)
    (Z : Zero c n t t' y y' a U' W e β) : Renorm c n :=
  by
  obtain ⟨V, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := Z.top
  exact
    ⟨hn, W, V, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, Z.conn, Z.βmem, Z.βfix,
      Z.βconn, fun i k h1 h2 z hz => (Z.meet h1 h2 hz.1 hz.2).2⟩

lemma fill_closed (hc : c ∈ M) : IsClosed (fill c) := by
  have X := hyps.dyn hc
  have : fill c = {z | Gr c z = 0} := by
    ext z; exact ⟨fun hz => X.gK z hz, fun hz => by by_contra h1; exact (Gr_pos h1).ne' hz⟩
  rw [this]; exact isClosed_eq X.gc continuous_const

namespace Pz
variable (Z : Pz Θ c α)
include Z

/-- a periodic angle in `Θ` -/
lemma exists_per : ∃ θ ∈ Θ, ∃ d, 0 < d ∧ PerAng d θ :=
  by
  obtain ⟨θ, hθ⟩ : Θ.Nonempty := Finset.card_pos.1 (by have := Z.two; omega)
  have h1 : ∀ i : ℕ, ∃ θ' ∈ Θ, ∃ m : ℤ, 2 ^ i * θ = θ' + m := fun i => by
    induction i with
    | zero => exact ⟨θ, hθ, 0, by simp⟩
    | succ i ih =>
      obtain ⟨θ₁, h1, m, hm⟩ := ih
      obtain ⟨θ₂, h2, m', hm'⟩ := Z.dbl θ₁ h1
      exact
        ⟨θ₂, h2, m' + 2 * m, by push_cast; rw [pow_succ]; linear_combination 2 * hm + hm'⟩
  choose g hg m hm using h1
  obtain ⟨i, -, j, -, hij, e⟩ :=
    infinite_univ.exists_ne_map_eq_of_mapsTo (f := g)
      (fun i _ => (hg i : g i ∈ (Θ : Set ℝ))) Θ.finite_toSet
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨d, h1, -, h2⟩ :=
    exists_perAng (n := j - i) (θ := g i) (by omega)
      ⟨m j - 2 ^ (j - i) * m i,
        by
        have h3 : (2 : ℝ) ^ j = 2 ^ (j - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
        have h4 := hm j
        rw [h3, mul_assoc, hm i, ← e] at h4
        push_cast; linear_combination h4⟩
  exact ⟨g i, hg i, d, h1, h2⟩

lemma iter_Θ {θ : ℝ} (hθ : θ ∈ Θ) (i : ℕ) (k : ℤ) : ∃ θ' ∈ Θ, ∃ m : ℤ, 2 ^ i * θ + k = θ' + m := by
  induction i with
  | zero => exact ⟨θ, hθ, k, by simp⟩
  | succ i ih =>
    obtain ⟨θ₁, h1, m, hm⟩ := ih
    obtain ⟨θ₂, h2, m', hm'⟩ := Z.dbl θ₁ h1
    exact ⟨θ₂, h2, m' + 2 * m - k, by push_cast; rw [pow_succ]; linear_combination 2 * hm + hm'⟩

/-- the critical value sector at `α`; its angles are in `Θ` -/
lemma exists_crit :
    ∃ (n : ℕ) (t t' : ℝ),
      Crit (Rb c) (fill c) (f c) n c α t t' ∧
        1 < ‖deriv (f c)^[n] α‖ ∧
          2 ≤ n ∧ (∃ θ ∈ Θ, ∃ m : ℤ, t = θ + m) ∧ ∃ θ ∈ Θ, ∃ m : ℤ, t' = θ + m :=
  by
  have I := MilS.itf
  obtain ⟨θ, hθ, n, hn, hper⟩ := Z.exists_per
  obtain ⟨θ', hθ', hne⟩ := Finset.exists_mem_ne (s := Θ) (by have := Z.two; omega) θ
  have hne' : ∀ m : ℤ, θ' ≠ θ + m := fun m e =>
    by
    have h1 := Z.mem θ hθ; have h2 := Z.mem θ' hθ'
    have h3 : (-1 : ℝ) < m := by linarith
    have h4 : (m : ℝ) < 1 := by linarith
    have h5 : m = 0 :=
      by
      have a1 : (-1 : ℤ) < m := by exact_mod_cast h3
      have a2 : m < (1 : ℤ) := by exact_mod_cast h4
      omega
    rw [h5] at e; exact hne (by simpa using e)
  have hit : ∀ i, (f c)^[i] α = α := fun i => Function.iterate_fixed Z.fix i
  obtain ⟨j, t, t', C, -⟩ :=
    sector_orb I.jan I.rays I.boe I.eq I.land Z.hc hn hper (Z.land θ hθ)
      (Z.land θ' hθ') hne'
  rw [hit] at C
  have hΘ : ∀ x, Ld (Rb c) x α → ∃ θ ∈ Θ, ∃ m : ℤ, x = θ + m := fun x hx =>
    by
    obtain ⟨i, m, h | h⟩ :=
      angs Z.hc hn hper hne' (Z.land θ hθ) (Z.land θ' hθ') (j := 0) (x := x) hx
    · obtain ⟨θ₁, a1, a2, a3⟩ := Z.iter_Θ hθ i m; exact ⟨θ₁, a1, a2, h.trans a3⟩
    · obtain ⟨θ₁, a1, a2, a3⟩ := Z.iter_Θ hθ' i m; exact ⟨θ₁, a1, a2, h.trans a3⟩
  refine ⟨n, t, t', C, ?_, ?_, hΘ t C.land, hΘ t' C.land'⟩
  · have h1 : HasDerivAt (f c)^[n] (deriv (f c) α ^ n) α :=
      by
      have h2 : HasDerivAt (f c) (deriv (f c) α) α := by
        rw [(DynR.f_deriv c α).deriv]; exact DynR.f_deriv c α
      exact HasDerivAt.iterate α h2 Z.fix n
    rw [h1.deriv, norm_pow]; exact one_lt_pow₀ Z.rep hn.ne'
  · by_contra h
    obtain rfl : n = 1 := by omega
    obtain ⟨m, hm⟩ := C.per
    have h1 : t = m := by linarith
    have h2 := C.pos; have h3 := C.lt; have h4 := C.lt_one
    have h5 : (0 : ℤ) < m := by exact_mod_cast h1 ▸ h2
    have h6 : m < (1 : ℤ) := by exact_mod_cast h1 ▸ (h3.trans h4)
    omega

/-- **in the star and in the critical value sector: in `Sec'`** -/
lemma sec'_of_star {t t' : ℝ} {y' a : ℂ} (C : Crit (Rb c) (fill c) (f c) n c α t t')
  (Q : Pull (Rb c) (fill c) (f c) n α y' a t t') (hn2 : 2 ≤ n)
    (ht : ∃ θ ∈ Θ, ∃ m : ℤ, t = θ + m) (ht' : ∃ θ ∈ Θ, ∃ m : ℤ, t' = θ + m) {x : ℂ}
      (hxS : x ∈ Sec (Rb c) α t t') (hxk : x ∈ Sk Θ c α n) :
    x ∈ Sec' (Rb c) n α y' t t' := by
  have H := hyps
  have X := Z.dyn
  obtain ⟨n1, n2, n3, n4⟩ := Dyn.num C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  set A := t + (t' - t) / 2 ^ n with hA
  set B := t' - (t' - t) / 2 ^ n with hB
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  -- the pair at `y'` is in the skeleton
  have hAa : Ang Θ n A := by
    obtain ⟨m, hm⟩ := C.per; obtain ⟨θ, hθ, k, hk⟩ := ht'
    refine ⟨θ, hθ, k + m, ?_⟩
    rw [hA, mul_add, mul_div_cancel₀ _ h2n]
    push_cast
    linear_combination hm + hk
  have hBa : Ang Θ n B := by
    obtain ⟨m, hm⟩ := C.per'; obtain ⟨θ, hθ, k, hk⟩ := ht
    refine ⟨θ, hθ, k + m, ?_⟩
    rw [hB, mul_sub, mul_div_cancel₀ _ h2n]
    push_cast
    linear_combination hm + hk
  have hdis : Sk Θ c α n ⊆ (ry (Rb c) y' A ∪ ry (Rb c) y' B)ᶜ := fun w hw => by
    rintro (h | h)
    · exact connectedComponentIn_subset _ _ hw (Or.inr ⟨A, y', Q.ne, hAa, Q.land, h⟩)
    · exact connectedComponentIn_subset _ _ hw (Or.inr ⟨B, y', Q.ne, hBa, Q.land', h⟩)
  set E := ry (Rb c) α t ∪ ry (Rb c) α t' ∪ (ry (Rb c) y' A ∪ ry (Rb c) y' B) with hE
  have hxE : x ∉ E := by
    rintro (h | h)
    · exact connectedComponentIn_subset _ _ hxS h
    · exact hdis hxk h
  have hcl : IsClosed E := ((X.ry_closed C.land).union (X.ry_closed C.land')).union ((X.ry_closed
    Q.land).union (X.ry_closed Q.land'))
  have hEK : ∀ z ∈ E, z ∈ fill c → z = α ∨ z = y' := fun z hz hzK => by
    rcases hz with (hz | hz) | hz | hz
    exacts [Or.inl (X.mem_K_ry hzK hz), Or.inl (X.mem_K_ry hzK hz), Or.inr (X.mem_K_ry hzK hz),
      Or.inr (X.mem_K_ry hzK hz)]
  have hK := fill_closed Z.hc
  have hKb : Bornology.IsBounded (fill c) := (Btt.level_bdd c 0).subset fun z hz => (X.gK z hz).le
  -- a point of a ray in the component of `x`
  obtain ⟨p, hp, hpK⟩ : ∃ p ∈ connectedComponentIn Eᶜ x, p ∉ fill c := by
    by_contra! h1
    refine no_finite hcl.isOpen_compl.connectedComponentIn (hKb.subset h1) ⟨x,
      mem_connectedComponentIn hxE⟩ ((finite_singleton y').insert α) fun z hz => ?_
    exact hEK z (Near.frontier_comp hcl x hz) (closure_minimal h1 hK (frontier_subset_closure hz))
  obtain ⟨θ, hθ⟩ := Z.surj hpK
  have hu := Gr_pos hpK
  set u := Gr c p
  have hpE := connectedComponentIn_subset _ _ hp
  have hpS : Rb c θ u ∈ Sec (Rb c) α t t' := by
    rw [← hθ, Sec, connectedComponentIn_eq hxS]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_left) hp
  obtain ⟨k, hk⟩ := X.angle_sec H.jan C.mem C.lt (by linarith) C.land C.land' hu hpS
  rw [← X.add θ k hu] at hθ
  have key : p ∈ Sec' (Rb c) n α y' t t' → x ∈ Sec' (Rb c) n α y' t t' := fun h => by
    have h1 := connectedComponentIn_eq (F := Eᶜ) hp
    have h2 := connectedComponentIn_eq (F := Eᶜ) (show p ∈ connectedComponentIn Eᶜ (Rb c (t + (t' -
      t) / 2 ^ (n + 1)) 1) from h)
    change x ∈ connectedComponentIn Eᶜ (Rb c (t + (t' - t) / 2 ^ (n + 1)) 1)
    rw [h2, ← h1]; exact mem_connectedComponentIn hxE
  rcases lt_trichotomy (θ + k) A with h1 | h1 | h1
  · exact key (by rw [hθ]; exact X.mem_sec' C Q ⟨hk.1, h1⟩ hu)
  · exact absurd (Or.inr (Or.inl (Or.inr ⟨u, hu, by rw [← h1]; exact hθ.symm⟩))) hpE
  rcases lt_trichotomy (θ + k) B with h2 | h2 | h2
  · -- between: then `α` would be in the sector at `y'`
    exfalso
    have h3 : p ∈ Sec (Rb c) y' A B := by
      rw [hθ]
      exact X.mem_sec Q.mem' (h1.trans h2) (by linarith) ⟨h1, h2⟩ hu
    have h4 : x ∈ Sec (Rb c) y' A B := by
      rw [Sec, connectedComponentIn_eq h3]
      have := mem_connectedComponentIn (F := Eᶜ) hxE
      rw [connectedComponentIn_eq hp] at this
      exact connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_right) this
    have h5 : α ∈ Sec (Rb c) y' A B := by
      rw [Sec, connectedComponentIn_eq h4]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxk hdis Z.α_sk
    have h6 : Rb c t 1 ∈ Sec (Rb c) y' A B := by
      rw [Sec, connectedComponentIn_eq h5]
      refine (X.ry_conn C.land).subset_connectedComponentIn (Or.inl rfl) (fun w hw => ?_)
        (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
      rintro (h | h)
      · exact disjoint_left.1 (X.ry_disj C.mem Q.mem' C.land Q.land Q.ne.symm) hw h
      · exact disjoint_left.1 (X.ry_disj C.mem Q.mem' C.land Q.land' Q.ne.symm) hw h
    obtain ⟨j, hj⟩ := X.angle_sec H.jan Q.mem' (h1.trans h2) (by linarith) Q.land Q.land' one_pos h6
    have a1 : (0 : ℝ) < j := by linarith [hj.1]
    have a2 : (j : ℝ) < 1 := by linarith [hj.2]
    have a3 : (0 : ℤ) < j := by exact_mod_cast a1
    have a4 : j < (1 : ℤ) := by exact_mod_cast a2
    omega
  · exact absurd (Or.inr (Or.inr (Or.inr ⟨u, hu, by rw [← h2]; exact hθ.symm⟩))) hpE
  · exact key (by
      rw [hθ]
      exact X.mem_sec₂ hn2 (Btt.level_bdd c 2) (fun z hz => Z.surj fun h5 =>
        by rw [X.gK z h5] at hz; exact lt_irrefl _ hz) C Q ⟨h2, hk.2⟩ hu)

/-- **the critical value in all stars: renormalizable** (satellite type) -/
theorem sat_ren (h : ∀ k, c ∈ Sk Θ c α k) : ∃ p, Renorm c p := by
  obtain ⟨n, t, t', C, hrep, hn2, ht, ht'⟩ := Z.exists_crit
  obtain ⟨y', a, U', U, e, D⟩ := exists_data Z.hc C hrep
  have hsk : ∀ j k, (f c)^[j] c ∈ Sk Θ c α k := fun j => by
    induction j with
    | zero => exact h
    | succ j ih => intro k; rw [Function.iterate_succ_apply']; exact Z.sk_map (ih (k + 1))
  have hcf : c ∈ fill c := by simpa [f] using Prim.fill_iter (w := 0) Z.hc 1
  have hit : ∀ k, ((f c)^[n])^[k] c ∈ Sec (Rb c) α t t' := fun k => by
    induction k with
    | zero => exact C.crit
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine D.pull.maps (Z.sec'_of_star C D.pull hn2 ht ht' ih ?_)
      rw [← Function.iterate_mul]; exact hsk _ _
  have hcK : c ∈ HC.Kf (f c)^[n] U' := by
    rw [D.Kf]
    refine ⟨hcf, fun k => subset_closure (Z.sec'_of_star C D.pull hn2 ht ht' (hit k) ?_)⟩
    rw [← Function.iterate_mul]; exact hsk _ _
  obtain ⟨h1, h2, -⟩ := pull_zero C.hn D.ql D.val (hcK 0)
  exact ⟨n, renorm_of_zero (by omega) ⟨⟨U, D⟩, ⟨_, h1⟩, h2, hcK, rfl⟩⟩

/-- not renormalizable: the critical value leaves the stars -/
lemma exists_off (hr : ∀ p, ¬ Renorm c p) : ∃ k, c ∉ Sk Θ c α k := by
  by_contra! h; obtain ⟨p, hp⟩ := Z.sat_ren h; exact hr p hp

end Pz

/-- **The star lemma.** -/
theorem star : Star := fun {Θ W α d} B hd hm hr z s hz O hO => by
  have Z := B.pz hd hm.1
  obtain ⟨k, hk⟩ := Z.exists_off hr
  obtain ⟨N, hN⟩ := Z.pieces_shrink hk hz hO
  exact ⟨N, hN N le_rfl⟩

end MLC.Yoc
