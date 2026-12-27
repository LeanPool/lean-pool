/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgH

/-! # Nested satellite levels, IX: the preimages of the cusps are no cut points

`cut_pre` ((J2) of notes-review/AL-proof.md): let `w` be in the little set `f^i(Kn c p)`, `p = n
(N-1)`, and let some iterate of `w` be a cusp of this level. Then `f^i(Kn c p) ∖ {w}` is
connected. The next level `n N` is used only to know that the critical orbit does not meet the
cusps; without this the statement is false (`z² - 2`).
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Rg
open MLC.HC MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co Kn)
open MLC.Nc (Chain)

/-- the preimage of a connected set that contains the critical value -/
lemma pre_conn {c : ℂ} {A : Set ℂ} (hA : IsPreconnected A) (hc : c ∈ A) : IsPreconnected (f c ⁻¹'
    A) := by
  have hf : Continuous (f c) := (Pseudo.f_iter_diff c 1).continuous
  have hop : IsOpenMap (f c) := by simpa using Pseudo.isOpenMap_iter c 1
  have h0 : ∀ z, f c z = c → z = 0 := fun z hz => by simpa [f] using hz
  -- an open part without `0` whose complement in the preimage is relatively open
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → f c ⁻¹' A ⊆ u ∪ v → f c ⁻¹' A ∩ (u ∩ v) =
      ∅ → (0 : ℂ) ∈ u → ¬ (f c ⁻¹' A ∩ v).Nonempty := by
    rintro u v hu hv huv hd h0u ⟨z, hz, hzv⟩
    have hAuv : A ⊆ f c '' v ∪ (f c '' v)ᶜ := fun _ _ => em _
    -- the image of `v`, and the points with both preimages in `u`
    set w : Set ℂ := {x | ∃ z ∈ u ∩ Neg.neg ⁻¹' u, f c z = x} with hw
    have hwo : IsOpen w := hop _ (hu.inter (hu.preimage continuous_neg))
    have h1 : A ⊆ f c '' v ∪ w := fun x hx => by
      obtain ⟨z, rfl⟩ := f_surj (c := c) x
      rcases huv (show z ∈ f c ⁻¹' A from hx) with h | h
      · rcases huv (show -z ∈ f c ⁻¹' A by rw [mem_preimage, f_neg]; exact hx) with h' | h'
        · exact Or.inr ⟨z, ⟨h, h'⟩, rfl⟩
        · exact Or.inl ⟨-z, h', f_neg z⟩
      · exact Or.inl ⟨z, h, rfl⟩
    obtain ⟨x, hx, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ := hA _ w (hop v hv) hwo h1 ⟨_, hz,
        mem_image_of_mem _ hzv⟩ ⟨c, hc, 0, ⟨h0u, by simpa using h0u⟩, by simp [f]⟩
    have hau : a ∈ u := by
      rcases f_sq.1 hab with rfl | rfl
      · exact hb.1
      · simpa using hb.2
    exact (hd.subset ⟨hx, hau, ha⟩ : a ∈ (∅ : Set ℂ))
  have hz0 : (0 : ℂ) ∈ f c ⁻¹' A := by simpa [f] using hc
  intro u v hu hv huv h1 h2
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  rcases huv hz0 with h' | h'
  · exact key u v hu hv huv h h' h2
  · exact key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h' h1

/-- a point of a connected set with more than one point is in the closure of the rest -/
lemma mem_clos_diff {A : Set ℂ} (hA : IsPreconnected A) {w : ℂ} (hw : w ∈ A)
    (hn : A.Nontrivial) : w ∈ closure (A \ { w }) :=
  by
  by_contra h
  obtain ⟨x, hx, hxw⟩ := hn.exists_ne w
  obtain ⟨z, hz, h1, h2⟩ :=
    hA (closure (A \ { w }))ᶜ { w }ᶜ isClosed_closure.isOpen_compl isOpen_compl_singleton
      (fun z hz => by
        by_cases e : z = w
        · exact Or.inl (e ▸ h)
        · exact Or.inr e)
      ⟨w, hw, h⟩ ⟨x, hx, hxw⟩
  exact h1 (subset_closure ⟨hz, h2⟩)

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- **(J2)** -/
theorem cut_pre (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) (s : ℕ) : ∀ {i : ℕ}, i < n (N - 1)
    → ∀ {w : ℂ}, w ∈ (f c)^[i] '' Kn c (n (N - 1)) → (∃ j, (f c)^[s] w = (f c)^[j] (y (N - 1))) →
    IsPreconnected ((f c)^[i] '' Kn c (n (N - 1)) \ {w}) := by
  have C' := chain_pred C hN
  obtain ⟨M, hM⟩ : ∃ M, N - 1 = M + 1 := ⟨N - 2, by omega⟩
  obtain ⟨-, -, hm, ⟨-, -⟩, hβ, -, -⟩ := lvl_facts C'
  obtain ⟨y', K', S⟩ := exists_nst C'
  have L := S.lv (N - 1) (by omega) le_rfl
  have T := exists_pet (hM ▸ C'.po M (by omega)) (hM ▸ (C'.mem M (by omega)).1) (hM ▸ (C'.mem M
      (by omega)).2) L
  obtain ⟨-, -, -, ⟨K₂, T₂⟩, -⟩ := lvl_facts C
  set m := n (N - 1) with hmd
  set b := y (N - 1) with hb
  have hf : Continuous (f c) := (Pseudo.f_iter_diff c 1).continuous
  have hK1 : (f c)^[1] '' Kn c m = K' (N - 1) := by rw [Function.iterate_one]; exact T.img
  have hsub : ∀ k, (f c)^[k + 1] '' Kn c m = f c '' ((f c)^[k] '' Kn c m) := fun k => by rw [←
      image_comp, ← Function.iterate_succ']
  -- the critical orbit does not meet the cusps
  have hcr : ∀ k j, (f c)^[k] 0 ≠ (f c)^[j] b := fun k j e => cusp_off C hN j k (e ▸
      mem_image_of_mem _ T₂.zero)
  have hm2 : 2 ≤ m := by
    have := S.mono (i := 0) (j := N - 1) (by omega) le_rfl
    rw [S.zero] at this
    exact this
  induction s with
  | zero =>
    rintro i hi w hw ⟨j, hj⟩
    rw [Function.iterate_zero, id] at hj
    have hbm : (f c)^[m] b = b := L.fix
    -- `w` is the cusp of the petal `i`
    have h1 : w ∈ (f c)^[(j + 1) % m] '' Kn c m := by
      rw [← image_mod T.cyc, hj]
      refine ⟨(f c)^[m - 1] b, hβ, ?_⟩
      rw [iter_add, show j + 1 + (m - 1) = j + m by omega, ← iter_add, hbm]
    have h2 : w = (f c)^[i] ((f c)^[m - 1] b) := by
      by_cases h : i = (j + 1) % m
      · have e1 : (f c)^[m] ((f c)^[m - 1] b) = (f c)^[m - 1] b := by rw [iter_add, Nat.add_comm,
          ← iter_add, hbm]
        have e2 : Function.IsPeriodicPt (f c) m ((f c)^[m - 1] b) := e1
        rw [h, e2.iterate_mod_apply, iter_add, show j + 1 + (m - 1) = j + m by omega, ← iter_add,
            hbm, hj]
      · exact (lit_meet C' hi (Nat.mod_lt _ hm) h hw h1).2
    rw [h2]
    exact T.cut_i hm L.kn L.I.ymem L.fix hi
  | succ s ih =>
    rintro i hi w hw ⟨j, hj⟩
    rw [Function.iterate_succ_apply] at hj
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · -- the critical petal
      rw [Function.iterate_zero, image_id] at hw ⊢
      have h1 := ih (i := 1) (by omega) (w := f c w) (by rw [hsub 0]; exact mem_image_of_mem _ (by
          simpa using hw)) ⟨j, hj⟩
      rw [hK1] at h1
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hcr (s + 1) j (by rw [Function.iterate_succ_apply]; exact hj)
      have hcK : c ∈ K' (N - 1) \ {f c w} := ⟨by rw [← hK1]; exact ⟨0, T.zero, by simp [f]⟩,
          fun e => hw0 (by simpa [f] using e)⟩
      have h2 := pre_conn h1 hcK
      have e : f c ⁻¹' (K' (N - 1) \ {f c w}) = (Kn c m \ {w}) \ {-w} := by
        rw [preimage_sdiff, ← T.pre]; ext z
        simp only [Set.mem_sdiff, mem_preimage, mem_singleton_iff, f_sq, not_or, and_assoc]
      rw [e] at h2
      by_cases hnw : -w ∈ Kn c m \ {w}
      · refine h2.subset_closure sdiff_subset fun z hz => ?_
        by_cases hzw : z = -w
        · subst hzw
          have h3 := mem_clos_diff T.conn.isPreconnected hnw.1 ⟨w, hw, -w, hnw.1,
              fun e => hnw.2 e.symm⟩
          -- away from `w` nothing changes
          have h4 : {w}ᶜ ∈ 𝓝 (-w) := isOpen_compl_singleton.mem_nhds hnw.2
          rw [mem_closure_iff_nhds] at h3 ⊢
          intro U hU
          obtain ⟨x, ⟨hx, hx'⟩, hx1, hx2⟩ := h3 _ (inter_mem hU h4)
          exact ⟨x, hx, ⟨hx1, hx'⟩, hx2⟩
        · exact subset_closure ⟨hz, hzw⟩
      · rwa [sdiff_singleton_eq_self hnw] at h2
    · -- the others are mapped one to one
      have hinj := T.inj_f hi0 hi
      obtain ⟨g1, g2⟩ : ContinuousOn (Function.invFunOn (f c) ((f c)^[i] '' Kn c m))
          (f c '' ((f c)^[i] '' Kn c m)) ∧ ∀ z ∈ (f c)^[i] '' Kn c m, Function.invFunOn (f c)
          ((f c)^[i] '' Kn c m) (f c z) = z :=
        ⟨PlaneRest.cont_inv (T.cpt_i i) hf.continuousOn hinj, fun z hz => hinj.leftInvOn_invFunOn
            hz⟩
      have hnext : IsPreconnected (f c '' ((f c)^[i] '' Kn c m) \ {f c w}) := by
        have h3 : f c w ∈ f c '' ((f c)^[i] '' Kn c m) := mem_image_of_mem _ hw
        rw [← hsub, image_mod T.cyc] at h3 ⊢
        exact ih (Nat.mod_lt _ hm) h3 ⟨j, hj⟩
      have h4 := hnext.image _ (g1.mono sdiff_subset)
      convert h4 using 1
      ext z; constructor
      · rintro ⟨hz, hzw⟩
        exact ⟨f c z, ⟨mem_image_of_mem _ hz, fun e => hzw (hinj hz hw e)⟩, g2 z hz⟩
      · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hx'⟩, rfl⟩
        rw [g2 x hx]
        exact ⟨hx, fun e => hx' (by rw [mem_singleton_iff.1 e]; rfl)⟩

end MLC.Rg
