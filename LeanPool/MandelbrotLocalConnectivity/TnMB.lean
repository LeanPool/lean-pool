/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnMA
public import LeanPool.MandelbrotLocalConnectivity.TnCB

/-! # The tuning data, package M, II: `Nest`

Paper proof: `notes-review/TunPackages-proof.md`, M4 and M5.
* `wake_sub`, `root_wake`: the wake and the root of the inner level are in the outer wake;
* `copy_sub`: **`Deep` gives the inclusion of the copies**; roots are included;
* `root_same`: two portraits at one root are equal;
* **`nest : Tun.Nest`**. [McM94, §7], `DHT` and the connectedness of the copies are not used. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb
open MLC.Tun (Po Co)
open MLC.Prim (fill)
open MLC.Crossing (rayG cut)
open MLC.Btt (Phi Rb)

variable {n m : ℕ} {t t' s s' : ℝ} {r u c : ℂ}

lemma wake_sub (P : Po n t t' r) (P₂ : Po m s s' u) (h : s ∈ Ioo t t')
    (h' : s' ∈ Ioo t t') : WP Phi s s' u ⊆ WP Phi t t' r :=
  by
  have p1 := P.pos; have p2 := P.lt; have p3 := P.lt_one
  have q1 := P₂.pos; have q2 := P₂.lt; have q3 := P₂.lt_one
  have k1 : ∀ g, 0 < g → rayG Phi t g ∉ WP Phi s s' u := fun g hg hz =>
    lt_asymm h.1 (ang_mem P₂ p1 (by linarith) hg hz).1
  have hm : ∀ g, 0 < g → rayG Phi ((s + s') / 2) g ∈ WP Phi t t' r := fun g hg =>
    ray_WP itf.ext P.root_mem p2 (by linarith) ⟨by linarith [h.1], by linarith [h'.2]⟩ hg
  refine
    comp_sub
      (ray_WP itf.ext P.root_mem p2 (by linarith) (θ := (t + t') / 2)
          ⟨by linarith, by linarith⟩ one_pos |>
        fun h => connectedComponentIn_subset _ _ h)
      isPreconnected_connectedComponentIn ?_
      (ray_WP itf.ext P₂.root_mem q2 (by linarith) ⟨by linarith, by linarith⟩ one_pos)
      (hm 1 one_pos)
  rintro z hz ((⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) | h1)
  · exact k1 g hg hz
  · exact lt_asymm h'.2 (ang_mem P₂ (p1.trans p2) p3 hg hz).2
  · rw [mem_singleton_iff.1 h1] at hz
    obtain ⟨g, h3, h4⟩ :=
      ((P.lands.eventually ((wp_open P₂).mem_nhds hz)).and self_mem_nhdsWithin).exists
    exact k1 g h4 h3

/-- the inner root is in the outer wake -/
lemma root_wake (P : Po n t t' r) (P₂ : Po m s s' u) (h : s ∈ Ioo t t') (hur : u ≠ r) :
    u ∈ WP Phi t t' r :=
  by
  refine wake_lim P P₂.root_mem hur (mem_closure_of_tendsto P₂.lands ?_)
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact ray_WP itf.ext P.root_mem P.lt (by linarith [P.pos, P.lt_one]) h hg

/-- **The inner copy is in the outer one.** -/
theorem copy_sub (P : Po n t t' r) (P₂ : Po m s s' u) (D : Deep n t t' m s s') (hur : u ≠ r)
    : Co m s s' u ⊆ Co n t t' r := by
  intro c hc
  by_cases hr : c = r
  · exact ⟨hc.1, Or.inl hr⟩
  have hw : c ∈ WP Phi t t' r := by
    by_cases h : c = u
    · rw [h]; exact root_wake P P₂ D.mem hur
    · exact wake_sub P P₂ D.mem D.mem' (copy_wake P₂ hc h)
  obtain ⟨v, A, I⟩ := exists_inn P₂ hc
  obtain ⟨y, y', α, U', U, e, E, -, -, -, -, -, hS⟩ := data4 P hc.1 hw
  have X := hyps.dyn hc.1
  have C := E.crit; have Q := E.pull; have C₂ := I.crit
  have hn := C.hn
  refine (co_iff P hc.1 hr).2 ⟨hw, fun k => ?_⟩
  rw [hS]
  set F := (f c)^[n * k] with hF
  have hz : Thurston.z c (k * n + 1) = F c := by
    rw [Thurston.z, Function.iterate_succ_apply, Nat.mul_comm k n]; simp [hF, f]
  rw [hz]
  -- `F^k(v)` is in the closure of `S'`
  have hv : F v ∈ closure (Sec' (Rb c) n y y' t t') := by
    obtain ⟨j, hj⟩ := D.arc k
    have hl := X.ld_add j (X.ld_iter C₂.land (n * k))
    refine mem_closure_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with g hg
    rcases hj with hj | hj
    · exact X.mem_sec' C Q hj hg
    · exact X.mem_sec₂ P.two_le (Btt.level_bdd c 2) (fun z hz => ray_surj hyps.boe hyps.eq hc.1
        fun h5 => by rw [X.gK z h5] at hz; exact lt_irrefl _ hz) C Q hj hg
  have hAK : ∀ z ∈ F '' A, z ∈ fill c := by rintro _ ⟨z, hz, rfl⟩; exact X.mem_iter (I.sub hz) _
  have hAc : IsPreconnected (F '' A) := I.conn.image _ (Pseudo.f_iter_diff c
      _).continuous.continuousOn
  -- `y` is not in `A`
  have hyA : y ∉ A := fun h => by
    obtain ⟨q, rfl⟩ := D.dvd
    have h1 := I.fix y t (fix_mul C.per q) C.land h
    exact C.none s D.mem (h1 ▸ C₂.land)
  by_contra hcon
  have hy : y ∈ (f c)^[n] '' (F '' A) := by
    by_contra h1
    have h2 : ∀ z ∈ F '' A, z ≠ y ∧ z ≠ y' := fun z hz => ⟨fun h => h1 ⟨z, hz, by rw [h]; exact
        C.fix⟩, fun h => h1 ⟨z, hz, by rw [h]; exact Q.map'⟩⟩
    have hv' := (X.closure_K C Q (hAK _ ⟨v, I.ymem, rfl⟩) hv).resolve_right fun h => h.elim (h2 _
        ⟨v, I.ymem, rfl⟩).1 (h2 _ ⟨v, I.ymem, rfl⟩).2
    refine hcon (subset_closure (comp_sub (X.mid_mem C Q) hAc (fun z hz h => ?_) ⟨v, I.ymem, rfl⟩
        hv' ⟨c, I.cmem, rfl⟩))
    rcases h with (h | h) | h | h
    exacts [(h2 z hz).1 (X.mem_K_ry (hAK z hz) h), (h2 z hz).1 (X.mem_K_ry (hAK z hz) h),
        (h2 z hz).2 (X.mem_K_ry (hAK z hz) h), (h2 z hz).2 (X.mem_K_ry (hAK z hz) h)]
  obtain ⟨_, ⟨x, hx, rfl⟩, e1⟩ := hy
  obtain ⟨q, hq⟩ := D.dvd
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by
    have hpos := npos P₂
    rw [hq, h, mul_zero] at hpos
    omega
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have h3 : ((f c)^[m])^[k + 1] x = y := by
    rw [← Function.iterate_mul, hq, show n * (q' + 1) * (k + 1) = n * (q' * (k + 1)) + (n + n * k)
        by ring, Function.iterate_add_apply, Function.iterate_add_apply, e1, Function.iterate_mul]
    exact Function.iterate_fixed C.fix _
  exact hyA (h3 ▸ I.maps.iterate (k + 1) hx)

/-- **Two portraits at one root are equal.** -/
theorem root_same (P : Po n t t' r) (P₂ : Po m s s' r) : n = m ∧ t = s ∧ t' = s' :=
  by
  obtain ⟨y, A, I, h⟩ := inn_root P
  obtain ⟨v, A₂, I₂, h₂⟩ := inn_root P₂
  have hself : ∀ {x : ℂ} {b b' : ℝ}, x ∉ Sec (Rb r) x b b' := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl (Or.inl rfl))
  rcases tri P.root_mem I I₂ with h1 | ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩
  · exact h1.2
  · exact absurd (h v s I₂.crit.land h2 ▸ h1) hself
  · exact absurd (h₂ y t I.crit.land h2 ▸ h1) hself

/-- **Nested copies.** Copies that meet are nested, and the periods divide each other. -/
theorem nest : Tun.Nest := fun n t t' r m s s' u P P₂ ⟨x, hx, hx₂⟩ hnm =>
  by
  have hself : ∀ {x : ℂ} {b b' : ℝ}, x ∉ Sec (Rb u) x b b' := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl (Or.inl rfl))
  have hself' : ∀ {x : ℂ} {b b' : ℝ}, x ∉ Sec (Rb r) x b b' := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl (Or.inl rfl))
  by_cases hru : r = u
  · subst hru
    obtain ⟨rfl, rfl, rfl⟩ := root_same P P₂
    exact ⟨dvd_rfl, subset_rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have hM :=
    hx.1
      -- equal angles give equal roots
  have key : t = s → False := fun h => hru (tendsto_nhds_unique P.lands (h ▸ P₂.lands))
  by_cases hxr : x = r
  · subst hxr
    exfalso
    obtain ⟨y, A, I, h⟩ := inn_root P
    obtain ⟨v, v', α, U', W, e, β, Z⟩ := exists_zero P₂ hx₂ hru
    rcases tri hM I (inn_zero Z) with h1 | ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩
    · exact key h1.2.2.1
    · exact hself' (h v s (inn_zero Z).crit.land h2 ▸ h1)
    · have D := deep_of P₂.two_le Z I.crit h1 h2
      exact D.ne P₂ P (le_antisymm (Nat.le_of_dvd (npos P) D.dvd) hnm)
  obtain ⟨y, y', α, U', W, e, β, Z⟩ := exists_zero P hx hxr
  have done :
    Deep n t t' m s s' →
      n ∣ m ∧ Co m s s' u ⊆ Co n t t' r ∧ (n = m → t = s ∧ t' = s' ∧ r = u) :=
    fun D => ⟨D.dvd, copy_sub P P₂ D (Ne.symm hru), fun h => absurd h (D.ne P P₂)⟩
  by_cases hxu : x = u
  · subst hxu
    obtain ⟨v, A₂, I₂, h⟩ := inn_root P₂
    rcases tri hM (inn_zero Z) I₂ with h1 | ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩
    · exact (key h1.2.2.1).elim
    · exact done (deep_of P.two_le Z I₂.crit h1 h2)
    · exact absurd (h y t (inn_zero Z).crit.land h2 ▸ h1) hself
  · obtain ⟨v, v', α₂, U₂, W₂, e₂, β₂, Z₂⟩ := exists_zero P₂ hx₂ hxu
    rcases tri hM (inn_zero Z) (inn_zero Z₂) with h1 | ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩
    · exact (key h1.2.2.1).elim
    · exact done (deep_of P.two_le Z (inn_zero Z₂).crit h1 h2)
    · have D := deep_of P₂.two_le Z₂ (inn_zero Z).crit h1 h2
      exact absurd (le_antisymm (Nat.le_of_dvd (npos P) D.dvd) hnm) (D.ne P₂ P)

end MLC.Tn
