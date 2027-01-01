/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnCB

/-! # The tuning data, package C, III: `CoFull`

Paper proof: `notes-review/TunPackages-proof.md`, C. `coFull : Tun.CoFull`: **the complement of a
small copy is connected.**
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.WakeD
open MLC.Tun (Po Co Kn)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)
open MLC.Thurston (z)
open MLC.Crossing (cut rayG)

variable {n : ℕ} {t t' : ℝ} {r c : ℂ}

/-- finitely many parameters have a critical orbit with a given coincidence -/
lemma pre_finite {m l : ℕ} (h : l < m) : {c : ℂ | z c m = z c l}.Finite :=
  by
  obtain ⟨a, a0, a1⟩ : ∃ a : ℕ → ℕ, a 0 = 0 ∧ ∀ k, a (k + 1) = a k ^ 2 + 2 :=
    ⟨fun k => Nat.rec 0 (fun _ x => x ^ 2 + 2) k, rfl, fun _ => rfl⟩
  have ha : ∀ k, (f 2)^[k] 0 = ((a k : ℕ) : ℂ) := fun k => by
    induction k with
    | zero => simp [a0]
    | succ k ih => rw [Function.iterate_succ_apply', ih, a1]; simp [f]
  have hm : StrictMono a :=
    strictMono_nat_of_lt_succ fun k => by
      rw [a1]
      nlinarith [Nat.le_self_pow two_ne_zero (a k)]
  have hne : Zpoly m - Zpoly l ≠ 0 := fun e =>
    by
    have h1 := congrArg (Polynomial.eval 2) e
    rw [Polynomial.eval_sub, eval_Zpoly, eval_Zpoly, ha, ha, Polynomial.eval_zero,
      sub_eq_zero] at h1
    exact (hm h).ne' (by exact_mod_cast h1)
  refine ((Zpoly m - Zpoly l).roots.toFinset.finite_toSet).subset fun c hc => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
    Polynomial.IsRoot.def, Polynomial.eval_sub, eval_Zpoly]
  exact sub_eq_zero.2 hc

lemma compl_M_conn : IsPreconnected Mᶜ := by
  have X := param_ex itf.ext
  have h1 : Mᶜ = (fun q : ℝ × ℝ => rayG Phi q.1 q.2) '' (univ ×ˢ Ioi 0) := by
    ext w; constructor
    · intro hw
      obtain ⟨τ, g, hg, rfl⟩ := exists_param itf.ext hw
      exact ⟨(τ, g), ⟨mem_univ _, hg⟩, rfl⟩
    · rintro ⟨⟨τ, g⟩, ⟨-, hg⟩, rfl⟩; exact Crossing.rayG_notMem itf.ext τ hg
  rw [h1]; exact X.pre (isPreconnected_univ.prod isPreconnected_Ioi) Subset.rfl

/--
a point of the orbit of the critical value that is on the closure of `S_c` is in `S_c`, with
finitely many exceptions
-/
lemma s4_of_clos (P : Po n t t' r) (hc : c ∈ M) (hw : c ∈ WP Phi t t' r) {k : ℕ}
    (hk : z c ((k + 2) * n + 1) ≠ z c ((k + 1) * n + 1))
    (h : z c (k * n + 1) ∈ closure (S4 n t t' c)) : z c (k * n + 1) ∈ S4 n t t' c :=
  by
  obtain ⟨y, y', α, U', U, e, D, -⟩ := data4 P hc hw
  have X := hyps.dyn hc
  have C := D.crit; have Q := D.pull
  have e1 : ∀ i, z c ((i + 1) * n + 1) = (f c)^[n] (z c (i * n + 1)) := fun i =>
    by
    change (f c)^[(i + 1) * n + 1] 0 = (f c)^[n] ((f c)^[i * n + 1] 0)
    rw [← Function.iterate_add_apply]; congr 1; ring
  have hx := z_fill hc (k * n + 1)
  have hne : z c (k * n + 1) ≠ y ∧ z c (k * n + 1) ≠ y' :=
    by
    refine ⟨fun h1 => hk ?_, fun h1 => hk ?_⟩
    · rw [e1, e1, h1, C.fix, C.fix]
    · rw [e1, e1, h1, Q.map', C.fix]
  rw [(s4_eq D).1] at h ⊢
  refine X.closure_sec' C Q h ?_
  rintro ((h1 | h1) | h1 | h1)
  exacts [hne.1 (X.mem_K_ry hx h1), hne.1 (X.mem_K_ry hx h1), hne.2 (X.mem_K_ry hx h1),
    hne.2 (X.mem_K_ry hx h1)]

/-- **No component of the complement of the copy is in `M`.** -/
theorem no_hole (P : Po n t t' r) {b : ℂ} (hb : b ∉ Co n t t' r) (hB : connectedComponentIn (Co n
    t t' r)ᶜ b ⊆ M) : False := by
  have hcl := co_closed P
  set B := connectedComponentIn (Co n t t' r)ᶜ b
  have hBo : IsOpen B := hcl.isOpen_compl.connectedComponentIn
  have hbB : b ∈ B := mem_connectedComponentIn hb
  have hBb : Bornology.IsBounded B := (isBounded_closedBall.subset M_subset).subset hB
  have hfr : frontier B ⊆ Co n t t' r := Near.frontier_comp hcl b
  have hrC : r ∈ Co n t t' r := ⟨P.root_mem, Or.inl rfl⟩
  have hBC : ∀ x ∈ B, x ∉ Co n t t' r := connectedComponentIn_subset _ _
  have hBr : ∀ x ∈ B, x ≠ r := fun x hx e => hBC x hx (e ▸ hrC)
  have hBcut : B ⊆ (cut Phi t t' r)ᶜ := fun x hx h => hBr x hx (by
    have h2 : x ∈ M ∩ cut Phi t t' r := ⟨hB hx, h⟩
    rwa [(line_cut itf.ext P.root_mem P.lands P.lands').2] at h2)
  have hBc : IsPreconnected B := isPreconnected_connectedComponentIn
  -- `B` is in the wake
  have hBW : B ⊆ WP Phi t t' r := by
    by_contra h
    obtain ⟨x, hx, hxW⟩ := not_subset.1 h
    have h1 : Disjoint B (WP Phi t t' r) := disjoint_left.2 fun v hv hvW => hxW (by
      rw [WP, connectedComponentIn_eq hvW]; exact hBc.subset_connectedComponentIn hv hBcut hx)
    refine no_finite hBo hBb ⟨b, hbB⟩ (finite_singleton r) fun v hv => ?_
    by_contra hvr
    obtain ⟨u, u1, u2⟩ := mem_closure_iff.1 (frontier_subset_closure hv) _ (wp_open P)
        (copy_wake P (hfr hv) hvr)
    exact disjoint_left.1 h1 u2 u1
  -- the time at which the orbit leaves
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z b (k * n + 1) ∉ closure (S4 n t t' b) := by
    by_contra! h
    exact hb ((co_iff P (hB hbB) (hBr b hbB)).2 ⟨hBW hbB, h⟩)
  have hn := npos P
  set Z := {c : ℂ | z c ((k + 2) * n + 1) = z c ((k + 1) * n + 1)}
  have hZ : Z.Finite := pre_finite (by nlinarith)
  have hcont : ∀ c, Tendsto (fun b : ℂ => (b, z b (k * n + 1))) (𝓝 c) (𝓝 (c, z c (k * n + 1))) :=
      fun c => (continuous_id.prodMk (z_cont _)).tendsto c
  set A₁ := {c | ∀ᶠ b in 𝓝 c, b ∈ M → z b (k * n + 1) ∉ closure (S4 n t t' b)}
  set A₂ := {c | ∀ᶠ b in 𝓝 c, b ∈ M → z b (k * n + 1) ∈ S4 n t t' b}
  have o1 : IsOpen A₁ := isOpen_iff_mem_nhds.2 fun c hc => eventually_eventually_nhds.2 hc
  have o2 : IsOpen A₂ := isOpen_iff_mem_nhds.2 fun c hc => eventually_eventually_nhds.2 hc
  have m1 : ∀ c ∈ M, c ∈ WP Phi t t' r → z c (k * n + 1) ∉ closure (S4 n t t' c) → c ∈ A₁ :=
      fun c hc hw h => (hcont c).eventually (far P hc hw (z_fill hc _) h)
  have m2 : ∀ c ∈ M, c ∈ WP Phi t t' r → c ∉ Z → z c (k * n + 1) ∈ closure (S4 n t t' c)
      → c ∈ A₂ := fun c hc hw hZc h => (hcont c).eventually (inn P hc hw (s4_of_clos P hc hw hZc h))
  have hconn : IsPreconnected (B \ Z) := Surf.isPreconnected_sdiff_finite hBo hBc hZ
  have hall : ∀ c ∈ B \ Z, z c (k * n + 1) ∉ closure (S4 n t t' c) := by
    -- a point of `B \ Z` near `b`
    obtain ⟨b', h1, h2⟩ : ((A₁ ∩ B) \ Z).Nonempty := by
      by_contra h
      have h3 : A₁ ∩ B ⊆ Z := fun x hx => by by_contra h4; exact h ⟨x, hx, h4⟩
      exact infinite_of_mem_nhds b ((o1.inter hBo).mem_nhds ⟨m1 b (hB hbB) (hBW hbB) hk, hbB⟩)
          (hZ.subset h3)
    have h3 : B \ Z ⊆ A₁ ∩ B := hconn.subset_left_of_subset_union (o1.inter hBo) (o2.inter hBo)
        (disjoint_left.2 fun x a1 a2 =>
      (show ∀ᶠ b in 𝓝 x, b ∈ M → z b (k * n + 1) ∉ closure (S4 n t t' b) from a1.1).self_of_nhds
          (hB a1.2) (subset_closure ((show ∀ᶠ b in 𝓝 x, b ∈ M → z b (k * n + 1) ∈ S4 n t t' b from
          a2.1).self_of_nhds (hB a1.2))))
      (fun x (hx : x ∈ B \ Z) => (em (z x (k * n + 1) ∈ closure (S4 n t t' x))).elim (fun h =>
          Or.inr ⟨m2 x (hB hx.1) (hBW hx.1) hx.2 h, hx.1⟩) fun h => Or.inl ⟨m1 x (hB hx.1)
          (hBW hx.1) h, hx.1⟩) ⟨b', ⟨h1.2, h2⟩, h1⟩
    exact fun c hc => (show ∀ᶠ b in 𝓝 c, b ∈ M → z b (k * n + 1) ∉ closure (S4 n t t' b)
        from (h3 hc).1).self_of_nhds (hB hc.1)
  -- the boundary is finite
  refine no_finite hBo hBb ⟨b, hbB⟩ (hZ.insert r) fun c hc => ?_
  by_contra h
  rw [mem_insert_iff, not_or] at h
  have hcC := hfr hc
  obtain ⟨hw, h1⟩ := (co_iff P hcC.1 h.1).1 hcC
  have h2 : (A₂ : Set ℂ) ∈ 𝓝 c := o2.mem_nhds (m2 c hcC.1 hw h.2 (h1 k))
  obtain ⟨u, u1, u2⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hc) _ (inter_mem h2
      (hZ.isClosed.isOpen_compl.mem_nhds h.2))
  exact hall u ⟨u2, u1.2⟩ (subset_closure ((show ∀ᶠ b in 𝓝 u, b ∈ M → z b (k * n + 1)
      ∈ S4 n t t' b from u1.1).self_of_nhds (hB u2)))

/-- **A small copy is full.** -/
theorem coFull : Tun.CoFull := fun n t t' r P =>
  by
  have hsub : Mᶜ ⊆ (Co n t t' r)ᶜ := compl_subset_compl.2 fun c h => h.1
  have h3 : (3 : ℂ) ∈ Mᶜ := fun h => by have := M_subset h; rw
      [mem_closedBall_zero_iff] at this; norm_num at this
  refine
    ⟨⟨3, hsub h3⟩,
      isPreconnected_of_forall 3 fun b hb =>
        ⟨connectedComponentIn (Co n t t' r)ᶜ b, connectedComponentIn_subset _ _, ?_,
          mem_connectedComponentIn hb, isPreconnected_connectedComponentIn⟩⟩
  obtain ⟨x, hx, hxM⟩ := not_subset.1 fun h => no_hole P hb h
  rw [connectedComponentIn_eq hx]
  exact compl_M_conn.subset_connectedComponentIn hxM hsub h3

end MLC.Tn
