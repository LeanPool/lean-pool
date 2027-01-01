/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PullE
public import LeanPool.MandelbrotLocalConnectivity.RayLE
public import LeanPool.MandelbrotLocalConnectivity.ModelFactsA

/-! # [Mil00b, Lemma 8.1] and the quadratic-like map after it

Last part of the proof of `LitRen.Mil00bS.pull`; see notes-review/Pull-proof.md.

* `Dat.pull`: the choice of the parameters, and the result for `Dat`;
* `orb_same`: a critical value sector is bounded by a shortest pair of its orbit;
* `pull_of`: **the field `pull` of `Mil00bS`**. It does not use [Mil00b, Theorems 1.2 and 1.4]. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.StarRot
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.FinOrb (Gr)

variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {g : ℂ → ℝ} {c y y₃ y₄ : ℂ} {n : ℕ} {t t' : ℝ}

namespace Dat

/--
compact connected sets from the filled Julia set outside the sector, but not near `y`, to the
potential `1`
-/
lemma outer (A : Dat r K g c n y t t' y₃ y₄) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∃ 𝒯 : Set (Set ℂ),
      𝒯.Finite ∧
        (∀ T ∈ 𝒯,
            IsClosed T ∧
              IsPreconnected T ∧
                (∃ z ∈ T, 1 ≤ g z) ∧
                  Disjoint T (Sec r y t t') ∧ Disjoint T (ry r y t ∪ ry r y t')) ∧
          ∀ z ∈ K, z ∉ closure (Sec r y t t') → z ∉ ball y ρ₁ → ∃ T ∈ 𝒯, z ∈ T :=
  by
  have X := A.X
  have hp : IsClosed (ry r y t ∪ ry r y t') :=
    (X.ry_closed A.C.land).union (X.ry_closed A.C.land')
  have h1' : t' < t + 1 := by linarith [A.C.pos, A.C.lt_one]
  have hlt := A.C.lt
  have key :
    ∀ z ∈ K \ (Sec r y t t' ∪ ball y ρ₁),
      ∃ T,
        T ∈ 𝓝 z ∧
          IsClosed T ∧
            IsPreconnected T ∧
              (∃ z ∈ T, 1 ≤ g z) ∧
                Disjoint T (Sec r y t t') ∧ Disjoint T (ry r y t ∪ ry r y t') :=
    by
    rintro z ⟨hzK, hz⟩
    have hzp : z ∈ (ry r y t ∪ ry r y t')ᶜ := fun h =>
      hz
        (Or.inr
          (by
            have : z = y := by rcases h with h | h <;> exact X.mem_K_ry hzK h
            rw [this]; exact mem_ball_self hρ₁))
    set V := connectedComponentIn (ry r y t ∪ ry r y t')ᶜ z with hV
    have hzV : z ∈ V := mem_connectedComponentIn hzp
    have hVo : IsOpen V := hp.isOpen_compl.connectedComponentIn
    have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
    have hVp : V ⊆ (ry r y t ∪ ry r y t')ᶜ := connectedComponentIn_subset _ _
    have hVS : Disjoint V (Sec r y t t') :=
      disjoint_left.2 fun w hw hw' =>
        hz
          (Or.inl
            (comp_sub (X.avoid A.C.mem h1' ⟨by linarith, by linarith⟩ one_pos) hVc hVp hw
              hw' hzV))
            -- a point with the potential at least `1`
    obtain ⟨α, s, hs, h⟩ :=
      X.comp_ray A.sur (F := { y }) (by simp) (by simpa using A.C.mem) hp
        (by
          rintro w ((h | ⟨u, hu, rfl⟩) | h | ⟨u, hu, rfl⟩)
          exacts [Or.inl h, Or.inr ⟨_, u, hu, rfl⟩, Or.inl h, Or.inr ⟨_, u, hu, rfl⟩])
        hzp
    have h2 : r α '' Ioi 0 ⊆ V :=
      by
      have h3 : IsPreconnected (r α '' Ioi 0) := isPreconnected_Ioi.image _ (X.cray α)
      have h4 : ∀ {θ : ℝ} {u : ℝ}, 0 < u → r α u ∈ ry r y θ → r α s ∈ ry r y θ :=
        fun {θ u} hu h5 =>
        by
        obtain ⟨j, hj⟩ := X.ray_mem_ry A.C.mem hu h5
        rw [hj, X.ry_add]; exact Or.inr ⟨s, hs, rfl⟩
      rw [hV, connectedComponentIn_eq h]
      refine h3.subset_connectedComponentIn ⟨s, hs, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩ (h5 | h5)
      · exact hVp h (Or.inl (h4 hu h5))
      · exact hVp h (Or.inr (h4 hu h5))
    obtain ⟨T, T1, T2, T3, T4, T5⟩ := arc hVo hVc hzV (h2 ⟨1, mem_Ioi.2 one_pos, rfl⟩)
    obtain ⟨δ, hδ, h6⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hzV)
    have h7 : T ∪ closedBall z δ ⊆ V := union_subset T3 h6
    exact
      ⟨T ∪ closedBall z δ, mem_of_superset (closedBall_mem_nhds z hδ) subset_union_right,
        T1.isClosed.union isClosed_closedBall,
        T2.union z T4 (mem_closedBall_self hδ.le) (convex_closedBall _ _).isPreconnected,
        ⟨_, Or.inl T5, (X.gr _ _ one_pos).ge⟩, hVS.mono_left h7,
        disjoint_left.2 fun w hw => hVp (h7 hw)⟩
  choose! T hT using key
  have hKc : IsCompact (K \ (Sec r y t t' ∪ ball y ρ₁)) :=
    A.cpt.diff (A.secO.union isOpen_ball)
  obtain ⟨F, hF, hcov⟩ := hKc.elim_nhds_subcover T fun z hz => (hT z hz).1
  refine ⟨T '' F, F.finite_toSet.image T, ?_, fun z hz h1 h2 => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (hT z (hF z hz)).2
  · obtain ⟨x, hx, hx'⟩ :=
      mem_iUnion₂.1 (hcov ⟨hz, fun h => h.elim (fun h => h1 (subset_closure h)) h2⟩)
    exact ⟨_, ⟨x, hx, rfl⟩, hx'⟩

/-- **[Mil00b, Lemma 8.1] and the quadratic-like map.** -/
theorem pull (A : Dat r K g c n y t t' y₃ y₄) (hRM : Ident.RiemannMapping) (hrep : 1 < ‖deriv
    (f c)^[n] y‖) :
    y₄ = y₃ ∧ MapsTo (f c)^[n] (Sec' r n y y₃ t t') (Sec r y t t') ∧ ∃ (U' U : Set ℂ) (e : ℂ),
        QE (f c)^[n] U' U e ∧ (f c)^[n] e = c ∧ closure (Sec r y t t') ∩ K ⊆ U ∧
      Kf (f c)^[n] U' = {z | z ∈ K ∧ ∀ k : ℕ, ((f c)^[n])^[k] z ∈ closure (Sec' r n y y₃ t
          t')} := by
  have hn := A.C.hn
  have hlt := A.C.lt
  have h1' : t' < t + 1 := by linarith [A.C.pos, A.C.lt_one]
  -- the expansion near `y`
  obtain ⟨κ, hκ, hκ'⟩ := exists_between hrep
  have hκ0 : 0 < κ := by linarith
  obtain ⟨ρ₁, hρ₁, hexp'⟩ := RayL.rep_ball ((Pseudo.f_iter_diff c n) y).hasDerivAt A.C.fix hκ'
      (lt_add_one _)
  have hexp : ∀ z, ‖z - y‖ ≤ ρ₁ → κ * ‖z - y‖ ≤ ‖(f c)^[n] z - y‖ := fun z hz => (hexp' z hz).1
  -- the landing points in the sector
  have hs3 : ∀ s, 0 < s → r (t + (t' - t) / 2 ^ n) s ∈ Sec r y t t' ∧ r (t' - (t' - t)
      / 2 ^ n) s ∈ Sec r y t t' := fun s hs => by
    obtain ⟨a1, a2⟩ := A.small hn
    exact ⟨A.X.mem_sec A.C.mem hlt h1' ⟨by linarith, by linarith⟩ hs, A.X.mem_sec A.C.mem hlt
        h1' ⟨by linarith, by linarith⟩ hs⟩
  have hne3 : y₃ ≠ y := A.ne₃ (k := 0) (zero_add n) hn
  have h3S : y₃ ∈ Sec r y t t' := by
    by_contra hcon
    have h2 := mem_connectedComponentIn (F := (ry r y t ∪ ry r y t')ᶜ) (x := y₃)
        (by rintro (h | h) <;> exact hne3 (A.X.mem_K_ry (A.land_K A.l₃) h))
    have h4 := ((A.X.ry_closed A.C.land).union (A.X.ry_closed
        A.C.land')).isOpen_compl.connectedComponentIn (x := y₃)
    obtain ⟨s, h5, h6⟩ := ((A.l₃.eventually (h4.mem_nhds h2)).and self_mem_nhdsWithin).exists
    exact hcon (comp_sub (A.X.avoid A.C.mem h1' ⟨by linarith, by linarith⟩ one_pos)
        isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) h5 (hs3 s h6).1 h2)
  have hSo : IsOpen {z | z ∈ Sec r y t t' ∧ g z < 1} := A.secO.inter (isOpen_lt A.X.gc
      continuous_const)
  obtain ⟨δ, hδ, hδS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hSo.mem_nhds ⟨h3S,
      by rw [A.X.gK _ (A.land_K A.l₃)]; exact one_pos⟩)
  -- the compact sets
  obtain ⟨T, T1, T2, T3, T4, T5⟩ := arc A.secO isPreconnected_connectedComponentIn A.C.crit
      (A.X.mem_sec A.C.mem hlt h1' (θ := (t + t') / 2) ⟨by linarith, by linarith⟩ one_pos)
  obtain ⟨𝒯, f1, f2, f3⟩ := A.outer hρ₁
  have l0 : ∀ S ∈ 𝒯, ((f c)^[0] y ∉ S ∧ (f c)^[0] y₃ ∉ S) ∧ ∀ s, 0 < s → r (2 ^ 0 * t)
      s ∉ S ∧ r (2 ^ 0 * t' - (t' - t) / 2 ^ n) s ∉ S ∧ r (2 ^ 0 * t + (t' - t) / 2 ^ n)
      s ∉ S ∧ r (2 ^ 0 * t') s ∉ S := fun S hS => by
    obtain ⟨-, -, -, d1, d2⟩ := f2 S hS
    rw [disjoint_right] at d1 d2
    simp only [pow_zero, one_mul]
    exact ⟨⟨d2 (Or.inl (Or.inl rfl)), d1 h3S⟩, fun s hs => ⟨d2 (Or.inl (Or.inr ⟨s, hs, rfl⟩)),
        d1 (hs3 s hs).2, d1 (hs3 s hs).1, d2 (Or.inr (Or.inr ⟨s, hs, rfl⟩))⟩⟩
  -- the radius
  have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k ∈ Ioo 0 n, ∀ x, x = (f c)^[k] y ∨ x = (f c)^[k]
      y₃ → ∀ C, IsPreconnected C → x ∈ C → MapsTo (f c)^[n - k] C (ball y ρ) → C ⊆ Tᶜ :=
    (eventually_all_finite (finite_Ioo 0 n)).2 fun k hk => by
      obtain ⟨⟨a1, a2⟩, -⟩ := A.sec_T (k := k) (i := n - k) (by have := hk.2; omega)
          hk.1 (by have := hk.2; omega) T3
      exact cl_ball T1.isClosed a1 a2
  have e2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ S ∈ 𝒯, ∀ x, x = (f c)^[0] y ∨ x = (f c)^[0] y₃ → ∀ C,
      IsPreconnected C → x ∈ C → MapsTo (f c)^[n] C (ball y ρ) → C ⊆ Sᶜ :=
    (eventually_all_finite f1).2 fun S hS => cl_ball (f2 S hS).1 (l0 S hS).1.1 (l0 S hS).1.2
  have e3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ C, IsPreconnected C → y₃ ∈ C → MapsTo (f c)^[n]
      C (ball y ρ) → C ⊆ closedBall y₃ δ :=
    iso (f_cont c n) (RayL.finite_pre c n (finite_singleton y)) (closedBall_mem_nhds y₃ hδ)
  obtain ⟨ρ₂, hρ₂, hlow⟩ := Metric.isOpen_iff.1 (isOpen_lt A.X.gc (continuous_const (y :=
      (1 : ℝ)))) y (by rw [mem_ofPred_eq, A.X.gK _ A.C.mem]; exact one_pos)
  obtain ⟨ρ, ⟨hρ0, hρm⟩, g1, g2, g3⟩ := ((Ioo_mem_nhdsGT (lt_min hρ₂ (mul_pos hκ0 hρ₁))
      : Ioo 0 (min ρ₂ (κ * ρ₁)) ∈ 𝓝[>] (0 : ℝ)) |> fun h => (show ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ρ ∈ Ioo 0 (min ρ₂ (κ * ρ₁)) from h).and (e1.and (e2.and e3))).exists
  -- the potential
  have hb : ball y ρ ∈ 𝓝 y := ball_mem_nhds y hρ0
  obtain ⟨σ, hσ, q1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((A.C.land.eventually hb).and
      (A.C.land'.eventually hb))
  have hσ : 0 < σ := hσ
  set s₀ := min (σ / 2) (1 / 2) with hs₀
  have s0 : 0 < s₀ := lt_min (by linarith) (by norm_num)
  have s1 : s₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have s2 : s₀ < σ := (min_le_left _ _).trans_lt (by linarith)
  have hray : ∀ s, 0 < s → s ≤ s₀ → r t s ∈ ball y ρ ∧ r t' s ∈ ball y ρ := fun s h1 h2 => q1
      ⟨h1, h2.trans_lt s2⟩
  -- the width
  have p : 0 < s₀ / 2 ^ n := by positivity
  have w1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k ∈ Ioo 0 n, ∀ x, |x| < η → ∀ s ∈ Icc (s₀ / 2 ^ n) 1,
      r (2 ^ k * t + x) s ∉ T ∧ r (2 ^ k * t' - (t' - t) / 2 ^ (n - k) + x) s ∉ T ∧ r (2 ^ k *
      t + (t' - t) / 2 ^ (n - k) + x) s ∉ T ∧ r (2 ^ k * t' + x) s ∉ T :=
    (eventually_all_finite (finite_Ioo 0 n)).2 fun k hk =>
      A.cl_ray s0 T1.isClosed (A.sec_T (k := k) (i := n - k) (by have := hk.2; omega)
          hk.1 (by have := hk.2; omega) T3).2
  have w2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ S ∈ 𝒯, ∀ x, |x| < η → ∀ s ∈ Icc (s₀ / 2 ^ n) 1,
      r (2 ^ 0 * t + x) s ∉ S ∧ r (2 ^ 0 * t' - (t' - t) / 2 ^ n + x) s ∉ S ∧ r (2 ^ 0 * t +
      (t' - t) / 2 ^ n + x) s ∉ S ∧ r (2 ^ 0 * t' + x) s ∉ S :=
    (eventually_all_finite f1).2 fun S hS => A.cl_ray s0 (f2 S hS).1 (l0 S hS).2
  have w3 := tube A.X.toEx isOpen_ball p (b := s₀) fun s hs => (hray s (p.trans_le hs.1) hs.2).1
  have w4 := tube A.X.toEx isOpen_ball p (b := s₀) fun s hs => (hray s (p.trans_le hs.1) hs.2).2
  have w5 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 (t' - t) := Ioo_mem_nhdsGT A.ell.1
  obtain ⟨η, v1, v2, v3, v4, v5⟩ := (w1.and (w2.and (w3.and (w4.and w5)))).exists
  have B : Par r g y t t' ρ s₀ η := ⟨hρ0, s0, s1, v5.1, v5.2, fun z hz => hlow
      (ball_subset_ball (hρm.le.trans (min_le_left _ _)) hz), hray⟩
  -- the chain
  obtain ⟨N, R, hF, hN⟩ := A.dom_fill B
  obtain ⟨W, φ, ψ, L⟩ := A.chain B hRM hF hN T2 T3 T4 ⟨_, T5, (A.X.gr _ _ one_pos).ge⟩
      fun k i hki hk hi => by
    obtain rfl : i = n - k := by omega
    exact ⟨v1 k ⟨hk, by omega⟩, g1 k ⟨hk, by omega⟩⟩
  have h34 : y₄ = y₃ := L.eq₃₄ A B
  subst h34
  have hρκ : ρ / κ ≤ ρ₁ := by rw [div_le_iff₀ hκ0]; linarith [hρm.le.trans (min_le_right _ _)]
  refine ⟨rfl, L.maps A B, W, Fil N y, ψ 0, ⟨⟨ψ, φ, L.M.src, ?_, L.M.eq⟩, ?_, ?_⟩, ?_, ?_,
      L.small A B hκ hexp fun z hzW hzK hz => ?_⟩
  · have h1 := L.M.eq 0 (mem_ball_self one_pos)
    rw [zero_pow two_ne_zero] at h1; rw [h1]; exact L.M.tgt
  · have h1 := L.comp A B hF hκ hexp hρκ hδS g3 fun x hx s hs => ⟨v3 x hx s hs, v4 x hx s hs⟩
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure ((isBounded_ball (x :=
        (0 : ℂ)) (r := R)).subset fun z hz => mem_ball_zero_iff.2 (hF.bdd (h1 hz)))
  · exact L.comp A B hF hκ hexp hρκ hδS g3 fun x hx s hs => ⟨v3 x hx s hs, v4 x hx s hs⟩
  · have h1 := L.M.eq 0 (mem_ball_self one_pos)
    rw [zero_pow two_ne_zero, L.zero] at h1; exact h1
  · rintro z ⟨h1, h2⟩
    exact L.dom (Lv.clos_dom A B h1 (by rw [A.X.gK _ h2]; exact one_pos))
  · by_contra! hcon
    obtain ⟨S, hS, hzS⟩ := f3 z hzK hz fun h => by rw [mem_ball_iff_norm] at h; linarith
    obtain ⟨b1, b2, b3, b4, b5⟩ := f2 S hS
    exact L.avoid A B hF rfl b2 b3 ⟨v2 S hS, g2 S hS⟩ (fun w hw hwW h => disjoint_left.1 b4 hw
        (A.sec'_sub (L.Q_sub A B hwW h.1))) z hzS hzW

end Dat
variable {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ}

/-- **A critical value sector is bounded by a shortest pair of its orbit.** -/
theorem orb_same (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) (hc : c ∈ M) (C : Crit (R c) (fill c) (f c) n c y t t') :
    Orb (R c) (fill c) (f c) n y t t' :=
  by
  have X := dyn hR hY hRY hc
  obtain ⟨j, a, a', C₂, O⟩ :=
    sector_orb hJ hR hY hRY hRL hc C.hn ⟨C.per, C.exact⟩ C.land C.land'
      (fun m hm => by
        have h1 : (0 : ℝ) < m := by linarith [C.lt]
        have h2 : (m : ℝ) < 1 := by linarith [C.pos, C.lt_one]
        have h1 : (0 : ℤ) < m := by exact_mod_cast h1
        have h2 : m < (1 : ℤ) := by exact_mod_cast h2
        omega)
  have hself : ∀ {x : ℂ} {b b' : ℝ}, x ∉ Sec (R c) x b b' := fun {x b b'} h =>
    connectedComponentIn_subset _ _ h (Or.inl (Or.inl rfl))
  have h1 : (f c)^[j] y ∉ Sec (R c) y t t' :=
    by
    by_cases h : (f c)^[j] y = y
    · rw [h]; exact hself
    · exact C.orb j h
  have h2 : y ∉ Sec (R c) ((f c)^[j] y) a a' :=
    by
    have e : (f c)^[n * j - j] ((f c)^[j] y) = y := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j C.hn),
        Function.iterate_mul, Function.iterate_fixed C.fix]
    by_cases h : y = (f c)^[j] y
    · rw [← h]; exact hself
    · have := C₂.orb (n * j - j) (by rw [e]; exact h)
      rwa [e] at this
  have e1 : t = a :=
    le_antisymm
      (X.sec_le hJ C₂.mem C₂.pos C₂.lt C₂.lt_one C.mem C.pos C.lt C.lt_one C.land C.land'
        (X.sec_sub hJ C₂ C h2))
      (X.sec_le hJ C.mem C.pos C.lt C.lt_one C₂.mem C₂.pos C₂.lt C₂.lt_one C₂.land C₂.land'
        (X.sec_sub hJ C C₂ h1))
  subst e1
  have e2 : (f c)^[j] y = y := tendsto_nhds_unique C₂.land C.land
  rw [e2] at C₂ O
  have e3 : t' = a' := by
    rcases lt_trichotomy t' a' with h | h | h
    · exact absurd C.land' (C₂.none t' ⟨C.lt, h⟩)
    · exact h
    · exact absurd C₂.land' (C.none a' ⟨C₂.lt, h⟩)
  rwa [e3]

/-- the potential is at least `1` outside a disk -/
lemma Gr_far (c : ℂ) : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → 1 ≤ Gr c z := by
  refine ⟨Real.exp (1 + Real.log (1 + ‖c‖)), fun z hz => ?_⟩
  have h1 := CoverFacts.Lp_le c z
  have h2 : 1 + Real.log (1 + ‖c‖) ≤ FinOrb.Lp z := by
    rw [FinOrb.Lp, ← Real.log_exp (1 + Real.log (1 + ‖c‖))]
    exact Real.log_le_log (Real.exp_pos _) (hz.trans (le_max_right _ _))
  linarith

/-- **The field `pull` of `Mil00bS`** ([Mil00b, Lemma 8.1], and the quadratic-like map constructed
after it). -/
theorem pull_of (hRM : Ident.RiemannMapping) (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R)
    (hY : RecordWire.Boe Y) (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y
    w c) θ t) (hRL : Centers.RaysLand) :
    ∀ c ∈ M, ∀ (n : ℕ) (y : ℂ) (t t' : ℝ), Crit (R c) (fill c) (f c) n c y t t' → 1 < ‖deriv (f
        c)^[n] y‖ →
    ∃ y' ∈ fill c, y' ≠ y ∧ (f c)^[n] y' = y ∧ Lands R c (t + (t' - t) / 2 ^ n) y' ∧ Lands R c (t'
        - (t' - t) / 2 ^ n) y' ∧ MapsTo (f c)^[n] (Sec' (R c) n y y' t t') (Sec (R c) y t t') ∧
      ∃ (U' U : Set ℂ) (e : ℂ), QE (f c)^[n] U' U e ∧ (f c)^[n] e = c ∧ closure (Sec (R c) y t t')
          ∩ fill c ⊆ U ∧
        Kf (f c)^[n] U' = {z | z ∈ fill c ∧ ∀ k : ℕ, ((f c)^[n])^[k] z ∈ closure (Sec' (R c)
            n y y' t t')} := by
  intro c hc n y t t' C hrep
  have X := dyn hR hY hRY hc
  have p : (2 : ℝ) ^ n ≠ 0 := by positivity
  obtain ⟨m, hm⟩ := C.per; obtain ⟨m', hm'⟩ := C.per'
  -- the two rays land
  obtain ⟨y₃, l₃⟩ := hR.land c hc (t + (t' - t) / 2 ^ n) n n C.hn ⟨m' + 2 ^ n * m - m, by
    have e : (2 : ℝ) ^ n * (t + (t' - t) / 2 ^ n) = t' + m :=
      by rw [mul_add, hm, mul_div_cancel₀ _ p]; ring
    rw [pow_add, mul_assoc, e, mul_add, hm']; push_cast; ring⟩
  obtain ⟨y₄, l₄⟩ := hR.land c hc (t' - (t' - t) / 2 ^ n) n n C.hn ⟨m + 2 ^ n * m' - m', by
    have e : (2 : ℝ) ^ n * (t' - (t' - t) / 2 ^ n) = t + m' :=
      by rw [mul_sub, hm', mul_div_cancel₀ _ p]; ring
    rw [pow_add, mul_assoc, e, mul_add, hm]; push_cast; ring⟩
  have hcK : c ∈ fill c := by have := X.PK 0 (zero_fill hc); simpa [f] using this
  have A : Dat (R c) (fill c) (Gr c) c n y t t' y₃ y₄ :=
    ⟨X, hJ, orb_same hJ hR hY hRY hRL hc C, C, hcK, fun w hw => by
      obtain ⟨x, s, hs, e⟩ := RayL.boe_sur (ArmTen.ext_boettcher (ParamFacts.ext_of_boe hY)
          (Gr_fill (zero_fill hc))) w (Gr_pos hw).ne'
      exact ⟨x, s, hs, by rw [hRY c hc _ _ hs]; exact e⟩, MFacts.fill_cpt c, Gr_far c, l₃, l₄⟩
  obtain ⟨e, h1, h2⟩ := A.pull hRM hrep
  subst e
  exact ⟨_, A.land_K A.l₃, A.ne₃ (k := 0) (zero_add n) C.hn, A.map₃, l₃, l₄, h1, h2⟩

end MLC.LitRen
