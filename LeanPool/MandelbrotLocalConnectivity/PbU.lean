/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbQ
public import LeanPool.MandelbrotLocalConnectivity.PbT

/-! # Tools for the pull-back argument (`Tun.PullBack`), IX: the decomposition of the sector

* `comp_ray`: a component of the complement of finitely many closed rays contains a ray;
* `Lc`: the sector `L` at `y'` with the angles between `t + ℓ/2^n` and `t' - ℓ/2^n`. The closed
  sector `SBar` is `SBar' ∪ L` (`clos_dec`), the union is disjoint, `y` is not in the closure of
  `L`, and near `K` the points of `L` are near `y'`;
* `Ctx.L_off`: near `K`, `f_c^n` maps `L` outside of the sector `S`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ}

/-- **A component of the complement of rays contains a ray.** -/
theorem comp_ray {r : ℝ → ℝ → ℂ} {K : Set ℂ} (hK : IsCompact K) (E : Ex r K)
    (sur : ∀ z ∉ K, ∃ θ s, 0 < s ∧ z = r θ s) (hesc : ∀ θ s, 0 < s → r θ s ∉ K) {G : Set ℂ}
    (hG : IsClosed G) (hGK : (G ∩ K).Finite)
    (hGr : ∀ θ u v, 0 < u → 0 < v → r θ u ∈ G → r θ v ∈ G) {z : ℂ} (hz : z ∉ G) :
    ∃ θ, ∀ u, 0 < u → r θ u ∈ connectedComponentIn Gᶜ z :=
  by
  set W := connectedComponentIn Gᶜ z with hW
  have hWo : IsOpen W := hG.isOpen_compl.connectedComponentIn
  have hzW : z ∈ W := mem_connectedComponentIn hz
  by_cases h : ∃ w ∈ W, w ∉ K
  · obtain ⟨w, hw, hwK⟩ := h
    obtain ⟨θ, s, hs, rfl⟩ := sur w hwK
    refine ⟨θ, fun u hu => ?_⟩
    have h1 : IsPreconnected (r θ '' Ioi 0) := isPreconnected_Ioi.image _ (E.cray θ)
    refine comp_sub hz h1 ?_ ⟨s, hs, rfl⟩ hw ⟨u, hu, rfl⟩
    rintro _ ⟨v, hv, rfl⟩ h2
    exact connectedComponentIn_subset _ _ hw (hGr θ v s hv hs h2)
  · push Not at h
    exfalso
    have h1 : IsPreconnected (G ∩ K)ᶜ :=
      (hGK.countable.isPathConnected_compl_of_one_lt_rank
          (by simp)).isConnected.isPreconnected
    have h2 : (G ∩ K)ᶜ ⊆ W :=
      h1.subset_of_closure_inter_subset hWo ⟨z, fun h3 => hz h3.1, hzW⟩ fun p hp =>
        by
        have hpK : p ∈ K := closure_minimal h hK.isClosed hp.1
        have hpG : p ∉ G := fun h3 => hp.2 ⟨h3, hpK⟩
        obtain ⟨v, hv, hv'⟩ :=
          mem_closure_iff.1 hp.1 _ (hG.isOpen_compl.connectedComponentIn (x := p))
            (mem_connectedComponentIn hpG)
        rw [hW, connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]
        exact mem_connectedComponentIn hpG
    exact hesc 0 1 one_pos (h _ (h2 fun h3 => hesc 0 1 one_pos h3.2))

/-- the sector `L` at `y'` -/
abbrev Lc (c : ℂ) (n : ℕ) (y' : ℂ) (t t' : ℝ) : Set ℂ :=
  Sec (Rb c) y' (t + (t' - t) / 2 ^ n) (t' - (t' - t) / 2 ^ n)

/-- the four rays -/
abbrev G4 (c : ℂ) (n : ℕ) (y y' : ℂ) (t t' : ℝ) : Set ℂ :=
  ry (Rb c) y t ∪ ry (Rb c) y t' ∪
    (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n))

variable (A : SD c n y t t' y')
include A

lemma sec'_op : IsOpen (Sec' (Rb c) n y y' t t') := A.four_closed.isOpen_compl.connectedComponentIn

lemma lc_op : IsOpen (Lc c n y' t t') :=
  ((A.X.ry_closed A.l₃).union (A.X.ry_closed A.l₄)).isOpen_compl.connectedComponentIn

lemma arc_cont {u : ℝ} (hu : 0 < u) : Continuous fun θ => Rb c θ u :=
  A.X.cont.comp_continuous (f := fun θ : ℝ => (θ, u)) (by fun_prop) fun θ => ⟨mem_univ _, hu⟩

lemma lclos {θ u : ℝ} (hθ : θ ∈ Icc t (t + (t' - t) / 2 ^ n)) (hu : 0 < u) :
    Rb c θ u ∈ closure (Sec' (Rb c) n y y' t t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  exact
    map_mem_closure (x := θ) (arc_cont A hu) (by rw [closure_Ioo (by linarith)]; exact hθ)
      fun x hx => A.mem_sec' hx hu

lemma rclos {θ u : ℝ} (hθ : θ ∈ Icc (t' - (t' - t) / 2 ^ n) t') (hu : 0 < u) :
    Rb c θ u ∈ closure (Sec' (Rb c) n y y' t t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  exact
    map_mem_closure (x := θ) (arc_cont A hu) (by rw [closure_Ioo (by linarith)]; exact hθ)
      fun x hx => up A hx hu

lemma four_clos : G4 c n y y' t t' ⊆ closure (Sec' (Rb c) n y y' t t') := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  intro z hz
  rcases hz with ((h | ⟨u, hu, rfl⟩) | h | ⟨u, hu, rfl⟩) | (h | ⟨u, hu, rfl⟩) | h | ⟨u, hu, rfl⟩
  · exact h ▸ A.y_clos.1
  · exact lclos A ⟨le_rfl, by linarith⟩ hu
  · exact h ▸ A.y_clos.1
  · exact rclos A ⟨by linarith, le_rfl⟩ hu
  · exact h ▸ A.y_clos.2
  · exact lclos A ⟨by linarith, le_rfl⟩ hu
  · exact h ▸ A.y_clos.2
  · exact rclos A ⟨le_rfl, by linarith⟩ hu

/-- the rays in `L` -/
lemma mem_lc {θ u : ℝ} (hθ : θ ∈ Ioo (t + (t' - t) / 2 ^ n) (t' - (t' - t) / 2 ^ n))
    (hu : 0 < u) : Rb c θ u ∈ Lc c n y' t t' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  exact A.X.mem_sec (A.land_K A.l₃) (by linarith) (by linarith) hθ hu

lemma angle_lc {θ u : ℝ} (hu : 0 < u) (h : Rb c θ u ∈ Lc c n y' t t') :
    ∃ k : ℤ, θ + k ∈ Ioo (t + (t' - t) / 2 ^ n) (t' - (t' - t) / 2 ^ n) :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  exact A.X.angle_sec A.hJ (A.land_K A.l₃) (by linarith) (by linarith) A.l₃ A.l₄ hu h

lemma lc_ray {θ u : ℝ} (hu : 0 < u) (h1 : t' - (t' - t) / 2 ^ n ≤ θ)
    (h2 : θ ≤ t + (t' - t) / 2 ^ n + 1) : Rb c θ u ∉ Lc c n y' t t' := fun h =>
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  obtain ⟨k, h3, h4⟩ := angle_lc A hu h
  have h5 : (-1 : ℝ) < k := by linarith
  have h6 : (k : ℝ) < 0 := by linarith
  have h5 : (-1 : ℤ) < k := by exact_mod_cast h5
  have h6 : k < (0 : ℤ) := by exact_mod_cast h6
  omega

/-- the rays at `y` are not in `L` -/
lemma lc_pair : Disjoint (Lc c n y' t t') (ry (Rb c) y t ∪ ry (Rb c) y t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  have h1 : ∀ u, 0 < u → Rb c t u ∉ Lc c n y' t t' := fun u hu h =>
    lc_ray A hu (θ := t + 1) (by linarith) (by linarith)
      (by have := A.X.add t 1 hu; rw [Int.cast_one] at this; rwa [this])
  have h2 : ∀ u, 0 < u → Rb c t' u ∉ Lc c n y' t t' := fun u hu =>
    lc_ray A hu (by linarith) (by linarith)
  have h3 : y ∉ Lc c n y' t t' := fun h =>
    by
    obtain ⟨u, hu, hu'⟩ :=
      ((A.C.land.eventually ((lc_op A).mem_nhds h)).and self_mem_nhdsWithin).exists
    exact h1 u hu' hu
  rw [disjoint_left]
  rintro z hz ((h | ⟨u, hu, rfl⟩) | h | ⟨u, hu, rfl⟩)
  exacts [h3 (h ▸ hz), h1 u hu hz, h3 (h ▸ hz), h2 u hu hz]

lemma lc_sub : Lc c n y' t t' ⊆ Sec (Rb c) y t t' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  have h1 : (t + t') / 2 ∈ Ioo (t + (t' - t) / 2 ^ n) (t' - (t' - t) / 2 ^ n) :=
    ⟨by linarith, by linarith⟩
  have h2 : Rb c ((t + t') / 2) 1 ∈ Sec (Rb c) y t t' :=
    A.X.mem_sec A.C.mem n2 (by linarith) ⟨by linarith, by linarith⟩ one_pos
  exact
    comp_sub (Dat.not_pair h2) isPreconnected_connectedComponentIn
      (fun z hz => disjoint_left.1 (lc_pair A) hz) (mem_lc A h1 one_pos) h2

lemma lc_sec' : Disjoint (Lc c n y' t t') (Sec' (Rb c) n y y' t t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  obtain ⟨m1, m2, -, -⟩ := Dyn.num A.C
  refine disjoint_left.2 fun z hz hz' => ?_
  have hx :
    ((t + (t' - t) / 2 ^ n) + (t' - (t' - t) / 2 ^ n)) / 2 ∈
      Ioo (t + (t' - t) / 2 ^ n) (t' - (t' - t) / 2 ^ n) :=
    ⟨by linarith, by linarith⟩
  have h1 : Sec' (Rb c) n y y' t t' ⊆ Lc c n y' t t' :=
    comp_sub (connectedComponentIn_subset _ _ (mem_lc A hx one_pos))
      isPreconnected_connectedComponentIn
      (fun w hw h => connectedComponentIn_subset _ _ hw (Or.inr h)) hz' hz
  have h2 :=
    h1
      (A.mem_sec' (θ := t + (t' - t) / 2 ^ (n + 1)) (u := 1) ⟨by linarith, by linarith⟩
        one_pos)
  refine
    lc_ray A one_pos (θ := t + (t' - t) / 2 ^ (n + 1) + 1) (by linarith) (by linarith) ?_
  have := A.X.add (t + (t' - t) / 2 ^ (n + 1)) 1 one_pos
  rw [Int.cast_one] at this; rwa [this]

lemma lc_clos' : Disjoint (Lc c n y' t t') (closure (Sec' (Rb c) n y y' t t')) :=
  (lc_sec' A).closure_right (lc_op A)

/-- **`SBar = SBar' ∪ L`** -/
theorem clos_dec {z : ℂ} (h : z ∈ closure (Sec (Rb c) y t t')) : z ∈ closure (Sec' (Rb c)
    n y y' t t') ∨ z ∈ Lc c n y' t t' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  by_contra! h1
  have hz : z ∉ G4 c n y y' t t' := fun h2 => h1.1 (four_clos A h2)
  have hzS : z ∈ Sec (Rb c) y t t' := (A.clos h).resolve_right fun h2 => hz (Or.inl h2)
  have hy' := A.land_K A.l₃
  have hfin : (G4 c n y y' t t' ∩ fill c).Finite := by
    refine ((finite_singleton y).union (finite_singleton y')).subset ?_
    rintro w ⟨(h2 | h2) | h2 | h2, h3⟩
    exacts [Or.inl (A.X.mem_K_ry h3 h2), Or.inl (A.X.mem_K_ry h3 h2), Or.inr (A.X.mem_K_ry h3 h2),
        Or.inr (A.X.mem_K_ry h3 h2)]
  have hray : ∀ {θ u v : ℝ} {x : ℂ} {a : ℝ}, x ∈ fill c → 0 < u → 0 < v → Rb c θ u ∈ ry (Rb c)
      x a → Rb c θ v ∈ ry (Rb c) x a := fun {θ u v x a} hx hu hv h2 => by
    obtain ⟨k, rfl⟩ := A.X.ray_mem_ry hx hu h2
    rw [A.X.ry_add]; exact Or.inr ⟨v, hv, rfl⟩
  obtain ⟨θ₀, h2⟩ := comp_ray A.cpt A.X.toEx A.sur (fun θ s hs => A.X.esc θ s hs)
      A.four_closed hfin (fun θ u v hu hv h2 => by
    rcases h2 with (h2 | h2) | h2 | h2
    exacts [Or.inl (Or.inl (hray A.C.mem hu hv h2)), Or.inl (Or.inr (hray A.C.mem hu hv h2)),
        Or.inr (Or.inl (hray hy' hu hv h2)), Or.inr (Or.inr (hray hy' hu hv h2))]) hz
  -- the angle in `[t, t + 1)`
  obtain ⟨θ, hθ, hθ', h2⟩ : ∃ θ, t ≤ θ ∧ θ < t + 1 ∧ ∀ u, 0 < u → Rb c θ u ∈ connectedComponentIn
      (G4 c n y y' t t')ᶜ z := by
    refine ⟨θ₀ + ((-⌊θ₀ - t⌋ : ℤ) : ℝ), ?_, ?_, fun u hu => by rw [A.X.add _ _ hu]; exact h2 u hu⟩
    · have := Int.floor_le (θ₀ - t); push_cast; linarith
    · have := Int.lt_floor_add_one (θ₀ - t); push_cast; linarith
  have h3 := h2 1 one_pos
  have hno := connectedComponentIn_subset _ _ h3
  have hzz := mem_connectedComponentIn (F := (G4 c n y y' t t')ᶜ) hz
  have e1 : θ ≠ t := fun e => hno (Or.inl (Or.inl (Or.inr ⟨1, mem_Ioi.2 one_pos, by rw [e]⟩)))
  have e2 : θ ≠ t' := fun e => hno (Or.inl (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, by rw [e]⟩)))
  have e3 : θ ≠ t + (t' - t) / 2 ^ n := fun e => hno (Or.inr (Or.inl (Or.inr ⟨1, mem_Ioi.2
      one_pos, by rw [e]⟩)))
  have e4 : θ ≠ t' - (t' - t) / 2 ^ n := fun e => hno (Or.inr (Or.inr (Or.inr ⟨1,
      mem_Ioi.2 one_pos, by rw [e]⟩)))
  have f1 := lt_of_le_of_ne hθ e1.symm
  have hin : ∀ {x : ℂ}, Rb c θ 1 ∈ Sec' (Rb c) n y y' t t' → z ∈ Sec' (Rb c) n y y' t t' :=
      fun {_} h4 =>
    comp_sub A.mid_mem isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        h3 h4 hzz
  rcases lt_or_gt_of_ne e3 with g1 | g1
  · exact h1.1 (subset_closure (hin (x := 0) (A.mem_sec' ⟨f1, g1⟩ one_pos)))
  rcases lt_or_gt_of_ne e4 with g2 | g2
  · have h4 := mem_lc A ⟨g1, g2⟩ one_pos
    have hx : ((t + (t' - t) / 2 ^ n) + (t' - (t' - t) / 2 ^ n)) / 2 ∈ Ioo (t + (t' - t) / 2 ^ n)
        (t' - (t' - t) / 2 ^ n) := ⟨by linarith, by linarith⟩
    exact h1.2 (comp_sub (connectedComponentIn_subset _ _ (mem_lc A hx one_pos))
        isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans
        (compl_subset_compl.2 fun w hw => Or.inr hw)) h3 h4 hzz)
  rcases lt_or_gt_of_ne e2 with g3 | g3
  · exact h1.1 (subset_closure (hin (x := 0) (up A ⟨g2, g3⟩ one_pos)))
  · have h4 : Rb c θ 1 ∈ Sec (Rb c) y t t' := comp_sub (Dat.not_pair (A.X.mem_sec A.C.mem n2 (by
      linarith) (θ := (t + t') / 2) ⟨by linarith, by linarith⟩ one_pos))
      isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 fun w hw => Or.inl hw))
          hzz hzS h3
    obtain ⟨k, h5, h6⟩ := A.X.angle_sec A.hJ A.C.mem n2 (by linarith) A.C.land A.C.land' one_pos h4
    have h7 : (-1 : ℝ) < k := by linarith
    have h8 : (k : ℝ) < 0 := by linarith
    have h7 : (-1 : ℤ) < k := by exact_mod_cast h7
    have h8 : k < (0 : ℤ) := by exact_mod_cast h8
    omega

lemma y_lc : y ∉ closure (Lc c n y' t t') := fun h =>
  by
  have hy' := A.land_K A.l₃
  by_cases h1 :
    y ∈ ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n)
  · rcases h1 with h1 | h1 <;> exact A.ne (A.X.mem_K_ry A.C.mem h1).symm
  · have h2 :=
      mem_connectedComponentIn (F :=
        (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n))ᶜ) h1
    obtain ⟨v, hv, hv'⟩ :=
      mem_closure_iff.1 h _
        (((A.X.ry_closed A.l₃).union (A.X.ry_closed A.l₄)).isOpen_compl.connectedComponentIn
          (x := y))
        h2
    have h3 : y ∈ Lc c n y' t t' := by
      rw [Lc, Sec, connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]; exact h2
    exact disjoint_left.1 (lc_pair A) h3 (Or.inl (Or.inl rfl))

omit A
namespace Ctx
variable {K N : Set ℂ} {Φ b : ℂ → ℂ} (X : Ctx c n y t t' y' K Φ b ε N)
include X

/-- the points of `K` -/
lemma K_dec {z : ℂ} (hz : z ∈ K) : z ∈ Sec' (Rb c) n y y' t t' ∨ z = y ∨ z = y' := by
  rcases X.clos' (X.cl hz) with h | (h | h) | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (X.A.X.mem_K_ry (X.fil hz) h))
  · exact Or.inr (Or.inl (X.A.X.mem_K_ry (X.fil hz) h))
  · exact Or.inr (Or.inr (X.A.X.mem_K_ry (X.fil hz) h))
  · exact Or.inr (Or.inr (X.A.X.mem_K_ry (X.fil hz) h))

/-- near `K` the points of `L` are near `y'` -/
lemma L_near {V : Set ℂ} (hV : V ∈ 𝓝 y') :
    ∃ δ > 0, ∀ s ∈ St δ, Φ s ∈ Lc c n y' t t' → Φ s ∈ V :=
  by
  obtain ⟨V', hV', hVo, hVy⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨δ, hδ, h1⟩ :=
    X.Z.near (Sec' (Rb c) n y y' t t' ∪ (closure (Lc c n y' t t'))ᶜ ∪ V')
      (((sec'_op X.A).union isClosed_closure.isOpen_compl).union hVo) fun z hz =>
      by
      rcases X.K_dec hz with h | rfl | rfl
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr (y_lc X.A)), Or.inr hVy]
  refine ⟨δ, hδ, fun s hs h => ?_⟩
  rcases h1 s hs with (h2 | h2) | h2
  · exact absurd h2 (disjoint_left.1 (lc_sec' X.A) h)
  · exact absurd (subset_closure h) h2
  · exact hV' h2

/-- `f_c^n` maps the points of `L` near `y'` outside of `S` -/
lemma L_off (hd : deriv (f c)^[n] y' ≠ 0) :
    ∃ δ > 0, ∀ s ∈ St δ, Φ s ∈ Lc c n y' t t' → (f c)^[n] (Φ s) ∉ Sec (Rb c) y t t' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  obtain ⟨k, hk⟩ := X.A.C.per
  obtain ⟨k', hk'⟩ := X.A.C.per'
  have p : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h1 :=
    loc_in X.A X.A.map₃ hd (β := t' - (t' - t) / 2 ^ n) (β' := t + (t' - t) / 2 ^ n) (k :=
      k') (k' := k) (by rw [mul_sub, hk', mul_div_cancel₀ _ p]; ring)
      (by rw [mul_add, hk, mul_div_cancel₀ _ p]; ring) X.A.l₄ X.A.l₃
      (fun ξ v h1 h2 h3 => up X.A ⟨by linarith, by linarith⟩ h3)
      (fun ξ v h1 h2 h3 => X.A.mem_sec' ⟨by linarith, by linarith⟩ h3)
  obtain ⟨δ, hδ, h2⟩ := X.L_near h1
  exact ⟨δ, hδ, fun s hs h h3 => disjoint_left.1 (lc_sec' X.A) h (h2 s hs h h3)⟩

end Ctx
end MLC.Pb
