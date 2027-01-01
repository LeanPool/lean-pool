/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SdC
public import LeanPool.MandelbrotLocalConnectivity.MrkA
public import LeanPool.MandelbrotLocalConnectivity.NcB
public import LeanPool.MandelbrotLocalConnectivity.SdA

/-!
# The marks and the petals of the sides

`notes-review/AL-blueprint-A.md`, section 4 (R1) 4, package B2. The strip of the flower `j`, read
in the plane of the polynomial: `G = Θ ∘ P`, `Θ` a marking of `U` (`Mk`).

* `enum`: a finite set of `N` points of `[0, 1)` and its translates, as an increasing sequence `x
  n`, `n ∈ ℤ`, `x (n + N) = x n + 1`.
* `ray_end`: the lift of a ray at the cusp ends at a point of the line; elsewhere near the line
  the ray is not seen.
* `touch`: each petal has infinitely many points that are ends of segments outside of all petals.
* `SideData`, `exists_sides`: **the ends of the `q` rays cut the line into sides, `q` in each
  period; no ray is seen near a point inside a side, and to each side belongs ONE petal**:
  whatever converges to a point of the side, with an image that
  converges, but not to the cusp, converges in the plane to a point of this petal.

That two petals of a flower are separated by the rays of this flower is `Nest.sect`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Sd
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Nc MLC.StarRot MLC.Prim

/-! ## 1. Enumeration -/

theorem enum (F : Finset ℝ) (hF : ∀ y ∈ F, y ∈ Ico (0 : ℝ) 1) {N : ℕ}
    (hN : F.card = N) (h0 : 0 < N) :
    ∃ x : ℤ → ℝ,
      StrictMono x ∧
        (∀ n, x (n + N) = x n + 1) ∧ ∀ y, (∃ n, x n = y) ↔ Int.fract y ∈ F :=
  by
  have hN' : (0 : ℤ) < N := by exact_mod_cast h0
  let e := F.orderEmbOfFin hN
  have hm : ∀ n : ℤ, (n % N).toNat < N := fun n => by
    have := Int.emod_lt_of_pos n hN'; have := Int.emod_nonneg n hN'.ne'; omega
  let x : ℤ → ℝ := fun n => e ⟨(n % N).toNat, hm n⟩ + (n / N : ℤ)
  have he : ∀ i, e i ∈ Ico (0 : ℝ) 1 := fun i => hF _ (F.orderEmbOfFin_mem hN i)
  refine
    ⟨x, strictMono_int_of_lt_succ fun n => ?_, fun n => ?_, fun y =>
      ⟨?_, fun hy => ?_⟩⟩
  · simp only [x]
    have h1 := Int.emod_add_mul_ediv n N
    have h2 := Int.emod_lt_of_pos n hN'
    have h3 := Int.emod_nonneg n hN'.ne'
    rcases (show n % N + 1 < N ∨ n % N + 1 = N by omega) with h4 | h4
    · have h5 : (n + 1) / N = n / N ∧ (n + 1) % N = n % N + 1 :=
        (Int.ediv_emod_unique hN').2 ⟨by linarith, by omega, h4⟩
      have : e ⟨(n % N).toNat, hm n⟩ < e ⟨((n + 1) % N).toNat, hm (n + 1)⟩ :=
        e.strictMono (by rw [Fin.lt_def]; simp only [h5.2]; omega)
      rw [h5.1]; linarith
    · have h5 : (n + 1) / N = n / N + 1 ∧ (n + 1) % N = 0 :=
        (Int.ediv_emod_unique hN').2
          ⟨by linear_combination h1 - h4, le_rfl, hN'⟩
      have h6 := (he ⟨(n % N).toNat, hm n⟩).2
      have h7 := (he ⟨((n + 1) % N).toNat, hm (n + 1)⟩).1
      rw [h5.1]; push_cast; linarith
  · have h5 : (n + N) / N = n / N + 1 ∧ (n + N) % N = n % N :=
      (Int.ediv_emod_unique hN').2
        ⟨by linear_combination Int.emod_add_mul_ediv n N,
          Int.emod_nonneg n hN'.ne', Int.emod_lt_of_pos n hN'⟩
    simp only [x, h5.1, h5.2]; push_cast; ring
  · rintro ⟨n, rfl⟩
    have : Int.fract (x n) = e ⟨(n % N).toNat, hm n⟩ := by
      simp only [x, Int.fract_add_intCast]; exact Int.fract_eq_self.2 (he _)
    rw [this]; exact F.orderEmbOfFin_mem hN _
  · obtain ⟨i, hi⟩ : Int.fract y ∈ range e := by
      rw [Finset.range_orderEmbOfFin]; exact hy
    refine ⟨i + ⌊y⌋ * N, ?_⟩
    have h5 : ((i : ℤ) + ⌊y⌋ * N) / N = ⌊y⌋ ∧ ((i : ℤ) + ⌊y⌋ * N) % N = i :=
      (Int.ediv_emod_unique hN').2 ⟨by ring, by omega, by exact_mod_cast i.isLt⟩
    have h6 : (⟨(((i : ℤ) + ⌊y⌋ * N) % N).toNat, hm _⟩ : Fin N) = i :=
      Fin.ext (by simp only [h5.2]; simp)
    simp only [x, h6, h5.1, hi]; exact Int.fract_add_floor y

lemma enum_side {x : ℤ → ℝ} (hx : StrictMono x) {N : ℕ} (hp : ∀ n, x (n + N) = x n + 1)
    (y : ℝ) : ∃ n, x n ≤ y ∧ y < x (n + 1) :=
  by
  have h1 : ∀ m : ℤ, x (m * N) = x 0 + m := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [show ((m : ℤ) + 1) * N = m * N + N by ring, hp, ih]; push_cast; ring
    | pred m ih =>
      have := hp ((-(m : ℤ) - 1) * N)
      rw [show (-(m : ℤ) - 1) * N + N = -(m : ℤ) * N by ring, ih] at this
      push_cast at this ⊢; linarith
  obtain ⟨m, hm⟩ := exists_int_gt (y - x 0)
  obtain ⟨m', hm'⟩ := exists_int_lt (y - x 0)
  obtain ⟨n, h2, h3⟩ :=
    Int.exists_greatest_of_bdd (P := fun n => x n ≤ y)
      ⟨m * N, fun n hn => by
        by_contra! h
        have := hx h
        rw [h1] at this; linarith⟩
      ⟨m' * N, by rw [h1]; linarith⟩
  refine ⟨n, h2, ?_⟩
  by_contra! h
  have := h3 _ h; omega

/-! ## 2. The plane -/

section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

/-- the indices of the petals and rays of the flower `j` -/
def Ix (j : ZMod p) : Set (Pt p q) := {i | fl i = j}

/-- the closed rays at the cusp `a j` -/
def Star (r : ℝ → ℝ → ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (j : ZMod p) : Set ℂ :=
  ⋃ l ∈ (Ix j : Set (Pt p q)), ry r (a j) (θ l)

lemma card_ix (j : ZMod p) : (Ix j : Set (Pt p q)).ncard = q := by
  classical
  have hs : Surjective (fl : Pt p q → ZMod p) := ZMod.castHom_surjective (dvd_mul_left p q)
  have h1 :
    ∀ j j' : ZMod p,
      (Finset.univ.filter fun i : Pt p q => fl i = j).card =
        (Finset.univ.filter fun i : Pt p q => fl i = j').card :=
    fun j j' => by
    obtain ⟨d, hd⟩ := hs (j' - j)
    refine
      Finset.card_bij (fun i _ => i + d) (fun i hi => ?_)
        (fun _ _ _ _ h => add_right_cancel h) fun i hi => ⟨i - d, ?_, by ring⟩
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have : fl (i + d) = fl i + fl d :=
        map_add (ZMod.castHom (dvd_mul_left p q) (ZMod p)) _ _
      rw [this, hi.2, hd]; ring
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have : fl (i - d) = fl i - fl d :=
        map_sub (ZMod.castHom (dvd_mul_left p q) (ZMod p)) _ _
      rw [this, hi.2, hd]; ring
  have h2 :=
    Finset.card_eq_sum_card_fiberwise (f := (fl : Pt p q → ZMod p)) (s := Finset.univ) (t :=
      Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.sum_congr rfl fun b _ => h1 b j, Finset.sum_const, Finset.card_univ,
    Finset.card_univ, ZMod.card, ZMod.card, smul_eq_mul] at h2
  replace h2 := (mul_comm p q).trans h2
  have h3 := Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h2
  have h4 :
    ((Finset.univ.filter fun i : Pt p q => fl i = j : Finset (Pt p q)) : Set (Pt p q)) =
      Ix j :=
    by
    ext i
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  exact (congrArg Set.ncard h4.symm).trans ((Set.ncard_coe_finset _).trans h3.symm)

variable (N : Nest c r p q K a θ Z)
include N

/-- a petal is not a point -/
lemma petal_nt (k : Pt p q) : (K k).Nontrivial := by
  by_contra hcon
  rw [not_nontrivial_iff] at hcon
  -- going back, all petals are points
  have hcrit : Continuous (f c) := by unfold f; fun_prop
  have back : ∀ i, (K (i + 1)).Subsingleton → (K i).Subsingleton := fun i hi => by
    obtain ⟨w, hw⟩ := (N.conn (i + 1)).nonempty
    have h1 : K i ⊆ {z | z ^ 2 = w - c} := fun z hz => by
      have h2 : f c z ∈ K (i + 1) := by have : z ∈ f c ⁻¹' K (i + 1) := by rw [N.pre]; exact .inl hz
                                        exact this
      have h3 := hi h2 hw
      change z ^ 2 = w - c; rw [← h3]; simp [f]
    have h4 : (K i).Finite := by
      by_cases h : ∃ z₀, z₀ ^ 2 = w - c
      · obtain ⟨z₀, h5⟩ := h
        refine (Set.toFinite {z₀, -z₀}).subset fun z hz => ?_
        have h6 : z ^ 2 = z₀ ^ 2 := (h1 hz).trans h5.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h6 with h | h
        · exact .inl h
        · exact .inr h
      · push Not at h; exact (Set.finite_empty).subset fun z hz => h z (h1 hz)
    exact h4.countable.isTotallyDisconnected _ Subset.rfl (N.conn i).isPreconnected
  have all : ∀ n : ℕ, (K (k - n)).Subsingleton := fun n => by
    induction n with
    | zero => simpa using hcon
    | succ n ih => refine back _ ?_; convert ih using 2; push_cast; ring
  have hK : ∀ i, (K i).Subsingleton := fun i => by
    have := all (k - i).val
    rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at this
  have h0 : a 0 = 0 := by
    have : a (fl (0 : Pt p q)) ∈ K 0 := N.mem 0
    have e : fl (0 : Pt p q) = 0 := map_zero (ZMod.castHom (dvd_mul_left p q) (ZMod p))
    rw [e] at this; exact hK 0 this N.crit
  -- then the opposite ray lands at `0`, too
  obtain ⟨g, D⟩ := N.dyn
  have e : fl (0 : Pt p q) = 0 := map_zero (ZMod.castHom (dvd_mul_left p q) (ZMod p))
  have h1 : Ld r (θ 0) (a 0) := by have := N.land 0; rwa [e] at this
  have h2 : Ld r (θ 0 + 1 / 2) (a 0) := by
    have h3 : Tendsto (fun t => -r (θ 0) t) (𝓝[>] 0) (𝓝 (a 0)) :=
      by have := h1.neg; rw [h0, neg_zero] at this; rw [h0]; exact this
    exact h3.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (D.neg _ t ht).symm)
  obtain ⟨i, hi, n, hn⟩ := N.all _ _ h2
  obtain ⟨n₁, h4⟩ := N.dbl i
  obtain ⟨n₂, h5⟩ := N.dbl 0
  have h6 : i + 1 = 0 + 1 := N.ang_inj _ _ (n₁ - n₂ + 1 - 2 * n)
    (by rw [h4, h5]; push_cast; linear_combination -2 * hn)
  have h7 : i = 0 := add_right_cancel h6
  rw [h7] at hn
  have h8 : (n : ℝ) = 1 / 2 := by linarith
  have h9 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have : 2 * n = 1 := by exact_mod_cast h9
  omega

/--
**Accessible points.** Each petal has infinitely many points that are the ends of segments outside
of all petals.
-/
theorem touch (k : Pt p q) :
    {b ∈ K k |
        b ≠ a (fl k) ∧ ∃ b', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, b + t * (b' - b) ∉ K i}.Infinite :=
  by
  intro hfin
  set T :=
    {b ∈ K k | b ≠ a (fl k) ∧ ∃ b', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, b + t * (b' - b) ∉ K i} with
    hT
  have hKc : IsCompact (⋃ i, K i) := isCompact_iUnion N.cpt
  have hfr : frontier (K k) ⊆ insert (a (fl k)) T := fun b₀ hb₀ =>
    by
    by_cases h0 : b₀ = a (fl k)
    · exact .inl h0
    right
    have hbK : b₀ ∈ K k := (N.cpt k).isClosed.frontier_subset hb₀
    rw [← hfin.isClosed.closure_eq]
      -- near `b₀` there are no other petals
    have hO : IsOpen (⋂ i ∈ {i | i ≠ k}, (K i)ᶜ) :=
      (Set.toFinite _).isOpen_biInter fun i _ => (N.cpt i).isClosed.isOpen_compl
    have hbO : b₀ ∈ ⋂ i ∈ {i | i ≠ k}, (K i)ᶜ :=
      mem_iInter₂.2 fun i hi h => by
        by_cases hf : fl i = fl k
        · have := (N.touch i k hi hf).subset ⟨h, hbK⟩
          rw [mem_singleton_iff, hf] at this; exact h0 this
        · exact disjoint_left.1 (N.disj i k hf) h hbK
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨ε', e1, e2⟩ :=
      Metric.isOpen_iff.1 (hO.inter isOpen_compl_singleton) b₀ ⟨hbO, h0⟩
    set η := min ε ε' / 2 with hη
    have hη0 : 0 < η := half_pos (lt_min hε e1)
    obtain ⟨b', h1, h2⟩ :=
      Metric.mem_closure_iff.1
        (show b₀ ∈ closure (K k)ᶜ from
          (frontier_eq_closure_inter_closure (s := K k) ▸ hb₀).2)
        η hη0
    have hb'O : b' ∈ ball b₀ ε' := by rw [mem_ball']; linarith [min_le_right ε ε']
    have hb' : ∀ i, b' ∉ K i := fun i h =>
      by
      by_cases hi : i = k
      · exact h1 (hi ▸ h)
      · exact mem_iInter₂.1 (e2 hb'O).1 i hi h
    obtain ⟨b, h3, h4⟩ := hKc.exists_infDist_eq_dist ⟨b₀, mem_iUnion.2 ⟨k, hbK⟩⟩ b'
    have h5 : dist b' b ≤ dist b' b₀ :=
      h4 ▸ Metric.infDist_le_dist_of_mem (mem_iUnion.2 ⟨k, hbK⟩)
    have h6 : dist b₀ b < 2 * η :=
      by
      have := dist_triangle b₀ b' b
      rw [dist_comm b' b₀] at h5; linarith
    have hbO' : b ∈ ball b₀ ε' := by rw [mem_ball']; linarith [min_le_right ε ε']
    obtain ⟨i, hi⟩ := mem_iUnion.1 h3
    have hik : i = k := by by_contra h; exact mem_iInter₂.1 (e2 hbO').1 i h hi
    refine
      ⟨b, ⟨hik ▸ hi, (e2 hbO').2, b', fun t ht i' h7 => ?_⟩, by linarith [min_le_left ε ε']⟩
    have h8 : Metric.infDist b' (⋃ i, K i) ≤ dist b' (b + t * (b' - b)) :=
      Metric.infDist_le_dist_of_mem (mem_iUnion.2 ⟨i', h7⟩)
    have h9 : dist b' (b + t * (b' - b)) = (1 - t) * dist b' b := by
      rw [dist_eq_norm, dist_eq_norm,
        show b' - (b + t * (b' - b)) = ((1 - t : ℝ) : ℂ) * (b' - b) by push_cast; ring,
        norm_mul, norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    have h10 : 0 < dist b' b := dist_pos.2 fun e => hb' i (e ▸ hi)
    rw [h4, h9] at h8; nlinarith [ht.1]
  have hF : (frontier (K k)).Finite := (hfin.insert _).subset hfr
  have hc : IsPreconnected (frontier (K k))ᶜ :=
    (hF.countable.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hun : ¬(univ : Set ℂ) ⊆ K k := fun h =>
    NormedSpace.unbounded_univ ℝ ℂ ((N.cpt k).isBounded.subset h)
  have hint : interior (K k) = ∅ := by
    by_contra hne
    obtain ⟨w, hw⟩ := ne_empty_iff_nonempty.1 hne
    have hd : ∀ z ∈ (frontier (K k))ᶜ, z ∈ interior (K k) ∪ (K k)ᶜ := fun z hz =>
      by
      by_cases h : z ∈ K k
      · exact .inl (by_contra fun h' => hz ⟨subset_closure h, h'⟩)
      · exact .inr h
    obtain ⟨z, -, h1, h2⟩ :=
      hc _ _ isOpen_interior (N.cpt k).isClosed.isOpen_compl hd ⟨w, fun h => h.2 hw, hw⟩
        (by
          by_contra h
          refine hun fun z _ => ?_
          by_contra hz
          exact h ⟨z, fun h' => hz ((N.cpt k).isClosed.frontier_subset h'), hz⟩)
    exact h2 (interior_subset h1)
  have hKf : (K k).Finite :=
    hF.subset fun z hz => ⟨subset_closure hz, by rw [hint]; exact notMem_empty z⟩
  exact
    (petal_nt N k).not_subsingleton
      (hKf.countable.isTotallyDisconnected _ Subset.rfl (N.conn k).isPreconnected)

omit N in
/--
**The sector of a side.** If `G` takes the points near each point of the interval `I` into `V`,
then it takes them into one component of `V`.
-/
theorem sector {G : ℂ → ℂ} {h : ℝ} (hh : 0 < h) (hG : ContinuousOn G (S h)) {V : Set ℂ}
    {I : Set ℝ} (hI : IsPreconnected I) (hne : I.Nonempty)
    (hV : ∀ y ∈ I, ∀ᶠ z in 𝓝[S h] (y : ℂ), G z ∈ V) :
    ∃ w₀, ∀ y ∈ I, ∀ᶠ z in 𝓝[S h] (y : ℂ), G z ∈ connectedComponentIn V w₀ := by
  -- near each point there is one component
  have h1 :
    ∀ y ∈ I, ∃ w, ∃ δ > 0, ∀ z ∈ ball (y : ℂ) δ ∩ S h, G z ∈ connectedComponentIn V w :=
    fun y hy => by
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hV y hy)
    have h3 : IsPreconnected (G '' (ball (y : ℂ) δ ∩ S h)) :=
      ((convex_ball _ _).inter (convex_S h)).isPreconnected.image _
        (hG.mono inter_subset_right)
    have := real_neBot hh y
    obtain ⟨z₀, h4⟩ :=
      (𝓝[S h] (y : ℂ)).nonempty_of_mem
        (inter_mem_nhdsWithin (S h) (ball_mem_nhds (y : ℂ) hδ))
    refine ⟨G z₀, δ, hδ, fun z hz => ?_⟩
    exact
      h3.subset_connectedComponentIn (mem_image_of_mem _ ⟨h4.2, h4.1⟩)
        (by rintro _ ⟨z, hz, rfl⟩; exact h2 hz) (mem_image_of_mem _ hz)
  choose! w δ hδ h2 using h1
  obtain ⟨y₀, hy₀⟩ := hne
  have h3 :
    ∀ y ∈ I,
      ∀ᶠ y' in 𝓝[I] y, connectedComponentIn V (w y) = connectedComponentIn V (w y') :=
    fun y hy =>
    by
    filter_upwards [inter_mem_nhdsWithin I (ball_mem_nhds y (hδ y hy))] with y' hy'
    have := real_neBot hh y'
    have h4 : (y' : ℂ) ∈ ball (y : ℂ) (δ y) := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real]; exact hy'.2
    have h8 : ball (y : ℂ) (δ y) ∩ (ball (y' : ℂ) (δ y') ∩ S h) ∈ 𝓝[S h] (y' : ℂ) :=
      inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds h4))
        (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (y' : ℂ) (hδ y' hy'.1)))
          self_mem_nhdsWithin)
    obtain ⟨z, h5, h6, h7⟩ := (𝓝[S h] (y' : ℂ)).nonempty_of_mem h8
    exact
      (connectedComponentIn_eq (h2 y hy z ⟨h5, h7⟩)).trans
        (connectedComponentIn_eq (h2 y' hy'.1 z ⟨h6, h7⟩)).symm
  have h4 : ∀ y ∈ I, connectedComponentIn V (w y) = connectedComponentIn V (w y₀) :=
    fun y hy =>
    hI.induction₂ (fun y y' => connectedComponentIn V (w y) = connectedComponentIn V (w y'))
      h3 (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hy hy₀
  refine ⟨w y₀, fun y hy => ?_⟩
  filter_upwards [inter_mem_nhdsWithin (S h) (ball_mem_nhds (y : ℂ) (hδ y hy))] with z hz
  rw [← h4 y hy]; exact h2 y hy z ⟨hz.2, hz.1⟩

/-! ## 3. The sides -/

omit N in
/--
**The sides of the strip of the flower `j`.** `x n`: the ends of the rays; `pt n`: the petal of
the side `(x n, x (n + 1))`
-/
structure Side (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ)
    (Θ P : ℂ → ℂ) (h : ℝ) (j : ZMod p) (x : ℤ → ℝ) (pt : ℤ → Pt p q) : Prop where
  mono : StrictMono x
  per : ∀ n, x (n + q) = x n + 1
  fl_pt : ∀ n, fl (pt n) = j
  pt_per : ∀ n, pt (n + q) = pt n
  pt_inj : ∀ n n', pt n = pt n' → ∃ m : ℤ, n' = n + m * q
  pt_surj : ∀ k, fl k = j → ∃ n, pt n = k
  /-- no ray is seen near a point inside a side -/
  clear : ∀ y : ℝ, (∀ n, y ≠ x n) → ∀ᶠ z in 𝓝[S h] (y : ℂ), ∀ l, ¬On r θ l (Θ (P z))
  /-- the limits of the plane part at a point inside a side are in one petal -/
  land :
    ∀ n,
      ∀ y ∈ Ioo (x n) (x (n + 1)),
        ∀ b, MapClusterPt b (𝓝[S h] (y : ℂ)) P → Θ b ≠ a j → Θ b ∈ K (pt n)
  /-- at each mark a curve ends whose image ends at the cusp (the lift of a ray) -/
  mark :
    ∀ n,
      ∃ (β : ℝ → ℂ) (τ : ℝ) (b : ℂ),
        0 < τ ∧
          ContinuousOn β (Ioo 0 τ) ∧
            MapsTo β (Ioo 0 τ) (S h) ∧
              Tendsto β (𝓝[>] 0) (𝓝 (x n : ℂ)) ∧
                Tendsto (fun t => P (β t)) (𝓝[>] 0) (𝓝 b) ∧ Θ b = a j

section
variable {U : Set ℂ} {C : ZMod p → Set ℂ} {Θ P : ℂ → ℂ} {h : ℝ} {j : ZMod p}
  (M : Mrk K U C Θ) (A : AC (C j) (U \ ⋃ i, C i) P h)

omit N [NeZero p] [NeZero q] in
lemma dY (U : Set ℂ) (C : ZMod p → Set ℂ) (j : ZMod p) : Disjoint (C j) (U \ ⋃ i, C i) :=
  disjoint_left.2 fun _ h1 h2 => h2.2 (mem_iUnion.2 ⟨j, h1⟩)

omit N [NeZero p] [NeZero q] in
include A in
lemma low_ev {O : Set ℂ} (hO : IsOpen O) (h1 : C j ⊆ O) (y : ℝ) :
    ∀ᶠ z in 𝓝[S h] (y : ℂ), P z ∈ O :=
  by
  obtain ⟨ε, hε, h2⟩ := A.low O hO h1
  have h3 : ∀ᶠ z in 𝓝[S h] (y : ℂ), z.im < ε :=
    nhdsWithin_le_nhds
      ((continuous_im.tendsto (y : ℂ)).eventually_lt_const (by simpa using hε))
  filter_upwards [h3, self_mem_nhdsWithin] with z h4 h5 using h2 z h5 h4

omit N [NeZero q] in
include M A in
/-- a limit of `P` at a real point is in the flower -/
lemma cl_mem {y : ℝ} {b : ℂ} (hb : MapClusterPt b (𝓝[S h] (y : ℂ)) P) : b ∈ C j :=
  by
  by_contra h1
  obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
    SeparatedNhds.of_isCompact_isCompact (M.holes.compact j) isCompact_singleton
      (disjoint_singleton_right.2 h1)
  obtain ⟨z, h2, h3⟩ :=
    ((hb.frequently (o2.mem_nhds (o4 rfl))).and_eventually (low_ev A o1 o3 y)).exists
  exact disjoint_left.1 o5 h3 h2

omit N [NeZero p] [NeZero q] in
/-- a limit along a curve in the strip is a cluster value -/
lemma cl_of {β : ℝ → ℂ} {y : ℝ} {b : ℂ} (h1 : Tendsto β (𝓝[>] 0) (𝓝 (y : ℂ)))
    (h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), β t ∈ S h)
    (h3 : Tendsto (fun t => P (β t)) (𝓝[>] 0) (𝓝 b)) : MapClusterPt b (𝓝[S h] (y : ℂ)) P :=
  MapClusterPt.of_comp (tendsto_nhdsWithin_iff.2 ⟨h1, h2⟩) h3.mapClusterPt

omit N [NeZero q] in
include M A in
/--
**A path in the plane that ends at a petal** lifts to a path that ends at a point of the line.
-/
theorem acc (hUb : Bornology.IsBounded U) {Λ : ℂ → ℂ} (hΛ : Continuous Λ)
    (hΛ1 : ∀ w, Λ w ∈ U ∧ Θ (Λ w) = w) {ρ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hρ : ContinuousOn ρ (Ioo 0 τ)) (hoff : ∀ t ∈ Ioo 0 τ, ∀ i, ρ t ∉ K i) {k : Pt p q}
    (hk : fl k = j) {b : ℂ} (hb : b ∈ K k) (hl : Tendsto ρ (𝓝[>] 0) (𝓝 b)) :
    ∃ (m : ℝ) (β : ℝ → ℂ) (τ' : ℝ),
      0 < τ' ∧
        τ' ≤ τ ∧
          ContinuousOn β (Ioo 0 τ') ∧
            MapsTo β (Ioo 0 τ') (S h) ∧
              (∀ t ∈ Ioo 0 τ', P (β t) = Λ (ρ t)) ∧
                Tendsto β (𝓝[>] 0) (𝓝 (m : ℂ)) ∧
                  Tendsto (fun t => P (β t)) (𝓝[>] 0) (𝓝 (Λ b)) :=
  by
  have h1 : Λ b ∈ C j := hk ▸ M.mem_of (hΛ1 b).1 (by rw [(hΛ1 b).2]; exact hb)
  have h2 : MapsTo (fun t => Λ (ρ t)) (Ioo 0 τ) (U \ ⋃ i, C i) := fun t ht =>
    ⟨(hΛ1 _).1, fun h3 => by
      obtain ⟨i, h3⟩ := mem_iUnion.1 h3
      obtain ⟨i', -, h4⟩ := M.petal h3
      rw [(hΛ1 _).2] at h4; exact hoff t ht i' h4⟩
  have h0 : Tendsto (fun t => Λ (ρ t)) (𝓝[>] 0) (𝓝 (Λ b)) := (hΛ.tendsto b).comp hl
  obtain ⟨β, τ', h3, h4, h5, h6, h7, h8⟩ :=
    lift_low A (dY U C j) hτ (hΛ.comp_continuousOn hρ) h2 h1 h0
  have h9 : Tendsto (fun t => P (β t)) (𝓝[>] 0) (𝓝 (Λ b)) :=
    h0.congr' (by filter_upwards [Ioo_mem_nhdsGT h3] with t ht using (h7 t ht).symm)
  obtain ⟨m, h10⟩ := conv A (hUb.subset sdiff_subset) h3 h5 h6 h8 h9
  exact ⟨m, β, τ', h3, h4, h5, h6, h7, h10, h9⟩

omit N [NeZero q] in
include M A in
/-- a closed set off the flower is not seen near the line -/
lemma far {B : Set ℂ} (hB : IsClosed B) (h2 : ∀ i, fl i = j → Disjoint (K i) B) (y : ℝ) :
    ∀ᶠ z in 𝓝[S h] (y : ℂ), Θ (P z) ∉ B :=
  by
  have h3 : IsOpen (U ∩ Θ ⁻¹' Bᶜ) :=
    M.cont.isOpen_inter_preimage M.holes.open' hB.isOpen_compl
  filter_upwards [low_ev A h3 (fun u hu => ⟨M.holes.sub j hu, by
          obtain ⟨i, h4, h5⟩ := M.petal hu
          exact disjoint_left.1 (h2 i h4) h5⟩)
      y] with
    z hz using hz.2

omit N [NeZero p] [NeZero q] in
private lemma cluster_strip_add_one (hper : ∀ z ∈ S h, P (z + 1) = P z)
    {y : ℝ} {b : ℂ} (hb : MapClusterPt b (𝓝[S h] (y : ℂ)) P) :
    MapClusterPt b (𝓝[S h] ((y + 1 : ℝ) : ℂ)) P := by
  refine MapClusterPt.of_comp (φ := fun z => z + 1) (p := 𝓝[S h] (y : ℂ))
    (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) ?_
  · exact ((continuous_id.add continuous_const).tendsto' _ _ (by simp)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz using by simpa [S] using hz
  · have hmap : Filter.map (P ∘ fun z => z + 1) (𝓝[S h] (y : ℂ)) =
        Filter.map P (𝓝[S h] (y : ℂ)) :=
      Filter.map_congr (by filter_upwards [self_mem_nhdsWithin] with z hz using hper z hz)
    rw [MapClusterPt, hmap]
    exact hb

omit N [NeZero p] [NeZero q] in
private lemma periodic_finset_index {α : Type*} {T : Finset α} {n : ℕ} {pt : ℤ → α}
    (hn : 0 < n) (hcard : n ≤ T.card) (hp : Function.Periodic pt (n : ℤ))
    (hmem : ∀ m, pt m ∈ T) (hsurj : ∀ a ∈ T, ∃ m, pt m = a) :
    n = T.card ∧ ∀ m m', pt m = pt m' → ∃ k : ℤ, m' = m + k * n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmod : ∀ m : ℤ, pt (m % n) = pt m := fun m => by
    have he := hp.int_mul (m / n) (m % n)
    rw [← he]
    congr 1
    simpa only [Int.cast_id, mul_comm] using Int.emod_add_mul_ediv m n
  have hsurj' : SurjOn (fun m : ℕ => pt m) (Finset.range n : Finset ℕ) (T : Set α) := by
    intro a ha
    obtain ⟨m, hm⟩ := hsurj a ha
    have h0 := Int.emod_nonneg m hn'.ne'
    have h1 := Int.emod_lt_of_pos m hn'
    refine ⟨(m % n).toNat, by rw [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
    change pt _ = a
    rw [Int.toNat_of_nonneg h0, hmod, hm]
  have heq : n = T.card := le_antisymm hcard (by
    have hle := Finset.card_le_card_of_surjOn _ hsurj'
    rwa [Finset.card_range] at hle)
  have hinj : InjOn (fun m : ℕ => pt m) (Finset.range n : Finset ℕ) :=
    Finset.injOn_of_surjOn_of_card_le _ (fun m _ => hmem m) hsurj' (by rw [Finset.card_range, heq])
  refine ⟨heq, fun m m' he => ?_⟩
  have h0 := Int.emod_nonneg m hn'.ne'
  have h1 := Int.emod_lt_of_pos m hn'
  have h0' := Int.emod_nonneg m' hn'.ne'
  have h1' := Int.emod_lt_of_pos m' hn'
  have hcast := hinj (x₁ := (m % n).toNat) (by rw [Finset.mem_coe, Finset.mem_range]; omega)
    (x₂ := (m' % n).toNat) (by rw [Finset.mem_coe, Finset.mem_range]; omega) (by
      change pt _ = pt _
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h0', hmod, hmod, he])
  have hrem : m % n = m' % n := by omega
  refine ⟨m' / n - m / n, ?_⟩
  have hdiv := Int.emod_add_mul_ediv m n
  have hdiv' := Int.emod_add_mul_ediv m' n
  linear_combination hdiv - hdiv' - hrem

include M A in
/-- **The sides exist.** -/
theorem exists_side (hUb : Bornology.IsBounded U) : ∃ x pt, Side r K a θ Θ P h j x pt := by
  classical
  obtain ⟨Λ, hΛ, hΛ1, hΛ2⟩ := M.exists_inv
  have hUo := M.holes.open'
  have hKc : IsClosed (⋃ i, C i) := isClosed_iUnion_of_finite fun i => (M.holes.compact i).isClosed
  have hYo : IsOpen (U \ ⋃ i, C i) := hUo.sdiff hKc
  have hYb : Bornology.IsBounded (U \ ⋃ i, C i) := hUb.subset sdiff_subset
  have E := N.ex
  have hesc : ∀ l t, 0 < t → ∀ i, r (θ l) t ∉ K i := fun l t ht i h1 => E.esc _ _ ht (N.sub i h1)
  have hG : ContinuousOn (fun z => Θ (P z)) (S h) := M.cont.comp A.diff.continuousOn fun z hz =>
      (A.maps hz).1
  have hoffG : ∀ z ∈ S h, ∀ i, Θ (P z) ∉ K i := fun z hz i => M.off (A.maps hz) i
  let T : Finset (Pt p q) := Finset.univ.filter fun l => fl l = j
  have hT : ∀ l, l ∈ T ↔ fl l = j := fun l => by simp [T]
  have hTc : T.card = q := by
    rw [← Set.ncard_coe_finset]
    exact (congrArg Set.ncard (Set.ext fun i => by rw [Finset.mem_coe, hT]; rfl)).trans (card_ix j)
  -- the ends of the rays
  have h1 : ∀ l : Pt p q, ∃ (m : ℝ), fl l = j → ∃ (β : ℝ → ℂ) (τ' : ℝ), 0 < τ' ∧ MapsTo β (Ioo 0
      τ') (S h) ∧ (∀ t ∈ Ioo 0 τ', P (β t) = Λ (r (θ l) t)) ∧ Tendsto β (𝓝[>] 0) (𝓝 (m : ℂ)) ∧
      ContinuousOn β (Ioo 0 τ') ∧ Tendsto (fun t => P (β t)) (𝓝[>] 0) (𝓝 (Λ (a j))) := fun l => by
    by_cases hl : fl l = j
    · obtain ⟨m, β, τ', h2, -, h6, h3, h4, h5, h7⟩ := acc M A hUb hΛ hΛ1 one_pos ((E.cray (θ
        l)).mono fun t ht => ht.1) (fun t ht i => hesc l t ht.1 i) hl (N.mem l) (N.land l)
      exact ⟨m, fun _ => ⟨β, τ', h2, h3, h4, h5, h6, hl ▸ h7⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose m hm using h1
  let F : Finset ℝ := T.image fun l => Int.fract (m l)
  have hF1 : F.card ≤ q := Finset.card_image_le.trans hTc.le
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Pt p q, fl l₀ = j := ZMod.castHom_surjective (dvd_mul_left p q) j
  have hF0 : 0 < F.card := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ ((hT l₀).2 hl₀)⟩
  obtain ⟨x, x1, x2, x3⟩ := enum F (by
    intro y hy
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) rfl hF0
  have xm : ∀ y : ℝ, (∀ n, y ≠ x n) → ∀ l, fl l = j → ∀ n : ℤ, y ≠ m l + n := fun y hy l hl n e =>
      by
    obtain ⟨n', h2⟩ := (x3 y).2 (Finset.mem_image.2 ⟨l, (hT l).2 hl, by rw [e,
        Int.fract_add_intCast]⟩)
    exact hy n' h2.symm
  have xs : ∀ n, ∀ y ∈ Ioo (x n) (x (n + 1)), ∀ n', y ≠ x n' := fun n y hy n' e => by
    have h2 := x1.lt_iff_lt.1 (e ▸ hy.1)
    have h3 := x1.lt_iff_lt.1 (e ▸ hy.2)
    omega
  have hclear : ∀ y : ℝ, (∀ n, y ≠ x n) → ∀ᶠ z in 𝓝[S h] (y : ℂ), ∀ l, ¬ On r θ l (Θ (P z)) :=
      fun y hy => eventually_all.2 fun l => by
    by_cases hl : fl l = j
    · obtain ⟨β, τ', b1, b2, b3, b4, -⟩ := hm l hl
      obtain ⟨σ, s1, s2⟩ := Sd.clear A (ρ := fun t => Λ (r (θ l) t)) b1 b2 b3 b4 (xm y hy l hl)
      obtain ⟨g, D⟩ := N.dyn
      have h3 := far M A (B := ry r (a (fl l)) (θ l) ∩ g ⁻¹' Ici σ) ((N.closed l).inter
          (isClosed_Ici.preimage D.gc)) (fun i _ => disjoint_left.2 fun w h4 h5 => by
        have h6 : σ ≤ g w := h5.2
        rw [D.gK w (N.sub i h4)] at h6; exact absurd s1.1 (not_lt.2 h6)) y
      filter_upwards [s2, h3, self_mem_nhdsWithin] with z h4 h5 h6 h7
      obtain ⟨t, h8, h9⟩ := id h7
      rcases lt_or_ge t σ with h10 | h10
      · exact h4 t ⟨h8, h10⟩ (by rw [← h9, hΛ2 _ (A.maps h6).1])
      · exact h5 ⟨on_ry h7, by rw [h9, mem_preimage, D.gr _ _ h8]; exact h10⟩
    · filter_upwards [far M A (N.closed l) (fun i hi => disjoint_left.2 fun w h4 h5 => by
        rcases h5 with h5 | ⟨t, h5, h6⟩
        · exact disjoint_left.1 (N.disj i l (fun h => hl (h.symm.trans hi)))
            h4 (by rw [mem_singleton_iff.1 h5]; exact N.mem l)
        · exact hesc l t h5 i (by rw [h6]; exact h4)) y] with z h4 h5 using h4 (on_ry h5)
  -- the sector of a side
  set V : Set ℂ := (Star r a θ j)ᶜ with hV
  have hSc : IsClosed (Star r a θ j) := (Set.toFinite _).isClosed_biUnion fun l hl => by
    have h2 := N.closed l; rw [show fl l = j from hl] at h2; exact h2
  have hVo : IsOpen V := hSc.isOpen_compl
  have hsec : ∀ n, ∃ w, ∀ y ∈ Ioo (x n) (x (n + 1)), ∀ᶠ z in 𝓝[S h] (y : ℂ), Θ (P z)
      ∈ connectedComponentIn V w := fun n =>
    sector A.h_pos hG isPreconnected_Ioo (nonempty_Ioo.2 (x1 (lt_add_one n))) fun y hy => by
      filter_upwards [hclear y (xs n y hy), self_mem_nhdsWithin] with z h2 h3 h4
      obtain ⟨l, hl, h5⟩ := mem_iUnion₂.1 h4
      rcases h5 with h5 | ⟨t, h5, h6⟩
      · exact hoffG z h3 l (by rw [mem_singleton_iff.1 h5, ← show fl l = j from hl]; exact N.mem l)
      · exact h2 l ⟨t, h5, h6.symm⟩
  choose w hw using hsec
  have hval : ∀ n, ∀ y ∈ Ioo (x n) (x (n + 1)), ∀ b, MapClusterPt b (𝓝[S h] (y : ℂ))
      P → Θ b ≠ a j → Θ b ∈ V ∧ connectedComponentIn V (w n) = connectedComponentIn V (Θ b) :=
      fun n y hy b hb hba => by
    have h2 := cl_mem M A hb
    obtain ⟨i, h3, h4⟩ := M.petal h2
    have h5 : Θ b ∈ V := fun h6 => by
      obtain ⟨l, hl, h7⟩ := mem_iUnion₂.1 h6
      rcases h7 with h7 | ⟨t, h7, h8⟩
      · exact hba h7
      · exact hesc l t h7 i (by rw [h8]; exact h4)
    have h6 : {u | Θ u ∈ connectedComponentIn V (Θ b)} ∈ 𝓝 b :=
      (M.cont.continuousAt (hUo.mem_nhds (M.holes.sub j h2))).eventually_mem
          (hVo.connectedComponentIn.mem_nhds (mem_connectedComponentIn h5))
    obtain ⟨z, h7, h8⟩ := ((hb.frequently h6).and_eventually (hw n y hy)).exists
    exact ⟨h5, (connectedComponentIn_eq h8).trans (connectedComponentIn_eq h7).symm⟩
  -- the petal of a side
  have hpt : ∀ n, ∃ i, fl i = j ∧ ∃ y ∈ Ioo (x n) (x (n + 1)), ∃ b, MapClusterPt b (𝓝[S h]
      (y : ℂ)) P ∧ Θ b ≠ a j ∧ Θ b ∈ K i := fun n => by
    obtain ⟨y, hy, b, hb, h2⟩ := good_line A hYb {Λ (a j)} (countable_singleton _)
        (x1 (lt_add_one n))
    have h3 : MapClusterPt b (𝓝[S h] (y : ℂ)) P := cl_of (β := fun t : ℝ => y + t * I)
        (((by fun_prop : Continuous fun t : ℝ => (y + t * I : ℂ)).tendsto' 0 _ (by
        simp)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT A.h_pos] with t ht; simpa [S] using ht) h2
    have h4 := cl_mem M A h3
    obtain ⟨i, h5, h6⟩ := M.petal h4
    exact ⟨i, h5, y, hy, b, h3, fun e => hb (by rw [mem_singleton_iff, ← e, hΛ2 b (M.holes.sub j
        h4)]), h6⟩
  choose pt pt1 y₀ hy₀ b₀ hb₀ hba hbK using hpt
  have hland : ∀ n, ∀ y ∈ Ioo (x n) (x (n + 1)), ∀ b, MapClusterPt b (𝓝[S h] (y : ℂ))
      P → Θ b ≠ a j → Θ b ∈ K (pt n) := fun n y hy b hb hne => by
    obtain ⟨i, h3, h4⟩ := M.petal (cl_mem M A hb)
    by_cases h5 : i = pt n
    · exact h5 ▸ h4
    · obtain ⟨-, h6⟩ := hval n y hy b hb hne
      obtain ⟨h7, h8⟩ := hval n (y₀ n) (hy₀ n) (b₀ n) (hb₀ n) (hba n)
      have h9 := N.sect i (pt n) h5 (h3.trans (pt1 n).symm) _ h4 (by rw [h3]; exact hne) _ (hbK n)
          (by rw [h3]; exact hba n)
      rw [h3] at h9
      exact absurd (show Θ (b₀ n) ∈ connectedComponentIn V (Θ b)
        by rw [← h6, h8]; exact mem_connectedComponentIn h7) h9
  have hper : ∀ n, pt (n + F.card) = pt n := fun n => by
    by_contra h2
    have h3 := cluster_strip_add_one A.period (hb₀ n)
    have h4 := hland (n + F.card) (y₀ n + 1) (by
      rw [show n + (F.card : ℤ) + 1 = n + 1 + F.card by ring, x2, x2]; exact ⟨by linarith [(hy₀
          n).1], by linarith [(hy₀ n).2]⟩) _ h3 (hba n)
    have h5 := (N.touch _ _ h2 ((pt1 _).trans (pt1 _).symm)).subset ⟨h4, hbK n⟩
    rw [pt1] at h5; exact hba n h5
  -- each petal belongs to a side
  have hsurj : ∀ k, fl k = j → ∃ n, pt n = k := fun k hk => by
    have h2 : ∀ b ∈ {b ∈ K k | b ≠ a (fl k) ∧ ∃ b', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, b + t * (b' - b)
        ∉ K i}, ∃ (m : ℝ) (β : ℝ → ℂ) (τ' : ℝ), 0 < τ' ∧ ContinuousOn β (Ioo 0 τ')
        ∧ MapsTo β (Ioo 0 τ') (S h) ∧
        Tendsto β (𝓝[>] 0) (𝓝 (m : ℂ)) ∧ Tendsto (fun t => P (β t)) (𝓝[>] 0) (𝓝 (Λ b)) :=
            fun b ⟨h3, h4, b', h5⟩ => by
      obtain ⟨m, β, τ', c1, -, c2, c3, -, c4, c5⟩ := acc M A hUb hΛ hΛ1 (ρ := fun t : ℝ => b + t *
          (b' - b)) one_pos (by fun_prop) h5 hk h3
        (((by fun_prop : Continuous fun t : ℝ => (b + t * (b' - b) : ℂ)).tendsto' 0 _ (by
            simp)).mono_left nhdsWithin_le_nhds)
      exact ⟨m, β, τ', c1, c2, c3, c4, c5⟩
    choose! μ β τ' c1 c2 c3 c4 c5 using h2
    have hinj : InjOn (fun b => Int.fract (μ b)) {b ∈ K k | b ≠ a (fl k) ∧ ∃ b', ∀ t ∈ Ioo (0 : ℝ)
        1, ∀ i, b + t * (b' - b) ∉ K i} := fun b hb b' hb' e => by
      obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 e
      have h3 : 0 < min (τ' b) (τ' b') := lt_min (c1 b hb) (c1 b' hb')
      have s1 : Ioo 0 (min (τ' b) (τ' b')) ⊆ Ioo 0 (τ' b) := Ioo_subset_Ioo_right (min_le_left _ _)
      have s2 : Ioo 0 (min (τ' b) (τ' b')) ⊆ Ioo 0 (τ' b') := Ioo_subset_Ioo_right (min_le_right _
          _)
      have h4 : Λ b = Λ b' := koebe A hYo hYb (β₂ := fun t => β b' t + n) h3 ((c2 b hb).mono s1)
          (((c2 b' hb').mono s2).add continuousOn_const) ((c3 b hb).mono_left s1)
        (fun t ht => by have := c3 b' hb' (s2 ht); simpa [S] using this) (c4 b hb) (by
          have h5 := (c4 b' hb').add_const (n : ℂ)
          have h6 : ((μ b' : ℝ) : ℂ) + n = (μ b : ℝ) :=
            by rw [show μ b = μ b' + n by linarith]; push_cast; ring
          rwa [h6] at h5) (c5 b hb) ((c5 b' hb').congr' (by
          filter_upwards [Ioo_mem_nhdsGT h3] with t ht using (per_int' A (c3 b' hb' (s2 ht))
              n).symm))
      rw [← (hΛ1 b).2, h4, (hΛ1 b').2]
    obtain ⟨_, ⟨b, hb, rfl⟩, h3⟩ := ((touch N k).image hinj).exists_notMem_finset F
    have h4 : ∀ n, μ b ≠ x n := fun n e => h3 ((x3 _).1 ⟨n, e.symm⟩)
    obtain ⟨n, h5, h6⟩ := enum_side x1 x2 (μ b)
    refine ⟨n, by_contra fun h7 => ?_⟩
    have h8 := hland n (μ b) ⟨h5.lt_of_ne fun e => h4 n e.symm, h6⟩ (Λ b) (cl_of (c4 b hb)
        (by filter_upwards [Ioo_mem_nhdsGT (c1 b hb)] with t ht using c3 b hb ht) (c5 b hb))
      (by rw [(hΛ1 b).2, ← hk]; exact hb.2.1)
    rw [(hΛ1 b).2] at h8
    have h9 := (N.touch _ _ h7 ((pt1 _).trans hk.symm)).subset ⟨h8, hb.1⟩
    rw [pt1, ← hk] at h9; exact hb.2.1 h9
  -- counting
  obtain ⟨hNq, hin⟩ := periodic_finset_index (T := T) hF0 (by rwa [hTc])
    hper (fun n => (hT _).2 (pt1 n)) (fun k hk => hsurj k ((hT k).1 hk))
  rw [hTc] at hNq
  have hmark : ∀ n, ∃ (β : ℝ → ℂ) (τ : ℝ) (b : ℂ), 0 < τ ∧ ContinuousOn β (Ioo 0 τ)
      ∧ MapsTo β (Ioo 0 τ) (S h) ∧ Tendsto β (𝓝[>] 0) (𝓝 (x n : ℂ)) ∧ Tendsto (fun t => P (β t))
      (𝓝[>] 0) (𝓝 b) ∧ Θ b = a j := fun n => by
    obtain ⟨l, hl, e⟩ := Finset.mem_image.1 ((x3 (x n)).1 ⟨n, rfl⟩)
    obtain ⟨i, hi⟩ := Int.fract_eq_fract.1 e.symm
    obtain ⟨β, τ', b1, b2, b3, b4, b5, b6⟩ := hm l ((hT l).1 hl)
    have b2' : ∀ t ∈ Ioo 0 τ', β t + i ∈ S h := fun t ht => by have := b2 ht; simpa [S] using this
    refine ⟨fun t => β t + i, τ', Λ (a j), b1, b5.add continuousOn_const, b2', ?_, b6.congr' (by
      filter_upwards [Ioo_mem_nhdsGT b1] with t ht using (per_int' A (b2 ht) i).symm), (hΛ1 _).2⟩
    have h2 := b4.add_const (i : ℂ)
    have hx : ((m l : ℝ) : ℂ) + i = (x n : ℝ) := by
      rw [show x n = m l + i by linarith]
      push_cast
      ring
    rwa [hx] at h2
  refine ⟨x, pt, x1, by rw [← hNq]; exact x2, pt1, ?_, ?_, hsurj, hclear, hland, hmark⟩
  · simpa only [hNq] using hper
  · simpa only [hNq] using hin
end

end
end MLC.Sd
