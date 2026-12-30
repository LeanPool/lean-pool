/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MinimalSubshift.Defs
public import LeanPool.MinimalSubshift.ThompsonV
public import LeanPool.MinimalSubshift.ThompsonSFT
public import LeanPool.MinimalSubshift.GroupK

-- Modified by Lean Pool contributors for this port.

/-! # The minimal subshift on a semidirect product -/

@[expose] public section

namespace MinimalSubshift

/-! ### Part 1: General SFT Subshift & Dense-Orbit Minimality Equivalence -/

lemma shiftLeft_one {H A : Type*} [Group H] (x : H → A) :
    shiftLeft (1 : H) x = x := by
  funext h
  simp [shiftLeft]

lemma shiftLeft_mul {H A : Type*} [Group H] (g₁ g₂ : H) (x : H → A) :
    shiftLeft (g₁ * g₂) x = shiftLeft g₁ (shiftLeft g₂ x) := by
  funext h
  simp [shiftLeft, mul_assoc]

lemma continuous_shiftLeft {H A : Type*} [Group H] [TopologicalSpace A] (g : H) :
    Continuous (shiftLeft g : (H → A) → (H → A)) :=
  continuous_pi fun h => continuous_apply (g⁻¹ * h)

lemma isOpen_cylinder {H A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (F : Finset H) (p : F → A) :
    IsOpen (cylinder F p) := by
  have heq : cylinder F p = ⋂ f : F, (fun x : H → A => x f.val) ⁻¹' {p f} := by
    ext x
    simp [cylinder]
  rw [heq]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete {p f}).preimage (continuous_apply f.val)

lemma isSFT_shiftInvariant {H A : Type*} [Group H] {X : Set (H → A)} (hSFT : IsSFT X) :
    ∀ (g : H), ∀ x ∈ X, shiftLeft g x ∈ X := by
  rcases hSFT with ⟨_, F, P, rfl⟩
  intro h x hx g p hp
  rw [← shiftLeft_mul]
  exact hx (g * h) p hp

lemma isSubshift_of_isSFT {H A : Type*} [Group H] [TopologicalSpace A] [DiscreteTopology A]
    {X : Set (H → A)} (hSFT : IsSFT X) :
    IsSubshift X := by
  refine ⟨hSFT.1, ?_, isSFT_shiftInvariant hSFT⟩
  rcases hSFT with ⟨_, F, P, rfl⟩
  have heq :
      {x : H → A | ∀ (g : H) (p : F → A), p ∈ P → shiftLeft g x ∉ cylinder F p} =
        ⋂ (g : H) (p : F → A) (_ : p ∈ P), ((shiftLeft g) ⁻¹' cylinder F p)ᶜ := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun g => isClosed_iInter fun p => isClosed_iInter fun _ =>
    ((isOpen_cylinder F p).preimage (continuous_shiftLeft g)).isClosed_compl

lemma isMinimalSubshift_of_dense_orbit {H A : Type*} [Group H] [TopologicalSpace A]
    {X : Set (H → A)} (hsub : IsSubshift X)
    (horb : ∀ x ∈ X, X ⊆ closure (Set.range fun g : H => shiftLeft g x)) :
    IsMinimalSubshift X := by
  refine ⟨hsub, fun Y hY hYX => ?_⟩
  obtain ⟨y, hyY⟩ := hY.1
  have hX_sub_Y : X ⊆ Y := by
    refine Set.Subset.trans (horb y (hYX hyY)) (closure_minimal ?_ hY.2.1)
    rintro _ ⟨g, rfl⟩
    exact hY.2.2 g y hyY
  exact Set.Subset.antisymm hYX hX_sub_Y

/-! ### Part 2: Pullback `K`-SFT `pullbackSubshift` (Le, §4, proof of Theorem 1) -/

/-- The local window for the pullback to the group `K`. -/
noncomputable def pullbackWindow : Finset ↥K :=
  open Classical in ({1} : Finset ↥K) ∪ kernelGenerators.toFinset ∪ thompsonWindow.image secK

lemma one_mem_FK : (1 : ↥K) ∈ pullbackWindow := by
  classical simp [pullbackWindow]

lemma mem_FK_of_S_N1 {n : ↥K} (hn : n ∈ kernelGenerators) : n ∈ pullbackWindow := by
  classical
  simp only [pullbackWindow, Finset.mem_union, List.mem_toFinset]
  exact Or.inl (Or.inr hn)

lemma secK_mem_FK (f : thompsonWindow) : secK f.val ∈ pullbackWindow := by
  classical
  simp only [pullbackWindow, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨f.val, f.property, rfl⟩

/-- The equality constraints on kernel generators and the inherited rules from `V`. -/
def PullbackPatternValid (q : pullbackWindow → Bool) : Prop :=
  (∀ (n : ↥K) (hn : n ∈ kernelGenerators), q ⟨n, mem_FK_of_S_N1 hn⟩ = q ⟨1, one_mem_FK⟩) ∧
  ThompsonPatternValid (fun f : thompsonWindow => q ⟨secK f.val, secK_mem_FK f⟩)

/-- The local patterns rejected by the pullback constraints. -/
noncomputable def pullbackForbidden : Set (pullbackWindow → Bool) := {q | ¬ PullbackPatternValid q}

/-- The pullback of the Thompson subshift to the group `K`. -/
noncomputable def pullbackSubshift : Set (↥K → Bool) :=
  {y | ∀ (k : ↥K) (q : pullbackWindow → Bool), q ∈ pullbackForbidden →
      shiftLeft k y ∉ cylinder pullbackWindow q}

/-- `y ∈ pullbackSubshift` if and only if `y = (Φ ξ) ∘ evalOne` for some `ξ : Cantor`
(Le, §4, proof of Theorem 1). -/
theorem mem_X_K_iff (y : ↥K → Bool) :
    y ∈ pullbackSubshift ↔ ∃ ξ : Cantor, y = fun k => Φ ξ (evalOne k) := by
  constructor
  · intro hy
    have hv : ∀ k : ↥K, PullbackPatternValid (fun u : pullbackWindow => y (k * u.val)) :=
      (mem_sft_valid_iff pullbackWindow PullbackPatternValid y).mp hy
    have hy_N1 : ∀ (k n : ↥K), evalOne n = 1 → y (k * n) = y k := by
      intro k n hn
      have hn_cl := mem_closure_S_N1List_of_evalOne_eq_one hn
      revert k
      refine Subgroup.closure_induction
        (fun m hm k => by
          have := (hv k).1 m hm
          simpa using this)
        (fun k => by simp)
        (fun m₁ m₂ _ _ ih₁ ih₂ k => by rw [← mul_assoc, ih₂ (k * m₁), ih₁ k])
        (fun m _ ih k => by
          have := ih (k * m⁻¹)
          rw [inv_mul_cancel_right] at this
          exact this.symm)
        hn_cl
    have hy_fact : ∀ k : ↥K, y k = y (secK (evalOne k)) := by
      intro k
      let n : ↥K := (secK (evalOne k))⁻¹ * k
      have hn : evalOne n = 1 := by simp [n]
      have hmul : secK (evalOne k) * n = k := mul_inv_cancel_left _ _
      conv_lhs => rw [← hmul]
      exact hy_N1 (secK (evalOne k)) n hn
    let x : ↥V → Bool := fun v => y (secK v)
    have hx : x ∈ thompsonSubshift := by
      change ∀ (v : ↥V) (p : thompsonWindow → Bool), ¬ ThompsonPatternValid p →
        shiftLeft v x ∉ cylinder thompsonWindow p
      rw [mem_sft_valid_iff]
      intro v
      have hv_sec := (hv (secK v)).2
      have hfun : (fun f : thompsonWindow => x (v * f.val)) =
          (fun f : thompsonWindow => y (secK v * secK f.val)) := by
        funext f
        simp [x, map_mul]
      rwa [hfun]
    obtain ⟨ξ, hξ⟩ := (mem_X_V_iff x).mp hx
    refine ⟨ξ, ?_⟩
    funext k
    rw [hy_fact k]
    exact congrFun hξ (evalOne k)
  · rintro ⟨ξ, rfl⟩
    change ∀ (k : ↥K) (q : pullbackWindow → Bool), ¬ PullbackPatternValid q →
      shiftLeft k (fun k' => Φ ξ (evalOne k')) ∉ cylinder pullbackWindow q
    rw [mem_sft_valid_iff]
    intro k
    refine ⟨?_, ?_⟩
    · intro n hn
      simp [evalOne_mem_S_N1List hn]
    · have hV := (mem_sft_valid_iff thompsonWindow ThompsonPatternValid (Φ ξ)).mp
        (phi_mem_X_V ξ) (evalOne k)
      have hfun : (fun f : thompsonWindow => Φ ξ (evalOne (k * secK f.val))) =
          (fun f : thompsonWindow => Φ ξ (evalOne k * f.val)) := by
        funext f
        simp
      rwa [hfun]

/-! ### Part 3: Co-Induced `G`-SFT `coinducedSubshift` (Le, §4, proof of Theorem 1) -/

/-- The embedding of `K` as the left factor of the semidirect product. -/
def embK : ↥K ↪ G :=
  ⟨SemidirectProduct.inl, SemidirectProduct.inl_injective⟩

/-- The pullback window viewed inside the semidirect product. -/
noncomputable def coinducedWindow : Finset G :=
  pullbackWindow.map embK

lemma embK_mem_FG (u : pullbackWindow) : embK u.val ∈ coinducedWindow :=
  Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩

/-- The patterns whose restriction to the embedded window violates the pullback rules. -/
noncomputable def coinducedForbidden : Set (coinducedWindow → Bool) :=
  {r | (fun u : pullbackWindow => r ⟨embK u.val, embK_mem_FG u⟩) ∈ pullbackForbidden}

/-- The co-induced subshift on the semidirect product. -/
noncomputable def coinducedSubshift : Set (G → Bool) :=
  {z | ∀ (g : G) (r : coinducedWindow → Bool), r ∈ coinducedForbidden →
      shiftLeft g z ∉ cylinder coinducedWindow r}

lemma inv_mul_embK (g : G) (u : ↥K) :
    g⁻¹ * embK u = ⟨shiftProduct g.right⁻¹ (g.left⁻¹ * u), g.right⁻¹⟩ := by
  ext
  · simp [embK, map_mul]
  · simp [embK]

lemma mem_X_G_iff_slices (z : G → Bool) :
    z ∈ coinducedSubshift ↔
      ∀ d : ↥D, (fun k : ↥K => z ⟨shiftProduct d k, d⟩) ∈ pullbackSubshift := by
  constructor
  · intro hz d k₀ q hq hcyl
    let r : coinducedWindow → Bool := fun w =>
      let hw := Finset.mem_map.mp w.property
      q ⟨w.val.left, by
        obtain ⟨u, hu, hueq⟩ := hw
        have hl : u = w.val.left := congrArg SemidirectProduct.left hueq
        exact hl ▸ hu⟩
    have hr : r ∈ coinducedForbidden := by
      change (fun u : pullbackWindow => r ⟨embK u.val, embK_mem_FG u⟩) ∈ pullbackForbidden
      have heq : (fun u : pullbackWindow => r ⟨embK u.val, embK_mem_FG u⟩) = q := by
        funext u
        rfl
      rwa [heq]
    refine hz ⟨k₀, d⁻¹⟩ r hr ?_
    intro w
    obtain ⟨u, hu, hueq⟩ := Finset.mem_map.mp w.property
    have hw_eq : w.val = embK u := hueq.symm
    have hc := hcyl ⟨u, hu⟩
    dsimp only [shiftLeft] at hc ⊢
    rw [hw_eq, inv_mul_embK]
    simpa [r, hw_eq, embK] using hc
  · intro hslices g r hr hcyl
    have hy := hslices g.right⁻¹ g.left (fun u : pullbackWindow => r ⟨embK u.val, embK_mem_FG u⟩) hr
    refine hy fun u => ?_
    have hc := hcyl ⟨embK u.val, embK_mem_FG u⟩
    dsimp only [shiftLeft] at hc ⊢
    rwa [inv_mul_embK] at hc

/-- The co-induced configuration associated with a Cantor point in each coordinate of `D`. -/
def coinducedConfiguration (ξ : ↥D → Cantor) (g : G) : Bool :=
  Φ (ξ g.right) (g.left.val g.right)

lemma z_cfg_mem_X_G (ξ : ↥D → Cantor) : coinducedConfiguration ξ ∈ coinducedSubshift := by
  rw [mem_X_G_iff_slices]
  intro d
  rw [mem_X_K_iff]
  refine ⟨ξ d, ?_⟩
  funext k
  simp [coinducedConfiguration, evalOne]

/-- `z ∈ coinducedSubshift` if and only if `z = coinducedConfiguration ξ` for some
`ξ : ↥D → Cantor` (Le, §4, proof of Theorem 1). -/
theorem mem_X_G_iff (z : G → Bool) :
    z ∈ coinducedSubshift ↔ ∃ ξ : ↥D → Cantor, z = coinducedConfiguration ξ := by
  constructor
  · intro hz
    have hsl := (mem_X_G_iff_slices z).mp hz
    choose ξ hξ using fun d : ↥D => (mem_X_K_iff _).mp (hsl d)
    refine ⟨ξ, ?_⟩
    funext g
    let d := g.right
    let k : ↥K := shiftProduct d⁻¹ g.left
    have hg_eq : g = ⟨shiftProduct d k, d⟩ := by
      ext
      · dsimp only [k, d]
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      · rfl
    have hval := congrFun (hξ d) k
    conv_lhs => rw [hg_eq]
    rw [hval]
    change Φ (ξ d) (((shiftProduct d⁻¹) g.left).val 1) = Φ (ξ d) (g.left.val d)
    rw [sigma_K_apply, inv_inv, mul_one]
  · rintro ⟨ξ, rfl⟩
    exact z_cfg_mem_X_G ξ

lemma X_G_nontrivial : coinducedSubshift.Nontrivial := by
  let ξ₀ : ↥D → Cantor := fun _ _ => false
  let ξ₁ : ↥D → Cantor := fun _ _ => true
  refine ⟨coinducedConfiguration ξ₀, z_cfg_mem_X_G ξ₀,
    coinducedConfiguration ξ₁, z_cfg_mem_X_G ξ₁, ?_⟩
  intro heq
  have h1 := congrFun heq (1 : G)
  have hv0 : coinducedConfiguration ξ₀ 1 = true := rfl
  have hv1 : coinducedConfiguration ξ₁ 1 = false := rfl
  rw [hv0, hv1] at h1
  exact Bool.false_ne_true h1.symm

lemma X_G_isSFT : IsSFT coinducedSubshift :=
  ⟨X_G_nontrivial.nonempty, coinducedWindow, coinducedForbidden, rfl⟩

/-! ### Part 4: Minimality of `coinducedSubshift` and Resolution of Question 7.18(i) -/

lemma shiftLeft_inl_z_cfg (k₀ : ↥K) (ξ : ↥D → Cantor) :
    shiftLeft (SemidirectProduct.inl k₀) (coinducedConfiguration ξ) =
      coinducedConfiguration (fun d => (k₀.val d).val (ξ d)) := by
  funext g
  have hprod : (SemidirectProduct.inl k₀ : G)⁻¹ * g = ⟨k₀⁻¹ * g.left, g.right⟩ := by
    ext <;> simp
  dsimp only [shiftLeft]
  rw [hprod]
  dsimp only [coinducedConfiguration, Φ]
  have hinv : ((k₀⁻¹ * g.left).val g.right)⁻¹ = (g.left.val g.right)⁻¹ * (k₀.val g.right) := by
    change ((k₀.val g.right)⁻¹ * g.left.val g.right)⁻¹ = _
    simp [mul_inv_rev]
  rw [hinv, V_mul_apply]

/-- A finite product of elements supported in individual coordinates of `K`. -/
noncomputable def prodSingleK (f : ↥D → ↥V) : List ↥D → ↥K
  | [] => 1
  | d :: tl => ⟨singleDV d (f d), singleDV_mem_K d (f d)⟩ * prodSingleK f tl

lemma prodSingleK_not_mem (f : ↥D → ↥V) :
    ∀ (L : List ↥D) {e : ↥D}, e ∉ L → (prodSingleK f L).val e = 1
  | [], _, _ => rfl
  | d :: tl, e, hnot => by
      have hne : e ≠ d := fun h => hnot (by simp [h])
      have hnot_tl : e ∉ tl := fun h => hnot (List.mem_cons_of_mem d h)
      change singleDV d (f d) e * (prodSingleK f tl).val e = 1
      rw [singleDV_of_ne (f d) hne, prodSingleK_not_mem f tl hnot_tl, mul_one]

lemma prodSingleK_mem (f : ↥D → ↥V) :
    ∀ {L : List ↥D} (_hnd : L.Nodup) {e : ↥D} (_he : e ∈ L), (prodSingleK f L).val e = f e
  | [], _, _, he => by cases he
  | d :: tl, hnd, e, he => by
      obtain ⟨hd_not, htl_nd⟩ := List.nodup_cons.mp hnd
      change singleDV d (f d) e * (prodSingleK f tl).val e = f e
      by_cases hed : e = d
      · subst hed
        rw [singleDV_same, prodSingleK_not_mem f tl hd_not, mul_one]
      · have he_tl : e ∈ tl := (List.mem_cons.mp he).resolve_left hed
        rw [singleDV_of_ne (f d) hed, prodSingleK_mem f htl_nd he_tl, one_mul]

lemma prepend_zero_eq_of_pos {u : List Bool} (hu : 1 ≤ u.length) (θ₁ θ₂ : Cantor) :
    prepend u θ₁ 0 = prepend u θ₂ 0 := by
  cases u with
  | nil => simp at hu
  | cons b _ => rfl

/-- A prefix depth at which a given Thompson permutation acts by prefix substitution. -/
noncomputable def depthV (u : ↥V) : ℕ :=
  Classical.choose u.property

lemma depthV_spec (u : ↥V) :
    ∀ w : List Bool, w.length = depthV u →
      ∃ v : List Bool, ∀ ζ : Cantor, u.val (prepend w ζ) = prepend v ζ :=
  Classical.choose_spec u.property

lemma z_cfg_mem_closure_orbit (ξ η : ↥D → Cantor) :
    coinducedConfiguration η ∈
      closure (Set.range fun g : G => shiftLeft g (coinducedConfiguration ξ)) := by
  rw [mem_closure_iff]
  intro U hU hηU
  obtain ⟨I, u, hu_mem, hpi_sub⟩ := isOpen_pi_iff.mp hU (coinducedConfiguration η) hηU
  classical
  let D_I : Finset ↥D := I.image SemidirectProduct.right
  let L : List ↥D := D_I.toList
  let N_d : ↥D → ℕ := fun d => 1 + I.sup (fun g => depthV (g.left.val d)⁻¹)
  let f : ↥D → ↥V := fun d =>
    swapWords (takePrefix (N_d d) (ξ d)) (takePrefix (N_d d) (η d)) (by simp)
  let k₀ : ↥K := prodSingleK f L
  have hagree : ∀ g ∈ I,
      shiftLeft (SemidirectProduct.inl k₀) (coinducedConfiguration ξ) g =
        coinducedConfiguration η g := by
    intro g hg
    rw [shiftLeft_inl_z_cfg]
    let d := g.right
    have hd_mem : d ∈ L :=
      Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
    have hk₀_d : k₀.val d = f d :=
      prodSingleK_mem f (Finset.nodup_toList D_I) hd_mem
    dsimp only [coinducedConfiguration, Φ]
    rw [hk₀_d]
    let a : ↥V := g.left.val d
    let Na : ℕ := depthV a⁻¹
    have hNa_lt : Na + 1 ≤ N_d d := by
      have hle : Na ≤ I.sup (fun g' => depthV (g'.left.val d)⁻¹) :=
        Finset.le_sup (f := fun g' : G => depthV (g'.left.val d)⁻¹) hg
      dsimp only [N_d]
      omega
    let w : List Bool := takePrefix (N_d d) (η d)
    have hw_len : w.length = N_d d := length_takePrefix _ _
    have hζ₁ : (f d).val (ξ d) = prepend w (dropPrefixN (N_d d) (ξ d)) := by
      have hξ_eq := (prepend_takePrefix_dropPrefixN (N_d d) (ξ d)).symm
      conv_lhs => arg 2; rw [hξ_eq]
      exact swapWords_prepend_left _ _ _ _
    have hζ₂ : η d = prepend w (dropPrefixN (N_d d) (η d)) :=
      (prepend_takePrefix_dropPrefixN (N_d d) (η d)).symm
    have htake_len : (w.take Na).length = Na := by simp [hw_len]; omega
    obtain ⟨v_out, hv_out⟩ := depthV_spec a⁻¹ (w.take Na) htake_len
    have happ : ∀ θ : Cantor,
        a⁻¹.val (prepend w θ) = prepend (v_out ++ w.drop Na) θ := by
      intro θ
      conv_lhs => rw [← List.take_append_drop Na w, prepend_append]
      rw [hv_out, prepend_append]
    have hpos : 1 ≤ (v_out ++ w.drop Na).length := by
      simp [hw_len]
      omega
    have hbit0 : (a⁻¹.val ((f d).val (ξ d))) 0 = (a⁻¹.val (η d)) 0 := by
      rw [hζ₁]
      conv_rhs => rw [hζ₂]
      rw [happ, happ]
      exact prepend_zero_eq_of_pos hpos _ _
    exact congrArg Bool.not hbit0
  refine ⟨shiftLeft (SemidirectProduct.inl k₀) (coinducedConfiguration ξ), ?_,
    ⟨SemidirectProduct.inl k₀, rfl⟩⟩
  apply hpi_sub
  intro g hg
  rw [hagree g hg]
  exact (hu_mem g hg).2

lemma X_G_isMinimalSubshift : IsMinimalSubshift coinducedSubshift := by
  refine isMinimalSubshift_of_dense_orbit (isSubshift_of_isSFT X_G_isSFT) ?_
  intro z hz y hy
  obtain ⟨ξ, rfl⟩ := (mem_X_G_iff z).mp hz
  obtain ⟨η, rfl⟩ := (mem_X_G_iff y).mp hy
  exact z_cfg_mem_closure_orbit ξ η

/-- A countable non-finitely generated group admits a nontrivial minimal
subshift of finite type over a finite discrete alphabet. -/
theorem exists_non_finitely_generated_minimal_subshift : ExistsNonFGMinimalSFT := by
  exact ⟨G, inferInstance, countable_G, not_fg_G, Bool, inferInstance, inferInstance,
    inferInstance, coinducedSubshift, X_G_nontrivial, X_G_isSFT, X_G_isMinimalSubshift⟩

end MinimalSubshift
