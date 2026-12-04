/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.QuasiFrobenius.NakayamaKasch
public import LeanPool.Dart.Proofs.QuasiFrobenius.DualRing

/-!
# AB5\* modules and Nicholson–Yousif's Corollary 6.27 / Lemma 6.28

A module `M` is **AB5\*** when `K + ⋂ᵢ Tᵢ = ⋂ᵢ (K + Tᵢ)` for every submodule `K` and every
*inverse* (downward directed) family `{Tᵢ}` of submodules.  Nicholson–Yousif, *Quasi-Frobenius
Rings*, §6.5.

Three results are developed, exactly the ones `LOG_000198` / `LOG_000199` need:

* `IsAB5Star.quotient` and `not_isAB5Star_of_iSupIndep` — **Proposition 6.25 (1), (2)**: AB5\*
  passes to quotients, and `E^(ℕ)` is never AB5\* (spelled as: an AB5\* module has no infinite
  independent family of pairwise isomorphic simple submodules).
* `isArtinian_of_isAB5Star` — **Corollary 6.27**: a semiartinian AB5\* module over a ring with
  only finitely many simple modules is artinian.  (N&Y route this through Vámos' Lemma 1.52; the
  proof here builds the forbidden independent family directly out of a non-stabilizing chain,
  which avoids finite cogeneration altogether.)
* `isAB5Star_rightIdeals_of_dual` — **Lemma 6.28**: the right ideals of a **dual ring** form an
  AB5\* lattice, because `l` and `r` are inclusion-reversing bijections turning intersections
  into sums (`DartLean/Slop/QuasiFrobenius/DualRing.lean`).
-/

@[expose] public section



universe u v

namespace DartLean

/-! ### The AB5\* condition -/

/-- `M` is an **AB5\*** module: `K ⊔ ⨅ 𝒯 = ⨅_{X ∈ 𝒯} (K ⊔ X)` for every submodule `K` and every
downward directed set `𝒯` of submodules.  Only the nontrivial inclusion `≤` is recorded; the
reverse one holds in any lattice. -/
def IsAB5Star (A : Type u) (M : Type v) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  ∀ (K : Submodule A M) (T : Set (Submodule A M)), DirectedOn (· ≥ ·) T →
    (⨅ X ∈ T, (K ⊔ X)) ≤ K ⊔ sInf T

section Transfer

variable {A : Type u} [Ring A] {M N : Type v} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- `comap` along a surjection preserves joins of submodules. -/
theorem comap_sup_of_surjective {f : M →ₗ[A] N} (hf : Function.Surjective f)
    (X Y : Submodule A N) :
    Submodule.comap f (X ⊔ Y) = Submodule.comap f X ⊔ Submodule.comap f Y := by
  refine le_antisymm ?_
    (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))
  intro z hz
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hz
  obtain ⟨u, hu⟩ := hf x
  refine Submodule.mem_sup.mpr ⟨u, by simpa [hu] using hx, z - u, ?_, by abel⟩
  have : f (z - u) = y := by rw [map_sub, hu, ← hxy]; abel
  simpa [Submodule.mem_comap, this] using hy

/-- **N&Y Proposition 6.25 (1)**: an epimorphic image of an AB5\* module is AB5\*. -/
theorem IsAB5Star.of_surjective (h : IsAB5Star A M) (q : M →ₗ[A] N)
    (hqs : Function.Surjective q) : IsAB5Star A N := by
  intro K T hT
  set cm : Submodule A N → Submodule A M := fun X => Submodule.comap q X with hcm
  have hmono : Monotone cm := fun _ _ hXY => Submodule.comap_mono hXY
  intro z hz
  obtain ⟨y, rfl⟩ := hqs z
  -- transport the hypothesis to `M`
  have hy : y ∈ ⨅ X ∈ T, (cm K ⊔ cm X) := by
    refine Submodule.mem_iInf _ |>.mpr fun X => Submodule.mem_iInf _ |>.mpr fun hX => ?_
    rw [← comap_sup_of_surjective hqs]
    exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz X) hX
  have himg : (⨅ X ∈ T, (cm K ⊔ cm X)) = ⨅ X' ∈ (cm '' T), (cm K ⊔ X') := by
    rw [iInf_image]
  rw [himg] at hy
  have hdir : DirectedOn (· ≥ ·) (cm '' T) := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    obtain ⟨Z, hZ, hZX, hZY⟩ := hT X hX Y hY
    exact ⟨cm Z, ⟨Z, hZ, rfl⟩, hmono hZX, hmono hZY⟩
  have hfin := h (cm K) (cm '' T) hdir hy
  have hsInf : sInf (cm '' T) = cm (sInf T) := by
    rw [sInf_eq_iInf, sInf_eq_iInf, iInf_image]
    simp only [hcm, Submodule.comap_iInf]
  rw [hsInf, ← comap_sup_of_surjective hqs] at hfin
  exact hfin

/-- A quotient of an AB5\* module is AB5\*. -/
theorem IsAB5Star.quotient (h : IsAB5Star A M) (P : Submodule A M) : IsAB5Star A (M ⧸ P) :=
  h.of_surjective P.mkQ P.mkQ_surjective

/-- AB5\* transfers along a linear equivalence. -/
theorem IsAB5Star.of_linearEquiv (h : IsAB5Star A M) (e : M ≃ₗ[A] N) : IsAB5Star A N :=
  h.of_surjective (e : M →ₗ[A] N) e.surjective

end Transfer


/-! ### An AB5\* module has no infinite independent family of isomorphic simples -/

section NoInfiniteSum

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

/-- **Nicholson–Yousif, Proposition 6.25 (2)**: `E^(ℕ)` is never AB5\*, in the form needed below —
an AB5\* module has no infinite independent family `N k = A ∙ x k` of nonzero cyclic submodules
whose generators all have the annihilator of `x 0` (in particular no infinite independent family
of pairwise isomorphic simple submodules).

The witnesses are N&Y's: `L n = ⊕_{k ≥ n} N k` is an inverse family with `⋂ₙ Lₙ = 0`, and the
"diagonal" `K = ⟨x 0 - x k | k ≥ 1⟩` satisfies `K + Lₙ = ⊕ₖ Nₖ` for every `n` while `x 0 ∉ K`.
So `⋂ₙ (K + Lₙ) = ⊕ₖ Nₖ ≠ K = K + ⋂ₙ Lₙ`. -/
theorem not_isAB5Star_of_iSupIndep (hab : IsAB5Star A M) {x : ℕ → M} {N : ℕ → Submodule A M}
    (hspan : ∀ k, N k = Submodule.span A {x k}) (hindep : iSupIndep N) (hx0 : x 0 ≠ 0)
    (hann : ∀ (k : ℕ) (a : A), a • x k = 0 → a • x 0 = 0) : False := by
  classical
  set L : ℕ → Submodule A M := fun n => ⨆ k, ⨆ (_ : n ≤ k), N k with hLdef
  set F : ℕ → Submodule A M := fun r => ⨆ k, ⨆ (_ : k ≤ r), N k with hFdef
  have hxN : ∀ k, x k ∈ N k := fun k => by
    rw [hspan]; exact Submodule.mem_span_singleton_self _
  have hNL : ∀ n k, n ≤ k → N k ≤ L n := fun n k hnk =>
    le_iSup₂ (f := fun k (_ : n ≤ k) => N k) k hnk
  have hNF : ∀ r k, k ≤ r → N k ≤ F r := fun r k hkr =>
    le_iSup₂ (f := fun k (_ : k ≤ r) => N k) k hkr
  have hLanti : Antitone L := by
    intro m n hmn
    exact iSup₂_le fun k hk => hNL m k (le_trans hmn hk)
  have hFmono : Monotone F := by
    intro m n hmn
    exact iSup₂_le fun k hk => hNF n k (le_trans hk hmn)
  have hLle : ∀ (n i : ℕ) , (∀ k, n ≤ k → k ≠ i) → L n ≤ ⨆ j, ⨆ (_ : j ≠ i), N j := by
    intro n i hni
    exact iSup₂_le fun k hk => le_iSup₂ (f := fun j (_ : j ≠ i) => N j) k (hni k hk)
  have hFle : ∀ (r i : ℕ), (∀ k, k ≤ r → k ≠ i) → F r ≤ ⨆ j, ⨆ (_ : j ≠ i), N j := by
    intro r i hri
    exact iSup₂_le fun k hk => le_iSup₂ (f := fun j (_ : j ≠ i) => N j) k (hri k hk)
  -- (1) the tails meet the heads trivially
  have hFL : ∀ r, F r ⊓ L (r + 1) = ⊥ := by
    intro r
    induction r with
    | zero =>
        have h1 : F 0 ≤ N 0 := iSup₂_le fun k hk => le_of_eq (by rw [Nat.le_zero.mp hk])
        have h2 : L (0 + 1) ≤ ⨆ j, ⨆ (_ : j ≠ 0), N j :=
          hLle (0 + 1) 0 (fun k hk => by omega)
        exact le_bot_iff.mp (le_trans (inf_le_inf h1 h2) (hindep 0).le_bot)
    | succ r ih =>
        refine Submodule.eq_bot_iff _ |>.mpr ?_
        rintro y ⟨hyF, hyL⟩
        have hFsplit : F (r + 1) ≤ F r ⊔ N (r + 1) := by
          refine iSup₂_le fun k hk => ?_
          rcases Nat.lt_or_ge k (r + 1) with hlt | hge
          · exact le_trans (hNF r k (by omega)) le_sup_left
          · have : k = r + 1 := by omega
            rw [this]; exact le_sup_right
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hFsplit hyF)
        have hvmem : v ∈ ⨆ j, ⨆ (_ : j ≠ r + 1), N j := by
          have hveq : v = y - u := by rw [← huv]; abel
          rw [hveq]
          exact Submodule.sub_mem _ (hLle (r + 2) (r + 1) (fun k hk => by omega) hyL)
            (hFle r (r + 1) (fun k hk => by omega) hu)
        have hv0 : v = 0 := by
          have := (hindep (r + 1)).le_bot (⟨hv, hvmem⟩ : v ∈ N (r + 1) ⊓ _)
          simpa using this
        have hyu : y = u := by rw [← huv, hv0, add_zero]
        have : y ∈ F r ⊓ L (r + 1) :=
          ⟨hyu ▸ hu, hLanti (Nat.le_succ (r + 1)) hyL⟩
        rw [ih, Submodule.mem_bot] at this
        exact this
  have hLinf : (⨅ n, L n) = ⊥ := by
    refine Submodule.eq_bot_iff _ |>.mpr fun y hy => ?_
    have hy0 : y ∈ L 0 := (Submodule.mem_iInf _).mp hy 0
    have hyF : y ∈ ⨆ r, F r := by
      refine (iSup₂_le fun k _ => le_iSup_of_le k (hNF k k le_rfl) : L 0 ≤ ⨆ r, F r) hy0
    rw [Submodule.mem_iSup_of_directed _ hFmono.directed_le] at hyF
    obtain ⟨r, hr⟩ := hyF
    have : y ∈ F r ⊓ L (r + 1) := ⟨hr, (Submodule.mem_iInf _).mp hy (r + 1)⟩
    rw [hFL r, Submodule.mem_bot] at this
    exact this
  -- (2) the diagonal
  obtain ⟨Kr, hKr0, hKrs⟩ : ∃ Kr : ℕ → Submodule A M, Kr 0 = ⊥ ∧
      ∀ r, Kr (r + 1) = Kr r ⊔ Submodule.span A {x 0 - x (r + 1)} :=
    ⟨fun n => Nat.rec ⊥ (fun r P => P ⊔ Submodule.span A {x 0 - x (r + 1)}) n, rfl, fun _ => rfl⟩
  have hKrmono : Monotone Kr :=
    monotone_nat_of_le_succ fun r => by rw [hKrs]; exact le_sup_left
  have hKrF : ∀ r, Kr r ≤ F r := by
    intro r
    induction r with
    | zero => rw [hKr0]; exact bot_le
    | succ r ih =>
        rw [hKrs]
        refine sup_le (ih.trans (hFmono (Nat.le_succ r))) ?_
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.sub_mem _ (hNF (r + 1) 0 (Nat.zero_le _) (hxN 0))
          (hNF (r + 1) (r + 1) le_rfl (hxN (r + 1)))
  have hKrN0 : ∀ r, Kr r ⊓ N 0 = ⊥ := by
    intro r
    induction r with
    | zero => rw [hKr0]; simp
    | succ r ih =>
        refine Submodule.eq_bot_iff _ |>.mpr ?_
        rintro y ⟨hyK, hyN⟩
        rw [hKrs] at hyK
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hyK
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
        have hveq : v = a • x 0 - a • x (r + 1) := by rw [← ha, smul_sub]
        have hax : a • x (r + 1) ∈ N (r + 1) := by
          rw [hspan]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        have haxother : a • x (r + 1) ∈ ⨆ j, ⨆ (_ : j ≠ r + 1), N j := by
          have hkey : a • x (r + 1) = a • x 0 - y + u := by
            rw [← huv, hveq]; abel
          rw [hkey]
          refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
          · exact le_iSup₂ (f := fun j (_ : j ≠ r + 1) => N j) 0 (by omega)
              (Submodule.smul_mem _ _ (hxN 0))
          · exact le_iSup₂ (f := fun j (_ : j ≠ r + 1) => N j) 0 (by omega) hyN
          · exact hFle r (r + 1) (fun k hk => by omega) (hKrF r hu)
        have hax0 : a • x (r + 1) = 0 := by
          have := (hindep (r + 1)).le_bot (⟨hax, haxother⟩ : a • x (r + 1) ∈ N (r + 1) ⊓ _)
          simpa using this
        have hv0 : v = 0 := by rw [hveq, hann _ a hax0, hax0, sub_zero]
        have hyu : y = u := by rw [← huv, hv0, add_zero]
        have : y ∈ Kr r ⊓ N 0 := ⟨hyu ▸ hu, hyN⟩
        rw [ih, Submodule.mem_bot] at this
        exact this
  set K : Submodule A M := ⨆ r, Kr r with hKdef
  have hKrK : ∀ r, Kr r ≤ K := fun r => le_iSup Kr r
  have hx0K : x 0 ∉ K := by
    intro hmem
    rw [hKdef, Submodule.mem_iSup_of_directed _ hKrmono.directed_le] at hmem
    obtain ⟨r, hr⟩ := hmem
    have : x 0 ∈ Kr r ⊓ N 0 := ⟨hr, hxN 0⟩
    rw [hKrN0 r, Submodule.mem_bot] at this
    exact hx0 this
  have hdiff : ∀ k : ℕ, x 0 - x (k + 1) ∈ K := fun k =>
    hKrK (k + 1) (by
      rw [hKrs]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hKL : ∀ n, K ⊔ L n = L 0 := by
    intro n
    refine le_antisymm (sup_le ?_ (hLanti (Nat.zero_le n))) ?_
    · exact iSup_le fun r => (hKrF r).trans (iSup₂_le fun k _ => hNL 0 k (Nat.zero_le k))
    · have hx0mem : x 0 ∈ K ⊔ L n := by
        cases n with
        | zero => exact Submodule.mem_sup_right (hNL 0 0 le_rfl (hxN 0))
        | succ m =>
            have h1 : x 0 - x (m + 1) ∈ K ⊔ L (m + 1) :=
              Submodule.mem_sup_left (hdiff m)
            have h2 : x (m + 1) ∈ K ⊔ L (m + 1) :=
              Submodule.mem_sup_right (hNL (m + 1) (m + 1) le_rfl (hxN (m + 1)))
            have := Submodule.add_mem _ h1 h2
            simpa using this
      have hxk : ∀ k, x k ∈ K ⊔ L n := by
        intro k
        cases k with
        | zero => exact hx0mem
        | succ m =>
            have := Submodule.sub_mem _ hx0mem (Submodule.mem_sup_left (hdiff m))
            simpa using this
      refine iSup₂_le fun k _ => ?_
      rw [hspan, Submodule.span_le, Set.singleton_subset_iff]
      exact hxk k
  have hdirL : DirectedOn (· ≥ ·) (Set.range L) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨L (max m n), ⟨max m n, rfl⟩, hLanti (le_max_left m n), hLanti (le_max_right m n)⟩
  have hbi : (⨅ X ∈ Set.range L, (K ⊔ X)) = L 0 := by
    rw [iInf_range]
    simp only [hKL]
    exact iInf_const
  have hsi : sInf (Set.range L) = ⊥ := by rw [sInf_range]; exact hLinf
  have hfin := hab K (Set.range L) hdirL
  rw [hbi, hsi, sup_bot_eq] at hfin
  exact hx0K (hfin (hNL 0 0 le_rfl (hxN 0)))

end NoInfiniteSum

/-! ### Corollary 6.27: a semiartinian AB5\* module is artinian -/

section Artinian

variable {A : Type u} [Ring A] {M : Type u} [AddCommGroup M] [Module A M]

/-- An antitone chain with zero intersection eventually meets any **artinian** submodule
trivially. -/
theorem exists_inf_eq_bot_of_isArtinian (V : ℕ → Submodule A M) (hV : Antitone V)
    (hinf : (⨅ n, V n) = ⊥) (G : Submodule A M) [IsArtinian A ↥G] : ∃ m, V m ⊓ G = ⊥ := by
  classical
  set g : ℕ → Submodule A ↥G := fun n => (V n ⊓ G).comap G.subtype with hg
  have hganti : Antitone g := fun m n hmn => Submodule.comap_mono (inf_le_inf_right _ (hV hmn))
  obtain ⟨-, ⟨m, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range g) ⟨g 0, ⟨0, rfl⟩⟩
  have hle : ∀ n, g m ≤ g n := by
    intro n
    have h1 : g (max m n) ≤ g m := hganti (le_max_left m n)
    have h2 : g (max m n) = g m := h1.eq_of_not_lt (hmin _ ⟨max m n, rfl⟩)
    exact h2 ▸ hganti (le_max_right m n)
  have hbot : g m = ⊥ := by
    refine Submodule.eq_bot_iff _ |>.mpr fun y hy => ?_
    have hyall : ∀ n, (y : M) ∈ V n := fun n => (hle n hy).1
    have hmem : (y : M) ∈ (⨅ n, V n) := (Submodule.mem_iInf _).mpr hyall
    rw [hinf, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  refine ⟨m, Submodule.eq_bot_iff _ |>.mpr fun y hy => ?_⟩
  have : (⟨y, hy.2⟩ : ↥G) ∈ g m := hy
  rw [hbot, Submodule.mem_bot] at this
  exact congrArg Subtype.val this

/-- **Nicholson–Yousif, Corollary 6.27.**  If every quotient of `M` is AB5\*, every nonzero
submodule of every quotient of `M` contains a simple submodule (semiartinianness), and the ring
has only finitely many simple modules up to isomorphism, then `M` is **artinian**.

Given a chain `U₀ ⊇ U₁ ⊇ ⋯` with intersection `P`, work in `M ⧸ P`, where the images `Vₙ` have
zero intersection.  If no `Vₙ` vanished, a simple `N₀ ≤ V₀` and — recursively, using
`exists_inf_eq_bot_of_isArtinian` on the finite sup built so far — simples `N_{k+1} ≤ V_{m}`
disjoint from it would give an infinite independent family of simple submodules
(`iSupIndep_nat_of_disjoint_sup_range`); finitely many isomorphism classes make an infinite
subfamily pairwise isomorphic, contradicting `not_isAB5Star_of_iSupIndep`. -/
theorem isArtinian_of_isAB5Star
    (hab : ∀ P : Submodule A M, IsAB5Star A (M ⧸ P))
    (hsa : ∀ (P : Submodule A M) (L : Submodule A (M ⧸ P)), L ≠ ⊥ →
      ∃ N : Submodule A (M ⧸ P), N ≤ L ∧ N ≠ ⊥ ∧ IsSimpleModule A ↥N)
    (hcl : ∃ (n : ℕ) (mm : Fin n → Ideal A), ∀ (X : Type u) [AddCommGroup X] [Module A X],
      IsSimpleModule A X → ∃ i, Nonempty ((A ⧸ mm i) ≃ₗ[A] X)) :
    IsArtinian A M := by
  classical
  obtain ⟨nc, mm, hmm⟩ := hcl
  refine monotone_stabilizes_iff_artinian.mp fun f => ?_
  set U : ℕ → Submodule A M := fun n => OrderDual.ofDual (f n) with hUdef
  have hUanti : Antitone U := fun m n hmn => f.monotone hmn
  set P : Submodule A M := ⨅ n, U n with hPdef
  have hPU : ∀ n, P ≤ U n := fun n => iInf_le U n
  set V : ℕ → Submodule A (M ⧸ P) := fun n => (U n).map P.mkQ with hVdef
  have hVanti : Antitone V := fun m n hmn => Submodule.map_mono (hUanti hmn)
  have hVinf : (⨅ n, V n) = ⊥ := by
    refine Submodule.eq_bot_iff _ |>.mpr fun z hz => ?_
    obtain ⟨y, rfl⟩ := P.mkQ_surjective z
    have hy : ∀ n, y ∈ U n := by
      intro n
      obtain ⟨u, hu, huy⟩ := (Submodule.mem_iInf _).mp hz n
      have hsub : y - u ∈ P := by
        rw [← Submodule.ker_mkQ P, LinearMap.mem_ker, map_sub, huy, sub_self]
      have := Submodule.add_mem _ (hPU n hsub) hu
      simpa using this
    have : y ∈ P := (Submodule.mem_iInf _).mpr hy
    rw [← Submodule.ker_mkQ P, LinearMap.mem_ker] at this
    exact this
  -- the key: some `V n` vanishes
  have hkey : ∃ n, V n = ⊥ := by
    by_contra hcon
    push Not at hcon
    -- one descent step
    have hstep : ∀ G : Submodule A (M ⧸ P), IsArtinian A ↥G →
        ∃ N : Submodule A (M ⧸ P), IsSimpleModule A ↥N ∧ N ⊓ G = ⊥ ∧ N ≠ ⊥ := by
      intro G hG
      obtain ⟨m, hm⟩ := exists_inf_eq_bot_of_isArtinian V hVanti hVinf G
      obtain ⟨N, hNle, hN0, hNs⟩ := hsa P (V m) (hcon m)
      exact ⟨N, hNs, le_bot_iff.mp (le_trans (inf_le_inf_right _ hNle) (le_of_eq hm)), hN0⟩
    have hchoice : ∀ G : Submodule A (M ⧸ P), ∃ N : Submodule A (M ⧸ P),
        IsArtinian A ↥G → (IsSimpleModule A ↥N ∧ N ⊓ G = ⊥ ∧ N ≠ ⊥) := by
      intro G
      by_cases hG : IsArtinian A ↥G
      · obtain ⟨N, h1, h2, h3⟩ := hstep G hG
        exact ⟨N, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨⊥, fun h => absurd h hG⟩
    choose ν hν using hchoice
    obtain ⟨G, hG0, hGs⟩ : ∃ G : ℕ → Submodule A (M ⧸ P), G 0 = ⊥ ∧
        ∀ k, G (k + 1) = G k ⊔ ν (G k) :=
      ⟨fun n => Nat.rec ⊥ (fun _ H => H ⊔ ν H) n, rfl, fun _ => rfl⟩
    obtain ⟨N, hNeq⟩ : ∃ N : ℕ → Submodule A (M ⧸ P), ∀ k, N k = ν (G k) :=
      ⟨fun k => ν (G k), fun _ => rfl⟩
    have hGs' : ∀ k, G (k + 1) = G k ⊔ N k := fun k => by rw [hNeq]; exact hGs k
    have hGart : ∀ k, IsArtinian A ↥(G k) := by
      intro k
      induction k with
      | zero => rw [hG0]; infer_instance
      | succ k ih =>
          have h1 : IsArtinian A ↥(N k) := by
            rw [hNeq]; have := (hν (G k) ih).1; infer_instance
          rw [hGs' k]
          have _ := ih
          have _ := h1
          infer_instance
    have hNsimple : ∀ k, IsSimpleModule A ↥(N k) := fun k => by
      rw [hNeq]; exact (hν (G k) (hGart k)).1
    have hNdisj : ∀ k, N k ⊓ G k = ⊥ := fun k => by
      rw [hNeq]; exact (hν (G k) (hGart k)).2.1
    have hsupG : ∀ k, (Finset.range k).sup N ≤ G k := by
      intro k
      induction k with
      | zero => rw [hG0]; simp
      | succ k ih =>
          rw [Finset.range_add_one, Finset.sup_insert, hGs' k]
          exact sup_le le_sup_right (ih.trans le_sup_left)
    have hindep : iSupIndep N := by
      refine iSupIndep_nat_of_disjoint_sup_range N fun k => ?_
      rw [disjoint_iff]
      exact le_bot_iff.mp (le_trans (inf_le_inf_left _ (hsupG k)) (le_of_eq (hNdisj k)))
    -- only finitely many isomorphism classes
    have hcls : ∀ k, ∃ i : Fin nc, Nonempty ((A ⧸ mm i) ≃ₗ[A] ↥(N k)) := by
      intro k
      have _ := hNsimple k
      exact hmm _ (hNsimple k)
    choose c hc using hcls
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber c
    have hinfset : (c ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi
    obtain ⟨σ, hσinj, hσc⟩ : ∃ σ : ℕ → ℕ, Function.Injective σ ∧ ∀ j, c (σ j) = i := by
      refine ⟨fun j => ((Set.Infinite.natEmbedding _ hinfset j : ↥(c ⁻¹' {i})) : ℕ), ?_,
        fun j => ?_⟩
      · intro a b hab
        exact (Set.Infinite.natEmbedding _ hinfset).injective (Subtype.ext hab)
      · exact (Set.Infinite.natEmbedding _ hinfset j).property
    have hτ : ∀ j, Nonempty ((A ⧸ mm i) ≃ₗ[A] ↥(N (σ j))) := by
      intro j
      have h := hc (σ j)
      rw [hσc j] at h
      exact h
    obtain ⟨τ, -⟩ : ∃ τ : ∀ j, (A ⧸ mm i) ≃ₗ[A] ↥(N (σ j)), True :=
      ⟨fun j => (hτ j).some, trivial⟩
    have _ := hNsimple (σ 0)
    have hsimQ : IsSimpleModule A (A ⧸ mm i) := IsSimpleModule.congr (τ 0)
    have hntQ : Nontrivial (A ⧸ mm i) := hsimQ.nontrivial
    have hone : (1 : A) ∉ mm i := by
      intro hcon1
      obtain ⟨z, hz⟩ := exists_ne (0 : A ⧸ mm i)
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact hz (Submodule.Quotient.mk_eq_zero _ |>.mpr
        (by rw [(Ideal.eq_top_iff_one _).mpr hcon1]; trivial))
    set x : ℕ → (M ⧸ P) := fun j => ((τ j (Submodule.Quotient.mk 1) : ↥(N (σ j))) : M ⧸ P)
      with hxdef
    have hsm : ∀ a : A, a • (Submodule.Quotient.mk 1 : A ⧸ mm i) = Submodule.Quotient.mk a := by
      intro a
      rw [← Submodule.Quotient.mk_smul]
      simp
    have hiff : ∀ (j : ℕ) (a : A), a • x j = 0 ↔ a ∈ mm i := by
      intro j a
      have hstep : (a • x j = 0) ↔ (τ j (Submodule.Quotient.mk a) = 0) := by
        constructor
        · intro hz
          have h1 : (a • (τ j (Submodule.Quotient.mk 1)) : ↥(N (σ j))) = 0 :=
            Subtype.ext (by simpa [hxdef] using hz)
          rw [← map_smul, hsm] at h1
          exact h1
        · intro hz
          have h1 : (a • (τ j (Submodule.Quotient.mk 1)) : ↥(N (σ j))) = 0 := by
            rw [← map_smul, hsm]; exact hz
          have := congrArg (Subtype.val) h1
          simpa [hxdef] using this
      rw [hstep]
      constructor
      · intro hz
        have hzz : (Submodule.Quotient.mk a : A ⧸ mm i) = 0 :=
          (τ j).injective (show τ j (Submodule.Quotient.mk a) = τ j 0 by rw [hz, map_zero])
        rwa [Submodule.Quotient.mk_eq_zero] at hzz
      · intro hz
        rw [Submodule.Quotient.mk_eq_zero _ |>.mpr hz, map_zero]
    have hxne : ∀ j, x j ≠ 0 := by
      intro j hz
      exact hone ((hiff j 1).mp (by rw [one_smul]; exact hz))
    have hxmem : ∀ j, x j ∈ N (σ j) := fun j => (τ j (Submodule.Quotient.mk 1)).property
    have hxspan : ∀ j, N (σ j) = Submodule.span A {x j} := by
      intro j
      have hatom : IsAtom (N (σ j)) := isSimpleModule_iff_isAtom.mp (hNsimple (σ j))
      refine (le_antisymm ?_ ?_).symm
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hxmem j
      · by_contra hcon
        have hlt : Submodule.span A {x j} < N (σ j) :=
          lt_of_le_of_ne (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hxmem j)
            (fun hEq => hcon (le_of_eq hEq.symm))
        have hbot := hatom.2 _ hlt
        have : x j ∈ Submodule.span A ({x j} : Set (M ⧸ P)) :=
          Submodule.mem_span_singleton_self _
        rw [hbot, Submodule.mem_bot] at this
        exact hxne j this
    have hxann : ∀ (j : ℕ) (a : A), a • x j = 0 → a • x 0 = 0 := fun j a ha =>
      (hiff 0 a).mpr ((hiff j a).mp ha)
    exact not_isAB5Star_of_iSupIndep (hab P) (x := x) (N := fun j => N (σ j))
      hxspan (hindep.comp hσinj) (hxne 0) hxann
  obtain ⟨n, hn⟩ := hkey
  refine ⟨n, fun m hnm => ?_⟩
  have hUn : U n ≤ P := by
    intro y hy
    have hmem : P.mkQ y ∈ V n := Submodule.mem_map_of_mem hy
    rw [hn, Submodule.mem_bot] at hmem
    rw [← Submodule.ker_mkQ P, LinearMap.mem_ker]
    exact hmem
  have hUm : U m = U n := le_antisymm (hUanti hnm) (hUn.trans (hPU m))
  exact congrArg OrderDual.toDual hUm.symm

end Artinian

/-! ### Lemma 6.28: the right ideals of a dual ring are AB5\* -/

section DualAB5

variable {R : Type u} [Ring R]

theorem mem_rAnn_iff {L : Ideal R} {y : R} : y ∈ rAnn L ↔ L ≤ leftAnnihilator ({y} : Set R) :=
  ⟨fun hy a ha => mem_leftAnnihilator_singleton.mpr (hy a ha),
    fun hL _a ha => mem_leftAnnihilator_singleton.mp (hL ha)⟩

/-- `r` turns arbitrary sums of left ideals into intersections of right ideals. -/
theorem rAnn_iSup {ι : Sort*} (L : ι → Ideal R) : rAnn (⨆ i, L i) = ⨅ i, rAnn (L i) := by
  refine le_antisymm (le_iInf fun i => rAnn_antitone (le_iSup L i)) fun y hy => ?_
  rw [mem_rAnn_iff]
  refine iSup_le fun i => ?_
  exact mem_rAnn_iff.mp ((Submodule.mem_iInf _).mp hy i)

/-- **Nicholson–Yousif, Lemma 6.28**: in a **dual ring** the lattice of right ideals is AB5\*.

`l` and `r` are inclusion-reversing bijections turning intersections into sums (`rAnn_inf`), so
`⋂ᵢ (K + Tᵢ) = ⋂ᵢ r(l K ∩ l Tᵢ) = r(∑ᵢ (l K ∩ l Tᵢ)) = r(l K ∩ ∑ᵢ l Tᵢ) = K + ⋂ᵢ Tᵢ`, the middle
step being modularity for the *directed* family `{l Tᵢ}`. -/
theorem isAB5Star_of_dual (hl : IsLeftDualRing R) (hr : IsRightDualRing R) :
    IsAB5Star Rᵐᵒᵖ R := by
  intro K T hT
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  · have _ : Nonempty ↥T := hTne.to_subtype
    -- the directed family of left annihilators
    have hdir2 : Directed (· ≤ ·) (fun X : ↥T => lAnn (X : Submodule Rᵐᵒᵖ R)) := by
      rintro ⟨X, hX⟩ ⟨Y, hY⟩
      obtain ⟨Z, hZ, hZX, hZY⟩ := hT X hX Y hY
      exact ⟨⟨Z, hZ⟩, lAnn_antitone hZX, lAnn_antitone hZY⟩
    have h1 : (⨅ X ∈ T, (K ⊔ X)) = ⨅ X : ↥T, rAnn (lAnn K ⊓ lAnn (X : Submodule Rᵐᵒᵖ R)) := by
      rw [← iInf_subtype'']
      refine iInf_congr fun X => ?_
      rw [rAnn_inf hl hr, hr K, hr (X : Submodule Rᵐᵒᵖ R)]
    have h2 : (⨅ X : ↥T, rAnn (lAnn K ⊓ lAnn (X : Submodule Rᵐᵒᵖ R)))
        = rAnn (⨆ X : ↥T, (lAnn K ⊓ lAnn (X : Submodule Rᵐᵒᵖ R))) := (rAnn_iSup _).symm
    have h3 : (⨆ X : ↥T, (lAnn K ⊓ lAnn (X : Submodule Rᵐᵒᵖ R)))
        = lAnn K ⊓ ⨆ X : ↥T, lAnn (X : Submodule Rᵐᵒᵖ R) := by
      refine le_antisymm (iSup_le fun X => inf_le_inf_left _
        (le_iSup (fun Y : ↥T => lAnn (Y : Submodule Rᵐᵒᵖ R)) X)) fun a ha => ?_
      have haK : a ∈ lAnn K := (Submodule.mem_inf.mp ha).1
      have hasup : a ∈ ⨆ X : ↥T, lAnn (X : Submodule Rᵐᵒᵖ R) := (Submodule.mem_inf.mp ha).2
      rw [Submodule.mem_iSup_of_directed _ hdir2] at hasup
      obtain ⟨X, hX⟩ := hasup
      exact le_iSup (fun X : ↥T => lAnn K ⊓ lAnn (X : Submodule Rᵐᵒᵖ R)) X ⟨haK, hX⟩
    have h4 : rAnn (lAnn K ⊓ ⨆ X : ↥T, lAnn (X : Submodule Rᵐᵒᵖ R))
        = K ⊔ sInf T := by
      rw [rAnn_inf hl hr, hr K, rAnn_iSup]
      congr 1
      rw [sInf_eq_iInf']
      exact iInf_congr fun X => hr (X : Submodule Rᵐᵒᵖ R)
    rw [h1, h2, h3, h4]

end DualAB5

/-! ### Corollary 6.27 for a left perfect dual ring -/

section Assembly

variable {R : Type u} [Ring R]

/-- **Nicholson–Yousif, Theorem 6.39, (4) ⟹ (1), the chain-condition half**: a *left perfect*
**dual ring** is **right artinian**.

Left perfectness enters twice: through the right T-nilpotency of `J(Rᵐᵒᵖ)` (which makes every
nonzero right `R`-module contain a simple submodule — N&Y Theorem B.32, (2) ⟹ (3)), and through
I-finiteness, which with the quasi-continuity coming from the IN condition gives the finite list
of simple right modules.  Lemma 6.28 supplies the AB5\* condition and `isArtinian_of_isAB5Star`
is Corollary 6.27. -/
theorem isArtinianRing_op_of_dual (hl : IsLeftDualRing R) (hr : IsRightDualRing R)
    (hsplitop : IsAnnSplitRing Rᵐᵒᵖ) (hfinop : OrthogonallyFinite Rᵐᵒᵖ)
    (hcoop : P83.left Rᵐᵒᵖ) [IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ)]
    (hT : NakayamaKasch.IsRightTNilpotent (Ring.jacobson Rᵐᵒᵖ)) : IsArtinianRing Rᵐᵒᵖ := by
  have hab : IsAB5Star Rᵐᵒᵖ Rᵐᵒᵖ :=
    (isAB5Star_of_dual hl hr).of_linearEquiv (unopLinearEquiv R).symm
  exact isArtinian_of_isAB5Star (fun P => hab.quotient P)
    (fun _ _ hL => NakayamaKasch.exists_isSimpleModule_le_of_isRightTNilpotent hT hL)
    (NakayamaKasch.exists_finite_simple_classification hsplitop hfinop hcoop)

end Assembly

end DartLean
