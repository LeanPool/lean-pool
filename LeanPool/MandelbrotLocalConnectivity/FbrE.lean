/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FbrB

/-! # The motion of finitely many rays over a connected set of parameters

`graph_motion` is `Fib.graph_motion` with another hypothesis: `N` is a connected subset of `M`,
and for each parameter of `N` the rays of `Θ` land at points whose orbits end in repelling cycles
and avoid `0` (`LandRep`). There, `N` is in `M_rep`, the set of the parameters all of whose cycles
repel. The proof is the same.
`stay`: if the `i`-th point of the critical orbit is on none of the graphs over `N`, its position
with respect to the graph is constant on `N`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Fbr
open MLC.Thurston (z)
open MLC.Pseudo (Rays Lands withEnd withEnd_zero withEnd_ne graph contin_unique
  separated_const closure_comp f_iter_diff)
open MLC.Fib (piece orbit_ne_ray)

variable {R : ℂ → ℝ → ℝ → ℂ} {N : Set ℂ} {Θ : Finset ℝ} {L K : ℕ} {c w : ℂ}

/-- the rays of `Θ` land at points whose orbits end in repelling cycles and avoid `0` -/
def LandRep (R : ℂ → ℝ → ℝ → ℂ) (L K : ℕ) (Θ : Finset ℝ) (c : ℂ) : Prop :=
  ∀ θ ∈ Θ,
    ∃ w,
      Lands R c θ w ∧
        (∀ i, (f c)^[i] w ≠ 0) ∧
          (f c)^[L + K] w = (f c)^[L] w ∧ 1 < ‖deriv (f c)^[K] ((f c)^[L] w)‖

lemma land_all (hK : 0 < K) (h3 : (f c)^[L + K] w = (f c)^[L] w)
    (h4 : 1 < ‖deriv (f c)^[K] ((f c)^[L] w)‖) :
    ∀ L' ≥ L,
      ∀ m > 0,
        (f c)^[L' + K * m] w = (f c)^[L'] w ∧ 1 < ‖deriv (f c)^[K * m] ((f c)^[L'] w)‖ :=
  fun L' hL' m hm => by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hL'
  have h5 : (f c)^[K] ((f c)^[L] w) = (f c)^[L] w := by
    rw [← Function.iterate_add_apply, add_comm]; exact h3
  have h6 : (f c)^[K] ((f c)^[d + L] w) = (f c)^[d + L] w := by
    rw [Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm K d,
      Function.iterate_add_apply, h5]
  refine ⟨?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed h6]
  · rw [RootP.mult_pow h6, norm_pow, Function.iterate_add_apply, deriv_shift hK h5]
    exact one_lt_pow₀ h4 hm.ne'

/-- The motion of the graph over a connected subset `N` of `M`. -/
theorem graph_motion (hN : IsPreconnected N) (hNM : N ⊆ M) (hR : Rays R) (hK : 0 < K)
    (hΘ : ∀ θ ∈ Θ, ∃ n : ℤ, 2 ^ (L + K) * θ = 2 ^ L * θ + n)
    (hW : ∀ c ∈ N, LandRep R L K Θ c) :
    ∃ (𝒢 : Type) (_ : TopologicalSpace 𝒢) (_ : CompactSpace 𝒢) (Φ : N × 𝒢 → ℂ),
      Continuous Φ ∧
        (∀ s s' x y, Φ (s, x) = Φ (s, y) → Φ (s', x) = Φ (s', y)) ∧
          ∀ s : N, (range fun x => Φ (s, x)) = graph R Θ s :=
  Pseudo.graph_motion_of hN hNM hR (l := fun _ => L) (k := fun _ => K)
    (fun θ h => ⟨hK, hΘ θ h⟩) fun θ h c =>
    let ⟨w, h1, h2, h3, h4⟩ := hW c c.property θ h;
    ⟨w, h1, h2, land_all hK h3 h4⟩

/-- the point of potential `1/2` on the ray `s` is not on the graph -/
lemma base_notMem (hR : Rays R) (hc : c ∈ M) {s : ℝ} (hs : ∀ θ ∈ Θ, ∀ n : ℤ, s ≠ θ + n)
    (hW : ∀ θ ∈ Θ, ∃ w, Lands R c θ w ∧ w ∈ Prim.fill c) : R c s (1 / 2) ∉ graph R Θ c :=
  by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  rintro (⟨θ, h⟩ | ⟨θ, h, ⟨t, h1, -, h3⟩ | h1⟩)
  · have := ((hR.inj c hc _ _ _ _ h2 one_pos).1 h).1; norm_num at this
  · obtain ⟨-, n, hn⟩ := (hR.inj c hc _ _ _ _ h1 h2).1 h3.symm
    exact hs θ h n hn
  · obtain ⟨w, h3, h4⟩ := hW θ h
    have h5 : R c s (1 / 2) = w := tendsto_nhds_unique h1 h3
    refine hR.esc c hc s _ h2 ?_
    rw [h5]; exact h4

/--
**The position of a point of the critical orbit is constant on `N`**, if it is on none of the
graphs.
-/
theorem stay (hN : IsPreconnected N) (hNM : N ⊆ M) (hR : Rays R) (hK : 0 < K)
    (hΘ : ∀ θ ∈ Θ, ∃ n : ℤ, 2 ^ (L + K) * θ = 2 ^ L * θ + n)
    (hW : ∀ c ∈ N, LandRep R L K Θ c)
    (hF : ∀ c ∈ N, ∀ θ ∈ Θ, ∃ w, Lands R c θ w ∧ w ∈ Prim.fill c) {s : ℝ}
    (hs : ∀ θ ∈ Θ, ∀ n : ℤ, s ≠ θ + n) {i : ℕ} (hi : ∀ x ∈ N, z x i ∉ graph R Θ x) {c y : ℂ}
    (hc : c ∈ N) (hy : y ∈ N) (h : z c i ∈ closure (piece R Θ s c)) :
    z y i ∈ closure (piece R Θ s y) :=
  by
  have : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 hN
  obtain ⟨𝒢, _, _, Ψ, h1, h2, h3⟩ := graph_motion hN hNM hR hK hΘ hW
  refine subset_closure ?_
  by_contra hcon
  have hin : ∀ (s' : N) x, Ψ (s', x) ∈ graph R Θ s' := fun s' x => h3 s' ▸ mem_range_self x
  have :=
    separated_const h1 h2 (u := fun s' : N => R s' s (1 / 2)) (v := fun s' : N => z s' i)
      (hR.cont.comp_continuous (f := fun s' : N => ((s' : ℂ), s, (1 / 2 : ℝ))) (by fun_prop)
        fun s' => ⟨hNM s'.property, mem_univ _, show (0 : ℝ) < 1 / 2 by norm_num⟩)
      ((MLC.Thurston.continuous_z i).comp continuous_subtypeVal)
      (fun s' x hx => base_notMem hR (hNM s'.property) hs (hF s' s'.property) (hx ▸ hin s' x))
      (fun s' x hx => hi s' s'.property (hx ▸ hin s' x)) (s₀ := ⟨y, hy⟩) (by rw [h3]; exact hcon)
      ⟨c, hc⟩
  rw [h3] at this
  have hcl : IsClosed (graph R Θ c) := by
    rw [← h3 ⟨c, hc⟩]; exact (isCompact_range (h1.comp (by fun_prop))).isClosed
  exact ((closure_comp hcl _ h).resolve_right (hi c hc) |> this)

end MLC.Fbr
