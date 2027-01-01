/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsA

/-!
# The sheets of the frame of a tower, and their monodromy

GENERATED from section 8 of `MLC/Surface.lean` by `notes-review/tests/count/gen_cs.py`: the same
statements and proofs for `Ct.FrameS`,
with `ft F 0 n = F 0 ∘ ⋯ ∘ F (n-1)` in place of `F^n`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw

namespace FrameS
variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} (R : FrameS F x₀ K n)


/-- the critical values of `F 0 ∘ ⋯ ∘ F (n-1)` in the normal form -/
def P : Set ℂ := R.Ψ '' CVS F x₀ n

/-- `g = F 0 ∘ ⋯ ∘ F (n-1)` read in the normal form -/
def G (z : ℂ) : ℂ := R.Ψ (ft F 0 n z)

lemma slit : Slit R.G R.P R.b where
  fin := (finite_CVS F x₀ n).image _
  inj := R.inj
  cov := by
    have := (ft_cov R.dbl n).homeomorph_comp R.Ψ
    have e1 : R.Pᶜ = R.Ψ '' (CVS F x₀ n)ᶜ := (image_compl_eq R.Ψ.bijective).symm
    rw [e1, R.Ψ.image_eq_preimage_symm]; exact this
  mem := R.mem

lemma isOpenMap_G : IsOpenMap R.G := R.Ψ.isOpenMap.comp (ft_isOpenMap R.dbl n)

lemma cont_G : Continuous R.G := R.Ψ.continuous.comp (ft_cont' R.dbl 0 n)

/-- the sheets of `g`: its fiber over the base point -/
abbrev Sheet : Type := R.G ⁻¹' {R.b}

instance : Finite R.Sheet :=
  by
  have h : R.G ⁻¹' {R.b} = ft F 0 n ⁻¹' {R.Ψ.symm R.b} := by
    ext z; simp only [mem_preimage, mem_singleton_iff, G];
    exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  have h2 : (R.G ⁻¹' { R.b }).Finite := h ▸ ft_finite_pre R.dbl (finite_singleton _) n
  exact h2

/-- the monodromy of `g` around its critical value `(F 0 ∘ ⋯ ∘ F k)(x₀ k)` -/
noncomputable def loop (k : ℕ) : Equiv.Perm R.Sheet := R.slit.τ (R.Ψ (ft F 0 (k + 1) (x₀ k)))

/-- the generators over `B_i` -/
noncomputable def gens (i : ZMod p) : Set (Equiv.Perm R.Sheet) :=
  R.loop '' {k | k < n ∧ ((k : ℕ) + 1 : ZMod p) = i}

lemma cv_mem {k : ℕ} (hk : k < n) : R.Ψ (ft F 0 (k + 1) (x₀ k)) ∈ R.P := ⟨_, ⟨k, hk, rfl⟩, rfl⟩

lemma cv_Sq (k : ℕ) : R.Ψ (ft F 0 (k + 1) (x₀ k)) ∈ Sq (R.a ((k : ℕ) + 1)) R.δ := by
  exact R.sub _ (R.crit_ft k)

lemma index {i j : ZMod p} {u v : ℝ} (h : |u - (R.a i).re| < R.δ)
    (h' : |v - (R.a j).re| < R.δ) (huv : u = v) : i = j :=
  by
  subst huv
  by_contra hij
  have h1 := R.sep i j hij
  have h4 := abs_sub_le (R.a i).re u (R.a j).re
  rw [abs_sub_comm (R.a i).re u] at h4; linarith

lemma strip_Sq (i : ZMod p) : ∀ v ∈ R.P, |v.re - (R.a i).re| < R.δ → v ∈ Sq (R.a i) R.δ := by
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ h
  have h1 := R.cv_Sq k
  rwa [← R.index h h1.1 rfl] at h1

/-- a base point in `B_i` -/
noncomputable def c (i : ZMod p) : ℂ := (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).2.some

lemma c_mem (i : ZMod p) : R.c i ∈ Sq (R.a i) R.δ ∩ Om R.P :=
  (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).2.some_mem

/-- the point of the sheet `x` over the base point of `B_i` -/
noncomputable def pt (i : ZMod p) (x : R.Sheet) : ℂ := R.slit.s x (R.c i)

lemma G_pt (i : ZMod p) (x : R.Sheet) : R.G (R.pt i x) = R.c i := R.slit.s_right x (R.c_mem i).2

lemma mem_W {i : ZMod p} {z : ℂ} : ft F 0 n z ∈ R.W i ↔ R.G z ∈ Sq (R.a i) R.δ := Iff.rfl

lemma pt_mem (i : ZMod p) (x : R.Sheet) : ft F 0 n (R.pt i x) ∈ R.W i := by
  rw [mem_W, G_pt]; exact (R.c_mem i).1

/-- the component of `z` -/
noncomputable def disk (i : ZMod p) (z : ℂ) (hz : ft F 0 n z ∈ R.W i) : R.Disk :=
  ⟨(i, connectedComponentIn (ft F 0 n ⁻¹' R.W i) z), z, hz, rfl⟩

lemma disk_eq {i : ZMod p} {z w : ℂ} (hz : ft F 0 n z ∈ R.W i) (hw : ft F 0 n w ∈ R.W i) :
    R.disk i z hz = R.disk i w hw ↔ w ∈ connectedComponentIn (ft F 0 n ⁻¹' R.W i) z :=
  by
  constructor
  · intro h
    have h1 :
      connectedComponentIn (ft F 0 n ⁻¹' R.W i) z =
        connectedComponentIn (ft F 0 n ⁻¹' R.W i) w :=
      congrArg (fun q : R.Disk => q.val.2) h
    rw [h1]; exact mem_connectedComponentIn hw
  · exact fun h => Subtype.ext (congrArg (Prod.mk i) (connectedComponentIn_eq h))

/-- the disk over `B_i` that contains the sheet `x` -/
noncomputable def dk (i : ZMod p) (x : R.Sheet) : R.Disk := R.disk i (R.pt i x) (R.pt_mem i x)

/-- a set of sheets that is preserved by the generators is preserved by the group -/
lemma orbit_iff (T : Set (Equiv.Perm R.Sheet)) (x : R.Sheet) {t : Equiv.Perm R.Sheet}
    (ht : t ∈ T) (y : R.Sheet) :
    y ∈ MulAction.orbit (Subgroup.closure T) x ↔
      t y ∈ MulAction.orbit (Subgroup.closure T) x :=
  by
  have h1 :
    MulAction.orbit (Subgroup.closure T) (t y) = MulAction.orbit (Subgroup.closure T) y :=
    MulAction.orbit_eq_iff.2 ⟨⟨t, Subgroup.subset_closure ht⟩, rfl⟩
  rw [MulAction.mem_orbit_symm, MulAction.mem_orbit_symm (a₂ := x), h1]

/-- **Disks over `B_i` are the orbits of the local monodromy group.** -/
theorem dk_eq (i : ZMod p) (x y : R.Sheet) :
    R.dk i x = R.dk i y ↔ y ∈ MulAction.orbit (Subgroup.closure (R.gens i)) x :=
  by
  constructor
  · intro h
    have h1 := (R.disk_eq _ _).1 h
    set D := connectedComponentIn (ft F 0 n ⁻¹' R.W i) (R.pt i x)
    have hD := R.lev R.nbds i n (R.pt i x) (R.pt_mem i x)
    have hf : (R.G ⁻¹' R.P).Finite :=
      by
      have : R.G ⁻¹' R.P = ft F 0 n ⁻¹' CVS F x₀ n := by
        ext z; simp only [mem_preimage, G, P, mem_image, R.Ψ.injective.eq_iff, exists_eq_right]
      rw [this]; exact ft_finite_pre R.dbl (finite_CVS F x₀ n) n
    have hC := isPreconnected_sdiff_finite hD.1.isOpen hD.1.conn.isPreconnected hf
    have hm : ∀ x, R.pt i x ∈ D → R.pt i x ∈ D \ R.G ⁻¹' R.P := fun x hx =>
      ⟨hx, fun h => by rw [mem_preimage, G_pt] at h; exact Om_sub (R.c_mem i).2 h⟩
    refine
      R.slit.stays hC (fun e he => he.2) ?_ (R.c_mem i).2 (R.c_mem i).2
        (hm x (mem_connectedComponentIn (R.pt_mem i x))) (hm y h1)
        (MulAction.mem_orbit_self x)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ ⟨e, he, -, h2⟩ z
    refine R.orbit_iff (R.gens i) _ (mem_image_of_mem _ ⟨hk, ?_⟩) z
    have h3 : R.G e ∈ Sq (R.a i) R.δ :=
      (connectedComponentIn_subset _ _ he.1 : e ∈ ft F 0 n ⁻¹' R.W i)
    have h4 := (R.cv_Sq k).1
    rw [← h2] at h4
    exact R.index h4 h3.1 rfl
  · rintro ⟨⟨h, hh⟩, rfl⟩
    change R.dk i x = R.dk i (h x)
    induction hh using Subgroup.closure_induction generalizing x with
    | mem h hh =>
      obtain ⟨k, ⟨hk, rfl⟩, rfl⟩ := hh
      obtain ⟨C, h1, h2, h3, h4⟩ :=
        R.slit.joined (isOpen_Sq _ _) (convex_Sq _ _)
          (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq _)).1 (R.cv_mem hk) (R.cv_Sq k)
          (R.c_mem _) x
      exact
        (R.disk_eq _ _).2 (h1.subset_connectedComponentIn h3 (fun e he => (h2 e he).1) h4)
    | one => rfl
    | mul g h _ _ h1 h2 => rw [h2 x]; exact h1 (h x)
    | inv g _ h1 =>
      have h2 := h1 (g⁻¹ x)
      rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at h2
      exact h2.symm

/-- Every disk contains a sheet. -/
theorem dk_surj (Y : R.Disk) : ∃ x, R.dk Y.val.1 x = Y :=
  by
  obtain ⟨⟨i, D⟩, z, hz, h⟩ := Y
  simp only at hz h
  subst h
  have hD := (R.lev R.nbds i n z hz).1
  obtain ⟨w, ⟨e, he, hew⟩, hw⟩ :=
    (dense_Om R.slit.fin).inter_open_nonempty _ (R.isOpenMap_G _ hD.isOpen)
      (hD.conn.nonempty.image _)
  subst hew
  obtain ⟨x, hx⟩ := R.slit.exists_label hw
  have heW : R.G e ∈ Sq (R.a i) R.δ :=
    (connectedComponentIn_subset _ _ he : e ∈ ft F 0 n ⁻¹' R.W i)
  have h1 : IsPreconnected (R.slit.s x '' (Sq (R.a i) R.δ ∩ Om R.P)) :=
    (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).1.image _
      ((R.slit.s_cont x).mono inter_subset_right)
  have h2 :=
    h1.subset_connectedComponentIn (F := ft F 0 n ⁻¹' R.W i) (x := e) ⟨R.G e, ⟨heW, hw⟩, hx⟩
      (by
        rintro _ ⟨u, hu, rfl⟩
        change R.G _ ∈ Sq (R.a i) R.δ
        rw [R.slit.s_right x hu.2]; exact hu.1)
      ⟨R.c i, R.c_mem i, rfl⟩
  rw [← connectedComponentIn_eq he] at h2
  exact ⟨x, ((R.disk_eq hz (R.pt_mem i x)).2 h2).symm⟩

/-- **`U_n` is connected**: the monodromy group is transitive. -/
theorem trans (x y : R.Sheet) : ∃ h ∈ Subgroup.closure (R.loop '' {k | k < n}), h x = y :=
  by
  have hf : (R.G ⁻¹' R.P).Finite :=
    by
    have : R.G ⁻¹' R.P = ft F 0 n ⁻¹' CVS F x₀ n := by
      ext z; simp only [mem_preimage, G, P, mem_image, R.Ψ.injective.eq_iff, exists_eq_right]
    rw [this]; exact ft_finite_pre R.dbl (finite_CVS F x₀ n) n
  have hC := isPreconnected_sdiff_finite isOpen_univ isPreconnected_univ hf
  have hm : ∀ x : R.Sheet, R.slit.s x R.b ∈ univ \ R.G ⁻¹' R.P := fun x =>
    ⟨mem_univ _, fun h => by
      rw [mem_preimage, R.slit.s_right x R.mem] at h
      exact Om_sub R.mem h⟩
  have h :=
    R.slit.stays hC (fun e he => he.2) (O :=
      MulAction.orbit (Subgroup.closure (R.loop '' {k | k < n})) x) ?_ R.mem R.mem (hm x)
      (hm y) (MulAction.mem_orbit_self x)
  · obtain ⟨⟨h, hh⟩, h1⟩ := h; exact ⟨h, hh, h1⟩
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ - z
    exact R.orbit_iff (R.loop '' {k | k < n}) _ (mem_image_of_mem _ hk) z

end FrameS
end MLC.Ct
