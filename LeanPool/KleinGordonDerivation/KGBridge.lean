/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon001RootAction
public import LeanPool.LatticeDiracDerivation.Core.Stationarity

/-! # Independent variation of the periodic C19 action in real coordinates -/

@[expose] public section

namespace KGBridge
noncomputable section
open LeanEinstein.V37Substrate LeanEinstein.Stage1

/-- Klein-Gordon cell with real coordinate pairs. -/
abbrev CellR := KleinGordonFormal.Cell ℝ

/-- Three-component vector of real coordinate pairs. -/
abbrev Vec := KleinGordonFormal.C3 ℝ

/-- Interpret a real coordinate pair as a complex number. -/
def asC (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

/-- Interpret the three coordinate pairs as a complex vector. -/
def vec (u : Vec) : C3 := ![asC u.a, asC u.b, asC u.c]

theorem norm_eq (u : Vec) : density (vec u) = KleinGordonFormal.rho u := by
  simp [density,Fin.sum_univ_three,vec,asC,Complex.normSq_apply,
    KleinGordonFormal.rho,KleinGordonFormal.pairNorm,KleinGordonFormal.square]

theorem sub_eq (u v : Vec) :
    difference (vec u) (vec v) = vec (v.sub u) := by
  funext j
  fin_cases j <;> rfl

/-- Signed permutation from exterior coordinates to cross-product coordinates. -/
def orient (x : C3) : C3 := ![x 2, -x 1, x 0]

theorem wedge_eq (u v : Vec) :
    wedge (vec u) (vec v) = orient (vec (KleinGordonFormal.cross u v)) := by
  funext j
  apply Complex.ext <;> fin_cases j <;>
    simp [wedge,vec,orient,asC,KleinGordonFormal.cross,KleinGordonFormal.cmul,
      KleinGordonFormal.csub]

theorem area_eq (u v : C3) :
    density (difference (orient u) (orient v)) = density (difference u v) := by
  simp [density,Fin.sum_univ_three,difference,orient,Complex.normSq_apply]
  ring

/-- Displacement and weight assigned to a directed neighbor. -/
def step (n : C19Neighbor) : KleinGordonFormal.Bond :=
  ⟨(c19Coord 0 n,c19Coord 1 n,c19Coord 2 n),if n.val < 6 then 2 else 1⟩

theorem neighbors : KleinGordonFormal.directedBonds.Perm (List.ofFn step) := by decide

theorem weight (n : C19Neighbor) : ((step n).weight : ℝ) = c19Weight n := by
  unfold step c19Weight LeanDirac.c19Weight
  split <;> norm_num

theorem local_eq (u : CellR) :
    KleinGordonFormal.onsite (RingHom.id ℝ) u = onsite (vec u.psi) (vec u.chi) := by
  simp only [KleinGordonFormal.onsite,onsite,norm_eq,radialWell,KleinGordonFormal.square,
    KleinGordonFormal.chi0,chi0,RingHom.id_apply]
  ring

theorem bond_eq (n : C19Neighbor) (u v : CellR) :
    KleinGordonFormal.bondEnergy (RingHom.id ℝ) (step n) u v +
    KleinGordonFormal.chiSpringEnergy (RingHom.id ℝ) (step n) u v =
    bond n (vec u.psi) (vec u.chi) (vec v.psi) (vec v.chi) := by
  simp only [KleinGordonFormal.bondEnergy,KleinGordonFormal.chiSpringEnergy,bond,
    wedge_eq,area_eq,sub_eq,norm_eq,KleinGordonFormal.square,weight,
    KleinGordonFormal.chi0,chi0,RingHom.id_apply]
  ring

variable {S : Type}

/-- Write the cell configuration in the shared complex state type. -/
def state (q : S → CellR) : State S := ⟨fun i => vec (q i).psi, fun i => vec (q i).chi⟩

theorem star_eq (g : C19Lattice S) (q : S → CellR) (i : S)
    (w : KleinGordonFormal.Field ℝ) (x : KleinGordonFormal.Site)
    (matchBonds : ∀ n, w (KleinGordonFormal.shift x (step n)) = q (g.neighbor i n))
    (u : CellR) :
    KleinGordonFormal.incidentPotential (RingHom.id ℝ) w x u =
    incidentPotential g (state q) i (vec u.psi) (vec u.chi) := by
  unfold KleinGordonFormal.incidentPotential incidentPotential
  rw [local_eq]
  apply congrArg (onsite (vec u.psi) (vec u.chi) + ·)
  refine Eq.trans (List.Perm.sum_eq (neighbors.map _)) ?_
  rw [List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Function.comp_apply,matchBonds,state,bond_reciprocal,
    KleinGordonFormal.bondEnergy_swap (RingHom.id ℝ) _ _ u,
    KleinGordonFormal.chiSpringEnergy_swap (RingHom.id ℝ) _ _ u]
  linear_combination 2 * bond_eq n u (q (g.neighbor i n))

variable [Fintype S] [DecidableEq S]

/-- Bond contribution evaluated on two real-coordinate cells. -/
def link (n : C19Neighbor) (u v : CellR) := bond n (vec u.psi) (vec u.chi) (vec v.psi) (vec v.chi)

/-- Replace a single cell and keep the rest of the field fixed. -/
def replaceAt (q : S → CellR) (i : S) (u : CellR) := fun j => if j=i then u else q j

private theorem reverse_involutive (n : C19Neighbor) : c19Reverse (c19Reverse n) = n := by
  fin_cases n <;> rfl

private theorem revSum (f : C19Neighbor → ℝ) :
    (∑ n, f (c19Reverse n)) = ∑ n, f n := by
  let rev : C19Neighbor ≃ C19Neighbor :=
    ⟨c19Reverse,c19Reverse,reverse_involutive,reverse_involutive⟩
  exact Equiv.sum_comp rev f

private theorem directedSum (g : C19Lattice S) (i : S)
    (U V : S → C19Neighbor → ℝ) (D : C19Neighbor → ℝ)
    (one : ∀ n j, U j n - V j n = (if j = i then D n else 0) +
      (if j = g.neighbor i (c19Reverse n) then D (c19Reverse n) else 0)) :
    (∑ e : C19Edge S, U e.1 e.2) - (∑ e : C19Edge S, V e.1 e.2) = ∑ n, (D n + D n) := by
  rw [← Finset.sum_sub_distrib,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [one,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact congrArg ((∑ n, D n) + ·) (revSum D)

/-- Group all changes with source i and all changes with target i. Multiple
directions may land at the same neighbor, but none may be a self-loop. -/
theorem global_delta (g : C19Lattice S) (q : S → CellR) (i : S)
    (loopless : ∀ n, g.neighbor i n ≠ i) (u : CellR) :
    potential g (state (replaceAt q i u)) - potential g (state q) =
      incidentPotential g (state q) i (vec u.psi) (vec u.chi) -
      incidentPotential g (state q) i (vec (q i).psi) (vec (q i).chi) := by
  let p := replaceAt q i u
  let D (n : C19Neighbor) := link n u (q (g.neighbor i n)) -
    link n (q i) (q (g.neighbor i n))
  have one (n : C19Neighbor) (j : S) :
      link n (p j) (p (g.neighbor j n)) - link n (q j) (q (g.neighbor j n)) =
      (if j = i then D n else 0) +
      (if j = g.neighbor i (c19Reverse n) then D (c19Reverse n) else 0) := by
    by_cases h : j = i
    · subst j
      simp [p,replaceAt,loopless,Ne.symm (loopless (c19Reverse n)),D]
    by_cases h' : j = g.neighbor i (c19Reverse n)
    · have hi : g.neighbor j n = i := by
        rw [h']
        simpa only [reverse_involutive] using g.neighbor_reverse i (c19Reverse n)
      simp only [p,replaceAt,h,hi,ite_true,ite_false,zero_add,D,link,bond_reciprocal]
      rw [ite_eq_left h',h']
    · have hi : g.neighbor j n ≠ i := by
        intro hj
        apply h'
        rw [← hj,g.neighbor_reverse]
      simp [p,replaceAt,h,h',hi]
  have bonds : (∑ e : C19Edge S, link e.2 (p e.1) (p (g.neighbor e.1 e.2))) -
      (∑ e : C19Edge S, link e.2 (q e.1) (q (g.neighbor e.1 e.2))) =
      ∑ n, (D n + D n) := by
    exact directedSum g i (fun j n => link n (p j) (p (g.neighbor j n)))
      (fun j n => link n (q j) (q (g.neighbor j n))) D one
  let W (v : CellR) := onsite (vec v.psi) (vec v.chi)
  have localChange : (∑ j, W (p j)) - (∑ j, W (q j)) = W u - W (q i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [p,replaceAt]
    · intro j _ h
      simp [p,replaceAt,h]
    · simp
  rw [potential_split,potential_split,add_sub_add_comm]
  unfold incidentPotential
  conv_rhs => rw [add_sub_add_comm]
  apply congrArg₂ (· + ·)
  · exact localChange
  · refine bonds.trans ?_
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [D,link,state,bond_reciprocal]
    ring

theorem finite_variation (g : C19Lattice S) (q : S → CellR) (i : S)
    (loopless : ∀ n, g.neighbor i n ≠ i)
    (w : KleinGordonFormal.Field ℝ) (x : KleinGordonFormal.Site)
    (center : w x = q i)
    (matchBonds : ∀ n, w (KleinGordonFormal.shift x (step n)) = q (g.neighbor i n))
    (test : CellR) :
    HasDerivAt (fun t => potential g (state (replaceAt q i
      (KleinGordonFormal.affineCell (q i) test t))))
      (KleinGordonFormal.potentialVariation w x test) 0 := by
  have h := KleinGordonFormal.actual_real_variation w x test
  rw [center] at h
  convert (h.sub_const (KleinGordonFormal.incidentPotential (RingHom.id ℝ) w x (q i))).add_const
    (potential g (state q)) using 1
  funext t
  simp only [star_eq g q i w x matchBonds]
  exact (sub_eq_iff_eq_add.mp (global_delta g q i loopless _))

/-- Reduce the three integer site coordinates modulo the period. -/
def point (L : ℕ) (x : KleinGordonFormal.Site) : PeriodicCubicSite L :=
  ![(x.1 : ZMod L), (x.2.1 : ZMod L), (x.2.2 : ZMod L)]

theorem periodic_variation (L : ℕ) [NeZero L] [Nontrivial (ZMod L)]
    (q : PeriodicCubicSite L → CellR) (x : KleinGordonFormal.Site) (test : CellR) :
    HasDerivAt (fun t => potential (periodicC19Geometry L) (state (replaceAt q (point L x)
      (KleinGordonFormal.affineCell (q (point L x)) test t))))
      (KleinGordonFormal.potentialVariation (fun y => q (point L y)) x test) 0 := by
  refine finite_variation (periodicC19Geometry L) q (point L x) ?_
    (fun y => q (point L y)) x rfl ?_ test
  · intro n h
    have axis (j : Fin 3) := congrFun h j
    simp only [periodicC19Geometry, periodicC19Neighbor,
      LeanDirac.periodicC19Neighbor, add_eq_left] at axis
    have existsAxis : ∀ d : C19Neighbor, ∃ j, c19Coord j d = 1 ∨ c19Coord j d = -1 := by decide
    obtain ⟨j,hj⟩ := existsAxis n
    rcases hj with h1 | h1 <;>
      simpa [← show c19Coord j n = LeanDirac.c19Coord j n from rfl, h1] using axis j
  · intro n
    apply congrArg q
    funext j
    fin_cases j <;> simp [point,step,KleinGordonFormal.shift,periodicC19Geometry,
      periodicC19Neighbor, LeanDirac.periodicC19Neighbor, c19Coord]

end
end KGBridge
