/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Radiation

/-! Radial test for a material medium on the infinite lattice. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Stage1Native Stage1Native.SharedAction
open FlatClock (incident)

/-- Exterior area of the site fields. -/
def areaField (s : State CubicSite) (i : CubicSite) := wedge (s.chi i) (s.psi i)

/-- Pair the area response with a test variation. -/
def areaLoad (s : State CubicSite) (i : CubicSite) :=
  c3RealPair (fun j => scalarC19Laplacian infiniteGeometry (fun l => areaField s l j) i)
    (areaField s i)

/-- Exact radial departure from spring evolution, with both fields live. -/
theorem radial_response {h : ℝ} {q : ℕ → State CubicSite} (free : Stage1.FreelyEvolves h q)
    (n : ℕ) (i : CubicSite) :
    let s := q (n + 1)
    let v := s.chi i
    c3RealPair (fun j => (q (n+2)).chi i j - 2*v j + (q n).chi i j) v +
      h^2 * chiSpatialIncidentVariation infiniteGeometry s.chi i v =
      -h^2 * (density (s.psi i) * density v + 2/361 * areaLoad s i +
        3*(density v-361)^5/19^8 * density v) := by
  intro s v
  have he := free n
  rw [← show incident 19 = Stage1.incidentPotential infiniteGeometry from
    funext fun a => funext fun l => funext fun p => funext fun c =>
      Stage1.incident_is_native a l p c] at he
  obtain ⟨g,hg,hbal⟩ := he i c3Zero v
  have hd := v37_site_slope 19 s i c3Zero v
  dsimp only at hd
  have well := (((density_line_hasDerivAt (s.chi i) v).sub_const (19^2)).pow 6).div_const (4*19^8)
  have line : c3Line (s.chi i) v 0 = s.chi i := by
    funext j
    simp [c3Line, LeanDirac.c3Line, LeanDirac.c3Add, LeanDirac.c3ScaleReal]
  rw [line] at well
  have wz (c : C3) : wedge c c3Zero = c3Zero := by
    funext j; fin_cases j <;> simp [wedge, c3Zero, LeanDirac.c3Zero]
  have zp (a : C3) : c3RealPair a c3Zero = 0 := by
    simp [c3RealPair, LeanDirac.c3RealPair, c3Zero, LeanDirac.c3Zero]
  have grad : HasDerivAt (fun t => incident 19 s i (c3Line (s.psi i) c3Zero t)
      (c3Line (s.chi i) v t))
      (density (s.psi i) * density v + 2/361 * areaLoad s i +
       chiSpatialIncidentVariation infiniteGeometry s.chi i v +
       6 * (density v - 361)^5 * (2 * density v) / (4*19^8)) 0 := by
    convert hd.fun_add well using 1 <;>
      norm_num [incident,FlatClock.well,v,areaLoad,areaField,c3_real_pair_self,zp,wz]
  change c3RealPair (fun j => (q (n+2)).psi i j - 2*s.psi i j + (q n).psi i j) c3Zero +
    1*c3RealPair (fun j => (q (n+2)).chi i j - 2*v j + (q n).chi i j) v + h^2*g = 0 at hbal
  rw [zp,← grad.unique hg] at hbal
  linear_combination hbal

private theorem nonnegative (v : C3) : 0 ≤ density v :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

private theorem area_bound (c p : C3) : density (wedge c p) ≤ density c * density p := by
  have id : density (wedge c p) + Complex.normSq (c3Inner c p) = density c * density p := by
    simp [density,c3Inner,wedge,Fin.sum_univ_three,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im]
    ring
  exact id ▸ le_add_of_nonneg_right (Complex.normSq_nonneg _)

private theorem pair_bound (b a : C3) : -density b ≤ c3RealPair (difference b a) a := by
  have id : 2*c3RealPair (difference b a) a =
      density a - density b + density (difference b a) := by
    simp [c3RealPair, LeanDirac.c3RealPair, density, difference, Fin.sum_univ_three,
      Complex.normSq_apply,
      Complex.mul_re]
    ring
  linarith [nonnegative a, nonnegative b, nonnegative (difference b a)]

private theorem load_bound (s : State CubicSite) (i : CubicSite)
    (radius : ∀ l, density (s.chi l) = 361) (M : ℝ)
    (hi : ∀ l, density (s.psi l) ≤ M) :
    -(24 * 361 * M) ≤ areaLoad s i := by
  have weight : ∑ n : C19Neighbor, c19Weight n = 24 := by
    norm_num [c19Weight, LeanDirac.c19Weight, C19Neighbor,Fin.sum_univ_succ]
  have expand : areaLoad s i =
      ∑ n : C19Neighbor, c19Weight n * c3RealPair
        (difference (areaField s (infiniteGeometry.neighbor i n))
          (areaField s i)) (areaField s i) := by
    simp only [areaLoad,c3RealPair, LeanDirac.c3RealPair,scalarC19Laplacian,
      Finset.sum_mul,Complex.re_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro j _
    simp [difference, Complex.mul_re, Complex.mul_im]
    ring
  rw [expand,show -(24*361*M) = ∑ n : C19Neighbor, c19Weight n * (-(361*M)) by
    rw [← Finset.sum_mul,weight]; ring]
  apply Finset.sum_le_sum
  intro n _
  apply mul_le_mul_of_nonneg_left _ (c19_weight_positive n).le
  refine le_trans (neg_le_neg ?_) (pair_bound _ _)
  let l := infiniteGeometry.neighbor i n
  have hh := area_bound (s.chi l) (s.psi l)
  rw [radius] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hi l) (by norm_num))

/-- On the entire infinite lattice a bounded material field cannot be hidden
under the same complete chi history as a vacuum carrier. Only three chi layers
are needed. Equality of transverse optical readouts alone does not suffice. -/
theorem unchanged_carrier {k : V} (m : Mode k) (e : ℝ)
    {q : ℕ → State CubicSite} (free : Stage1.FreelyEvolves tick q) (n : ℕ)
    (before : (q n).chi = (history m e n).chi)
    (now : (q (n + 1)).chi = (history m e (n + 1)).chi)
    (after : (q (n + 2)).chi = (history m e (n + 2)).chi)
    (cap : ℝ) (bounded : ∀ i, density ((q (n + 1)).psi i) ≤ cap) :
    ∀ i, (q (n + 1)).psi i = c3Zero := by
  let s := q (n+1)
  have radius (i) : density (s.chi i) = 361 := by
    unfold s
    rw [now]
    exact carrier_density m _
  have balance (i) : density (s.psi i)*361 + 2/361 * areaLoad s i = 0 := by
    have sec : (fun j => (q (n+2)).chi i j - 2*(q (n+1)).chi i j + (q n).chi i j) =
        c3ScaleReal (-(2*tick^2))
          (fun j => scalarC19Laplacian infiniteGeometry (fun l => s.chi l j) i) := by
      unfold s
      rw [before,now,after]
      exact funext (recurrence m e n i)
    have b := radial_response free n i
    dsimp only at b
    rw [sec,c3_real_pair_scale_left,spring_empty_force_pair,radius i,
      show tick = (1/19 : ℝ) from rfl] at b
    linear_combination 361 * b
  let A := Set.range (fun i => density (s.psi i))
  let M := sSup A
  have ub : BddAbove A := ⟨cap,by rintro _ ⟨i,rfl⟩; exact bounded i⟩
  have hi (i) : density (s.psi i) ≤ M := le_csSup ub ⟨i,rfl⟩
  have hm : M ≤ M/2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    have h0 := nonnegative (s.psi i)
    linarith only [balance i,load_bound s i radius M hi,h0]
  intro i
  funext j
  have hj : Complex.normSq (s.psi i j) ≤ density (s.psi i) :=
    Finset.single_le_sum (f := fun k => Complex.normSq (s.psi i k))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith [hi i]) (Complex.normSq_nonneg _))

end
end LeanEinstein.Wave
