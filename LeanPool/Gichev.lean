/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Minimum
public import LeanPool.Gichev.Extension.CircleIff
public import LeanPool.Gichev.Extension.CxTable
public import LeanPool.Gichev.Extension.ExampleTwelve
public import LeanPool.Gichev.Extension.FullList
public import LeanPool.Gichev.Extension.GermSign
public import LeanPool.Gichev.Extension.Inequivalent
public import LeanPool.Gichev.Extension.MetricIndex
public import LeanPool.Gichev.Extension.ProjectiveGCD
public import LeanPool.Gichev.Extension.Saturation
public import LeanPool.Gichev.Extension.SingleMode
public import LeanPool.Gichev.Extension.SurfSpectrum
public import LeanPool.Gichev.Extension.TwoCones

/-!
# Counting common zeros of spherical harmonics

Source: url:https://hexagonmath.org/2701.01024v2
Authors: Artur Arslanov
Status: verified
Main declarations: `ForgetDB.Harmonics.Signed.Gichev.gichev_complete`,
  `ForgetDB.Harmonics.Signed.Gichev.sphere_gcd`,
  `ForgetDB.Harmonics.Signed.Gichev.sphere_gcd_signature`,
  `ForgetDB.Harmonics.Signed.Gichev.sphere_coprime_count`,
  `ForgetDB.Harmonics.Signed.Gichev.winding_gcd`,
  `ForgetDB.Harmonics.Signed.Gichev.sphere_gcd_sharp`,
  `ForgetDB.Harmonics.Signed.Gichev.sharp_orders`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.shared_spectrum`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.separate_restriction`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.separate_unique`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.all_planar_indices`, `Conic.not_circles`,
  `ForgetDB.Harmonics.Signed.Gichev.line_count`, `ForgetDB.Harmonics.Signed.Gichev.branches_order`,
  `ForgetDB.Harmonics.Signed.Gichev.sphere_minimum`,
  `ForgetDB.Harmonics.Signed.Gichev.signed_bound`,
  `ForgetDB.Harmonics.Signed.Gichev.ELK.elk_formula`,
  `ForgetDB.Harmonics.Signed.Gichev.ELK.moment_signature`,
  `ForgetDB.Harmonics.Signed.Gichev.two_zeros_iff`, `sphere_two_distinct`,
  `SplitRoots.sphere_table`, `Extremal.sphere_min`, `OddZero.odd_zero`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.crossing`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.Prescribe.all_intermediate`,
  `ForgetDB.Harmonics.Signed.Gichev.equality_signs`, `Conic.circles_iff`, `Conic.quintic_isolated`,
  `Conic.Five.necessary`, `Conic.Five.basis`, `Conic.Five.distinct`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.separated_sign`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.AngularMode.mode_spectrum`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.elliptic_jet_index`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart.eigen_index`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart.surface_shared`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart.surface_separated`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart.surface_polynomials`,
  `ForgetDB.Harmonics.Signed.Gichev.Projective.projective_gcd`,
  `ForgetDB.Harmonics.Signed.Gichev.Projective.one_iff`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.gcd_six_example`,
  `ForgetDB.Harmonics.Signed.Gichev.Spectrum.EllipticExample.two_indices`,
  `SplitRoots.Joint.full_list`, `SplitRoots.Joint.sphere_table_complex`,
  `Extremal.Cx.sphere_min_complex`
Tags: spherical-harmonics, nodal-sets, winding-number, harmonic-polynomials
MSC: 33C55, 58J50
-/
