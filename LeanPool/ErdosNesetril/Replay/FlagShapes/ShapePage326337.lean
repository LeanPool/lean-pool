/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325

/-! Keep the ShapePage326337 replay names for the shared ShapePage implementation. -/

@[expose] public section
namespace EN.Certificate.ShapePage326337

@[inherit_doc EN.Certificate.ShapePage000325.Entry]
abbrev Entry := @EN.Certificate.ShapePage000325.Entry

namespace Entry

/-- Construct a gluing entry from the checked flags, template, and witnesses. -/
abbrev mk := @EN.Certificate.ShapePage000325.Entry.mk

@[inherit_doc EN.Certificate.ShapePage000325.Entry.i]
abbrev i {block : CertificateBlock} {root : TypeKey} (entry : Entry block root) :=
  EN.Certificate.ShapePage000325.Entry.i entry

@[inherit_doc EN.Certificate.ShapePage000325.Entry.j]
abbrev j {block : CertificateBlock} {root : TypeKey} (entry : Entry block root) :=
  EN.Certificate.ShapePage000325.Entry.j entry

@[inherit_doc EN.Certificate.ShapePage000325.Entry.left]
abbrev left {block : CertificateBlock} {root : TypeKey} (entry : Entry block root) :=
  EN.Certificate.ShapePage000325.Entry.left entry

@[inherit_doc EN.Certificate.ShapePage000325.Entry.right]
abbrev right {block : CertificateBlock} {root : TypeKey} (entry : Entry block root) :=
  EN.Certificate.ShapePage000325.Entry.right entry

@[inherit_doc EN.Certificate.ShapePage000325.Entry.template]
abbrev template {block : CertificateBlock} {root : TypeKey} (entry : Entry block root) :=
  EN.Certificate.ShapePage000325.Entry.template entry

@[inherit_doc EN.Certificate.ShapePage000325.Entry.ws]
abbrev ws {block : CertificateBlock} {root : TypeKey} (entry : Entry block root) :=
  EN.Certificate.ShapePage000325.Entry.ws entry

end Entry

@[inherit_doc EN.Certificate.ShapePage000325.test]
abbrev test := @EN.Certificate.ShapePage000325.test

theorem test_eq {block : CertificateBlock} {root : TypeKey} (x : Entry block root) :
    test x = checkedMarkGluingCellOK block root x.i x.j x.left x.right x.template x.ws
      (witnessKeys x.ws) :=
  EN.Certificate.ShapePage000325.test_eq x

@[inherit_doc EN.Certificate.ShapePage000325.assemble]
abbrev assemble := @EN.Certificate.ShapePage000325.assemble

end EN.Certificate.ShapePage326337
