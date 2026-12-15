/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage15

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch272 : Certificate 149 1467 991 :=
  .split ⟨79, of_decide_eq_true rfl⟩ certificateBranch273
    certificateBranch342

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch272Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730234923409960883927958947840
    certificateBranch272 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730234923409960883927958947840
    546369618991970445955028168049222087931330560
    85070591730235527872870691242546300928
    ⟨79, of_decide_eq_true rfl⟩ certificateBranch273 certificateBranch342
    (by decide +kernel) certificateBranch273Checked certificateBranch342Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch343 : Certificate 149 1467 991 :=
  (.reject ⟨358, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch343Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954428427505897642989191168
    85070591730234918687594401058313734144
    certificateBranch343 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch271 : Certificate 149 1467 991 :=
  .split ⟨72, of_decide_eq_true rfl⟩ certificateBranch272
    certificateBranch343

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch271Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730234918687594401058313734144
    certificateBranch271 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730234918687594401058313734144
    546369618991970445954428427505897642989191168
    85070591730234923409960883927958947840
    ⟨72, of_decide_eq_true rfl⟩ certificateBranch272 certificateBranch343
    (by decide +kernel) certificateBranch272Checked certificateBranch343Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch344 : Certificate 149 1467 991 :=
  (.reject ⟨391, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch344Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954725936594318430637654016
    85070591730234616456139497401020057600
    certificateBranch344 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch270 : Certificate 149 1467 991 :=
  .split ⟨78, of_decide_eq_true rfl⟩ certificateBranch271
    certificateBranch344

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch270Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730234616456139497401020057600
    certificateBranch270 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730234616456139497401020057600
    546369618991970445954725936594318430637654016
    85070591730234918687594401058313734144
    ⟨78, of_decide_eq_true rfl⟩ certificateBranch271 certificateBranch344
    (by decide +kernel) certificateBranch271Checked certificateBranch344Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch345 : Certificate 149 1467 991 :=
  (.reject ⟨266, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch345Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954424295435225132049629184
    85070591730234615865843687042314405888
    certificateBranch345 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch269 : Certificate 149 1467 991 :=
  .split ⟨69, of_decide_eq_true rfl⟩ certificateBranch270
    certificateBranch345

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch269Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730234615865843687042314405888
    certificateBranch269 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730234615865843687042314405888
    546369618991970445954424295435225132049629184
    85070591730234616456139497401020057600
    ⟨69, of_decide_eq_true rfl⟩ certificateBranch270 certificateBranch345
    (by decide +kernel) certificateBranch270Checked certificateBranch345Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch267 : Certificate 149 1467 991 :=
  .split ⟨92, of_decide_eq_true rfl⟩ certificateBranch268
    certificateBranch269

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch267Checked : Certificate.checkMask projection candidates clauses
    546369618991970441002663547997893673747480576
    85070591730234615865843687042314405888
    certificateBranch267 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970441002663547997893673747480576
    85070591730234615865843687042314405888
    546369618991970445954423705139414773343977472
    85070591735186376022985208141910902784
    ⟨92, of_decide_eq_true rfl⟩ certificateBranch268 certificateBranch269
    (by decide +kernel) certificateBranch268Checked certificateBranch269Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch265 : Certificate 149 1467 991 :=
  .split ⟨21, of_decide_eq_true rfl⟩ certificateBranch266
    certificateBranch267

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch265Checked : Certificate.checkMask projection candidates clauses
    546369618991970441002663547997893673745383424
    85070591730234615865843687042314405888
    certificateBranch265 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970441002663547997893673745383424
    85070591730234615865843687042314405888
    546369618991970441002663547997893673747480576
    85070591730234615865843687042316503040
    ⟨21, of_decide_eq_true rfl⟩ certificateBranch266 certificateBranch267
    (by decide +kernel) certificateBranch266Checked certificateBranch267Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch346 : Certificate 149 1467 991 :=
  (.reject ⟨87, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch346Checked : Certificate.checkMask projection candidates clauses
    546369618991970441002663547997893673745385472
    85070591730234615865843687042314403840
    certificateBranch346 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch264 : Certificate 149 1467 991 :=
  .split ⟨11, of_decide_eq_true rfl⟩ certificateBranch265
    certificateBranch346

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch264Checked : Certificate.checkMask projection candidates clauses
    546369618991970441002663547997893673745383424
    85070591730234615865843687042314403840
    certificateBranch264 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970441002663547997893673745383424
    85070591730234615865843687042314403840
    546369618991970441002663547997893673745385472
    85070591730234615865843687042314405888
    ⟨11, of_decide_eq_true rfl⟩ certificateBranch265 certificateBranch346
    (by decide +kernel) certificateBranch265Checked certificateBranch346Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert316 : Certificate 149 1467 991 :=
  .split ⟨105, of_decide_eq_true rfl⟩ certificateBranch263
    certificateBranch264

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert316Checked : Certificate.checkMask projection candidates clauses
    546369618991929876183456244657045779242811392
    85070591730234615865843687042314403840
    cert316 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991929876183456244657045779242811392
    85070591730234615865843687042314403840
    546369618991970441002663547997893673745383424
    85070632295053823169184534936816975872
    ⟨105, of_decide_eq_true rfl⟩ certificateBranch263 certificateBranch264
    (by decide +kernel) certificateBranch263Checked certificateBranch264Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert252 : Certificate 149 1467 991 :=
  .split ⟨130, of_decide_eq_true rfl⟩ cert253
    cert316

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert252Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    85070591730234615865843687042314403840
    cert252 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    85070591730234615865843687042314403840
    546369618991929876183456244657045779242811392
    1446200059413988469719342116769387249664
    ⟨130, of_decide_eq_true rfl⟩ cert253 cert316
    (by decide +kernel) cert253Checked cert316Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert250 : Certificate 149 1467 991 :=
  .split ⟨118, of_decide_eq_true rfl⟩ cert251
    cert252

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert250Checked : Certificate.checkMask projection candidates clauses
    546368257530155193483373422932664287099879424
    85070591730234615865843687042314403840
    cert250 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257530155193483373422932664287099879424
    85070591730234615865843687042314403840
    546368257862462192429602391158616052169965568
    85402898729180844834069638807384489984
    ⟨118, of_decide_eq_true rfl⟩ cert251 cert252
    (by decide +kernel) cert251Checked cert252Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert248 : Certificate 149 1467 991 :=
  .split ⟨82, of_decide_eq_true rfl⟩ cert249
    cert250

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert248Checked : Certificate.checkMask projection candidates clauses
    546368257530155193478537719654205770401054720
    85070591730234615865843687042314403840
    cert248 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257530155193478537719654205770401054720
    85070591730234615865843687042314403840
    546368257530155193483373422932664287099879424
    85070591730239451569122145559013228544
    ⟨82, of_decide_eq_true rfl⟩ cert249 cert250
    (by decide +kernel) cert249Checked cert250Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert246 : Certificate 149 1467 991 :=
  .split ⟨89, of_decide_eq_true rfl⟩ cert247
    cert248

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert246Checked : Certificate.checkMask projection candidates clauses
    546368257530155192859567700011515632951492608
    85070591730234615865843687042314403840
    cert246 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257530155192859567700011515632951492608
    85070591730234615865843687042314403840
    546368257530155193478537719654205770401054720
    85070591730853585885486377179763965952
    ⟨89, of_decide_eq_true rfl⟩ cert247 cert248
    (by decide +kernel) cert247Checked cert248Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert317 : Certificate 149 1467 991 :=
  (.reject ⟨64, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert317Checked : Certificate.checkMask projection candidates clauses
    546368257530155192859567700011515632951754752
    85070591730234615865843687042314141696
    cert317 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert245 : Certificate 149 1467 991 :=
  .split ⟨18, of_decide_eq_true rfl⟩ cert246
    cert317

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert245Checked : Certificate.checkMask projection candidates clauses
    546368257530155192859567700011515632951492608
    85070591730234615865843687042314141696
    cert245 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257530155192859567700011515632951492608
    85070591730234615865843687042314141696
    546368257530155192859567700011515632951754752
    85070591730234615865843687042314403840
    ⟨18, of_decide_eq_true rfl⟩ cert246 cert317
    (by decide +kernel) cert246Checked cert317Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert243 : Certificate 149 1467 991 :=
  .split ⟨35, of_decide_eq_true rfl⟩ cert244
    cert245

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert243Checked : Certificate.checkMask projection candidates clauses
    546368257530155192859567700011515598591754240
    85070591730234615865843687042314141696
    cert243 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257530155192859567700011515598591754240
    85070591730234615865843687042314141696
    546368257530155192859567700011515632951492608
    85070591730234615865843687076673880064
    ⟨35, of_decide_eq_true rfl⟩ cert244 cert245
    (by decide +kernel) cert244Checked cert245Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert241 : Certificate 149 1467 991 :=
  .split ⟨40, of_decide_eq_true rfl⟩ cert242
    cert243

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert241Checked : Certificate.checkMask projection candidates clauses
    546368257530155192859567700011514499080126464
    85070591730234615865843687042314141696
    cert241 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257530155192859567700011514499080126464
    85070591730234615865843687042314141696
    546368257530155192859567700011515598591754240
    85070591730234615865843688141825769472
    ⟨40, of_decide_eq_true rfl⟩ cert242 cert243
    (by decide +kernel) cert242Checked cert243Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert239 : Certificate 149 1467 991 :=
  .split ⟨100, of_decide_eq_true rfl⟩ cert240
    cert241

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert239Checked : Certificate.checkMask projection candidates clauses
    546368257530153925208967471782113002376921088
    85070591730234615865843687042314141696
    cert239 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257530153925208967471782113002376921088
    85070591730234615865843687042314141696
    546368257530155192859567700011514499080126464
    85070592997885216094073088539017347072
    ⟨100, of_decide_eq_true rfl⟩ cert240 cert241
    (by decide +kernel) cert240Checked cert241Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert237 : Certificate 149 1467 991 :=
  .split ⟨81, of_decide_eq_true rfl⟩ cert238
    cert239

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert237Checked : Certificate.checkMask projection candidates clauses
    546368257530153925206549620142883744027508736
    85070591730234615865843687042314141696
    cert237 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257530153925206549620142883744027508736
    85070591730234615865843687042314141696
    546368257530153925208967471782113002376921088
    85070591730237033717482916300663554048
    ⟨81, of_decide_eq_true rfl⟩ cert238 cert239
    (by decide +kernel) cert238Checked cert239Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert235 : Certificate 149 1467 991 :=
  .split ⟨41, of_decide_eq_true rfl⟩ cert236
    cert237

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert235Checked : Certificate.checkMask projection candidates clauses
    546368257530153925206549620142881545004253184
    85070591730234615865843687042314141696
    cert235 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257530153925206549620142881545004253184
    85070591730234615865843687042314141696
    546368257530153925206549620142883744027508736
    85070591730234615865843689241337397248
    ⟨41, of_decide_eq_true rfl⟩ cert236 cert237
    (by decide +kernel) cert236Checked cert237Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert233 : Certificate 149 1467 991 :=
  .split ⟨143, of_decide_eq_true rfl⟩ cert234
    cert235

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert233Checked : Certificate.checkMask projection candidates clauses
    535217884930888613635781761006557364251262976
    85070591730234615865843687042314141696
    cert233 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884930888613635781761006557364251262976
    85070591730234615865843687042314141696
    546368257530153925206549620142881545004253184
    11150457669857041805383724980011223067131904
    ⟨143, of_decide_eq_true rfl⟩ cert234 cert235
    (by decide +kernel) cert234Checked cert235Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert231 : Certificate 149 1467 991 :=
  .split ⟨117, of_decide_eq_true rfl⟩ cert232
    cert233

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert231Checked : Certificate.checkMask projection candidates clauses
    535217884764735114162667276893581481716219904
    85070591730234615865843687042314141696
    cert231 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764735114162667276893581481716219904
    85070591730234615865843687042314141696
    535217884930888613635781761006557364251262976
    85236745229707730349956662924849184768
    ⟨117, of_decide_eq_true rfl⟩ cert232 cert233
    (by decide +kernel) cert232Checked cert233Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert229 : Certificate 149 1467 991 :=
  .split ⟨97, of_decide_eq_true rfl⟩ cert230
    cert231

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert229Checked : Certificate.checkMask projection candidates clauses
    535217884764734955706342248364906294628319232
    85070591730234615865843687042314141696
    cert229 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955706342248364906294628319232
    85070591730234615865843687042314141696
    535217884764735114162667276893581481716219904
    85070591888690940894372362229402042368
    ⟨97, of_decide_eq_true rfl⟩ cert230 cert231
    (by decide +kernel) cert230Checked cert231Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert227 : Certificate 149 1467 991 :=
  .split ⟨88, of_decide_eq_true rfl⟩ cert228
    cert229

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert227Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543561225903538176
    85070591730234615865843687042314141696
    cert227 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543561225903538176
    85070591730234615865843687042314141696
    535217884764734955706342248364906294628319232
    85070591730544100875665032111038922752
    ⟨88, of_decide_eq_true rfl⟩ cert228 cert229
    (by decide +kernel) cert228Checked cert229Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert225 : Certificate 149 1467 991 :=
  .split ⟨39, of_decide_eq_true rfl⟩ cert226
    cert227

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert225Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676147724288
    85070591730234615865843687042314141696
    cert225 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676147724288
    85070591730234615865843687042314141696
    535217884764734955396857238543561225903538176
    85070591730234615865843687592069955584
    ⟨39, of_decide_eq_true rfl⟩ cert226 cert227
    (by decide +kernel) cert226Checked cert227Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert7 : Certificate 149 1467 991 :=
  .split ⟨22, of_decide_eq_true rfl⟩ cert8
    cert225

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert7Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843687042314141696
    cert7 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843687042314141696
    535217884764734955396857238543560676147724288
    85070591730234615865843687042318336000
    ⟨22, of_decide_eq_true rfl⟩ cert8 cert225
    (by decide +kernel) cert8Checked cert225Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert5 : Certificate 149 1467 991 :=
  .split ⟨148, of_decide_eq_true rfl⟩ cert6
    cert7

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert5Checked : Certificate.checkMask projection candidates clauses
    178405961588244985132285746181186892047843328
    85070591730234615865843687042314141696
    cert5 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    178405961588244985132285746181186892047843328
    85070591730234615865843687042314141696
    535217884764734955396857238543560676143529984
    356812008247081700499187358206060826409828352
    ⟨148, of_decide_eq_true rfl⟩ cert6 cert7
    (by decide +kernel) cert6Checked cert7Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert3 : Certificate 149 1467 991 :=
  .split ⟨147, of_decide_eq_true rfl⟩ cert4
    cert5

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert3Checked : Certificate.checkMask projection candidates clauses
    0
    85070591730234615865843687042314141696
    cert3 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    0
    85070591730234615865843687042314141696
    178405961588244985132285746181186892047843328
    178406046658836715366901612024873934361985024
    ⟨147, of_decide_eq_true rfl⟩ cert4 cert5
    (by decide +kernel) cert4Checked cert5Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert318 : Certificate 149 1467 991 :=
  (.reject ⟨677, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert318Checked : Certificate.checkMask projection candidates clauses
    85070591730234615865843651857942052864
    35184372088832
    cert318 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert2 : Certificate 149 1467 991 :=
  .split ⟨126, of_decide_eq_true rfl⟩ cert3
    cert318

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert2Checked : Certificate.checkMask projection candidates clauses
    0
    35184372088832
    cert2 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    0
    35184372088832
    85070591730234615865843651857942052864
    85070591730234615865843687042314141696
    ⟨126, of_decide_eq_true rfl⟩ cert3 cert318
    (by decide +kernel) cert3Checked cert318Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch348 : Certificate 149 1467 991 :=
  (.reject ⟨244, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch348Checked : Certificate.checkMask projection candidates clauses
    35184372088832
    2097184
    certificateBranch348 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch350 : Certificate 149 1467 991 :=
  (.reject ⟨245, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch350Checked : Certificate.checkMask projection candidates clauses
    35184374185984
    16777248
    certificateBranch350 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch352 : Certificate 149 1467 991 :=
  (.reject ⟨111, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch352Checked : Certificate.checkMask projection candidates clauses
    35184390963200
    1056
    certificateBranch352 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch354 : Certificate 149 1467 991 :=
  (.reject ⟨112, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch354Checked : Certificate.checkMask projection candidates clauses
    35184390964224
    1237940039285380274899124256
    certificateBranch354 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch356 : Certificate 149 1467 991 :=
  (.reject ⟨246, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch356Checked : Certificate.checkMask projection candidates clauses
    1237940039285415459290088448
    8589934624
    certificateBranch356 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch358 : Certificate 149 1467 991 :=
  (.reject ⟨247, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch358Checked : Certificate.checkMask projection candidates clauses
    1237940039285415467880023040
    1125899906842656
    certificateBranch358 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch360 : Certificate 149 1467 991 :=
  (.reject ⟨248, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch360Checked : Certificate.checkMask projection candidates clauses
    1237940039286541367786865664
    4503599627370528
    certificateBranch360 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch362 : Certificate 149 1467 991 :=
  (.reject ⟨249, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch362Checked : Certificate.checkMask projection candidates clauses
    1237940039291044967414236160
    18446744073709551648
    certificateBranch362 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch364 : Certificate 149 1467 991 :=
  (.reject ⟨250, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch364Checked : Certificate.checkMask projection candidates clauses
    1237940057737789041123787776
    9671406556917033397649440
    certificateBranch364 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
