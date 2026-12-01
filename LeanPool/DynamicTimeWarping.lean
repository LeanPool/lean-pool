/-
Copyright (c) 2026 Srihari Maruthachalam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Srihari Maruthachalam
-/

/-
Adapted for Lean Pool from harimaruthachalam/dtw-lean at a2b27a4d28965858c655494963467ed94922ec1a.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

/-
MIT License

Copyright (c) 2026 Srihari Maruthachalam

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.DynamicTimeWarping.Defs
public import LeanPool.DynamicTimeWarping.Path
public import LeanPool.DynamicTimeWarping.PathLength
public import LeanPool.DynamicTimeWarping.Recurrence
public import LeanPool.DynamicTimeWarping.Properties
public import LeanPool.DynamicTimeWarping.Band
public import LeanPool.DynamicTimeWarping.LBKim
public import LeanPool.DynamicTimeWarping.LBKeogh
public import LeanPool.DynamicTimeWarping.Fast

/-!
# Dynamic time warping

Source: arxiv:2611.41065v1, url:https://github.com/harimaruthachalam/dtw-lean/tree/a2b27a4d28965858c655494963467ed94922ec1a
Authors: Srihari Maruthachalam
Status: verified
Main declarations: `DTW.isLeast_table`, `DTW.lbKeoghRegion_le_dtwRegion`, `DTW.lbKim_le_dtw`,
  `DTW.dtwFast_eq_table`
Tags: dynamic programming, verified algorithms, time series
MSC: 68Q25, 62M10
-/
