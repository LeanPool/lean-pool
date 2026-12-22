/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks

/-! Check the graph relabelings and weight data used by the degree transfer identities. -/

@[expose] public section
namespace EN.Certificate.DegreeTransfer.P006

/-- The checked relabeling at position 1920 in the degree row witness data. -/
noncomputable def m1920 : CheckedMaskMove where
  level := 4
  source := 246
  destination := 246
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1921 in the degree row witness data. -/
noncomputable def m1921 : CheckedMaskMove where
  level := 5
  source := 1589718
  destination := 15796
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1922 in the degree row witness data. -/
noncomputable def m1922 : CheckedMaskMove where
  level := 5
  source := 1705430
  destination := 15797
  witness := ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1923 in the degree row witness data. -/
noncomputable def m1923 : CheckedMaskMove where
  level := 5
  source := 1704406
  destination := 15796
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1924 in the degree row witness data. -/
noncomputable def m1924 : CheckedMaskMove where
  level := 4
  source := 246
  destination := 246
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1925 in the degree row witness data. -/
noncomputable def m1925 : CheckedMaskMove where
  level := 4
  source := 246
  destination := 246
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1926 in the degree row witness data. -/
noncomputable def m1926 : CheckedMaskMove where
  level := 5
  source := 132598
  destination := 3054
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1927 in the degree row witness data. -/
noncomputable def m1927 : CheckedMaskMove where
  level := 5
  source := 1049078
  destination := 3064
  witness := ⟨#[1, 0, 5, 4, 6, 2, 3], #[1, 0, 5, 6, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1928 in the degree row witness data. -/
noncomputable def m1928 : CheckedMaskMove where
  level := 5
  source := 1050102
  destination := 3066
  witness := ⟨#[1, 0, 5, 4, 6, 3, 2], #[1, 0, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1929 in the degree row witness data. -/
noncomputable def m1929 : CheckedMaskMove where
  level := 5
  source := 1196534
  destination := 15340
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1930 in the degree row witness data. -/
noncomputable def m1930 : CheckedMaskMove where
  level := 5
  source := 1197558
  destination := 15341
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1931 in the degree row witness data. -/
noncomputable def m1931 : CheckedMaskMove where
  level := 5
  source := 1705462
  destination := 15799
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1932 in the degree row witness data. -/
noncomputable def m1932 : CheckedMaskMove where
  level := 5
  source := 148950
  destination := 7086
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1933 in the degree row witness data. -/
noncomputable def m1933 : CheckedMaskMove where
  level := 5
  source := 1196502
  destination := 15276
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1934 in the degree row witness data. -/
noncomputable def m1934 : CheckedMaskMove where
  level := 5
  source := 1197526
  destination := 15277
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1935 in the degree row witness data. -/
noncomputable def m1935 : CheckedMaskMove where
  level := 5
  source := 1721814
  destination := 15805
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1936 in the degree row witness data. -/
noncomputable def m1936 : CheckedMaskMove where
  level := 5
  source := 1574358
  destination := 7866
  witness := ⟨#[1, 0, 6, 5, 4, 3, 2], #[1, 0, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1937 in the degree row witness data. -/
noncomputable def m1937 : CheckedMaskMove where
  level := 5
  source := 1704406
  destination := 15796
  witness := ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1938 in the degree row witness data. -/
noncomputable def m1938 : CheckedMaskMove where
  level := 5
  source := 1574390
  destination := 7930
  witness := ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1939 in the degree row witness data. -/
noncomputable def m1939 : CheckedMaskMove where
  level := 5
  source := 1573334
  destination := 7864
  witness := ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1940 in the degree row witness data. -/
noncomputable def m1940 : CheckedMaskMove where
  level := 4
  source := 247
  destination := 247
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1941 in the degree row witness data. -/
noncomputable def m1941 : CheckedMaskMove where
  level := 5
  source := 503
  destination := 503
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1942 in the degree row witness data. -/
noncomputable def m1942 : CheckedMaskMove where
  level := 5
  source := 1527
  destination := 1007
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1943 in the degree row witness data. -/
noncomputable def m1943 : CheckedMaskMove where
  level := 5
  source := 16887
  destination := 2927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1944 in the degree row witness data. -/
noncomputable def m1944 : CheckedMaskMove where
  level := 5
  source := 17911
  destination := 3055
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1945 in the degree row witness data. -/
noncomputable def m1945 : CheckedMaskMove where
  level := 5
  source := 131575
  destination := 2927
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1946 in the degree row witness data. -/
noncomputable def m1946 : CheckedMaskMove where
  level := 5
  source := 132599
  destination := 3055
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1947 in the degree row witness data. -/
noncomputable def m1947 : CheckedMaskMove where
  level := 5
  source := 147959
  destination := 7087
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1948 in the degree row witness data. -/
noncomputable def m1948 : CheckedMaskMove where
  level := 5
  source := 148983
  destination := 7151
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1949 in the degree row witness data. -/
noncomputable def m1949 : CheckedMaskMove where
  level := 5
  source := 524791
  destination := 2941
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1950 in the degree row witness data. -/
noncomputable def m1950 : CheckedMaskMove where
  level := 5
  source := 525815
  destination := 3067
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1951 in the degree row witness data. -/
noncomputable def m1951 : CheckedMaskMove where
  level := 5
  source := 541175
  destination := 7095
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1952 in the degree row witness data. -/
noncomputable def m1952 : CheckedMaskMove where
  level := 5
  source := 542199
  destination := 7159
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1953 in the degree row witness data. -/
noncomputable def m1953 : CheckedMaskMove where
  level := 5
  source := 655863
  destination := 7095
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1954 in the degree row witness data. -/
noncomputable def m1954 : CheckedMaskMove where
  level := 5
  source := 656887
  destination := 7159
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1955 in the degree row witness data. -/
noncomputable def m1955 : CheckedMaskMove where
  level := 5
  source := 672247
  destination := 15279
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1956 in the degree row witness data. -/
noncomputable def m1956 : CheckedMaskMove where
  level := 5
  source := 673271
  destination := 15343
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1957 in the degree row witness data. -/
noncomputable def m1957 : CheckedMaskMove where
  level := 5
  source := 1049079
  destination := 3065
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1958 in the degree row witness data. -/
noncomputable def m1958 : CheckedMaskMove where
  level := 5
  source := 1050103
  destination := 3067
  witness := ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1959 in the degree row witness data. -/
noncomputable def m1959 : CheckedMaskMove where
  level := 5
  source := 1065463
  destination := 7157
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1960 in the degree row witness data. -/
noncomputable def m1960 : CheckedMaskMove where
  level := 5
  source := 1066487
  destination := 7159
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1961 in the degree row witness data. -/
noncomputable def m1961 : CheckedMaskMove where
  level := 5
  source := 1180151
  destination := 7157
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1962 in the degree row witness data. -/
noncomputable def m1962 : CheckedMaskMove where
  level := 5
  source := 1181175
  destination := 7159
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1963 in the degree row witness data. -/
noncomputable def m1963 : CheckedMaskMove where
  level := 5
  source := 1196535
  destination := 15341
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1964 in the degree row witness data. -/
noncomputable def m1964 : CheckedMaskMove where
  level := 5
  source := 1197559
  destination := 15343
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1965 in the degree row witness data. -/
noncomputable def m1965 : CheckedMaskMove where
  level := 5
  source := 1573367
  destination := 7867
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1966 in the degree row witness data. -/
noncomputable def m1966 : CheckedMaskMove where
  level := 5
  source := 1574391
  destination := 7931
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1967 in the degree row witness data. -/
noncomputable def m1967 : CheckedMaskMove where
  level := 5
  source := 1589751
  destination := 15799
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1968 in the degree row witness data. -/
noncomputable def m1968 : CheckedMaskMove where
  level := 5
  source := 1590775
  destination := 15863
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1969 in the degree row witness data. -/
noncomputable def m1969 : CheckedMaskMove where
  level := 5
  source := 1704439
  destination := 15799
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1970 in the degree row witness data. -/
noncomputable def m1970 : CheckedMaskMove where
  level := 5
  source := 1705463
  destination := 15863
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1971 in the degree row witness data. -/
noncomputable def m1971 : CheckedMaskMove where
  level := 5
  source := 1720823
  destination := 15869
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1972 in the degree row witness data. -/
noncomputable def m1972 : CheckedMaskMove where
  level := 5
  source := 1721847
  destination := 15871
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1973 in the degree row witness data. -/
noncomputable def m1973 : CheckedMaskMove where
  level := 4
  source := 247
  destination := 247
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1974 in the degree row witness data. -/
noncomputable def m1974 : CheckedMaskMove where
  level := 5
  source := 16855
  destination := 2923
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1975 in the degree row witness data. -/
noncomputable def m1975 : CheckedMaskMove where
  level := 5
  source := 17879
  destination := 2927
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1976 in the degree row witness data. -/
noncomputable def m1976 : CheckedMaskMove where
  level := 5
  source := 147927
  destination := 7085
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1977 in the degree row witness data. -/
noncomputable def m1977 : CheckedMaskMove where
  level := 5
  source := 148951
  destination := 7087
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1978 in the degree row witness data. -/
noncomputable def m1978 : CheckedMaskMove where
  level := 5
  source := 541143
  destination := 7093
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1979 in the degree row witness data. -/
noncomputable def m1979 : CheckedMaskMove where
  level := 5
  source := 542167
  destination := 7157
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1980 in the degree row witness data. -/
noncomputable def m1980 : CheckedMaskMove where
  level := 5
  source := 672215
  destination := 15277
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1981 in the degree row witness data. -/
noncomputable def m1981 : CheckedMaskMove where
  level := 5
  source := 673239
  destination := 15341
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1982 in the degree row witness data. -/
noncomputable def m1982 : CheckedMaskMove where
  level := 5
  source := 1065431
  destination := 7093
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1983 in the degree row witness data. -/
noncomputable def m1983 : CheckedMaskMove where
  level := 5
  source := 1066455
  destination := 7095
  witness := ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1984 in the degree row witness data. -/
noncomputable def m1984 : CheckedMaskMove where
  level := 5
  source := 1196503
  destination := 15277
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1985 in the degree row witness data. -/
noncomputable def m1985 : CheckedMaskMove where
  level := 5
  source := 1197527
  destination := 15279
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1986 in the degree row witness data. -/
noncomputable def m1986 : CheckedMaskMove where
  level := 5
  source := 1589719
  destination := 15797
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1987 in the degree row witness data. -/
noncomputable def m1987 : CheckedMaskMove where
  level := 5
  source := 1590743
  destination := 15799
  witness := ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1988 in the degree row witness data. -/
noncomputable def m1988 : CheckedMaskMove where
  level := 5
  source := 1720791
  destination := 15868
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1989 in the degree row witness data. -/
noncomputable def m1989 : CheckedMaskMove where
  level := 5
  source := 1721815
  destination := 15869
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1990 in the degree row witness data. -/
noncomputable def m1990 : CheckedMaskMove where
  level := 5
  source := 524759
  destination := 2937
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1991 in the degree row witness data. -/
noncomputable def m1991 : CheckedMaskMove where
  level := 5
  source := 525783
  destination := 3065
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1992 in the degree row witness data. -/
noncomputable def m1992 : CheckedMaskMove where
  level := 5
  source := 655831
  destination := 7093
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1993 in the degree row witness data. -/
noncomputable def m1993 : CheckedMaskMove where
  level := 5
  source := 656855
  destination := 7157
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1994 in the degree row witness data. -/
noncomputable def m1994 : CheckedMaskMove where
  level := 5
  source := 1573335
  destination := 7865
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1995 in the degree row witness data. -/
noncomputable def m1995 : CheckedMaskMove where
  level := 5
  source := 1574359
  destination := 7867
  witness := ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1996 in the degree row witness data. -/
noncomputable def m1996 : CheckedMaskMove where
  level := 5
  source := 1704407
  destination := 15797
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1997 in the degree row witness data. -/
noncomputable def m1997 : CheckedMaskMove where
  level := 5
  source := 1705431
  destination := 15799
  witness := ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1998 in the degree row witness data. -/
noncomputable def m1998 : CheckedMaskMove where
  level := 4
  source := 247
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1999 in the degree row witness data. -/
noncomputable def m1999 : CheckedMaskMove where
  level := 5
  source := 1495
  destination := 503
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2000 in the degree row witness data. -/
noncomputable def m2000 : CheckedMaskMove where
  level := 5
  source := 132567
  destination := 2927
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2001 in the degree row witness data. -/
noncomputable def m2001 : CheckedMaskMove where
  level := 5
  source := 1050071
  destination := 2941
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2002 in the degree row witness data. -/
noncomputable def m2002 : CheckedMaskMove where
  level := 5
  source := 1181143
  destination := 7095
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2003 in the degree row witness data. -/
noncomputable def m2003 : CheckedMaskMove where
  level := 5
  source := 131543
  destination := 2923
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2004 in the degree row witness data. -/
noncomputable def m2004 : CheckedMaskMove where
  level := 5
  source := 1180119
  destination := 7093
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2005 in the degree row witness data. -/
noncomputable def m2005 : CheckedMaskMove where
  level := 5
  source := 1049047
  destination := 2937
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2006 in the degree row witness data. -/
noncomputable def m2006 : CheckedMaskMove where
  level := 4
  source := 247
  destination := 247
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2007 in the degree row witness data. -/
noncomputable def m2007 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2008 in the degree row witness data. -/
noncomputable def m2008 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2009 in the degree row witness data. -/
noncomputable def m2009 : CheckedMaskMove where
  level := 5
  source := 1704439
  destination := 15799
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2010 in the degree row witness data. -/
noncomputable def m2010 : CheckedMaskMove where
  level := 5
  source := 1705463
  destination := 15863
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2011 in the degree row witness data. -/
noncomputable def m2011 : CheckedMaskMove where
  level := 5
  source := 1589751
  destination := 15799
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2012 in the degree row witness data. -/
noncomputable def m2012 : CheckedMaskMove where
  level := 5
  source := 1590775
  destination := 15863
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2013 in the degree row witness data. -/
noncomputable def m2013 : CheckedMaskMove where
  level := 5
  source := 1705431
  destination := 15799
  witness := ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2014 in the degree row witness data. -/
noncomputable def m2014 : CheckedMaskMove where
  level := 5
  source := 132599
  destination := 3055
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2015 in the degree row witness data. -/
noncomputable def m2015 : CheckedMaskMove where
  level := 5
  source := 1049079
  destination := 3065
  witness := ⟨#[1, 0, 5, 4, 6, 2, 3], #[1, 0, 5, 6, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2016 in the degree row witness data. -/
noncomputable def m2016 : CheckedMaskMove where
  level := 5
  source := 1050103
  destination := 3067
  witness := ⟨#[1, 0, 5, 4, 6, 3, 2], #[1, 0, 6, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2017 in the degree row witness data. -/
noncomputable def m2017 : CheckedMaskMove where
  level := 5
  source := 1196535
  destination := 15341
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2018 in the degree row witness data. -/
noncomputable def m2018 : CheckedMaskMove where
  level := 5
  source := 1197559
  destination := 15343
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2019 in the degree row witness data. -/
noncomputable def m2019 : CheckedMaskMove where
  level := 5
  source := 1705463
  destination := 15863
  witness := ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2020 in the degree row witness data. -/
noncomputable def m2020 : CheckedMaskMove where
  level := 5
  source := 148951
  destination := 7087
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2021 in the degree row witness data. -/
noncomputable def m2021 : CheckedMaskMove where
  level := 5
  source := 1196503
  destination := 15277
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2022 in the degree row witness data. -/
noncomputable def m2022 : CheckedMaskMove where
  level := 5
  source := 1197527
  destination := 15279
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2023 in the degree row witness data. -/
noncomputable def m2023 : CheckedMaskMove where
  level := 5
  source := 1590743
  destination := 15799
  witness := ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2024 in the degree row witness data. -/
noncomputable def m2024 : CheckedMaskMove where
  level := 5
  source := 1721815
  destination := 15869
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2025 in the degree row witness data. -/
noncomputable def m2025 : CheckedMaskMove where
  level := 5
  source := 1574359
  destination := 7867
  witness := ⟨#[1, 0, 6, 5, 4, 3, 2], #[1, 0, 6, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2026 in the degree row witness data. -/
noncomputable def m2026 : CheckedMaskMove where
  level := 5
  source := 1704407
  destination := 15797
  witness := ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2027 in the degree row witness data. -/
noncomputable def m2027 : CheckedMaskMove where
  level := 5
  source := 1574391
  destination := 7931
  witness := ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2028 in the degree row witness data. -/
noncomputable def m2028 : CheckedMaskMove where
  level := 5
  source := 1573335
  destination := 7865
  witness := ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2029 in the degree row witness data. -/
noncomputable def m2029 : CheckedMaskMove where
  level := 5
  source := 510
  destination := 510
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2030 in the degree row witness data. -/
noncomputable def m2030 : CheckedMaskMove where
  level := 5
  source := 1534
  destination := 1022
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2031 in the degree row witness data. -/
noncomputable def m2031 : CheckedMaskMove where
  level := 5
  source := 16894
  destination := 2942
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2032 in the degree row witness data. -/
noncomputable def m2032 : CheckedMaskMove where
  level := 5
  source := 17918
  destination := 3070
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2033 in the degree row witness data. -/
noncomputable def m2033 : CheckedMaskMove where
  level := 5
  source := 131582
  destination := 2942
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2034 in the degree row witness data. -/
noncomputable def m2034 : CheckedMaskMove where
  level := 5
  source := 132606
  destination := 3070
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2035 in the degree row witness data. -/
noncomputable def m2035 : CheckedMaskMove where
  level := 5
  source := 147966
  destination := 7102
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2036 in the degree row witness data. -/
noncomputable def m2036 : CheckedMaskMove where
  level := 5
  source := 148990
  destination := 7166
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2037 in the degree row witness data. -/
noncomputable def m2037 : CheckedMaskMove where
  level := 5
  source := 524798
  destination := 2942
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2038 in the degree row witness data. -/
noncomputable def m2038 : CheckedMaskMove where
  level := 5
  source := 525822
  destination := 3070
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2039 in the degree row witness data. -/
noncomputable def m2039 : CheckedMaskMove where
  level := 5
  source := 541182
  destination := 7102
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2040 in the degree row witness data. -/
noncomputable def m2040 : CheckedMaskMove where
  level := 5
  source := 542206
  destination := 7166
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2041 in the degree row witness data. -/
noncomputable def m2041 : CheckedMaskMove where
  level := 5
  source := 655870
  destination := 7102
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2042 in the degree row witness data. -/
noncomputable def m2042 : CheckedMaskMove where
  level := 5
  source := 656894
  destination := 7166
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2043 in the degree row witness data. -/
noncomputable def m2043 : CheckedMaskMove where
  level := 5
  source := 672254
  destination := 15293
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2044 in the degree row witness data. -/
noncomputable def m2044 : CheckedMaskMove where
  level := 5
  source := 673278
  destination := 15357
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2045 in the degree row witness data. -/
noncomputable def m2045 : CheckedMaskMove where
  level := 5
  source := 1049086
  destination := 3902
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2046 in the degree row witness data. -/
noncomputable def m2046 : CheckedMaskMove where
  level := 5
  source := 1050110
  destination := 3966
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2047 in the degree row witness data. -/
noncomputable def m2047 : CheckedMaskMove where
  level := 5
  source := 1065470
  destination := 7870
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2048 in the degree row witness data. -/
noncomputable def m2048 : CheckedMaskMove where
  level := 5
  source := 1066494
  destination := 7934
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2049 in the degree row witness data. -/
noncomputable def m2049 : CheckedMaskMove where
  level := 5
  source := 1180158
  destination := 7870
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2050 in the degree row witness data. -/
noncomputable def m2050 : CheckedMaskMove where
  level := 5
  source := 1181182
  destination := 7934
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2051 in the degree row witness data. -/
noncomputable def m2051 : CheckedMaskMove where
  level := 5
  source := 1196542
  destination := 15805
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2052 in the degree row witness data. -/
noncomputable def m2052 : CheckedMaskMove where
  level := 5
  source := 1197566
  destination := 15869
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2053 in the degree row witness data. -/
noncomputable def m2053 : CheckedMaskMove where
  level := 5
  source := 1573374
  destination := 7870
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2054 in the degree row witness data. -/
noncomputable def m2054 : CheckedMaskMove where
  level := 5
  source := 1574398
  destination := 7934
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2055 in the degree row witness data. -/
noncomputable def m2055 : CheckedMaskMove where
  level := 5
  source := 1589758
  destination := 15805
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2056 in the degree row witness data. -/
noncomputable def m2056 : CheckedMaskMove where
  level := 5
  source := 1590782
  destination := 15869
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2057 in the degree row witness data. -/
noncomputable def m2057 : CheckedMaskMove where
  level := 5
  source := 1704446
  destination := 15805
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2058 in the degree row witness data. -/
noncomputable def m2058 : CheckedMaskMove where
  level := 5
  source := 1705470
  destination := 15869
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2059 in the degree row witness data. -/
noncomputable def m2059 : CheckedMaskMove where
  level := 5
  source := 1720830
  destination := 16317
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2060 in the degree row witness data. -/
noncomputable def m2060 : CheckedMaskMove where
  level := 5
  source := 1721854
  destination := 16319
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2061 in the degree row witness data. -/
noncomputable def m2061 : CheckedMaskMove where
  level := 5
  source := 1502
  destination := 1006
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2062 in the degree row witness data. -/
noncomputable def m2062 : CheckedMaskMove where
  level := 5
  source := 17886
  destination := 3066
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2063 in the degree row witness data. -/
noncomputable def m2063 : CheckedMaskMove where
  level := 5
  source := 132574
  destination := 3066
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2064 in the degree row witness data. -/
noncomputable def m2064 : CheckedMaskMove where
  level := 5
  source := 148958
  destination := 7164
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2065 in the degree row witness data. -/
noncomputable def m2065 : CheckedMaskMove where
  level := 5
  source := 525790
  destination := 3066
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2066 in the degree row witness data. -/
noncomputable def m2066 : CheckedMaskMove where
  level := 5
  source := 542174
  destination := 7164
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2067 in the degree row witness data. -/
noncomputable def m2067 : CheckedMaskMove where
  level := 5
  source := 656862
  destination := 7164
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2068 in the degree row witness data. -/
noncomputable def m2068 : CheckedMaskMove where
  level := 5
  source := 673246
  destination := 15356
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2069 in the degree row witness data. -/
noncomputable def m2069 : CheckedMaskMove where
  level := 5
  source := 1050078
  destination := 3964
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2070 in the degree row witness data. -/
noncomputable def m2070 : CheckedMaskMove where
  level := 5
  source := 1066462
  destination := 7932
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2071 in the degree row witness data. -/
noncomputable def m2071 : CheckedMaskMove where
  level := 5
  source := 1181150
  destination := 7932
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2072 in the degree row witness data. -/
noncomputable def m2072 : CheckedMaskMove where
  level := 5
  source := 1197534
  destination := 15868
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2073 in the degree row witness data. -/
noncomputable def m2073 : CheckedMaskMove where
  level := 5
  source := 1574366
  destination := 7932
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2074 in the degree row witness data. -/
noncomputable def m2074 : CheckedMaskMove where
  level := 5
  source := 1590750
  destination := 15868
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2075 in the degree row witness data. -/
noncomputable def m2075 : CheckedMaskMove where
  level := 5
  source := 1705438
  destination := 15868
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2076 in the degree row witness data. -/
noncomputable def m2076 : CheckedMaskMove where
  level := 5
  source := 1721822
  destination := 16318
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2077 in the degree row witness data. -/
noncomputable def m2077 : CheckedMaskMove where
  level := 5
  source := 16862
  destination := 2938
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2078 in the degree row witness data. -/
noncomputable def m2078 : CheckedMaskMove where
  level := 5
  source := 147934
  destination := 7100
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2079 in the degree row witness data. -/
noncomputable def m2079 : CheckedMaskMove where
  level := 5
  source := 541150
  destination := 7100
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2080 in the degree row witness data. -/
noncomputable def m2080 : CheckedMaskMove where
  level := 5
  source := 672222
  destination := 15292
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2081 in the degree row witness data. -/
noncomputable def m2081 : CheckedMaskMove where
  level := 5
  source := 1065438
  destination := 7868
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2082 in the degree row witness data. -/
noncomputable def m2082 : CheckedMaskMove where
  level := 5
  source := 1196510
  destination := 15804
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2083 in the degree row witness data. -/
noncomputable def m2083 : CheckedMaskMove where
  level := 5
  source := 1589726
  destination := 15804
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2084 in the degree row witness data. -/
noncomputable def m2084 : CheckedMaskMove where
  level := 5
  source := 1720798
  destination := 16316
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2085 in the degree row witness data. -/
noncomputable def m2085 : CheckedMaskMove where
  level := 4
  source := 254
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2086 in the degree row witness data. -/
noncomputable def m2086 : CheckedMaskMove where
  level := 5
  source := 131550
  destination := 2938
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2087 in the degree row witness data. -/
noncomputable def m2087 : CheckedMaskMove where
  level := 5
  source := 655838
  destination := 7100
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2088 in the degree row witness data. -/
noncomputable def m2088 : CheckedMaskMove where
  level := 5
  source := 1180126
  destination := 7868
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2089 in the degree row witness data. -/
noncomputable def m2089 : CheckedMaskMove where
  level := 5
  source := 1704414
  destination := 15804
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2090 in the degree row witness data. -/
noncomputable def m2090 : CheckedMaskMove where
  level := 5
  source := 1049054
  destination := 3898
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2091 in the degree row witness data. -/
noncomputable def m2091 : CheckedMaskMove where
  level := 5
  source := 1573342
  destination := 7868
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2092 in the degree row witness data. -/
noncomputable def m2092 : CheckedMaskMove where
  level := 5
  source := 1590750
  destination := 15868
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2093 in the degree row witness data. -/
noncomputable def m2093 : CheckedMaskMove where
  level := 4
  source := 254
  destination := 254
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2094 in the degree row witness data. -/
noncomputable def m2094 : CheckedMaskMove where
  level := 5
  source := 1589726
  destination := 15804
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2095 in the degree row witness data. -/
noncomputable def m2095 : CheckedMaskMove where
  level := 5
  source := 524766
  destination := 2938
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2096 in the degree row witness data. -/
noncomputable def m2096 : CheckedMaskMove where
  level := 5
  source := 1705438
  destination := 15868
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2097 in the degree row witness data. -/
noncomputable def m2097 : CheckedMaskMove where
  level := 5
  source := 1704414
  destination := 15804
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2098 in the degree row witness data. -/
noncomputable def m2098 : CheckedMaskMove where
  level := 4
  source := 494
  destination := 254
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2099 in the degree row witness data. -/
noncomputable def m2099 : CheckedMaskMove where
  level := 4
  source := 8430
  destination := 954
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2100 in the degree row witness data. -/
noncomputable def m2100 : CheckedMaskMove where
  level := 4
  source := 254
  destination := 254
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2101 in the degree row witness data. -/
noncomputable def m2101 : CheckedMaskMove where
  level := 5
  source := 1502
  destination := 1006
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2102 in the degree row witness data. -/
noncomputable def m2102 : CheckedMaskMove where
  level := 4
  source := 27118
  destination := 4061
  witness := ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2103 in the degree row witness data. -/
noncomputable def m2103 : CheckedMaskMove where
  level := 4
  source := 26862
  destination := 4060
  witness := ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2104 in the degree row witness data. -/
noncomputable def m2104 : CheckedMaskMove where
  level := 5
  source := 1050078
  destination := 3964
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2105 in the degree row witness data. -/
noncomputable def m2105 : CheckedMaskMove where
  level := 4
  source := 26862
  destination := 4060
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2106 in the degree row witness data. -/
noncomputable def m2106 : CheckedMaskMove where
  level := 5
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2107 in the degree row witness data. -/
noncomputable def m2107 : CheckedMaskMove where
  level := 5
  source := 1535
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2108 in the degree row witness data. -/
noncomputable def m2108 : CheckedMaskMove where
  level := 5
  source := 16895
  destination := 2943
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2109 in the degree row witness data. -/
noncomputable def m2109 : CheckedMaskMove where
  level := 5
  source := 17919
  destination := 3071
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2110 in the degree row witness data. -/
noncomputable def m2110 : CheckedMaskMove where
  level := 5
  source := 131583
  destination := 2943
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2111 in the degree row witness data. -/
noncomputable def m2111 : CheckedMaskMove where
  level := 5
  source := 132607
  destination := 3071
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2112 in the degree row witness data. -/
noncomputable def m2112 : CheckedMaskMove where
  level := 5
  source := 147967
  destination := 7103
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2113 in the degree row witness data. -/
noncomputable def m2113 : CheckedMaskMove where
  level := 5
  source := 148991
  destination := 7167
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2114 in the degree row witness data. -/
noncomputable def m2114 : CheckedMaskMove where
  level := 5
  source := 524799
  destination := 2943
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2115 in the degree row witness data. -/
noncomputable def m2115 : CheckedMaskMove where
  level := 5
  source := 525823
  destination := 3071
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2116 in the degree row witness data. -/
noncomputable def m2116 : CheckedMaskMove where
  level := 5
  source := 541183
  destination := 7103
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2117 in the degree row witness data. -/
noncomputable def m2117 : CheckedMaskMove where
  level := 5
  source := 542207
  destination := 7167
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2118 in the degree row witness data. -/
noncomputable def m2118 : CheckedMaskMove where
  level := 5
  source := 655871
  destination := 7103
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2119 in the degree row witness data. -/
noncomputable def m2119 : CheckedMaskMove where
  level := 5
  source := 656895
  destination := 7167
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2120 in the degree row witness data. -/
noncomputable def m2120 : CheckedMaskMove where
  level := 5
  source := 672255
  destination := 15295
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2121 in the degree row witness data. -/
noncomputable def m2121 : CheckedMaskMove where
  level := 5
  source := 673279
  destination := 15359
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2122 in the degree row witness data. -/
noncomputable def m2122 : CheckedMaskMove where
  level := 5
  source := 1049087
  destination := 3903
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2123 in the degree row witness data. -/
noncomputable def m2123 : CheckedMaskMove where
  level := 5
  source := 1050111
  destination := 3967
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2124 in the degree row witness data. -/
noncomputable def m2124 : CheckedMaskMove where
  level := 5
  source := 1065471
  destination := 7871
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2125 in the degree row witness data. -/
noncomputable def m2125 : CheckedMaskMove where
  level := 5
  source := 1066495
  destination := 7935
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2126 in the degree row witness data. -/
noncomputable def m2126 : CheckedMaskMove where
  level := 5
  source := 1180159
  destination := 7871
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2127 in the degree row witness data. -/
noncomputable def m2127 : CheckedMaskMove where
  level := 5
  source := 1181183
  destination := 7935
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2128 in the degree row witness data. -/
noncomputable def m2128 : CheckedMaskMove where
  level := 5
  source := 1196543
  destination := 15807
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2129 in the degree row witness data. -/
noncomputable def m2129 : CheckedMaskMove where
  level := 5
  source := 1197567
  destination := 15871
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2130 in the degree row witness data. -/
noncomputable def m2130 : CheckedMaskMove where
  level := 5
  source := 1573375
  destination := 7871
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2131 in the degree row witness data. -/
noncomputable def m2131 : CheckedMaskMove where
  level := 5
  source := 1574399
  destination := 7935
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2132 in the degree row witness data. -/
noncomputable def m2132 : CheckedMaskMove where
  level := 5
  source := 1589759
  destination := 15807
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2133 in the degree row witness data. -/
noncomputable def m2133 : CheckedMaskMove where
  level := 5
  source := 1590783
  destination := 15871
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2134 in the degree row witness data. -/
noncomputable def m2134 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2135 in the degree row witness data. -/
noncomputable def m2135 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2136 in the degree row witness data. -/
noncomputable def m2136 : CheckedMaskMove where
  level := 5
  source := 1720831
  destination := 16319
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2137 in the degree row witness data. -/
noncomputable def m2137 : CheckedMaskMove where
  level := 5
  source := 1721855
  destination := 16383
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2138 in the degree row witness data. -/
noncomputable def m2138 : CheckedMaskMove where
  level := 5
  source := 1503
  destination := 1007
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2139 in the degree row witness data. -/
noncomputable def m2139 : CheckedMaskMove where
  level := 5
  source := 17887
  destination := 3067
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2140 in the degree row witness data. -/
noncomputable def m2140 : CheckedMaskMove where
  level := 5
  source := 132575
  destination := 3067
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2141 in the degree row witness data. -/
noncomputable def m2141 : CheckedMaskMove where
  level := 5
  source := 148959
  destination := 7165
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2142 in the degree row witness data. -/
noncomputable def m2142 : CheckedMaskMove where
  level := 5
  source := 525791
  destination := 3067
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2143 in the degree row witness data. -/
noncomputable def m2143 : CheckedMaskMove where
  level := 5
  source := 542175
  destination := 7165
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2144 in the degree row witness data. -/
noncomputable def m2144 : CheckedMaskMove where
  level := 5
  source := 656863
  destination := 7165
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2145 in the degree row witness data. -/
noncomputable def m2145 : CheckedMaskMove where
  level := 5
  source := 673247
  destination := 15357
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2146 in the degree row witness data. -/
noncomputable def m2146 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2147 in the degree row witness data. -/
noncomputable def m2147 : CheckedMaskMove where
  level := 5
  source := 1066463
  destination := 7933
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2148 in the degree row witness data. -/
noncomputable def m2148 : CheckedMaskMove where
  level := 5
  source := 1181151
  destination := 7933
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2149 in the degree row witness data. -/
noncomputable def m2149 : CheckedMaskMove where
  level := 5
  source := 1197535
  destination := 15869
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2150 in the degree row witness data. -/
noncomputable def m2150 : CheckedMaskMove where
  level := 5
  source := 1574367
  destination := 7933
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2151 in the degree row witness data. -/
noncomputable def m2151 : CheckedMaskMove where
  level := 5
  source := 1590751
  destination := 15869
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2152 in the degree row witness data. -/
noncomputable def m2152 : CheckedMaskMove where
  level := 5
  source := 1705439
  destination := 15869
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2153 in the degree row witness data. -/
noncomputable def m2153 : CheckedMaskMove where
  level := 5
  source := 1721823
  destination := 16382
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2154 in the degree row witness data. -/
noncomputable def m2154 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2155 in the degree row witness data. -/
noncomputable def m2155 : CheckedMaskMove where
  level := 5
  source := 16863
  destination := 2939
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2156 in the degree row witness data. -/
noncomputable def m2156 : CheckedMaskMove where
  level := 5
  source := 147935
  destination := 7101
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2157 in the degree row witness data. -/
noncomputable def m2157 : CheckedMaskMove where
  level := 5
  source := 541151
  destination := 7101
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2158 in the degree row witness data. -/
noncomputable def m2158 : CheckedMaskMove where
  level := 5
  source := 672223
  destination := 15293
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2159 in the degree row witness data. -/
noncomputable def m2159 : CheckedMaskMove where
  level := 5
  source := 1065439
  destination := 7869
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2160 in the degree row witness data. -/
noncomputable def m2160 : CheckedMaskMove where
  level := 5
  source := 1196511
  destination := 15805
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2161 in the degree row witness data. -/
noncomputable def m2161 : CheckedMaskMove where
  level := 5
  source := 1589727
  destination := 15805
  witness := ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2162 in the degree row witness data. -/
noncomputable def m2162 : CheckedMaskMove where
  level := 5
  source := 1720799
  destination := 16318
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2163 in the degree row witness data. -/
noncomputable def m2163 : CheckedMaskMove where
  level := 5
  source := 1049055
  destination := 3899
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2164 in the degree row witness data. -/
noncomputable def m2164 : CheckedMaskMove where
  level := 5
  source := 1180127
  destination := 7869
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2165 in the degree row witness data. -/
noncomputable def m2165 : CheckedMaskMove where
  level := 5
  source := 1573343
  destination := 7869
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2166 in the degree row witness data. -/
noncomputable def m2166 : CheckedMaskMove where
  level := 5
  source := 1704415
  destination := 15805
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2167 in the degree row witness data. -/
noncomputable def m2167 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2168 in the degree row witness data. -/
noncomputable def m2168 : CheckedMaskMove where
  level := 5
  source := 131551
  destination := 2939
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2169 in the degree row witness data. -/
noncomputable def m2169 : CheckedMaskMove where
  level := 5
  source := 655839
  destination := 7101
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2170 in the degree row witness data. -/
noncomputable def m2170 : CheckedMaskMove where
  level := 5
  source := 1503
  destination := 1007
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2171 in the degree row witness data. -/
noncomputable def m2171 : CheckedMaskMove where
  level := 5
  source := 1050079
  destination := 3965
  witness := ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2172 in the degree row witness data. -/
noncomputable def m2172 : CheckedMaskMove where
  level := 5
  source := 1704447
  destination := 15807
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2173 in the degree row witness data. -/
noncomputable def m2173 : CheckedMaskMove where
  level := 5
  source := 1705471
  destination := 15871
  witness := ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2174 in the degree row witness data. -/
noncomputable def m2174 : CheckedMaskMove where
  level := 5
  source := 1589759
  destination := 15807
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2175 in the degree row witness data. -/
noncomputable def m2175 : CheckedMaskMove where
  level := 5
  source := 1590783
  destination := 15871
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2176 in the degree row witness data. -/
noncomputable def m2176 : CheckedMaskMove where
  level := 4
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2177 in the degree row witness data. -/
noncomputable def m2177 : CheckedMaskMove where
  level := 5
  source := 524767
  destination := 2939
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.DegreeTransfer.P006
