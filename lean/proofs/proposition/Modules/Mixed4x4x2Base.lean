import MixedGroup
import EncodedSplit
import TreeCertificate

namespace E34C.Mixed4x4x2
def factors : List ℕ := [4, 4, 2]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (((a / 8) % 4 + 4 - (b / 8) % 4) % 4) * 8 + (((a / 2) % 4 + 4 - (b / 2) % 4) % 4) * 2 + ((a % 2 + 2 - b % 2) % 2)
def all := List.range 32
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 32 := by decide
theorem decode_code : ∀ a : Fin 32, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 1, 14, 15, 20, 21, 26, 27, 2, 3, 8, 9, 22, 23, 28, 29, 4, 5, 10, 11, 16, 17, 30, 31, 6, 7, 12, 13, 18, 19, 24, 25]
theorem ok0 : ValidCode 32 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 5, 7, 2, 4, 1, 3, 6, 8, 13, 15, 10, 12, 9, 11, 14, 16, 21, 23, 18, 20, 17, 19, 22, 24, 29, 31, 26, 28, 25, 27, 30]
theorem ok1 : ValidCode 32 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 24, 25, 26, 27]
theorem ok2 : ValidCode 32 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 14, 15, 9, 8, 10, 11, 13, 12, 20, 21, 23, 22, 16, 17, 19, 18, 26, 27, 29, 28, 30, 31, 25, 24]
theorem ok3 : ValidCode 32 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 1, 6, 7, 4, 5, 2, 3, 8, 9, 14, 15, 12, 13, 10, 11, 16, 17, 22, 23, 20, 21, 18, 19, 24, 25, 30, 31, 28, 29, 26, 27]
theorem ok4 : ValidCode 32 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 8, 9, 20, 21, 22, 23, 16, 17, 18, 19, 30, 31, 24, 25, 26, 27, 28, 29]
theorem ok5 : ValidCode 32 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 13, 12, 15, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 24, 27, 26, 29, 28, 31, 30]
theorem ok6 : ValidCode 32 diff (listCode amap6) := by decide
def amap7 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 16, 17, 18, 19, 26, 27, 28, 29, 30, 31, 24, 25]
theorem ok7 : ValidCode 32 diff (listCode amap7) := by decide
def amap8 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28, 29, 30, 31, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15]
theorem ok8 : ValidCode 32 diff (listCode amap8) := by decide
def amap9 : List ℕ := [0, 1, 18, 19, 4, 5, 22, 23, 26, 27, 12, 13, 30, 31, 8, 9, 20, 21, 6, 7, 16, 17, 2, 3, 14, 15, 24, 25, 10, 11, 28, 29]
theorem ok9 : ValidCode 32 diff (listCode amap9) := by decide
def amap10 : List ℕ := [0, 1, 6, 7, 4, 5, 2, 3, 9, 8, 15, 14, 13, 12, 11, 10, 16, 17, 22, 23, 20, 21, 18, 19, 25, 24, 31, 30, 29, 28, 27, 26]
theorem ok10 : ValidCode 32 diff (listCode amap10) := by decide
def amap11 : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14, 16, 17, 19, 18, 20, 21, 23, 22, 24, 25, 27, 26, 28, 29, 31, 30]
theorem ok11 : ValidCode 32 diff (listCode amap11) := by decide
def amap12 : List ℕ := [0, 1, 18, 19, 4, 5, 22, 23, 8, 9, 26, 27, 12, 13, 30, 31, 16, 17, 2, 3, 20, 21, 6, 7, 24, 25, 10, 11, 28, 29, 14, 15]
theorem ok12 : ValidCode 32 diff (listCode amap12) := by decide
def amap13 : List ℕ := [0, 1, 18, 19, 4, 5, 22, 23, 12, 13, 30, 31, 8, 9, 26, 27, 16, 17, 2, 3, 20, 21, 6, 7, 28, 29, 14, 15, 24, 25, 10, 11]
theorem ok13 : ValidCode 32 diff (listCode amap13) := by decide
def amap14 : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11, 13, 12, 14, 15, 16, 17, 19, 18, 20, 21, 23, 22, 25, 24, 26, 27, 29, 28, 30, 31]
theorem ok14 : ValidCode 32 diff (listCode amap14) := by decide
def amap15 : List ℕ := [0, 1, 6, 7, 4, 5, 2, 3, 12, 13, 10, 11, 8, 9, 14, 15, 16, 17, 22, 23, 20, 21, 18, 19, 28, 29, 26, 27, 24, 25, 30, 31]
theorem ok15 : ValidCode 32 diff (listCode amap15) := by decide
def amap16 : List ℕ := [0, 1, 18, 19, 4, 5, 22, 23, 24, 25, 10, 11, 28, 29, 14, 15, 16, 17, 2, 3, 20, 21, 6, 7, 8, 9, 26, 27, 12, 13, 30, 31]
theorem ok16 : ValidCode 32 diff (listCode amap16) := by decide
def amap17 : List ℕ := [0, 5, 2, 7, 4, 1, 6, 3, 13, 8, 15, 10, 9, 12, 11, 14, 16, 21, 18, 23, 20, 17, 22, 19, 29, 24, 31, 26, 25, 28, 27, 30]
theorem ok17 : ValidCode 32 diff (listCode amap17) := by decide
def amap18 : List ℕ := [0, 17, 2, 19, 4, 21, 6, 23, 26, 11, 28, 13, 30, 15, 24, 9, 20, 5, 22, 7, 16, 1, 18, 3, 14, 31, 8, 25, 10, 27, 12, 29]
theorem ok18 : ValidCode 32 diff (listCode amap18) := by decide
def amap19 : List ℕ := [0, 5, 2, 7, 4, 1, 6, 3, 8, 13, 10, 15, 12, 9, 14, 11, 16, 21, 18, 23, 20, 17, 22, 19, 24, 29, 26, 31, 28, 25, 30, 27]
theorem ok19 : ValidCode 32 diff (listCode amap19) := by decide
def amap20 : List ℕ := [0, 17, 2, 19, 4, 21, 6, 23, 8, 25, 10, 27, 12, 29, 14, 31, 16, 1, 18, 3, 20, 5, 22, 7, 24, 9, 26, 11, 28, 13, 30, 15]
theorem ok20 : ValidCode 32 diff (listCode amap20) := by decide
def amap21 : List ℕ := [0, 17, 2, 19, 4, 21, 6, 23, 24, 9, 26, 11, 28, 13, 30, 15, 16, 1, 18, 3, 20, 5, 22, 7, 8, 25, 10, 27, 12, 29, 14, 31]
theorem ok21 : ValidCode 32 diff (listCode amap21) := by decide
def amap22 : List ℕ := [0, 17, 18, 3, 4, 21, 22, 7, 10, 27, 28, 13, 14, 31, 24, 9, 20, 5, 6, 23, 16, 1, 2, 19, 30, 15, 8, 25, 26, 11, 12, 29]
theorem ok22 : ValidCode 32 diff (listCode amap22) := by decide
def amap23 : List ℕ := [0, 1, 22, 23, 4, 5, 18, 19, 26, 27, 8, 9, 30, 31, 12, 13, 20, 21, 2, 3, 16, 17, 6, 7, 14, 15, 28, 29, 10, 11, 24, 25]
theorem ok23 : ValidCode 32 diff (listCode amap23) := by decide
def amap24 : List ℕ := [0, 17, 18, 3, 4, 21, 22, 7, 8, 25, 26, 11, 12, 29, 30, 15, 16, 1, 2, 19, 20, 5, 6, 23, 24, 9, 10, 27, 28, 13, 14, 31]
theorem ok24 : ValidCode 32 diff (listCode amap24) := by decide
def amap25 : List ℕ := [0, 17, 18, 3, 4, 21, 22, 7, 12, 29, 30, 15, 8, 25, 26, 11, 16, 1, 2, 19, 20, 5, 6, 23, 28, 13, 14, 31, 24, 9, 10, 27]
theorem ok25 : ValidCode 32 diff (listCode amap25) := by decide
def amap26 : List ℕ := [0, 17, 2, 19, 4, 21, 6, 23, 25, 8, 27, 10, 29, 12, 31, 14, 16, 1, 18, 3, 20, 5, 22, 7, 9, 24, 11, 26, 13, 28, 15, 30]
theorem ok26 : ValidCode 32 diff (listCode amap26) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5), (6, amap6), (7, amap7), (8, amap8), (9, amap9), (10, amap10), (11, amap11), (12, amap12), (13, amap13), (14, amap14), (15, amap15), (16, amap16), (17, amap17), (18, amap18), (19, amap19), (20, amap20), (21, amap21), (22, amap22), (23, amap23), (24, amap24), (25, amap25), (26, amap26)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 32 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
def lookupIds (k : ℕ) : List ℕ := if k < 1247838464 then (if k < 21508224 then (if k < 18092160 then (if k < 336000 then (if k < 274560 then (if k < 4352 then (if k < 4160 then (if k = 64 then [0, 1, 2] else []) else (if k < 4224 then (if k = 4160 then [0, 3, 4] else []) else (if k = 4224 then [17, 18, 7] else []))) else (if k < 266496 then (if k < 266368 then (if k = 4352 then [1, 22, 17, 23] else []) else (if k = 266368 then [5, 6, 7, 8] else [])) else (if k < 270400 then (if k = 266496 then [9, 3, 10] else []) else (if k = 270400 then [5, 6, 7, 8] else [])))) else (if k < 295040 then (if k < 278656 then (if k < 278592 then (if k = 274560 then [5, 6, 7, 8] else []) else (if k = 278592 then [9, 3, 10] else [])) else (if k < 282688 then (if k = 278656 then [17, 18, 7] else []) else (if k = 282688 then [9, 3, 10] else []))) else (if k < 327808 then (if k < 295168 then (if k = 295040 then [19, 20] else []) else (if k = 295168 then [1, 24] else [])) else (if k < 327936 then (if k = 327808 then [17, 21] else []) else (if k = 327936 then [1, 25, 26] else []))))) else (if k < 17629312 then (if k < 17105152 then (if k < 17072384 then (if k < 17055872 then (if k = 336000 then [17, 21] else []) else (if k = 17055872 then [5, 6, 7, 8] else [])) else (if k < 17105024 then (if k = 17072384 then [11, 4, 12] else []) else (if k = 17105024 then [6, 2, 8] else []))) else (if k < 17317952 then (if k < 17113216 then (if k = 17105152 then [10, 13, 11, 8] else []) else (if k = 17113216 then [6, 2, 8] else [])) else (if k < 17580160 then (if k = 17317952 then [5, 6, 7, 8] else []) else (if k = 17580160 then [5, 6, 7, 8] else [])))) else (if k < 17838208 then (if k < 17830016 then (if k < 17637504 then (if k = 17629312 then [6, 2, 8] else []) else (if k = 17637504 then [6, 2, 8] else [])) else (if k < 17834048 then (if k = 17830016 then [5, 6, 7, 8] else []) else (if k = 17834048 then [5, 6, 7, 8] else []))) else (if k < 17891456 then (if k < 17858688 then (if k = 17838208 then [5, 6, 7, 8] else []) else (if k = 17858688 then [19, 20] else [])) else (if k < 17899648 then (if k = 17891456 then [17, 21] else []) else (if k = 17899648 then [17, 21] else [])))))) else (if k < 20975872 then (if k < 18940032 then (if k < 18878720 then (if k < 18358336 then (if k = 18092160 then [5, 6, 7, 8] else []) else (if k < 18624640 then (if k = 18358336 then [5, 6, 7, 8] else []) else (if k = 18624640 then [5, 6, 7, 8] else []))) else (if k < 18890880 then (if k < 18890816 then (if k = 18878720 then [11, 4, 12] else []) else (if k = 18890816 then [11, 4, 12] else [])) else (if k < 18894912 then (if k = 18890880 then [19, 20] else []) else (if k = 18894912 then [11, 4, 12] else [])))) else (if k < 19431680 then (if k < 18948224 then (if k < 18940160 then (if k = 18940032 then [19, 20] else []) else (if k = 18940160 then [1, 24] else [])) else (if k < 19169536 then (if k = 18948224 then [19, 20] else []) else (if k = 19169536 then [11, 4, 12] else []))) else (if k < 19955840 then (if k < 19464320 then (if k = 19431680 then [19, 20] else []) else (if k = 19464320 then [19, 20] else [])) else (if k < 20975744 then (if k = 19955840 then [19, 20] else []) else (if k = 20975744 then [6, 2, 8] else []))))) else (if k < 21237888 then (if k < 20988032 then (if k < 20983936 then (if k < 20979776 then (if k = 20975872 then [10, 13, 11, 8] else []) else (if k = 20979776 then [6, 2, 8] else [])) else (if k < 20987968 then (if k = 20983936 then [6, 2, 8] else []) else (if k = 20987968 then [10, 13, 11, 8] else []))) else (if k < 21004416 then (if k < 20992064 then (if k = 20988032 then [17, 21] else []) else (if k = 20992064 then [10, 13, 11, 8] else [])) else (if k < 21004544 then (if k = 21004416 then [19, 20] else []) else (if k = 21004544 then [1, 24] else [])))) else (if k < 21250112 then (if k < 21241920 then (if k < 21238016 then (if k = 21237888 then [6, 2, 8] else []) else (if k = 21238016 then [10, 13, 11, 8] else [])) else (if k < 21246080 then (if k = 21241920 then [6, 2, 8] else []) else (if k = 21246080 then [6, 2, 8] else []))) else (if k < 21500032 then (if k < 21254208 then (if k = 21250112 then [10, 13, 11, 8] else []) else (if k = 21254208 then [10, 13, 11, 8] else [])) else (if k < 21504064 then (if k = 21500032 then [6, 2, 8] else []) else (if k = 21504064 then [6, 2, 8] else []))))))) else (if k < 1158480000 then (if k < 1092681984 then (if k < 22085760 then (if k < 21762176 then (if k < 21512320 then (if k = 21508224 then [6, 2, 8] else []) else (if k < 21528704 then (if k = 21512320 then [17, 21] else []) else (if k = 21528704 then [19, 20] else []))) else (if k < 21770368 then (if k < 21766208 then (if k = 21762176 then [6, 2, 8] else []) else (if k = 21766208 then [6, 2, 8] else [])) else (if k < 22052992 then (if k = 21770368 then [6, 2, 8] else []) else (if k = 22052992 then [19, 20] else [])))) else (if k < 24150144 then (if k < 23101568 then (if k < 22618240 then (if k = 22085760 then [17, 21] else []) else (if k = 22618240 then [17, 21] else [])) else (if k < 23101696 then (if k = 23101568 then [19, 20] else []) else (if k = 23101696 then [1, 24] else []))) else (if k < 1091633280 then (if k < 24674432 then (if k = 24150144 then [19, 20] else []) else (if k = 24674432 then [19, 20] else [])) else (if k < 1091641472 then (if k = 1091633280 then [6, 2, 8] else []) else (if k = 1091641472 then [6, 2, 8] else []))))) else (if k < 1109459200 then (if k < 1095827584 then (if k < 1094746368 then (if k < 1094729856 then (if k = 1092681984 then [11, 4, 12] else []) else (if k = 1094729856 then [6, 2, 8] else [])) else (if k < 1095254144 then (if k = 1094746368 then [11, 4, 12] else []) else (if k = 1095254144 then [6, 2, 8] else []))) else (if k < 1096843520 then (if k < 1096360064 then (if k = 1095827584 then [6, 2, 8] else []) else (if k = 1096360064 then [6, 2, 8] else [])) else (if k < 1107624192 then (if k = 1096843520 then [11, 4, 12] else []) else (if k = 1107624192 then [6, 2, 8] else [])))) else (if k < 1113620736 then (if k < 1111523584 then (if k < 1111494912 then (if k = 1109459200 then [19, 20] else []) else (if k = 1111494912 then [6, 2, 8] else [])) else (if k < 1111757056 then (if k = 1111523584 then [19, 20] else []) else (if k = 1111757056 then [6, 2, 8] else []))) else (if k < 1129914496 then (if k < 1129382016 then (if k = 1113620736 then [19, 20] else []) else (if k = 1129382016 then [6, 2, 8] else [])) else (if k < 1158430848 then (if k = 1129914496 then [6, 2, 8] else []) else (if k = 1158430848 then [5, 6, 7, 8] else [])))))) else (if k < 1196175488 then (if k < 1162092608 then (if k < 1159209024 then (if k < 1158488192 then (if k = 1158480000 then [6, 2, 8] else []) else (if k < 1158688896 then (if k = 1158488192 then [6, 2, 8] else []) else (if k = 1158688896 then [5, 6, 7, 8] else []))) else (if k < 1161830464 then (if k < 1160020224 then (if k = 1159209024 then [5, 6, 7, 8] else []) else (if k = 1160020224 then [11, 4, 12] else [])) else (if k < 1161834624 then (if k = 1161830464 then [6, 2, 8] else []) else (if k = 1161834624 then [6, 2, 8] else [])))) else (if k < 1162616896 then (if k < 1162354752 then (if k < 1162096768 then (if k = 1162092608 then [6, 2, 8] else []) else (if k = 1162096768 then [6, 2, 8] else [])) else (if k < 1162358912 then (if k = 1162354752 then [6, 2, 8] else []) else (if k = 1162358912 then [6, 2, 8] else []))) else (if k < 1192042624 then (if k < 1162621056 then (if k = 1162616896 then [6, 2, 8] else []) else (if k = 1162621056 then [6, 2, 8] else [])) else (if k < 1195913344 then (if k = 1192042624 then [6, 2, 8] else []) else (if k = 1195913344 then [6, 2, 8] else []))))) else (if k < 1243676800 then (if k < 1231061248 then (if k < 1212420352 then (if k < 1209081984 then (if k = 1196175488 then [6, 2, 8] else []) else (if k = 1209081984 then [19, 20] else [])) else (if k < 1212694656 then (if k = 1212420352 then [11, 4, 12] else []) else (if k = 1212694656 then [19, 20] else []))) else (if k < 1242628224 then (if k < 1242595456 then (if k = 1231061248 then [11, 4, 12] else []) else (if k = 1242595456 then [19, 20] else [])) else (if k < 1243627648 then (if k = 1242628224 then [19, 20] else []) else (if k = 1243627648 then [19, 20] else [])))) else (if k < 1245741184 then (if k < 1245724800 then (if k < 1245724736 then (if k = 1243676800 then [19, 20] else []) else (if k = 1245724736 then [14, 15, 16] else [])) else (if k < 1245728832 then (if k = 1245724800 then [19, 20] else []) else (if k = 1245728832 then [14, 15, 16] else []))) else (if k < 1245986880 then (if k < 1245974784 then (if k = 1245741184 then [19, 20] else []) else (if k = 1245974784 then [14, 15, 16] else [])) else (if k < 1245990976 then (if k = 1245986880 then [14, 15, 16] else []) else (if k = 1245990976 then [14, 15, 16] else [])))))))) else (if k < 1411678464 then (if k < 1360535616 then (if k < 1343238272 then (if k < 1292140800 then (if k < 1277186112 then (if k < 1248886912 then (if k = 1247838464 then [19, 20] else []) else (if k < 1249411200 then (if k = 1248886912 then [19, 20] else []) else (if k = 1249411200 then [19, 20] else []))) else (if k < 1279819904 then (if k < 1277239424 then (if k = 1277186112 then [11, 4, 12] else []) else (if k = 1277239424 then [19, 20] else [])) else (if k < 1282441344 then (if k = 1279819904 then [19, 20] else []) else (if k = 1282441344 then [19, 20] else [])))) else (if k < 1342718016 then (if k < 1293959232 then (if k < 1293947136 then (if k = 1292140800 then [11, 4, 12] else []) else (if k = 1293947136 then [11, 4, 12] else [])) else (if k < 1342455936 then (if k = 1293959232 then [11, 4, 12] else []) else (if k = 1342455936 then [6, 2, 8] else []))) else (if k < 1343230080 then (if k < 1342980224 then (if k = 1342718016 then [6, 2, 8] else []) else (if k = 1342980224 then [6, 2, 8] else [])) else (if k < 1343234112 then (if k = 1343230080 then [6, 2, 8] else []) else (if k = 1343234112 then [6, 2, 8] else []))))) else (if k < 1359290496 then (if k < 1346646144 then (if k < 1343758400 then (if k < 1343492224 then (if k = 1343238272 then [6, 2, 8] else []) else (if k = 1343492224 then [6, 2, 8] else [])) else (if k < 1344024704 then (if k = 1343758400 then [6, 2, 8] else []) else (if k = 1344024704 then [6, 2, 8] else []))) else (if k < 1347166272 then (if k < 1347162240 then (if k = 1346646144 then [6, 2, 8] else []) else (if k = 1347162240 then [6, 2, 8] else [])) else (if k < 1359233152 then (if k = 1347166272 then [6, 2, 8] else []) else (if k = 1359233152 then [6, 2, 8] else [])))) else (if k < 1360007296 then (if k < 1359757440 then (if k < 1359495232 then (if k = 1359290496 then [6, 2, 8] else []) else (if k = 1359495232 then [6, 2, 8] else [])) else (if k < 1359806592 then (if k = 1359757440 then [6, 2, 8] else []) else (if k = 1359806592 then [6, 2, 8] else []))) else (if k < 1360015488 then (if k < 1360011328 then (if k = 1360007296 then [6, 2, 8] else []) else (if k = 1360011328 then [6, 2, 8] else [])) else (if k < 1360269440 then (if k = 1360015488 then [6, 2, 8] else []) else (if k = 1360269440 then [6, 2, 8] else [])))))) else (if k < 1383104640 then (if k < 1377046656 then (if k < 1361072192 then (if k < 1360801920 then (if k = 1360535616 then [6, 2, 8] else []) else (if k < 1361068096 then (if k = 1360801920 then [6, 2, 8] else []) else (if k = 1361068096 then [11, 4, 12] else []))) else (if k < 1363677312 then (if k < 1363161216 then (if k = 1361072192 then [11, 4, 12] else []) else (if k = 1363161216 then [6, 2, 8] else [])) else (if k < 1363681344 then (if k = 1363677312 then [6, 2, 8] else []) else (if k = 1363681344 then [6, 2, 8] else [])))) else (if k < 1380192384 then (if k < 1377579136 then (if k < 1377312832 then (if k = 1377046656 then [6, 2, 8] else []) else (if k = 1377312832 then [6, 2, 8] else [])) else (if k < 1378910336 then (if k = 1377579136 then [6, 2, 8] else []) else (if k = 1378910336 then [19, 20] else []))) else (if k < 1380724864 then (if k < 1380196416 then (if k = 1380192384 then [6, 2, 8] else []) else (if k = 1380196416 then [6, 2, 8] else [])) else (if k < 1382056064 then (if k = 1380724864 then [6, 2, 8] else []) else (if k = 1382056064 then [19, 20] else []))))) else (if k < 1397239936 then (if k < 1394090048 then (if k < 1393369216 then (if k < 1392836736 then (if k = 1383104640 then [19, 20] else []) else (if k = 1392836736 then [6, 2, 8] else [])) else (if k < 1393823872 then (if k = 1393369216 then [6, 2, 8] else []) else (if k = 1393823872 then [6, 2, 8] else []))) else (if k < 1396707456 then (if k < 1394356352 then (if k = 1394090048 then [6, 2, 8] else []) else (if k = 1394356352 then [6, 2, 8] else [])) else (if k < 1396711488 then (if k = 1396707456 then [6, 2, 8] else []) else (if k = 1396711488 then [6, 2, 8] else [])))) else (if k < 1410408576 then (if k < 1409622144 then (if k < 1409581312 then (if k = 1397239936 then [6, 2, 8] else []) else (if k = 1409581312 then [11, 4, 12] else [])) else (if k < 1410146432 then (if k = 1409622144 then [6, 2, 8] else []) else (if k = 1410146432 then [6, 2, 8] else []))) else (if k < 1411403840 then (if k < 1411387648 then (if k = 1410408576 then [17, 21] else []) else (if k = 1411387648 then [11, 4, 12] else [])) else (if k < 1411457152 then (if k = 1411403840 then [11, 4, 12] else []) else (if k = 1411457152 then [19, 20] else []))))))) else (if k < 1431048320 then (if k < 1426358528 then (if k < 1414008960 then (if k < 1413746944 then (if k < 1413500992 then (if k = 1411678464 then [11, 4, 12] else []) else (if k < 1413746816 then (if k = 1413500992 then [10, 13, 11, 8] else []) else (if k = 1413746816 then [6, 2, 8] else []))) else (if k < 1413755008 then (if k < 1413750848 then (if k = 1413746944 then [10, 13, 11, 8] else []) else (if k = 1413750848 then [6, 2, 8] else [])) else (if k < 1413759040 then (if k = 1413755008 then [6, 2, 8] else []) else (if k = 1413759040 then [10, 13, 11, 8] else [])))) else (if k < 1414271104 then (if k < 1414021248 then (if k < 1414017152 then (if k = 1414008960 then [6, 2, 8] else []) else (if k = 1414017152 then [6, 2, 8] else [])) else (if k < 1414037632 then (if k = 1414021248 then [17, 21] else []) else (if k = 1414037632 then [19, 20] else []))) else (if k < 1415610496 then (if k < 1414275136 then (if k = 1414271104 then [6, 2, 8] else []) else (if k = 1414275136 then [6, 2, 8] else [])) else (if k < 1415610624 then (if k = 1415610496 then [19, 20] else []) else (if k = 1415610624 then [1, 24] else []))))) else (if k < 1430261888 then (if k < 1426915456 then (if k < 1426391296 then (if k < 1426391168 then (if k = 1426358528 then [11, 4, 12] else []) else (if k = 1426391168 then [6, 2, 8] else [])) else (if k < 1426399360 then (if k = 1426391296 then [10, 13, 11, 8] else []) else (if k = 1426399360 then [6, 2, 8] else []))) else (if k < 1428176960 then (if k < 1428164864 then (if k = 1426915456 then [6, 2, 8] else []) else (if k = 1428164864 then [11, 4, 12] else [])) else (if k < 1428455680 then (if k = 1428176960 then [11, 4, 12] else []) else (if k = 1428455680 then [11, 4, 12] else [])))) else (if k < 1430274112 then (if k < 1430265920 then (if k < 1430262016 then (if k = 1430261888 then [6, 2, 8] else []) else (if k = 1430262016 then [10, 13, 11, 8] else [])) else (if k < 1430270080 then (if k = 1430265920 then [6, 2, 8] else []) else (if k = 1430270080 then [6, 2, 8] else []))) else (if k < 1430786176 then (if k < 1430540352 then (if k = 1430274112 then [10, 13, 11, 8] else []) else (if k = 1430540352 then [10, 13, 11, 8] else [])) else (if k < 1430790208 then (if k = 1430786176 then [6, 2, 8] else []) else (if k = 1430790208 then [6, 2, 8] else [])))))) else (if k < 1463820352 then (if k < 1447571584 then (if k < 1445495040 then (if k < 1443700864 then (if k < 1431056512 then (if k = 1431048320 then [6, 2, 8] else []) else (if k = 1431056512 then [6, 2, 8] else [])) else (if k < 1445011584 then (if k = 1443700864 then [6, 2, 8] else []) else (if k = 1445011584 then [19, 20] else []))) else (if k < 1447301248 then (if k < 1446019200 then (if k = 1445495040 then [19, 20] else []) else (if k = 1446019200 then [19, 20] else [])) else (if k < 1447305280 then (if k = 1447301248 then [6, 2, 8] else []) else (if k = 1447305280 then [6, 2, 8] else [])))) else (if k < 1450213504 then (if k < 1447833728 then (if k < 1447592064 then (if k = 1447571584 then [6, 2, 8] else []) else (if k = 1447592064 then [19, 20] else [])) else (if k < 1449164928 then (if k = 1447833728 then [6, 2, 8] else []) else (if k = 1449164928 then [19, 20] else []))) else (if k < 1460478080 then (if k < 1459945600 then (if k = 1450213504 then [19, 20] else []) else (if k = 1459945600 then [6, 2, 8] else [])) else (if k < 1463816320 then (if k = 1460478080 then [6, 2, 8] else []) else (if k = 1463816320 then [6, 2, 8] else []))))) else (if k < 1560576256 then (if k < 1481146496 then (if k < 1464610944 then (if k < 1464348800 then (if k = 1463820352 then [6, 2, 8] else []) else (if k = 1464348800 then [6, 2, 8] else [])) else (if k < 1478566016 then (if k = 1464610944 then [6, 2, 8] else []) else (if k = 1478566016 then [19, 20] else []))) else (if k < 1484292224 then (if k < 1483767936 then (if k = 1481146496 then [19, 20] else []) else (if k = 1483767936 then [19, 20] else [])) else (if k < 1545621568 then (if k = 1484292224 then [19, 20] else []) else (if k = 1545621568 then [11, 4, 12] else [])))) else (if k < 1579171968 then (if k < 1562394688 then (if k < 1562382592 then (if k = 1560576256 then [11, 4, 12] else []) else (if k = 1562382592 then [11, 4, 12] else [])) else (if k < 1578139776 then (if k = 1562394688 then [11, 4, 12] else []) else (if k = 1578139776 then [19, 20] else []))) else (if k < 1581285504 then (if k < 1579221120 then (if k = 1579171968 then [19, 20] else []) else (if k = 1579221120 then [19, 20] else [])) else (if k < 1584431232 then (if k = 1581285504 then [19, 20] else []) else (if k = 1584431232 then [19, 20] else []))))))))
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  lookupIds (p.labels.foldl (fun k x => 64*k+x.2) 1)
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 32 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 4294967295⟩],
  [⟨true, 1, 2863311530⟩, ⟨false, 1, 1431655765⟩],
  [⟨true, 6, 3233857728⟩, ⟨false, 2, 1061109567⟩],
  [⟨true, 7, 2155905152⟩, ⟨true, 5, 1077952576⟩, ⟨false, 1, 707406378⟩, ⟨false, 3, 353703189⟩],
  [⟨true, 4, 4042322160⟩, ⟨false, 4, 252645135⟩],
  [⟨true, 5, 2694881440⟩, ⟨true, 3, 1347440720⟩, ⟨false, 3, 168430090⟩, ⟨false, 5, 84215045⟩],
  [⟨true, 2, 4244438268⟩, ⟨false, 6, 50529027⟩],
  [⟨true, 3, 2829625512⟩, ⟨true, 1, 1414812756⟩, ⟨false, 5, 33686018⟩, ⟨false, 7, 16843009⟩],
  [⟨true, 24, 4278190080⟩, ⟨false, 8, 16777215⟩],
  [⟨true, 25, 2852126720⟩, ⟨true, 23, 1426063360⟩, ⟨false, 7, 11184810⟩, ⟨false, 9, 5592405⟩],
  [⟨true, 30, 3221225472⟩, ⟨true, 22, 1056964608⟩, ⟨false, 2, 12632256⟩, ⟨false, 10, 4144959⟩],
  [⟨true, 31, 2147483648⟩, ⟨true, 29, 1073741824⟩, ⟨true, 23, 704643072⟩, ⟨true, 21, 352321536⟩, ⟨false, 1, 8421504⟩, ⟨false, 3, 4210752⟩, ⟨false, 9, 2763306⟩, ⟨false, 11, 1381653⟩],
  [⟨true, 28, 4026531840⟩, ⟨true, 20, 251658240⟩, ⟨false, 4, 15790320⟩, ⟨false, 12, 986895⟩],
  [⟨true, 29, 2684354560⟩, ⟨true, 27, 1342177280⟩, ⟨true, 21, 167772160⟩, ⟨true, 19, 83886080⟩, ⟨false, 3, 10526880⟩, ⟨false, 5, 5263440⟩, ⟨false, 11, 657930⟩, ⟨false, 13, 328965⟩],
  [⟨true, 26, 4227858432⟩, ⟨true, 18, 50331648⟩, ⟨false, 6, 16579836⟩, ⟨false, 14, 197379⟩],
  [⟨true, 27, 2818572288⟩, ⟨true, 25, 1409286144⟩, ⟨true, 19, 33554432⟩, ⟨true, 17, 16777216⟩, ⟨false, 5, 11053224⟩, ⟨false, 7, 5526612⟩, ⟨false, 13, 131586⟩, ⟨false, 15, 65793⟩],
  [⟨true, 16, 4294901760⟩, ⟨false, 16, 65535⟩],
  [⟨true, 17, 2863267840⟩, ⟨true, 15, 1431633920⟩, ⟨false, 15, 43690⟩, ⟨false, 17, 21845⟩],
  [⟨true, 22, 3233808384⟩, ⟨true, 14, 1061093376⟩, ⟨false, 10, 49344⟩, ⟨false, 18, 16191⟩],
  [⟨true, 23, 2155872256⟩, ⟨true, 21, 1077936128⟩, ⟨true, 15, 707395584⟩, ⟨true, 13, 353697792⟩, ⟨false, 9, 32896⟩, ⟨false, 11, 16448⟩, ⟨false, 17, 10794⟩, ⟨false, 19, 5397⟩],
  [⟨true, 20, 4042260480⟩, ⟨true, 12, 252641280⟩, ⟨false, 12, 61680⟩, ⟨false, 20, 3855⟩],
  [⟨true, 21, 2694840320⟩, ⟨true, 19, 1347420160⟩, ⟨true, 13, 168427520⟩, ⟨true, 11, 84213760⟩, ⟨false, 11, 41120⟩, ⟨false, 13, 20560⟩, ⟨false, 19, 2570⟩, ⟨false, 21, 1285⟩],
  [⟨true, 18, 4244373504⟩, ⟨true, 10, 50528256⟩, ⟨false, 14, 64764⟩, ⟨false, 22, 771⟩],
  [⟨true, 19, 2829582336⟩, ⟨true, 17, 1414791168⟩, ⟨true, 11, 33685504⟩, ⟨true, 9, 16842752⟩, ⟨false, 13, 43176⟩, ⟨false, 15, 21588⟩, ⟨false, 21, 514⟩, ⟨false, 23, 257⟩],
  [⟨true, 8, 4294967040⟩, ⟨false, 24, 255⟩],
  [⟨true, 9, 2863311360⟩, ⟨true, 7, 1431655680⟩, ⟨false, 23, 170⟩, ⟨false, 25, 85⟩],
  [⟨true, 14, 3233857536⟩, ⟨true, 6, 1061109504⟩, ⟨false, 18, 192⟩, ⟨false, 26, 63⟩],
  [⟨true, 15, 2155905024⟩, ⟨true, 13, 1077952512⟩, ⟨true, 7, 707406336⟩, ⟨true, 5, 353703168⟩, ⟨false, 17, 128⟩, ⟨false, 19, 64⟩, ⟨false, 25, 42⟩, ⟨false, 27, 21⟩],
  [⟨true, 12, 4042321920⟩, ⟨true, 4, 252645120⟩, ⟨false, 20, 240⟩, ⟨false, 28, 15⟩],
  [⟨true, 13, 2694881280⟩, ⟨true, 11, 1347440640⟩, ⟨true, 5, 168430080⟩, ⟨true, 3, 84215040⟩, ⟨false, 19, 160⟩, ⟨false, 21, 80⟩, ⟨false, 27, 10⟩, ⟨false, 29, 5⟩],
  [⟨true, 10, 4244438016⟩, ⟨true, 2, 50529024⟩, ⟨false, 22, 252⟩, ⟨false, 30, 3⟩],
  [⟨true, 11, 2829625344⟩, ⟨true, 9, 1414812672⟩, ⟨true, 3, 33686016⟩, ⟨true, 1, 16843008⟩, ⟨false, 21, 168⟩, ⟨false, 23, 84⟩, ⟨false, 29, 2⟩, ⟨false, 31, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 32, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 32 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Mixed4x4x2
