import MixedGroup
import EncodedSplit
import TreeCertificate
import SortedMin

namespace E34C.Sorted28
def factors : List ℕ := [28]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (a + 28 - b) % 28
def all := List.range 28
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 28 := by decide
theorem decode_code : ∀ a : Fin 28, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 2, 5, 8, 11, 14, 17, 20, 23, 26, 1, 4, 7, 10, 13, 16, 19, 22, 25]
theorem ok0 : ValidCode 28 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 19, 10, 1, 20, 11, 2, 21, 12, 3, 22, 13, 4, 23, 14, 5, 24, 15, 6, 25, 16, 7, 26, 17, 8, 27, 18, 9]
theorem ok1 : ValidCode 28 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 11, 22, 5, 16, 27, 10, 21, 4, 15, 26, 9, 20, 3, 14, 25, 8, 19, 2, 13, 24, 7, 18, 1, 12, 23, 6, 17]
theorem ok2 : ValidCode 28 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 17, 6, 23, 12, 1, 18, 7, 24, 13, 2, 19, 8, 25, 14, 3, 20, 9, 26, 15, 4, 21, 10, 27, 16, 5, 22, 11]
theorem ok3 : ValidCode 28 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 15, 2, 17, 4, 19, 6, 21, 8, 23, 10, 25, 12, 27, 14, 1, 16, 3, 18, 5, 20, 7, 22, 9, 24, 11, 26, 13]
theorem ok4 : ValidCode 28 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 5, 10, 15, 20, 25, 2, 7, 12, 17, 22, 27, 4, 9, 14, 19, 24, 1, 6, 11, 16, 21, 26, 3, 8, 13, 18, 23]
theorem ok5 : ValidCode 28 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 25, 22, 19, 16, 13, 10, 7, 4, 1, 26, 23, 20, 17, 14, 11, 8, 5, 2, 27, 24, 21, 18, 15, 12, 9, 6, 3]
theorem ok6 : ValidCode 28 diff (listCode amap6) := by decide
def amap7 : List ℕ := [0, 13, 26, 11, 24, 9, 22, 7, 20, 5, 18, 3, 16, 1, 14, 27, 12, 25, 10, 23, 8, 21, 6, 19, 4, 17, 2, 15]
theorem ok7 : ValidCode 28 diff (listCode amap7) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5), (6, amap6), (7, amap7)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 28 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
def lookupIds (k : ℕ) : List ℕ := if k < 1178091648 then (if k < 21012608 then (if k < 360576 then (if k < 303360 then (if k < 278656 then (if k < 4544 then (if k < 4224 then (if k = 64 then [0, 1, 2, 3] else []) else (if k < 4352 then (if k = 4224 then [4] else []) else (if k = 4352 then [4] else []))) else (if k < 4992 then (if k = 4544 then [5, 6, 3, 7] else []) else (if k < 271232 then (if k = 4992 then [0, 1, 2, 3] else []) else (if k = 271232 then [4] else [])))) else (if k < 286976 then (if k < 279424 then (if k = 278656 then [4] else []) else (if k < 286848 then (if k = 279424 then [4] else []) else (if k = 286848 then [4] else []))) else (if k < 295168 then (if k < 295040 then (if k = 286976 then [4] else []) else (if k = 295040 then [4] else [])) else (if k < 303232 then (if k = 295168 then [4] else []) else (if k = 303232 then [4] else []))))) else (if k < 327808 then (if k < 319616 then (if k < 311424 then (if k = 303360 then [4] else []) else (if k < 311552 then (if k = 311424 then [4] else []) else (if k = 311552 then [4] else []))) else (if k < 319744 then (if k = 319616 then [4] else []) else (if k < 319936 then (if k = 319744 then [4] else []) else (if k = 319936 then [5, 6, 3, 7] else [])))) else (if k < 344192 then (if k < 336000 then (if k = 327808 then [4] else []) else (if k < 336128 then (if k = 336000 then [4] else []) else (if k = 336128 then [4] else []))) else (if k < 352384 then (if k < 344320 then (if k = 344192 then [4] else []) else (if k = 344320 then [4] else [])) else (if k < 352512 then (if k = 352384 then [4] else []) else (if k = 352512 then [4] else [])))))) else (if k < 19947776 then (if k < 18891648 then (if k < 18359168 then (if k < 368896 then (if k = 360576 then [4] else []) else (if k < 17834880 then (if k = 368896 then [4] else []) else (if k = 17834880 then [4] else []))) else (if k < 18367360 then (if k = 18359168 then [4] else []) else (if k < 18890880 then (if k = 18367360 then [4] else []) else (if k = 18890880 then [4] else [])))) else (if k < 19431680 then (if k < 19407744 then (if k = 18891648 then [4] else []) else (if k < 19415168 then (if k = 19407744 then [4] else []) else (if k = 19415168 then [4] else []))) else (if k < 19940224 then (if k < 19939456 then (if k = 19431680 then [4] else []) else (if k = 19939456 then [4] else [])) else (if k < 19947648 then (if k = 19940224 then [4] else []) else (if k = 19947648 then [4] else []))))) else (if k < 20480256 then (if k < 20463744 then (if k < 19955840 then (if k = 19947776 then [4] else []) else (if k < 19964160 then (if k = 19955840 then [4] else []) else (if k = 19964160 then [4] else []))) else (if k < 20471936 then (if k = 20463744 then [4] else []) else (if k < 20472064 then (if k = 20471936 then [4] else []) else (if k = 20472064 then [4] else [])))) else (if k < 20988032 then (if k < 20488320 then (if k = 20480256 then [4] else []) else (if k < 20496640 then (if k = 20488320 then [4] else []) else (if k = 20496640 then [4] else []))) else (if k < 20996224 then (if k < 20988800 then (if k = 20988032 then [4] else []) else (if k = 20988800 then [4] else [])) else (if k < 21004416 then (if k = 20996224 then [4] else []) else (if k = 21004416 then [4] else []))))))) else (if k < 22601984 then (if k < 22044928 then (if k < 21537024 then (if k < 21520640 then (if k < 21020800 then (if k = 21012608 then [4] else []) else (if k < 21512320 then (if k = 21020800 then [4] else []) else (if k = 21512320 then [4] else []))) else (if k < 21528704 then (if k = 21520640 then [4] else []) else (if k < 21528832 then (if k = 21528704 then [4] else []) else (if k = 21528832 then [4] else [])))) else (if k < 22029184 then (if k < 21545216 then (if k = 21537024 then [4] else []) else (if k < 21553280 then (if k = 21545216 then [4] else []) else (if k = 21553280 then [4] else []))) else (if k < 22037376 then (if k < 22036608 then (if k = 22029184 then [4] else []) else (if k = 22036608 then [4] else [])) else (if k < 22044800 then (if k = 22037376 then [4] else []) else (if k = 22044800 then [4] else []))))) else (if k < 22085760 then (if k < 22069376 then (if k < 22052992 then (if k = 22044928 then [4] else []) else (if k < 22061312 then (if k = 22052992 then [4] else []) else (if k = 22061312 then [4] else []))) else (if k < 22077568 then (if k = 22069376 then [4] else []) else (if k < 22077696 then (if k = 22077568 then [4] else []) else (if k = 22077696 then [4] else [])))) else (if k < 22569088 then (if k < 22094080 then (if k = 22085760 then [4] else []) else (if k < 22560896 then (if k = 22094080 then [4] else []) else (if k = 22560896 then [4] else []))) else (if k < 22577408 then (if k < 22569216 then (if k = 22569088 then [4] else []) else (if k = 22569216 then [4] else [])) else (if k < 22585472 then (if k = 22577408 then [4] else []) else (if k = 22585472 then [4] else [])))))) else (if k < 23602048 then (if k < 23085952 then (if k < 22626560 then (if k < 22610048 then (if k = 22601984 then [4] else []) else (if k < 22618240 then (if k = 22610048 then [4] else []) else (if k = 22618240 then [4] else []))) else (if k < 23077760 then (if k = 22626560 then [4] else []) else (if k < 23085184 then (if k = 23077760 then [4] else []) else (if k = 23085184 then [4] else [])))) else (if k < 23117952 then (if k < 23101568 then (if k = 23085952 then [4] else []) else (if k < 23109760 then (if k = 23101568 then [4] else []) else (if k = 23109760 then [4] else []))) else (if k < 23134336 then (if k < 23126144 then (if k = 23117952 then [4] else []) else (if k = 23126144 then [4] else [])) else (if k < 23150720 then (if k = 23134336 then [4] else []) else (if k = 23150720 then [4] else []))))) else (if k < 1112047872 then (if k < 23634176 then (if k < 23610240 then (if k = 23602048 then [4] else []) else (if k < 23625984 then (if k = 23610240 then [4] else []) else (if k = 23625984 then [4] else []))) else (if k < 23650560 then (if k < 23642368 then (if k = 23634176 then [4] else []) else (if k = 23642368 then [4] else [])) else (if k < 23666944 then (if k = 23650560 then [4] else []) else (if k = 23666944 then [4] else [])))) else (if k < 1114153216 then (if k < 1112596736 then (if k = 1112047872 then [4] else []) else (if k < 1114145024 then (if k = 1112596736 then [4] else []) else (if k = 1114145024 then [4] else []))) else (if k < 1114185984 then (if k < 1114161408 then (if k = 1114153216 then [4] else []) else (if k = 1114161408 then [4] else [])) else (if k < 1177035648 then (if k = 1114185984 then [4] else []) else (if k = 1177035648 then [4] else [])))))))) else (if k < 1345347840 then (if k < 1278771456 then (if k < 1213227136 then (if k < 1179713664 then (if k < 1179140224 then (if k < 1178615936 then (if k = 1178091648 then [4] else []) else (if k < 1178616704 then (if k = 1178615936 then [4] else []) else (if k = 1178616704 then [4] else []))) else (if k < 1179181184 then (if k = 1179140224 then [4] else []) else (if k < 1179664512 then (if k = 1179181184 then [4] else []) else (if k = 1179664512 then [4] else [])))) else (if k < 1180246144 then (if k < 1179721984 then (if k = 1179713664 then [4] else []) else (if k < 1180188800 then (if k = 1179721984 then [4] else []) else (if k = 1180188800 then [4] else []))) else (if k < 1180713856 then (if k < 1180254464 then (if k = 1180246144 then [4] else []) else (if k = 1180254464 then [4] else [])) else (if k < 1211129984 then (if k = 1180713856 then [4] else []) else (if k = 1211129984 then [4] else []))))) else (if k < 1246257408 then (if k < 1245208704 then (if k < 1243627648 then (if k = 1213227136 then [4] else []) else (if k < 1244684544 then (if k = 1243627648 then [4] else []) else (if k = 1244684544 then [4] else []))) else (if k < 1245724800 then (if k = 1245208704 then [4] else []) else (if k < 1245741184 then (if k = 1245724800 then [4] else []) else (if k = 1245741184 then [4] else [])))) else (if k < 1247838336 then (if k < 1246281984 then (if k = 1246257408 then [4] else []) else (if k < 1247821952 then (if k = 1246281984 then [4] else []) else (if k = 1247821952 then [4] else []))) else (if k < 1248338816 then (if k < 1247871104 then (if k = 1247838336 then [4] else []) else (if k = 1247871104 then [4] else [])) else (if k < 1277706368 then (if k = 1248338816 then [4] else []) else (if k = 1277706368 then [4] else [])))))) else (if k < 1311793408 then (if k < 1280893184 then (if k < 1279820032 then (if k < 1279295616 then (if k = 1278771456 then [4] else []) else (if k < 1279303808 then (if k = 1279295616 then [4] else []) else (if k = 1279303808 then [4] else []))) else (if k < 1279828224 then (if k = 1279820032 then [4] else []) else (if k < 1280868608 then (if k = 1279828224 then [4] else []) else (if k = 1280868608 then [4] else [])))) else (if k < 1310736512 then (if k < 1281917184 then (if k = 1280893184 then [4] else []) else (if k < 1281958144 then (if k = 1281917184 then [4] else []) else (if k = 1281958144 then [4] else []))) else (if k < 1311785088 then (if k < 1311277312 then (if k = 1310736512 then [4] else []) else (if k = 1311277312 then [4] else [])) else (if k < 1311793280 then (if k = 1311785088 then [4] else []) else (if k = 1311793280 then [4] else []))))) else (if k < 1314431104 then (if k < 1313898624 then (if k < 1311801472 then (if k = 1311793408 then [4] else []) else (if k < 1313882240 then (if k = 1311801472 then [4] else []) else (if k = 1313882240 then [4] else []))) else (if k < 1313915008 then (if k < 1313906944 then (if k = 1313898624 then [4] else []) else (if k = 1313906944 then [4] else [])) else (if k < 1314414720 then (if k = 1313915008 then [4] else []) else (if k = 1314414720 then [4] else [])))) else (if k < 1314963584 then (if k < 1314930816 then (if k = 1314431104 then [4] else []) else (if k < 1314947200 then (if k = 1314930816 then [4] else []) else (if k = 1314947200 then [4] else []))) else (if k < 1315471616 then (if k < 1314996352 then (if k = 1314963584 then [4] else []) else (if k = 1314996352 then [4] else [])) else (if k < 1345347712 then (if k = 1315471616 then [4] else []) else (if k = 1345347712 then [4] else []))))))) else (if k < 1413505152 then (if k < 1379967104 then (if k < 1347469440 then (if k < 1346937088 then (if k < 1345364224 then (if k = 1345347840 then [4] else []) else (if k < 1345872128 then (if k = 1345364224 then [4] else []) else (if k = 1345872128 then [4] else []))) else (if k < 1346945280 then (if k = 1346937088 then [4] else []) else (if k < 1347444864 then (if k = 1346945280 then [4] else []) else (if k = 1347444864 then [4] else [])))) else (if k < 1377313664 then (if k < 1348509824 then (if k = 1347469440 then [4] else []) else (if k < 1349042432 then (if k = 1348509824 then [4] else []) else (if k = 1349042432 then [4] else []))) else (if k < 1378918656 then (if k < 1378369664 then (if k = 1377313664 then [4] else []) else (if k = 1378369664 then [4] else [])) else (if k < 1379942528 then (if k = 1378918656 then [4] else []) else (if k = 1379942528 then [4] else []))))) else (if k < 1382088832 then (if k < 1381564544 then (if k < 1380999424 then (if k = 1379967104 then [4] else []) else (if k < 1381539968 then (if k = 1380999424 then [4] else []) else (if k = 1381539968 then [4] else []))) else (if k < 1382039680 then (if k = 1381564544 then [4] else []) else (if k < 1382064256 then (if k = 1382039680 then [4] else []) else (if k = 1382064256 then [4] else [])))) else (if k < 1382596864 then (if k < 1382556544 then (if k = 1382088832 then [4] else []) else (if k < 1382588672 then (if k = 1382556544 then [4] else []) else (if k = 1382588672 then [4] else []))) else (if k < 1411399808 then (if k < 1410343808 then (if k = 1382596864 then [4] else []) else (if k = 1410343808 then [4] else [])) else (if k < 1412972672 then (if k = 1411399808 then [4] else []) else (if k = 1412972672 then [4] else [])))))) else (if k < 1448132736 then (if k < 1416159488 then (if k < 1414037632 then (if k < 1414021248 then (if k = 1413505152 then [4] else []) else (if k < 1414029568 then (if k = 1414021248 then [4] else []) else (if k = 1414029568 then [4] else []))) else (if k < 1414062208 then (if k = 1414037632 then [4] else []) else (if k < 1415078144 then (if k = 1414062208 then [4] else []) else (if k = 1415078144 then [4] else [])))) else (if k < 1447592192 then (if k < 1446002816 then (if k = 1416159488 then [4] else []) else (if k < 1446003584 then (if k = 1446002816 then [4] else []) else (if k = 1446003584 then [4] else []))) else (if k < 1448108160 then (if k < 1448099968 then (if k = 1447592192 then [4] else []) else (if k = 1448099968 then [4] else [])) else (if k < 1448108288 then (if k = 1448108160 then [4] else []) else (if k = 1448108288 then [4] else []))))) else (if k < 1482227840 then (if k < 1480605824 then (if k < 1449149312 then (if k = 1448132736 then [4] else []) else (if k < 1479032960 then (if k = 1449149312 then [4] else []) else (if k = 1479032960 then [4] else []))) else (if k < 1482178688 then (if k < 1480630400 then (if k = 1480605824 then [4] else []) else (if k = 1480630400 then [4] else [])) else (if k < 1482203264 then (if k = 1482178688 then [4] else []) else (if k = 1482203264 then [4] else [])))) else (if k < 1514717440 then (if k < 1512063872 then (if k = 1482227840 then [4] else []) else (if k < 1513652480 then (if k = 1512063872 then [4] else []) else (if k = 1513652480 then [4] else []))) else (if k < 1515749632 then (if k < 1515209600 then (if k = 1514717440 then [4] else []) else (if k = 1515209600 then [4] else [])) else (if k < 1515774208 then (if k = 1515749632 then [4] else []) else (if k = 1515774208 then [4] else []))))))))
def actionIds (p : MaskPartial ℕ) : List ℕ :=
  lookupIds (p.labels.foldl (fun k x => 64*k+x.2) 1)
def actions (p : MaskPartial ℕ) : List (ℕ → ℕ) :=
  (mapTable.filter fun a => (actionIds p).contains a.1).map fun a => listCode a.2
theorem actions_valid (p : MaskPartial ℕ) (g : ℕ → ℕ) (hg : g ∈ actions p) :
    ∃ e : A ≃+ A, ∀ a, g (code a) = code (e a) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact equiv_of_code 28 code decode code_inj code_bound decode_code diff diff_code _
    (mapTable_valid a (List.mem_filter.mp ha).1)
def choices := encodedSortedMinChoices all actions

def shiftTable : Array (List ShiftRule) := (
  [
  [⟨false, 0, 268435455⟩],
  [⟨true, 27, 134217728⟩, ⟨false, 1, 134217727⟩],
  [⟨true, 26, 201326592⟩, ⟨false, 2, 67108863⟩],
  [⟨true, 25, 234881024⟩, ⟨false, 3, 33554431⟩],
  [⟨true, 24, 251658240⟩, ⟨false, 4, 16777215⟩],
  [⟨true, 23, 260046848⟩, ⟨false, 5, 8388607⟩],
  [⟨true, 22, 264241152⟩, ⟨false, 6, 4194303⟩],
  [⟨true, 21, 266338304⟩, ⟨false, 7, 2097151⟩],
  [⟨true, 20, 267386880⟩, ⟨false, 8, 1048575⟩],
  [⟨true, 19, 267911168⟩, ⟨false, 9, 524287⟩],
  [⟨true, 18, 268173312⟩, ⟨false, 10, 262143⟩],
  [⟨true, 17, 268304384⟩, ⟨false, 11, 131071⟩],
  [⟨true, 16, 268369920⟩, ⟨false, 12, 65535⟩],
  [⟨true, 15, 268402688⟩, ⟨false, 13, 32767⟩],
  [⟨true, 14, 268419072⟩, ⟨false, 14, 16383⟩],
  [⟨true, 13, 268427264⟩, ⟨false, 15, 8191⟩],
  [⟨true, 12, 268431360⟩, ⟨false, 16, 4095⟩],
  [⟨true, 11, 268433408⟩, ⟨false, 17, 2047⟩],
  [⟨true, 10, 268434432⟩, ⟨false, 18, 1023⟩],
  [⟨true, 9, 268434944⟩, ⟨false, 19, 511⟩],
  [⟨true, 8, 268435200⟩, ⟨false, 20, 255⟩],
  [⟨true, 7, 268435328⟩, ⟨false, 21, 127⟩],
  [⟨true, 6, 268435392⟩, ⟨false, 22, 63⟩],
  [⟨true, 5, 268435424⟩, ⟨false, 23, 31⟩],
  [⟨true, 4, 268435440⟩, ⟨false, 24, 15⟩],
  [⟨true, 3, 268435448⟩, ⟨false, 25, 7⟩],
  [⟨true, 2, 268435452⟩, ⟨false, 26, 3⟩],
  [⟨true, 1, 268435454⟩, ⟨false, 27, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 28, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 28 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Sorted28
