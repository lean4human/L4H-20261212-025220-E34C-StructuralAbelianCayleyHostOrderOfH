import MixedGroup
import EncodedSplit
import TreeCertificate
import SortedMin

namespace E34C.Sorted14x2
def factors : List ℕ := [14, 2]
instance factorNonZero (i : Fin factors.length) : NeZero (factors.get i) :=
  factor_pos_neZero factors (by simp [factors]) i
abbrev A := MixedGroup factors
def vs : List A := mixedValues factors
def decode := mixedDecode factors
def code := mixedCode factors
def diff (a b : ℕ) : ℕ := (((a / 2) % 14 + 14 - (b / 2) % 14) % 14) * 2 + ((a % 2 + 2 - b % 2) % 2)
def all := List.range 28
theorem all_mem : ∀ x : A, x ∈ vs := by decide
theorem nodup : vs.Nodup := by decide
theorem code_inj : Function.Injective code := by intro x y; revert x y; decide
theorem code_bound : ∀ a : A, code a < 28 := by decide
theorem decode_code : ∀ a : Fin 28, code (decode a) = a := by decide
theorem diff_code : ∀ a b : A, diff (code a) (code b) = code (a-b) := by decide
theorem vs_code : vs.map code = all := by decide
theorem zero_code : code (0 : A) = 0 := by decide
def amap0 : List ℕ := [0, 15, 5, 18, 8, 23, 13, 26, 16, 3, 21, 6, 24, 11, 1, 14, 4, 19, 9, 22, 12, 27, 17, 2, 20, 7, 25, 10]
theorem ok0 : ValidCode 28 diff (listCode amap0) := by decide
def amap1 : List ℕ := [0, 15, 6, 21, 12, 27, 18, 5, 24, 11, 2, 17, 8, 23, 14, 1, 20, 7, 26, 13, 4, 19, 10, 25, 16, 3, 22, 9]
theorem ok1 : ValidCode 28 diff (listCode amap1) := by decide
def amap2 : List ℕ := [0, 14, 9, 23, 16, 2, 25, 11, 4, 18, 13, 27, 20, 6, 1, 15, 8, 22, 17, 3, 24, 10, 5, 19, 12, 26, 21, 7]
theorem ok2 : ValidCode 28 diff (listCode amap2) := by decide
def amap3 : List ℕ := [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14, 16, 17, 19, 18, 20, 21, 23, 22, 24, 25, 27, 26]
theorem ok3 : ValidCode 28 diff (listCode amap3) := by decide
def amap4 : List ℕ := [0, 1, 10, 11, 20, 21, 2, 3, 12, 13, 22, 23, 4, 5, 14, 15, 24, 25, 6, 7, 16, 17, 26, 27, 8, 9, 18, 19]
theorem ok4 : ValidCode 28 diff (listCode amap4) := by decide
def amap5 : List ℕ := [0, 1, 7, 6, 12, 13, 19, 18, 24, 25, 3, 2, 8, 9, 15, 14, 20, 21, 27, 26, 4, 5, 11, 10, 16, 17, 23, 22]
theorem ok5 : ValidCode 28 diff (listCode amap5) := by decide
def amap6 : List ℕ := [0, 1, 22, 23, 16, 17, 10, 11, 4, 5, 26, 27, 20, 21, 14, 15, 8, 9, 2, 3, 24, 25, 18, 19, 12, 13, 6, 7]
theorem ok6 : ValidCode 28 diff (listCode amap6) := by decide
def amap7 : List ℕ := [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 2, 3, 8, 9, 14, 15, 20, 21, 26, 27, 4, 5, 10, 11, 16, 17, 22, 23]
theorem ok7 : ValidCode 28 diff (listCode amap7) := by decide
def amap8 : List ℕ := [0, 15, 2, 17, 4, 19, 6, 21, 8, 23, 10, 25, 12, 27, 14, 1, 16, 3, 18, 5, 20, 7, 22, 9, 24, 11, 26, 13]
theorem ok8 : ValidCode 28 diff (listCode amap8) := by decide
def amap9 : List ℕ := [0, 15, 17, 2, 4, 19, 21, 6, 8, 23, 25, 10, 12, 27, 1, 14, 16, 3, 5, 18, 20, 7, 9, 22, 24, 11, 13, 26]
theorem ok9 : ValidCode 28 diff (listCode amap9) := by decide
def mapTable : List (ℕ × List ℕ) := [(0, amap0), (1, amap1), (2, amap2), (3, amap3), (4, amap4), (5, amap5), (6, amap6), (7, amap7), (8, amap8), (9, amap9)]
theorem mapTable_valid (p : ℕ × List ℕ) (hp : p ∈ mapTable) : ValidCode 28 diff (listCode p.2) := by
  simp only [mapTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def lookupIds (k : ℕ) : List ℕ := if k < 1179713664 then (if k < 20988032 then (if k < 18890816 then (if k < 303232 then (if k < 282688 then (if k < 4352 then (if k < 4160 then (if k = 64 then [0, 1, 2, 3, 4] else []) else (if k < 4224 then (if k = 4160 then [5, 6, 3, 4] else []) else (if k = 4224 then [8] else []))) else (if k < 278592 then (if k < 266496 then (if k = 4352 then [9] else []) else (if k = 266496 then [3] else [])) else (if k < 278656 then (if k = 278592 then [3] else []) else (if k = 278656 then [8] else [])))) else (if k < 286976 then (if k < 282880 then (if k = 282688 then [3] else []) else (if k < 286848 then (if k = 282880 then [3] else []) else (if k = 286848 then [8] else []))) else (if k < 295168 then (if k < 295040 then (if k = 286976 then [8] else []) else (if k = 295040 then [8] else [])) else (if k < 299264 then (if k = 295168 then [9] else []) else (if k = 299264 then [3] else []))))) else (if k < 327808 then (if k < 311552 then (if k < 303360 then (if k = 303232 then [8] else []) else (if k < 311424 then (if k = 303360 then [8] else []) else (if k = 311424 then [8] else []))) else (if k < 319552 then (if k < 315648 then (if k = 311552 then [9] else []) else (if k = 315648 then [3] else [])) else (if k < 319616 then (if k = 319552 then [7, 6, 4] else []) else (if k = 319616 then [8] else [])))) else (if k < 344320 then (if k < 336000 then (if k = 327808 then [8] else []) else (if k < 344192 then (if k = 336000 then [8] else []) else (if k = 344192 then [8] else []))) else (if k < 360576 then (if k < 352384 then (if k = 344320 then [9] else []) else (if k = 352384 then [8] else [])) else (if k < 18878720 then (if k = 360576 then [8] else []) else (if k = 18878720 then [3] else [])))))) else (if k < 19947776 then (if k < 19431680 then (if k < 18895104 then (if k < 18890880 then (if k = 18890816 then [3] else []) else (if k < 18894912 then (if k = 18890880 then [8] else []) else (if k = 18894912 then [3] else []))) else (if k < 19169536 then (if k < 19140864 then (if k = 18895104 then [3] else []) else (if k = 19140864 then [3] else [])) else (if k < 19415168 then (if k = 19169536 then [3] else []) else (if k = 19415168 then [8] else [])))) else (if k < 19939456 then (if k < 19927296 then (if k = 19431680 then [8] else []) else (if k < 19939392 then (if k = 19927296 then [3] else []) else (if k = 19939392 then [3] else []))) else (if k < 19943680 then (if k < 19943488 then (if k = 19939456 then [8] else []) else (if k = 19943488 then [3] else [])) else (if k < 19947648 then (if k = 19943680 then [3] else []) else (if k = 19947648 then [8] else []))))) else (if k < 20218112 then (if k < 20189440 then (if k < 19955840 then (if k = 19947776 then [8] else []) else (if k < 19964160 then (if k = 19955840 then [8] else []) else (if k = 19964160 then [8] else []))) else (if k < 20205632 then (if k < 20201536 then (if k = 20189440 then [3] else []) else (if k = 20201536 then [3] else [])) else (if k < 20205824 then (if k = 20205632 then [3] else []) else (if k = 20205824 then [3] else [])))) else (if k < 20471936 then (if k < 20234496 then (if k = 20218112 then [3] else []) else (if k < 20463744 then (if k = 20234496 then [3] else []) else (if k = 20463744 then [8] else []))) else (if k < 20488320 then (if k < 20472064 then (if k = 20471936 then [8] else []) else (if k = 20472064 then [8] else [])) else (if k < 20987968 then (if k = 20488320 then [8] else []) else (if k = 20987968 then [3] else []))))))) else (if k < 22319360 then (if k < 22040640 then (if k < 21520640 then (if k < 21012608 then (if k < 20996224 then (if k = 20988032 then [8] else []) else (if k < 21004416 then (if k = 20996224 then [8] else []) else (if k = 21004416 then [8] else []))) else (if k < 21250112 then (if k < 21020800 then (if k = 21012608 then [8] else []) else (if k = 21020800 then [8] else [])) else (if k < 21512320 then (if k = 21250112 then [3] else []) else (if k = 21512320 then [8] else [])))) else (if k < 21553280 then (if k < 21528704 then (if k = 21520640 then [8] else []) else (if k < 21537024 then (if k = 21528704 then [8] else []) else (if k = 21537024 then [8] else []))) else (if k < 22036544 then (if k < 22024448 then (if k = 21553280 then [8] else []) else (if k = 22024448 then [3] else [])) else (if k < 22036608 then (if k = 22036544 then [3] else []) else (if k = 22036608 then [8] else []))))) else (if k < 22069376 then (if k < 22044928 then (if k < 22040832 then (if k = 22040640 then [3] else []) else (if k < 22044800 then (if k = 22040832 then [3] else []) else (if k = 22044800 then [8] else []))) else (if k < 22057216 then (if k < 22052992 then (if k = 22044928 then [8] else []) else (if k = 22052992 then [8] else [])) else (if k < 22061312 then (if k = 22057216 then [3] else []) else (if k = 22061312 then [8] else [])))) else (if k < 22286592 then (if k < 22077568 then (if k = 22069376 then [8] else []) else (if k < 22085760 then (if k = 22077568 then [8] else []) else (if k = 22085760 then [8] else []))) else (if k < 22302784 then (if k < 22298688 then (if k = 22286592 then [3] else []) else (if k = 22298688 then [3] else [])) else (if k < 22302976 then (if k = 22302784 then [3] else []) else (if k = 22302976 then [3] else [])))))) else (if k < 23150720 then (if k < 23085120 then (if k < 22569216 then (if k < 22560896 then (if k = 22319360 then [3] else []) else (if k < 22569088 then (if k = 22560896 then [8] else []) else (if k = 22569088 then [8] else []))) else (if k < 22610048 then (if k < 22585472 then (if k = 22569216 then [8] else []) else (if k = 22585472 then [8] else [])) else (if k < 22618240 then (if k = 22610048 then [8] else []) else (if k = 22618240 then [8] else [])))) else (if k < 23109760 then (if k < 23085184 then (if k = 23085120 then [3] else []) else (if k < 23101568 then (if k = 23085184 then [8] else []) else (if k = 23101568 then [8] else []))) else (if k < 23126144 then (if k < 23117952 then (if k = 23109760 then [8] else []) else (if k = 23117952 then [8] else [])) else (if k < 23134336 then (if k = 23126144 then [8] else []) else (if k = 23134336 then [8] else []))))) else (if k < 1161085184 then (if k < 23384320 then (if k < 23351360 then (if k = 23150720 then [8] else []) else (if k < 23351552 then (if k = 23351360 then [3] else []) else (if k = 23351552 then [3] else []))) else (if k < 1093959936 then (if k < 23634176 then (if k = 23384320 then [3] else []) else (if k = 23634176 then [8] else [])) else (if k < 1114153216 then (if k = 1093959936 then [3] else []) else (if k = 1114153216 then [8] else [])))) else (if k < 1178615936 then (if k < 1164235008 then (if k = 1161085184 then [3] else []) else (if k < 1178091648 then (if k = 1164235008 then [3] else []) else (if k = 1178091648 then [8] else []))) else (if k < 1179181184 then (if k < 1179140224 then (if k = 1178615936 then [8] else []) else (if k = 1179140224 then [8] else [])) else (if k < 1179664512 then (if k = 1179181184 then [8] else []) else (if k = 1179664512 then [8] else [])))))))) else (if k < 1345347840 then (if k < 1279303808 then (if k < 1245741184 then (if k < 1228165184 then (if k < 1211129984 then (if k < 1180188800 then (if k = 1179713664 then [8] else []) else (if k < 1180246144 then (if k = 1180188800 then [8] else []) else (if k = 1180246144 then [8] else []))) else (if k < 1226854656 then (if k < 1213227136 then (if k = 1211129984 then [8] else []) else (if k = 1213227136 then [8] else [])) else (if k < 1227898944 then (if k = 1226854656 then [3] else []) else (if k = 1227898944 then [3] else [])))) else (if k < 1243627648 then (if k < 1231044672 then (if k = 1228165184 then [3] else []) else (if k < 1231310912 then (if k = 1231044672 then [3] else []) else (if k = 1231310912 then [3] else []))) else (if k < 1245208704 then (if k < 1244684544 then (if k = 1243627648 then [8] else []) else (if k = 1244684544 then [8] else [])) else (if k < 1245724800 then (if k = 1245208704 then [8] else []) else (if k = 1245724800 then [8] else []))))) else (if k < 1277186304 then (if k < 1247838336 then (if k < 1246257408 then (if k = 1245741184 then [8] else []) else (if k < 1247821952 then (if k = 1246257408 then [8] else []) else (if k = 1247821952 then [8] else []))) else (if k < 1277169920 then (if k < 1247871104 then (if k = 1247838336 then [8] else []) else (if k = 1247871104 then [8] else [])) else (if k < 1277186112 then (if k = 1277169920 then [3] else []) else (if k = 1277186112 then [3] else [])))) else (if k < 1277706368 then (if k < 1277432064 then (if k = 1277186304 then [3] else []) else (if k < 1277460736 then (if k = 1277432064 then [3] else []) else (if k = 1277460736 then [3] else []))) else (if k < 1278509312 then (if k < 1278497024 then (if k = 1277706368 then [8] else []) else (if k = 1278497024 then [3] else [])) else (if k < 1279295616 then (if k = 1278509312 then [3] else []) else (if k = 1279295616 then [8] else [])))))) else (if k < 1311793408 then (if k < 1295012096 then (if k < 1293947136 then (if k < 1279828224 then (if k = 1279303808 then [8] else []) else (if k < 1281642752 then (if k = 1279828224 then [8] else []) else (if k = 1281642752 then [3] else []))) else (if k < 1294209280 then (if k < 1293959232 then (if k = 1293947136 then [3] else []) else (if k = 1293959232 then [3] else [])) else (if k < 1294237952 then (if k = 1294209280 then [3] else []) else (if k = 1294237952 then [3] else [])))) else (if k < 1310736512 then (if k < 1297104960 then (if k = 1295012096 then [3] else []) else (if k < 1297371200 then (if k = 1297104960 then [3] else []) else (if k = 1297371200 then [3] else []))) else (if k < 1311785088 then (if k < 1311277312 then (if k = 1310736512 then [8] else []) else (if k = 1311277312 then [8] else [])) else (if k < 1311793280 then (if k = 1311785088 then [8] else []) else (if k = 1311793280 then [8] else []))))) else (if k < 1314431104 then (if k < 1313898624 then (if k < 1311801472 then (if k = 1311793408 then [8] else []) else (if k < 1313882240 then (if k = 1311801472 then [8] else []) else (if k = 1313882240 then [8] else []))) else (if k < 1313915008 then (if k < 1313906944 then (if k = 1313898624 then [8] else []) else (if k = 1313906944 then [8] else [])) else (if k < 1314414720 then (if k = 1313915008 then [8] else []) else (if k = 1314414720 then [8] else [])))) else (if k < 1314963584 then (if k < 1314930816 then (if k = 1314431104 then [8] else []) else (if k < 1314947200 then (if k = 1314930816 then [8] else []) else (if k = 1314947200 then [8] else []))) else (if k < 1345343744 then (if k < 1314996352 then (if k = 1314963584 then [8] else []) else (if k = 1314996352 then [8] else [])) else (if k < 1345347712 then (if k = 1345343744 then [3] else []) else (if k = 1345347712 then [8] else []))))))) else (if k < 1412698368 then (if k < 1364201728 then (if k < 1347686656 then (if k < 1345872128 then (if k < 1345364224 then (if k = 1345347840 then [8] else []) else (if k < 1345634560 then (if k = 1345364224 then [8] else []) else (if k = 1345634560 then [3] else []))) else (if k < 1347444864 then (if k < 1346937088 then (if k = 1345872128 then [8] else []) else (if k = 1346937088 then [8] else [])) else (if k < 1347469440 then (if k = 1347444864 then [8] else []) else (if k = 1347469440 then [8] else [])))) else (if k < 1361072384 then (if k < 1348509824 then (if k = 1347686656 then [3] else []) else (if k < 1348751616 then (if k = 1348509824 then [8] else []) else (if k = 1348751616 then [3] else []))) else (if k < 1362395392 then (if k < 1362383104 then (if k = 1361072384 then [3] else []) else (if k = 1362383104 then [3] else [])) else (if k < 1362411776 then (if k = 1362395392 then [3] else []) else (if k = 1362411776 then [3] else []))))) else (if k < 1381539968 then (if k < 1378918656 then (if k < 1365561600 then (if k = 1364201728 then [3] else []) else (if k < 1378369664 then (if k = 1365561600 then [3] else []) else (if k = 1378369664 then [8] else []))) else (if k < 1379967104 then (if k < 1379942528 then (if k = 1378918656 then [8] else []) else (if k = 1379942528 then [8] else [])) else (if k < 1380999424 then (if k = 1379967104 then [8] else []) else (if k = 1380999424 then [8] else [])))) else (if k < 1382064256 then (if k < 1381564544 then (if k = 1381539968 then [8] else []) else (if k < 1382039680 then (if k = 1381564544 then [8] else []) else (if k = 1382039680 then [8] else []))) else (if k < 1382588672 then (if k < 1382088832 then (if k = 1382064256 then [8] else []) else (if k = 1382088832 then [8] else [])) else (if k < 1411399808 then (if k = 1382588672 then [8] else []) else (if k = 1411399808 then [8] else [])))))) else (if k < 1432371264 then (if k < 1414062208 then (if k < 1413759040 then (if k < 1412972672 then (if k = 1412698368 then [3] else []) else (if k < 1413505152 then (if k = 1412972672 then [8] else []) else (if k = 1413505152 then [8] else []))) else (if k < 1414029568 then (if k < 1414021248 then (if k = 1413759040 then [3] else []) else (if k = 1414021248 then [8] else [])) else (if k < 1414037632 then (if k = 1414029568 then [8] else []) else (if k = 1414037632 then [8] else [])))) else (if k < 1415078144 then (if k < 1414811904 then (if k = 1414062208 then [8] else []) else (if k < 1414828288 then (if k = 1414811904 then [3] else []) else (if k = 1414828288 then [3] else []))) else (if k < 1431326976 then (if k < 1430274112 then (if k = 1415078144 then [8] else []) else (if k = 1430274112 then [3] else [])) else (if k < 1431343360 then (if k = 1431326976 then [3] else []) else (if k = 1431343360 then [3] else []))))) else (if k < 1479032960 then (if k < 1448099968 then (if k < 1432637504 then (if k = 1432371264 then [3] else []) else (if k < 1446002816 then (if k = 1432637504 then [3] else []) else (if k = 1446002816 then [8] else []))) else (if k < 1448108288 then (if k < 1448108160 then (if k = 1448099968 then [8] else []) else (if k = 1448108160 then [8] else [])) else (if k < 1448132736 then (if k = 1448108288 then [8] else []) else (if k = 1448132736 then [8] else [])))) else (if k < 1482203264 then (if k < 1480630400 then (if k < 1480605824 then (if k = 1479032960 then [8] else []) else (if k = 1480605824 then [8] else [])) else (if k < 1482178688 then (if k = 1480630400 then [8] else []) else (if k = 1482178688 then [8] else []))) else (if k < 1496338688 then (if k < 1482227840 then (if k = 1482203264 then [8] else []) else (if k = 1482227840 then [8] else [])) else (if k < 1498697984 then (if k = 1496338688 then [3] else []) else (if k = 1498697984 then [3] else []))))))))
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
  [⟨true, 1, 178956970⟩, ⟨false, 1, 89478485⟩],
  [⟨true, 26, 201326592⟩, ⟨false, 2, 67108863⟩],
  [⟨true, 27, 134217728⟩, ⟨true, 25, 67108864⟩, ⟨false, 1, 44739242⟩, ⟨false, 3, 22369621⟩],
  [⟨true, 24, 251658240⟩, ⟨false, 4, 16777215⟩],
  [⟨true, 25, 167772160⟩, ⟨true, 23, 83886080⟩, ⟨false, 3, 11184810⟩, ⟨false, 5, 5592405⟩],
  [⟨true, 22, 264241152⟩, ⟨false, 6, 4194303⟩],
  [⟨true, 23, 176160768⟩, ⟨true, 21, 88080384⟩, ⟨false, 5, 2796202⟩, ⟨false, 7, 1398101⟩],
  [⟨true, 20, 267386880⟩, ⟨false, 8, 1048575⟩],
  [⟨true, 21, 178257920⟩, ⟨true, 19, 89128960⟩, ⟨false, 7, 699050⟩, ⟨false, 9, 349525⟩],
  [⟨true, 18, 268173312⟩, ⟨false, 10, 262143⟩],
  [⟨true, 19, 178782208⟩, ⟨true, 17, 89391104⟩, ⟨false, 9, 174762⟩, ⟨false, 11, 87381⟩],
  [⟨true, 16, 268369920⟩, ⟨false, 12, 65535⟩],
  [⟨true, 17, 178913280⟩, ⟨true, 15, 89456640⟩, ⟨false, 11, 43690⟩, ⟨false, 13, 21845⟩],
  [⟨true, 14, 268419072⟩, ⟨false, 14, 16383⟩],
  [⟨true, 15, 178946048⟩, ⟨true, 13, 89473024⟩, ⟨false, 13, 10922⟩, ⟨false, 15, 5461⟩],
  [⟨true, 12, 268431360⟩, ⟨false, 16, 4095⟩],
  [⟨true, 13, 178954240⟩, ⟨true, 11, 89477120⟩, ⟨false, 15, 2730⟩, ⟨false, 17, 1365⟩],
  [⟨true, 10, 268434432⟩, ⟨false, 18, 1023⟩],
  [⟨true, 11, 178956288⟩, ⟨true, 9, 89478144⟩, ⟨false, 17, 682⟩, ⟨false, 19, 341⟩],
  [⟨true, 8, 268435200⟩, ⟨false, 20, 255⟩],
  [⟨true, 9, 178956800⟩, ⟨true, 7, 89478400⟩, ⟨false, 19, 170⟩, ⟨false, 21, 85⟩],
  [⟨true, 6, 268435392⟩, ⟨false, 22, 63⟩],
  [⟨true, 7, 178956928⟩, ⟨true, 5, 89478464⟩, ⟨false, 21, 42⟩, ⟨false, 23, 21⟩],
  [⟨true, 4, 268435440⟩, ⟨false, 24, 15⟩],
  [⟨true, 5, 178956960⟩, ⟨true, 3, 89478480⟩, ⟨false, 23, 10⟩, ⟨false, 25, 5⟩],
  [⟨true, 2, 268435452⟩, ⟨false, 26, 3⟩],
  [⟨true, 3, 178956968⟩, ⟨true, 1, 89478484⟩, ⟨false, 25, 2⟩, ⟨false, 27, 1⟩],
]).toArray
def shifts (y : ℕ) : List ShiftRule := shiftTable[y]?.getD []
theorem shifts_sound : ∀ a y : Fin 28, translatedSources (shifts y) a = [diff a y] := by decide
theorem choices_bound (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) (ha : a ∈ choices p v) : a < 28 :=
  List.mem_range.mp (List.mem_filter.mp ha).1
end E34C.Sorted14x2
