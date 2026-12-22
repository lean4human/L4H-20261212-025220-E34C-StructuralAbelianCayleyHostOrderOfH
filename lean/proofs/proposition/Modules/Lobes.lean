import Core

namespace E34C

structure LobeData (A : Type) where
  z : A
  a : A
  b : A
  c : A
  d : A

def LobeData.vertices {A : Type} (L : LobeData A) : List A :=
  [L.z, L.a, L.b, L.c, L.d]

def LobeData.ofFn {A : Type} (g : Fin 5 → A) : LobeData A :=
  ⟨g 4, g 0, g 1, g 2, g 3⟩

def noCross {A : Type} [AddCommGroup A] [DecidableEq A]
    (s : A → Bool) (L M : LobeData A) : Bool :=
  L.vertices.all fun x => M.vertices.all fun y => x != y && !s (x-y)

def lobes {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (s : A → Bool) : List (LobeData A) :=
  let outer := vs.filter (fun a => a != 0 && !s a)
  (vs.filter (fun z => z != 0 && s z)).flatMap fun z =>
    let ab := outer.filter (fun a => s (z-a))
    ab.flatMap fun a =>
      (ab.filter (fun b => a != b && !s (a-b))).flatMap fun b =>
        let cd := outer.filter (fun c => c != a && c != b &&
          !s (z-c) && s (a-c) && s (b-c))
        cd.flatMap fun c =>
          (cd.filter (fun d => c != d && s (c-d))).map fun d =>
            ⟨z,a,b,c,d⟩

def hasThree {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (s : A → Bool) : Bool :=
  let ls := lobes vs s
  ls.any fun x =>
    let cs := ls.filter (noCross s x)
    cs.any fun y => cs.any fun z => noCross s y z

theorem ofFn_mem_lobes {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (hvs : ∀ a, a ∈ vs)
    (s : A → Bool) (S : Set A) (hs : ∀ a, s a = true ↔ a ∈ S)
    (g : Fin 5 → A) (hg : RootedLobe S g) :
    LobeData.ofFn g ∈ lobes vs s := by
  obtain ⟨hi, hz, hcenter, he⟩ := hg
  have hne (i j : Fin 5) (h : i ≠ j) : g i ≠ g j := fun e => h (hi e)
  have hS (i : Fin 5) : s (g i) = true ↔ i = 4 := (hs _).trans (hcenter i)
  have hdiff (i j : Fin 5) (h : i ≠ j) :
      s (g i - g j) = true ↔ E34CModel.hAdj (some (0,i)) (some (0,j)) :=
    (hs _).trans (he i j h).symm
  have hneg (i j : Fin 5) (h : i ≠ j)
      (hn : ¬ E34CModel.hAdj (some (0,i)) (some (0,j))) :
      s (g i - g j) = false := Bool.eq_false_iff.mpr (fun ht => hn ((hdiff i j h).mp ht))
  have hcenterneg (i : Fin 5) (h : i ≠ 4) :
      s (g i) = false := Bool.eq_false_iff.mpr (fun ht => h ((hS i).mp ht))
  -- All tests in the enumeration are the explicit induced-lobe incidences.
  unfold lobes LobeData.ofFn
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true,
    bne_iff_ne, Bool.not_eq_true']
  refine ⟨g 4, ⟨hvs _, hz _, (hS 4).mpr rfl⟩, g 0, ?_, g 1, ?_, g 2, ?_, g 3, ?_, rfl⟩
  all_goals repeat' constructor
  all_goals
    first | exact hvs _ | exact hz _ | exact hne _ _ (by decide)
          | exact hcenterneg _ (by decide)
          | apply (hdiff _ _ (by decide)).mpr; decide
          | exact hneg _ _ (by decide) (by decide)

theorem compatible_noCross {A : Type} [AddCommGroup A] [DecidableEq A]
    (s : A → Bool) (S : Set A) (hs : ∀ a, s a = true ↔ a ∈ S)
    (g h : Fin 5 → A) (hc : Compatible S g h) :
    noCross s (LobeData.ofFn g) (LobeData.ofFn h) = true := by
  simp only [noCross, List.all_eq_true, LobeData.vertices, LobeData.ofFn]
  intro x hx y hy
  have hx' : ∃ i, x = g i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h
    all_goals exact ⟨_, ‹_›⟩
  have hy' : ∃ i, y = h i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h
    all_goals exact ⟨_, ‹_›⟩
  obtain ⟨i,rfl⟩ := hx'
  obtain ⟨j,rfl⟩ := hy'
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  exact ⟨(hc i j).1, Bool.eq_false_iff.mpr (fun h => (hc i j).2 ((hs _).mp h))⟩

theorem hasThree_of_lobes {A : Type} [AddCommGroup A] [DecidableEq A]
    (vs : List A) (hvs : ∀ a, a ∈ vs)
    (s : A → Bool) (S : Set A) (hs : ∀ a, s a = true ↔ a ∈ S)
    (g : Fin 3 → Fin 5 → A) (hg : ∀ i, RootedLobe S (g i))
    (hc : ∀ i j, i ≠ j → Compatible S (g i) (g j)) :
    hasThree vs s = true := by
  unfold hasThree
  simp only [List.any_eq_true, List.mem_filter]
  refine ⟨LobeData.ofFn (g 0), ofFn_mem_lobes vs hvs s S hs _ (hg 0),
    LobeData.ofFn (g 1), ⟨ofFn_mem_lobes vs hvs s S hs _ (hg 1), ?_⟩,
    LobeData.ofFn (g 2), ⟨ofFn_mem_lobes vs hvs s S hs _ (hg 2), ?_⟩, ?_⟩
  all_goals exact compatible_noCross s S hs _ _ (hc _ _ (by decide))

end E34C
