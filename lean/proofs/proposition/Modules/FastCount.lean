import FastLocal

namespace E34C

def countNibble (m : ℕ) : ℕ := (155746543670344 >>> ((m % 16) * 3)) % 8

theorem nibble_checked : ∀ a : Fin 16, countNibble a = (List.range 4 |>.filter (fun i => (a : ℕ).testBit i)).length := by decide

theorem nibble_count (m : ℕ) : countNibble m = (List.range 4 |>.filter (fun i => m.testBit i)).length := by
  have h := nibble_checked ⟨m % 16, Nat.mod_lt _ (by decide)⟩
  unfold countNibble at h ⊢
  simp only [Nat.mod_mod] at h
  rw [h]
  congr 1
  apply List.filter_congr
  intro i hi
  have hlt : i < 4 := List.mem_range.mp hi
  change (m % 2^4).testBit i = m.testBit i
  rw [Nat.testBit_mod_two_pow]
  simp [hlt]

def countRange : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, m => countNibble (m % 2)
  | 2, m => countNibble (m % 4)
  | 3, m => countNibble (m % 8)
  | n+4, m => countNibble m + countRange n (m >>> 4)

theorem countRange_correct (n m : ℕ) : countRange n m = (List.range n |>.filter (fun i => m.testBit i)).length := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    rcases n with _ | _ | _ | _ | n
    · rfl
    · rw [countRange, nibble_count]
      change (List.filter (fun i => (m % 2^1).testBit i) (List.range 4)).length = _
      simp only [Nat.testBit_mod_two_pow]
      simp [List.range_succ, List.filter_cons]
    · rw [countRange, nibble_count]
      change (List.filter (fun i => (m % 2^2).testBit i) (List.range 4)).length = _
      simp only [Nat.testBit_mod_two_pow]
      simp [List.range_succ, List.filter_cons]
    · rw [countRange, nibble_count]
      change (List.filter (fun i => (m % 2^3).testBit i) (List.range 4)).length = _
      simp only [Nat.testBit_mod_two_pow]
      simp [List.range_succ, List.filter_cons]
    · rw [countRange, nibble_count, ih n (by omega)]
      rw [show n + 1 + 1 + 1 + 1 = 4+n by omega, List.range_add]
      simp [List.filter_append, List.filter_map, Function.comp_def, Nat.testBit_shiftRight]

end E34C

namespace E34C

def vertexIndex : Vertex → ℕ
  | none => 0
  | some (i, j) => 1 + 5 * i.val + j.val

def fastAdj (u v : Vertex) : Bool :=
  (10857661720126433603308870232175182275494520000962190615768359778873553486880 : ℕ).testBit (16 * vertexIndex u + vertexIndex v)

theorem fastAdj_eq : ∀ u v : Vertex, fastAdj u v = decide (E34CModel.hAdj u v) := by decide

def fastExtend (diff : ℕ → ℕ → ℕ) (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) : MaskPartial ℕ :=
  let (pp, qq) := p.labels.foldr (fun (w,b) pq =>
    let bits := (1 <<< diff a b) ||| (1 <<< diff b a)
    if fastAdj v w then (bits ||| pq.1, pq.2) else (pq.1, bits ||| pq.2)) (p.positive, p.negative)
  ⟨(v,a)::p.labels, pp, qq⟩

theorem fastExtend_eq (diff : ℕ → ℕ → ℕ) (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) :
    fastExtend diff p v a = encodedExtend diff p v a := by
  simp [fastExtend, encodedExtend, fastAdj_eq, Nat.shiftLeft_eq]

def fastFuture (p : MaskPartial ℕ) (rest : List Vertex) : List Vertex :=
  rest.filter fun v => p.labels.all fun w => w.1 == none || !fastAdj v w.1

theorem fastFuture_eq (p : MaskPartial ℕ) (rest : List Vertex) :
    fastFuture p rest = crossFuture p rest := by
  simp [fastFuture, crossFuture, fastAdj_eq]

def fastLocalOK (n : ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) : Bool :=
  !p.labels.any (fun x => x.2 == a) &&
    (let p' := fastExtend diff p v a
     goodMask p' && decide (countRange n p'.positive ≤ cap))

theorem fastLocalOK_eq (n : ℕ) (diff : ℕ → ℕ → ℕ) (cap : ℕ)
    (p : MaskPartial ℕ) (v : Vertex) (a : ℕ) :
    fastLocalOK n diff cap p v a = encodedLocalOK (List.range n) diff cap p v a := by
  simp [fastLocalOK,encodedLocalOK,countRange_correct,maskCount,fastExtend_eq]
  rfl

def fastCrossPrune (n : ℕ) (rules : ℕ → List ShiftRule) (p : MaskPartial ℕ)
    (rest : List Vertex) : Bool :=
  let future := fastFuture p rest
  let forbidden := shiftedCrossForbidden rules p
  decide (future.length ≤ n - countRange n forbidden) &&
    decide ((future.filter fun v => !fastAdj v none).length ≤
      n - countRange n (forbidden ||| p.positive))

theorem filter_complement_length (n m : ℕ) :
    ((List.range n).filter fun a => !m.testBit a).length = n - countRange n m := by
  rw [countRange_correct]
  have h : ((List.range n).filter fun a => m.testBit a).length +
      ((List.range n).filter fun a => !m.testBit a).length = n := by
    rw [← List.length_eq_length_filter_add]; simp
  omega

theorem fastCrossPrune_eq (n : ℕ) (rules : ℕ → List ShiftRule) (p : MaskPartial ℕ)
    (rest : List Vertex) :
    fastCrossPrune n rules p rest = shiftedCrossPrune n rules p rest := by
  unfold fastCrossPrune shiftedCrossPrune shiftedCrossAvailable
  dsimp only
  simp only [fastFuture_eq,fastAdj_eq]
  rw [filter_complement_length]
  rw [List.filter_filter]
  have he : (fun a => !p.positive.testBit a && !(shiftedCrossForbidden rules p).testBit a) =
      (fun a => !((shiftedCrossForbidden rules p ||| p.positive).testBit a)) := by
    funext a
    simp [Nat.testBit_or, Bool.and_comm]
  rw [he, filter_complement_length]

def fastFutureCounts (p : MaskPartial ℕ) (rest : List Vertex) : ℕ × ℕ :=
  let future := fastFuture p rest
  (future.length, (future.filter fun v => !fastAdj v none).length)

theorem futureCounts_same (diff : ℕ → ℕ → ℕ) (p : MaskPartial ℕ) (v : Vertex)
    (a : ℕ) (rest : List Vertex) :
    fastFutureCounts (fastExtend diff p v a) rest =
      fastFutureCounts ⟨(v,0)::p.labels,0,0⟩ rest := by
  unfold fastFutureCounts fastFuture fastExtend
  split
  rfl

def fastCrossWith (n : ℕ) (rules : ℕ → List ShiftRule) (p : MaskPartial ℕ)
    (required : ℕ × ℕ) : Bool :=
  let forbidden := shiftedCrossForbidden rules p
  decide (required.1 ≤ n - countRange n forbidden) &&
    decide (required.2 ≤ n - countRange n (forbidden ||| p.positive))

theorem fastCrossWith_eq (n : ℕ) (rules : ℕ → List ShiftRule) (p : MaskPartial ℕ)
    (rest : List Vertex) :
    fastCrossWith n rules p (fastFutureCounts p rest) = fastCrossPrune n rules p rest := rfl

def fastCandidate (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (cap : ℕ) (p : MaskPartial ℕ) (v : Vertex) (required : ℕ × ℕ) (a : ℕ) : Bool :=
  !p.labels.any (fun x => x.2 == a) &&
    match fastExtend diff p v a with
    | ⟨labels, pos, neg⟩ =>
      goodMask ⟨labels,pos,neg⟩ && decide (countRange n pos ≤ cap) &&
      fastCrossWith n rules ⟨labels,pos,neg⟩ required

theorem fastCandidate_eq (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (cap : ℕ) (p : MaskPartial ℕ) (v : Vertex) (rest : List Vertex) (a : ℕ) :
    fastCandidate n diff rules cap p v (fastFutureCounts ⟨(v,0)::p.labels,0,0⟩ rest) a =
      (fastCrossPrune n rules (fastExtend diff p v a) rest && fastLocalOK n diff cap p v a) := by
  rw [← futureCounts_same diff p v a rest]
  unfold fastCandidate fastLocalOK fastCrossPrune fastCrossWith fastFutureCounts
  cases fastExtend diff p v a
  simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

def fastActiveChoices (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (cap : ℕ) (choices : MaskPartial ℕ → Vertex → List ℕ)
    (p : MaskPartial ℕ) (v : Vertex) (rest : List Vertex) : List ℕ :=
  let banned := prelimForbidden rules p v
  let required := fastFutureCounts ⟨(v,0)::p.labels,0,0⟩ rest
  ((choices p v).filter fun a => !banned.testBit a).filter
    (fastCandidate n diff rules cap p v required)

theorem fastActiveChoices_eq (n : ℕ) (diff : ℕ → ℕ → ℕ) (rules : ℕ → List ShiftRule)
    (cap : ℕ) (choices : MaskPartial ℕ → Vertex → List ℕ)
    (p : MaskPartial ℕ) (v : Vertex) (rest : List Vertex) :
    fastActiveChoices n diff rules cap choices p v rest = shiftedActiveChoices n diff rules cap choices p v rest := by
  unfold fastActiveChoices shiftedActiveChoices shiftedValidChoices
  dsimp only
  simp only [List.filter_filter]
  apply List.filter_congr
  intro a ha
  rw [fastCandidate_eq,fastLocalOK_eq,fastCrossPrune_eq,fastExtend_eq]
  simp [Bool.and_assoc]

end E34C
