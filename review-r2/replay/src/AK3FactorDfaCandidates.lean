import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def acceptedAt (s t : Nat) : Bool := output M0 s 0 && output M1 t 4

def collect : List Int → Nat → Nat → Nat → List (List Int)
  | w,s,t,0 => if acceptedAt s t then [w] else []
  | w,s,t,n+1 =>
    (if acceptedAt s t then [w] else []) ++
    (List.range 4).flatMap (fun c =>
      let a := letter c
      if w.head? == some (-a) then [] else collect (a::w) (edge M0 s c) (edge M1 t c) n)

def collectAt (w : List Int) (n : Nat) : List (List Int) :=
  collect w (runMachine M0 w) (runMachine M1 w) n

theorem collect_cover (pre base : List Int) (n : Nat) (len : pre.length ≤ n)
    (red : Reduced (pre ++ base))
    (h : acceptedAt (runMachine M0 (pre ++ base)) (runMachine M1 (pre ++ base)) = true) :
    pre ++ base ∈ collectAt base n := by
  induction pre using List.reverseRecOn generalizing base n with
  | nil =>
    simp only [List.nil_append] at h ⊢
    cases n <;> simp [collectAt,collect,h]
  | append_singleton pre a ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      have hp : Reduced (pre ++ a::base) := by simpa [List.append_assoc] using red
      have get (u v : List Int) (hu : Reduced (u++v)) : Reduced v := by
        induction u with
        | nil => exact hu
        | cons a u ih => exact ih hu.2.2
      have ha := get pre (a::base) hp
      have hz := letter_index a ha.1
      have hlen : pre.length ≤ n := by simpa using len
      have hi := ih (a::base) n hlen hp (by simpa [List.append_assoc] using h)
      simp only [collectAt,collect,List.mem_append,List.mem_flatMap,List.mem_range]
      right
      refine ⟨alphabet.idxOf a,hz.1,?_⟩
      simp only [hz.2, beq_false_of_ne ha.2.1, Bool.false_eq_true, ite_false]
      simpa only [collectAt,runMachine,List.foldr_cons,List.append_assoc,List.singleton_append] using hi

def leaves (w : List Int) : Nat → List (List Int)
  | 0 => [w]
  | n+1 => (List.range 4).flatMap fun c =>
    let a := letter c
    if w.head? == some (-a) then [] else leaves (a::w) n

theorem leaves_cover (pre base : List Int) (red : Reduced (pre ++ base)) :
    pre ++ base ∈ leaves base pre.length := by
  induction pre using List.reverseRecOn generalizing base with
  | nil => simp [leaves]
  | append_singleton pre a ih =>
    have hp : Reduced (pre ++ a::base) := by simpa [List.append_assoc] using red
    have get (u v : List Int) (hu : Reduced (u++v)) : Reduced v := by
      induction u with
      | nil => exact hu
      | cons a u ih => exact ih hu.2.2
    have ha := get pre (a::base) hp
    have hz := letter_index a ha.1
    simp only [List.length_append,List.length_singleton,leaves,List.mem_flatMap,List.mem_range]
    refine ⟨alphabet.idxOf a,hz.1,?_⟩
    simpa only [hz.2,beq_false_of_ne ha.2.1,Bool.false_eq_true,ite_false,List.append_assoc,List.singleton_append] using ih (a::base) hp

theorem mem_shard_or_small (w : List Int) (red : Reduced w) (len : w.length ≤ 10)
    (h : acceptedAt (runMachine M0 w) (runMachine M1 w) = true) :
    w ∈ collectAt [] 2 ∨ ∃ b ∈ leaves [] 3, w ∈ collectAt b 7 := by
  by_cases hs : w.length ≤ 2
  · left
    simpa using collect_cover w [] 2 hs (by simpa using red) (by simpa using h)
  · right
    let pre := w.take (w.length - 3)
    let b := w.drop (w.length - 3)
    have eq : pre ++ b = w := List.take_append_drop _ _
    have hb : b.length = 3 := by simp [b]; omega
    have hp : pre.length ≤ 7 := by simp [pre]; omega
    have br : Reduced b := by
      have get (u v : List Int) (hu : Reduced (u++v)) : Reduced v := by
        induction u with
        | nil => exact hu
        | cons a u ih => exact ih hu.2.2
      exact get pre b (eq ▸ red)
    refine ⟨b,?_,?_⟩
    · have hc := leaves_cover b [] (by simpa using br)
      rw [hb] at hc
      simpa using hc
    · simpa only [eq] using collect_cover pre b 7 hp (eq ▸ red) (eq ▸ h)

#print axioms collect_cover
end AK3.FactorLower.Shortlist
