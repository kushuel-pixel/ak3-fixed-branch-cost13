import AK3FactorBridgeBudgetEleven
import AK3FactorDfaTwoTests

namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness AK3.FactorBridge
set_option maxRecDepth 24000
set_option maxHeartbeats 500000

def lengthTwelveSurvivor : List Int := [6,6,1,-6,-1,-6,1,1,1,-6,1,-6]

/-- Prepend letters, keeping the two certified DFA states and accepting leaves only. -/
def collectExact12 (w : List Int) (s t : Nat) : Nat → List (List Int)
  | 0 => if acceptedAt s t then [w] else []
  | n+1 => (List.range 4).flatMap fun c =>
      let a := letter c
      if w.head? == some (-a) then [] else
        collectExact12 (a::w) (edge M0 s c) (edge M1 t c) n

theorem collectExact12_cover (pre base : List Int)
    (red : Reduced (pre ++ base))
    (h : acceptedAt (runMachine M0 (pre ++ base)) (runMachine M1 (pre ++ base)) = true) :
    pre ++ base ∈ collectExact12 base (runMachine M0 base) (runMachine M1 base) pre.length := by
  induction pre using List.reverseRecOn generalizing base with
  | nil => simp [collectExact12, ← h]
  | append_singleton pre a ih =>
    have hp : Reduced (pre ++ a::base) := by simpa [List.append_assoc] using red
    have suffix (u v : List Int) (hu : Reduced (u++v)) : Reduced v := by
      induction u with
      | nil => exact hu
      | cons a u ih => exact ih hu.2.2
    have ha := suffix pre (a::base) hp
    have hz := letter_index a ha.1
    have hi := ih (a::base) hp (by simpa [List.append_assoc] using h)
    simp only [List.length_append,List.length_singleton,collectExact12,List.mem_flatMap,List.mem_range]
    refine ⟨alphabet.idxOf a,hz.1,?_⟩
    simp only [hz.2,beq_false_of_ne ha.2.1,Bool.false_eq_true,ite_false]
    simpa only [runMachine,List.foldr_cons,List.append_assoc,List.singleton_append] using hi

def acceptsTail12 (w : List Int) (r : Nat) : Bool :=
  fastTest w r gates2 roots2 links2 &&
  fastTest w r gates3 roots3 links3 &&
  fastTest w r gates4 roots4 links4

def survivors12 : List (List Int × Nat) :=
  (collectExact12 [] 0 0 12).flatMap fun w =>
    ([4,10,16,22,28].filter (acceptsTail12 w)).map (fun r => (w,r))

def rejectedA : List Int := [-1,-6,-6,-1,6,6,1,-6,-6,-1,-1,6]
def rejectedB : List Int := [-1,6,-1,-6,-6,-1,6,-1,6,-1,6,-1]

theorem raw_mem_survivors12 (w : List Int) (r : Fin 30)
    (hw : Reduced w) (hlen : w.length = 12) (hp : RawPasses w r) :
    (w,r.val) ∈ survivors12 := by
  have h0 := (first_eq_full w r).trans hp.1
  have h1 := (second_eq_full w r).trans hp.2.1
  obtain ⟨hr,h⟩ := (two_tests_characterization w hw r.val).mp ⟨h0,h1⟩
  have hw' : w ∈ collectExact12 [] 0 0 12 := by
    have hc := collectExact12_cover w [] (by simpa using hw) (by simpa using h)
    simpa [runMachine,hlen] using hc
  have hrs : r.val ∈ [4,10,16,22,28] := by
    have hh := r.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have ht : acceptsTail12 w r.val = true := by
    simp only [acceptsTail12, ← test_eq, Bool.and_eq_true]
    exact ⟨⟨hp.2.2.1,hp.2.2.2.1⟩,hp.2.2.2.2⟩
  unfold survivors12
  exact List.mem_flatMap.mpr ⟨w,hw',List.mem_map.mpr ⟨r.val,List.mem_filter.mpr ⟨hrs,ht⟩,rfl⟩⟩

private theorem left_fast (ps : List (Code × Code)) (a : Code) :
    decode (ps.foldl (fun a p => fastMul a p.1) a) = decode a * leftTotal (decodedPairs ps) := by
  induction ps generalizing a with
  | nil => simp [decodedPairs,leftTotal]
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, decode_mul, decodedPairs,leftTotal,List.map_cons,List.prod_cons]
    exact mul_assoc _ _ _

private theorem right_fast (ps : List (Code × Code)) (a : Code) :
    decode (ps.foldl (fun a p => fastMul p.2 a) a) = rightTotal (decodedPairs ps) * decode a := by
  induction ps generalizing a with
  | nil => simp [decodedPairs,rightTotal]
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, decode_mul, decodedPairs,rightTotal,List.map_cons,
      List.reverse_cons,List.map_append,List.prod_append,List.prod_cons]
    exact (mul_assoc _ _ _).symm

theorem sixth_exclusion (w : List Int) (r k : Nat) (x : Perm5)
    (ha : (fastPairs w r planSix planSixRoots).foldl (fun a p => fastMul a p.1) (code 0) = code 0)
    (hb : (fastPairs w r planSix planSixRoots).foldl (fun a p => fastMul p.2 a) (code 0) = code k)
    (hk : decode (code k) ≠ 1) : ¬ Returns (actualPairs w r) x x := by
  have eq : planPairs w r = fastPairs w r planSix planSixRoots := pairs_eq _ _ _ _
  rw [← plan_sound,eq]
  apply no_return_of_products
  · have h := left_fast (fastPairs w r planSix planSixRoots) (code 0)
    rw [ha] at h
    simpa only [← show codeOps.one = code 0 from rfl,decode_one,one_mul] using h.symm
  · have h := right_fast (fastPairs w r planSix planSixRoots) (code 0)
    rw [hb] at h
    have he : decode (code k) = rightTotal (decodedPairs (fastPairs w r planSix planSixRoots)) := by
      simpa only [← show codeOps.one = code 0 from rfl,decode_one,mul_one] using h
    rwa [← he]

/-- Semantic assembly: the finite coverage proof has a single, explicit interface. -/
theorem original_length12_requires_only
    (cover : ∀ z ∈ survivors12, z = (rejectedA,10) ∨ z = (rejectedB,4) ∨ z = (lengthTwelveSurvivor,22))
    (a_no_sixth : ∀ x : Perm5, ¬ Returns (actualPairs rejectedA 10) x x)
    (b_no_sixth : ∀ x : Perm5, ¬ Returns (actualPairs rejectedB 4) x x)
    (j : Int) (d : AK3.LabelReplay.Grounding.B) (w : List Signed)
    (hlen : (reducedInput w).length = 12)
    (sol : compareZ j d = target (liftedInput w)) :
    reducedInput w = lengthTwelveSurvivor ∧ (inputResidue w).val = 22 := by
  have hm := raw_mem_survivors12 (reducedInput w) (inputResidue w)
    (reducedInput_reduced w) hlen (original_raw_passes j d w sol)
  have hs := cover _ hm
  have hr := original_returns_in_sixth j d w sol
  change Returns (actualPairs _ (inputResidue w).val) _ _ at hr
  rcases hs with hh|hh|hh
  · obtain ⟨ha,hb⟩ := Prod.mk.inj hh
    rw [ha,hb] at hr
    exact False.elim (a_no_sixth _ hr)
  · obtain ⟨ha,hb⟩ := Prod.mk.inj hh
    rw [ha,hb] at hr
    exact False.elim (b_no_sixth _ hr)
  · exact Prod.mk.inj hh

#print axioms collectExact12_cover
#print axioms raw_mem_survivors12
#print axioms original_length12_requires_only

end AK3.FactorLower.Shortlist

