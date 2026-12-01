import AK3FactorThirdLinkMath
namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxRecDepth 36000
set_option maxHeartbeats 16000000

private theorem trace_before (ps : List (Code × Code)) (x : Code) (i s j : Nat) (hj : j < i) :
    slot (trace ps x i s).2 j = slot s j := by
  induction ps generalizing x i s with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨l,r⟩
    simp only [trace]
    rw [ih _ _ _ (by omega),slot_before _ _ _ _ hj]

theorem trace_at (ps : List (Code × Code)) (x : Code) (i s n : Nat)
    (hn : n < ps.length) (hs : s < 64^i) :
    slot (trace ps x i s).2 (i+n) = (walkValue (ps.take n) x).val := by
  induction ps generalizing x i s n with
  | nil => simp at hn
  | cons q qs ih =>
    rcases q with ⟨l,r⟩
    cases n with
    | zero =>
      simp only [trace,Nat.add_zero,List.take_zero,walkValue,List.foldl_nil]
      rw [trace_before _ _ _ _ _ (by omega),slot_at _ _ _ hs (lt_trans x.isLt (by decide))]
    | succ n =>
      have ht := addSlot_bound s i x.val hs (lt_trans x.isLt (by decide))
      have hN : n < qs.length := by simp at hn; omega
      simpa only [trace,List.take_succ_cons,walkValue,List.foldl_cons,Nat.add_succ,Nat.succ_add,nextValue]
        using ih (nextValue l x r) (i+1) (addSlot s i x.val) n hN ht

def linkAuto : Nat := links2.head!.2.2
def linkConjugator : Code := code 4

theorem link_auto_exact : ∀ x : Code, slot linkAuto x.val = (conjugateCode linkConjugator x).val := by
  decide +kernel

theorem first_link_mandatory (ps : List (Code × Code)) (x : Code)
    (len : 6 < ps.length) (h : checkStart ps links2 x = true) :
    walkValue (ps.take 6) x = conjugateCode linkConjugator x := by
  have head_mem : (0,6,linkAuto) ∈ links2 := by
    change (0,6,linkAuto) ∈ _ :: _
    exact List.mem_cons_self
  have hh : links2.all (fun (i,j,a) => slot (trace ps x 0 0).2 j == slot a (slot (trace ps x 0 0).2 i)) = true := by
    unfold checkStart at h
    cases he : trace ps x 0 0 with
    | mk m s =>
      rw [he] at h
      simp only [Bool.and_eq_true] at h ⊢
      exact h.2
  have eq := beq_iff_eq.mp (List.all_eq_true.mp hh _ head_mem)
  change slot (trace ps x 0 0).2 6 = slot linkAuto (slot (trace ps x 0 0).2 0) at eq
  have eq6 := trace_at ps x 0 0 6 len (by decide)
  have eq0 := trace_at ps x 0 0 0 (by omega) (by decide)
  simp only [Nat.zero_add,List.take_zero,walkValue,List.foldl_nil] at eq6 eq0
  rw [eq6,eq0,link_auto_exact] at eq
  -- Unfolding walkValue in that simplification leaves the same fold on both sides.
  exact Fin.ext eq

def linkRejectsPairs (ps : List (Code × Code)) : Bool :=
  let (l,r) := products (ps.take 6)
  tag (packedOps.mul l linkConjugator) !=
    tag (packedOps.mul (packedOps.inv r) linkConjugator)

def linkRejects (w : List Int) (r : Nat) : Bool :=
  linkRejectsPairs (readPairs w r gates2 roots2)

theorem linkRejects_sound (w : List Int) (r : Nat) (h : linkRejects w r = true) :
    third w r = false := by
  apply Bool.eq_false_iff.mpr
  intro hthird
  let ps := readPairs w r gates2 roots2
  have hs : (List.range 60).any (fun k => checkStart ps links2 (code k)) = true := by
    unfold third test testPairs at hthird
    simp only [Bool.and_eq_true] at hthird
    exact hthird.2
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hs
  have hlen : 6 < ps.length := by
    simp only [ps,readPairs,List.length_map]
    decide +kernel
  have hw := first_link_mandatory ps (code k) hlen hk
  have hc := code_product_link (ps.take 6) (code k) linkConjugator hw
  have hn : tag (packedOps.mul (products (ps.take 6)).1 linkConjugator) ≠
      tag (packedOps.mul (packedOps.inv (products (ps.take 6)).2) linkConjugator) := by
    simpa only [linkRejects,linkRejectsPairs,bne_iff_ne,ps] using h
  exact hn hc

#print axioms linkRejects_sound
end AK3.FactorLower.Shortlist
