import AK3FactorThirdLink
namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxRecDepth 36000
set_option maxHeartbeats 16000000

private theorem runPlan_append (w : List Int) (r i s : Nat) (a b : List Gate) :
    runPlan w r i s (a ++ b) = runPlan w r (i+a.length) (runPlan w r i s a) b := by
  induction a generalizing i s with
  | nil => simp [runPlan]
  | cons g gs ih =>
    simpa only [List.cons_append,runPlan,List.length_cons,Nat.add_succ,Nat.succ_add] using
      ih (i+1) (addSlot s i (planValue w r s g).val)

private theorem planBefore (w : List Int) (r i s j : Nat) (gs : List Gate) (hj : j < i) :
    slot (runPlan w r i s gs) j = slot s j := by
  induction gs generalizing i s with
  | nil => rfl
  | cons g gs ih =>
    simp only [runPlan]
    rw [ih _ _ (by omega),slot_before _ _ _ _ hj]

theorem read_root_prefix (w : List Int) (r : Nat) (gs : List Gate) (k j : Nat)
    (size : k ≤ gs.length) (hj : j < k) :
    slot (runPlan w r 0 0 gs) j = slot (runPlan w r 0 0 (gs.take k)) j := by
  have h := runPlan_append w r 0 0 (gs.take k) (gs.drop k)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left size,Nat.zero_add] at h
  rw [h,planBefore _ _ _ _ _ _ hj]

def prefixPairs (w : List Int) (r : Nat) : List (Code × Code) :=
  readPairs w r (gates2.take 302) (roots2.take 6)

private theorem root_cover : ∀ p ∈ roots2.take 6, p.1 < 302 ∧ p.2 < 302 := by
  simp only [roots2,List.take_succ_cons,List.take_zero,List.mem_cons,List.not_mem_nil,or_false]
  rintro p (h|h|h|h|h|h) <;> subst p <;> decide +kernel

private theorem take_map_eq {A B : Type} (f : A → B) (xs : List A) (n : Nat) :
    (xs.map f).take n = (xs.take n).map f := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp only [List.map_nil,List.take_nil,List.map_cons,List.take_succ_cons,ih]

theorem prefixPairs_exact (w : List Int) (r : Nat) :
    prefixPairs w r = (readPairs w r gates2 roots2).take 6 := by
  simp only [prefixPairs,readPairs,take_map_eq]
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨i,j⟩
  have h := root_cover (i,j) hp
  have sz : 302 ≤ gates2.length := by decide +kernel
  exact Prod.ext (congrArg code (read_root_prefix w r gates2 302 i sz h.1).symm)
    (congrArg code (read_root_prefix w r gates2 302 j sz h.2).symm)

def fastLinkRejects (w : List Int) (r : Nat) : Bool :=
  let (l,z) := products (prefixPairs w r)
  tag (packedOps.mul l linkConjugator) !=
    tag (packedOps.mul (packedOps.inv z) linkConjugator)

theorem fastLinkRejects_exact (w : List Int) (r : Nat) :
    fastLinkRejects w r = linkRejects w r := by
  simp only [fastLinkRejects,linkRejects,linkRejectsPairs,prefixPairs_exact]

theorem fastLinkRejects_sound (w : List Int) (r : Nat) (h : fastLinkRejects w r = true) :
    third w r = false :=
  linkRejects_sound w r ((fastLinkRejects_exact w r).symm.trans h)

#print axioms fastLinkRejects_sound
end AK3.FactorLower.Shortlist
