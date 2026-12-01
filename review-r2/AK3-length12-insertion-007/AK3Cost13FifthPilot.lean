import AK3FactorThirdTags

namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def productTagReject (ps : List (Code × Code)) : Bool :=
  let (l,z) := products ps
  tag l != tag (packedOps.inv z)

/-- A list of transfer pairs cannot pass if its product tags disagree. -/
theorem product_tag_reject_sound (ps : List (Code × Code)) (ls : List Link)
    (bad : productTagReject ps = true) : testPairs ps ls = false := by
  cases h : testPairs ps ls
  · rfl
  · simp only [testPairs,Bool.and_eq_true] at h
    unfold productTagReject at bad
    generalize products ps = q at h bad
    rcases q with ⟨l,z⟩
    obtain ⟨k,_,hk⟩ := List.any_eq_true.mp h.1
    have he : conjugateCode (code k) l = packedOps.inv z := beq_iff_eq.mp hk
    have htag : tag l = tag (packedOps.inv z) :=
      (tag_invariant (code k) l).symm.trans (congrArg tag he)
    exact False.elim ((bne_iff_ne.mp bad) htag)

def fifthPilotTable : List (List Int × Nat) := [
  ([1,-6,-6,-6,-1,-6,1,1,6,-1,-1,-1],4),
  ([1,6,1,1,-6,-6,-6,-1,-6,-1,-6,-1],10),
  ([-6,1,6,1,1,6,6,1,1,-6,-6,-1],22),
  ([-6,-1,6,-1,-6,-1,6,-1,6,6,6,-1],4),
  ([6,6,1,-6,-1,-6,1,-6,-6,1,6,1],4),
  ([-6,-6,-1,-1,6,6,1,-6,1,6,6,1],10),
  ([1,6,-1,-6,-1,-6,-6,-6,-6,-6,-1,-6],4),
  ([1,1,1,6,-1,-6,-1,-1,6,-1,-6,-6],28),
  ([-6,1,6,6,6,6,-1,-1,-6,1,-6,-6],16),
  ([-6,-6,-6,1,-6,1,6,-1,-1,-6,-6,-6],28)
]

private theorem rejectF0 : fifth [1,-6,-6,-6,-1,-6,1,1,6,-1,-1,-1] 4 = false := by
  exact product_tag_reject_sound (readPairs [1,-6,-6,-6,-1,-6,1,1,6,-1,-1,-1] 4 gates4 roots4) links4 (by decide +kernel)

private theorem rejectF1 : fifth [1,6,1,1,-6,-6,-6,-1,-6,-1,-6,-1] 10 = false := by
  exact product_tag_reject_sound (readPairs [1,6,1,1,-6,-6,-6,-1,-6,-1,-6,-1] 10 gates4 roots4) links4 (by decide +kernel)

private theorem rejectF2 : fifth [-6,1,6,1,1,6,6,1,1,-6,-6,-1] 22 = false := by
  exact product_tag_reject_sound (readPairs [-6,1,6,1,1,6,6,1,1,-6,-6,-1] 22 gates4 roots4) links4 (by decide +kernel)

private theorem rejectF3 : fifth [-6,-1,6,-1,-6,-1,6,-1,6,6,6,-1] 4 = false := by
  exact product_tag_reject_sound (readPairs [-6,-1,6,-1,-6,-1,6,-1,6,6,6,-1] 4 gates4 roots4) links4 (by decide +kernel)

private theorem rejectF4 : fifth [6,6,1,-6,-1,-6,1,-6,-6,1,6,1] 4 = false := by
  exact product_tag_reject_sound (readPairs [6,6,1,-6,-1,-6,1,-6,-6,1,6,1] 4 gates4 roots4) links4 (by decide +kernel)

private theorem rejectF5 : fifth [-6,-6,-1,-1,6,6,1,-6,1,6,6,1] 10 = false := by
  exact product_tag_reject_sound (readPairs [-6,-6,-1,-1,6,6,1,-6,1,6,6,1] 10 gates4 roots4) links4 (by decide +kernel)

private theorem rejectF6 : fifth [1,6,-1,-6,-1,-6,-6,-6,-6,-6,-1,-6] 4 = false := by
  exact product_tag_reject_sound (readPairs [1,6,-1,-6,-1,-6,-6,-6,-6,-6,-1,-6] 4 gates4 roots4) links4 (by decide +kernel)

private theorem rejectF7 : fifth [1,1,1,6,-1,-6,-1,-1,6,-1,-6,-6] 28 = false := by
  exact product_tag_reject_sound (readPairs [1,1,1,6,-1,-6,-1,-1,6,-1,-6,-6] 28 gates4 roots4) links4 (by decide +kernel)

private theorem rejectF8 : fifth [-6,1,6,6,6,6,-1,-1,-6,1,-6,-6] 16 = false := by
  exact product_tag_reject_sound (readPairs [-6,1,6,6,6,6,-1,-1,-6,1,-6,-6] 16 gates4 roots4) links4 (by decide +kernel)

private theorem rejectF9 : fifth [-6,-6,-6,1,-6,1,6,-1,-1,-6,-6,-6] 28 = false := by
  exact product_tag_reject_sound (readPairs [-6,-6,-6,1,-6,1,6,-1,-1,-6,-6,-6] 28 gates4 roots4) links4 (by decide +kernel)

theorem fifth_pilot_table_rejected (z : List Int × Nat) (hm : z ∈ fifthPilotTable) :
    fifth z.1 z.2 = false := by
  simp only [fifthPilotTable,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · subst z; exact rejectF0
  · subst z; exact rejectF1
  · subst z; exact rejectF2
  · subst z; exact rejectF3
  · subst z; exact rejectF4
  · subst z; exact rejectF5
  · subst z; exact rejectF6
  · subst z; exact rejectF7
  · subst z; exact rejectF8
  · subst z; exact rejectF9

#print axioms fifth_pilot_table_rejected
end AK3.FactorLower.Shortlist
