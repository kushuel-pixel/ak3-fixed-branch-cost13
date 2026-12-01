import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix323 : List Int := [6,6,6,6,1,1]
private def w323_0 : List Int := [-6,1,-6,-6,-6,-1,6,6,6,6,1,1]
private theorem k323_0 : ClosedSkeleton12 w323_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w323_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w323_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w323_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w323_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w323_0 28 (by decide +kernel))
private def w323_1 : List Int := [-6,1,6,6,6,-1,6,6,6,6,1,1]
private theorem k323_1 : ClosedSkeleton12 w323_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_2 : List Int := [-1,-6,1,1,1,1,6,6,6,6,1,1]
private theorem k323_2 : ClosedSkeleton12 w323_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_3 : List Int := [-6,-6,-6,-1,-6,1,6,6,6,6,1,1]
private theorem k323_3 : ClosedSkeleton12 w323_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_4 : List Int := [6,6,6,-1,-6,1,6,6,6,6,1,1]
private theorem k323_4 : ClosedSkeleton12 w323_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_5 : List Int := [-6,-1,-6,-6,-6,1,6,6,6,6,1,1]
private theorem k323_5 : ClosedSkeleton12 w323_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_6 : List Int := [-6,-1,6,6,6,1,6,6,6,6,1,1]
private theorem k323_6 : ClosedSkeleton12 w323_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_7 : List Int := [-6,-6,-1,-1,-1,6,6,6,6,6,1,1]
private theorem k323_7 : ClosedSkeleton12 w323_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w323_7 4 gates3 roots3) links3 = false
    have hp : readPairs w323_7 4 gates3 roots3 = [(code 51,code 17),(code 12,code 34),(code 27,code 27),(code 7,code 20),(code 22,code 58),(code 47,code 20),(code 22,code 54),(code 3,code 26),(code 12,code 12),(code 1,code 56),(code 5,code 35),(code 8,code 56),(code 5,code 21),(code 27,code 48),(code 3,code 3),(code 40,code 45),(code 51,code 38),(code 53,code 45)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w323_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w323_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w323_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w323_7 28 (by decide +kernel))
private def w323_8 : List Int := [-6,-6,1,1,1,6,6,6,6,6,1,1]
private theorem k323_8 : ClosedSkeleton12 w323_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_9 : List Int := [6,1,1,-6,1,6,6,6,6,6,1,1]
private theorem k323_9 : ClosedSkeleton12 w323_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_10 : List Int := [6,1,1,6,1,6,6,6,6,6,1,1]
private theorem k323_10 : ClosedSkeleton12 w323_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_11 : List Int := [-6,-1,6,1,6,6,6,6,6,6,1,1]
private theorem k323_11 : ClosedSkeleton12 w323_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket323 : List (List Int) := [w323_0,w323_1,w323_2,w323_3,w323_4,w323_5,w323_6,w323_7,w323_8,w323_9,w323_10,w323_11]
private theorem cov323 : dfaShardWords suffix323 6 = bucket323 := by decide +kernel
theorem close323 (v : List Int) (hv : v ∈ dfaShardWords suffix323 6) : ClosedSkeleton12 v := by
  rw [cov323] at hv
  simp only [bucket323,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k323_0
  · exact hv.symm ▸ k323_1
  · exact hv.symm ▸ k323_2
  · exact hv.symm ▸ k323_3
  · exact hv.symm ▸ k323_4
  · exact hv.symm ▸ k323_5
  · exact hv.symm ▸ k323_6
  · exact hv.symm ▸ k323_7
  · exact hv.symm ▸ k323_8
  · exact hv.symm ▸ k323_9
  · exact hv.symm ▸ k323_10
  · exact hv.symm ▸ k323_11
#print axioms close323
end AK3.Cost13.Batch
