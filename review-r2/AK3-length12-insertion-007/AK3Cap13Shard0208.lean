import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix208 : List Int := [-6,-1,6,1,6,-1]
private def w208_0 : List Int := [6,6,-1,-6,-1,-1,-6,-1,6,1,6,-1]
private theorem k208_0 : ClosedSkeleton12 w208_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_1 : List Int := [-1,-1,6,-1,-6,-1,-6,-1,6,1,6,-1]
private theorem k208_1 : ClosedSkeleton12 w208_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w208_1 4 gates3 roots3) links3 = false
    have hp : readPairs w208_1 4 gates3 roots3 = [(code 0,code 41),(code 35,code 57),(code 25,code 8),(code 25,code 23),(code 47,code 6),(code 16,code 11),(code 0,code 59),(code 38,code 23),(code 36,code 53),(code 36,code 44),(code 8,code 28),(code 42,code 41),(code 0,code 11),(code 58,code 44),(code 31,code 47),(code 31,code 57),(code 53,code 37),(code 18,code 59)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_1 28 (by decide +kernel))
private def w208_2 : List Int := [1,6,-1,6,6,-1,-6,-1,6,1,6,-1]
private theorem k208_2 : ClosedSkeleton12 w208_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_3 : List Int := [-1,6,1,1,1,1,-6,-1,6,1,6,-1]
private theorem k208_3 : ClosedSkeleton12 w208_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w208_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_3 28 (by decide +kernel))
private def w208_4 : List Int := [-6,-6,-6,-1,6,1,-6,-1,6,1,6,-1]
private theorem k208_4 : ClosedSkeleton12 w208_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_5 : List Int := [6,6,6,-1,6,1,-6,-1,6,1,6,-1]
private theorem k208_5 : ClosedSkeleton12 w208_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,-1,6,1,6,-1]
private theorem k208_6 : ClosedSkeleton12 w208_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_7 : List Int := [-6,1,1,-6,1,-6,-6,-1,6,1,6,-1]
private theorem k208_7 : ClosedSkeleton12 w208_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 28 (by decide +kernel))
private def w208_8 : List Int := [1,1,-6,-6,1,-6,-6,-1,6,1,6,-1]
private theorem k208_8 : ClosedSkeleton12 w208_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w208_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_8 28 (by decide +kernel))
private def w208_9 : List Int := [-1,6,-1,-1,-6,-6,-6,-1,6,1,6,-1]
private theorem k208_9 : ClosedSkeleton12 w208_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_10 : List Int := [-6,-1,-6,1,-6,-6,-6,-1,6,1,6,-1]
private theorem k208_10 : ClosedSkeleton12 w208_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket208 : List (List Int) := [w208_0,w208_1,w208_2,w208_3,w208_4,w208_5,w208_6,w208_7,w208_8,w208_9,w208_10]
private theorem cov208 : dfaShardWords suffix208 6 = bucket208 := by decide +kernel
theorem close208 (v : List Int) (hv : v ∈ dfaShardWords suffix208 6) : ClosedSkeleton12 v := by
  rw [cov208] at hv
  simp only [bucket208,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k208_0
  · exact hv.symm ▸ k208_1
  · exact hv.symm ▸ k208_2
  · exact hv.symm ▸ k208_3
  · exact hv.symm ▸ k208_4
  · exact hv.symm ▸ k208_5
  · exact hv.symm ▸ k208_6
  · exact hv.symm ▸ k208_7
  · exact hv.symm ▸ k208_8
  · exact hv.symm ▸ k208_9
  · exact hv.symm ▸ k208_10
#print axioms close208
end AK3.Cost13.Batch
