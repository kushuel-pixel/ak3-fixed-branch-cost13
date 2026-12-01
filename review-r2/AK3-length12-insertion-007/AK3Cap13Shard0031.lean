import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix31 : List Int := [1,-6,-1,-6,-1,-1]
private def w31_0 : List Int := [1,6,1,6,1,1,1,-6,-1,-6,-1,-1]
private theorem k31_0 : ClosedSkeleton12 w31_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_1 : List Int := [6,1,6,6,1,1,1,-6,-1,-6,-1,-1]
private theorem k31_1 : ClosedSkeleton12 w31_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w31_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w31_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_1 28 (by decide +kernel))
private def w31_2 : List Int := [-1,-6,-6,-1,-6,1,1,-6,-1,-6,-1,-1]
private theorem k31_2 : ClosedSkeleton12 w31_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_3 : List Int := [1,-6,-6,-1,6,1,1,-6,-1,-6,-1,-1]
private theorem k31_3 : ClosedSkeleton12 w31_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w31_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w31_3 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w31_3 22 gates3 roots3) links3 = false
    have hp : readPairs w31_3 22 gates3 roots3 = [(code 25,code 17),(code 2,code 32),(code 15,code 22),(code 50,code 8),(code 57,code 47),(code 9,code 49),(code 36,code 54),(code 52,code 50),(code 15,code 5),(code 46,code 53),(code 23,code 8),(code 29,code 9),(code 31,code 21),(code 10,code 46),(code 15,code 51),(code 32,code 47),(code 44,code 53),(code 49,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_3 28 (by decide +kernel))
private def w31_4 : List Int := [-1,-1,-1,-6,1,-6,1,-6,-1,-6,-1,-1]
private theorem k31_4 : ClosedSkeleton12 w31_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_5 : List Int := [1,1,1,-6,1,-6,1,-6,-1,-6,-1,-1]
private theorem k31_5 : ClosedSkeleton12 w31_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_6 : List Int := [-6,1,-6,-6,-6,-6,1,-6,-1,-6,-1,-1]
private theorem k31_6 : ClosedSkeleton12 w31_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_7 : List Int := [-6,1,6,-1,-1,6,1,-6,-1,-6,-1,-1]
private theorem k31_7 : ClosedSkeleton12 w31_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w31_7 28 (by decide +kernel))
private def w31_8 : List Int := [6,6,1,6,-1,6,1,-6,-1,-6,-1,-1]
private theorem k31_8 : ClosedSkeleton12 w31_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_9 : List Int := [-6,1,6,1,1,6,1,-6,-1,-6,-1,-1]
private theorem k31_9 : ClosedSkeleton12 w31_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_10 : List Int := [6,6,1,6,1,6,1,-6,-1,-6,-1,-1]
private theorem k31_10 : ClosedSkeleton12 w31_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_11 : List Int := [1,1,-6,-1,6,6,1,-6,-1,-6,-1,-1]
private theorem k31_11 : ClosedSkeleton12 w31_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket31 : List (List Int) := [w31_0,w31_1,w31_2,w31_3,w31_4,w31_5,w31_6,w31_7,w31_8,w31_9,w31_10,w31_11]
private theorem cov31 : dfaShardWords suffix31 6 = bucket31 := by decide +kernel
theorem close31 (v : List Int) (hv : v ∈ dfaShardWords suffix31 6) : ClosedSkeleton12 v := by
  rw [cov31] at hv
  simp only [bucket31,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k31_0
  · exact hv.symm ▸ k31_1
  · exact hv.symm ▸ k31_2
  · exact hv.symm ▸ k31_3
  · exact hv.symm ▸ k31_4
  · exact hv.symm ▸ k31_5
  · exact hv.symm ▸ k31_6
  · exact hv.symm ▸ k31_7
  · exact hv.symm ▸ k31_8
  · exact hv.symm ▸ k31_9
  · exact hv.symm ▸ k31_10
  · exact hv.symm ▸ k31_11
#print axioms close31
end AK3.Cost13.Batch
