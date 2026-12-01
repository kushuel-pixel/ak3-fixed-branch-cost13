import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix452 : List Int := [6,-1,6,1,6,1]
private def w452_0 : List Int := [-1,-1,-1,6,-1,-1,6,-1,6,1,6,1]
private theorem k452_0 : ClosedSkeleton12 w452_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w452_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w452_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w452_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w452_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w452_0 28 (by decide +kernel))
private def w452_1 : List Int := [1,1,1,6,-1,-1,6,-1,6,1,6,1]
private theorem k452_1 : ClosedSkeleton12 w452_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_2 : List Int := [6,-1,-6,-6,-6,-1,6,-1,6,1,6,1]
private theorem k452_2 : ClosedSkeleton12 w452_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_3 : List Int := [6,-1,6,6,6,-1,6,-1,6,1,6,1]
private theorem k452_3 : ClosedSkeleton12 w452_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_4 : List Int := [-6,-6,-1,-6,1,1,6,-1,6,1,6,1]
private theorem k452_4 : ClosedSkeleton12 w452_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_5 : List Int := [-6,-6,-1,6,1,1,6,-1,6,1,6,1]
private theorem k452_5 : ClosedSkeleton12 w452_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_6 : List Int := [-6,-1,-1,-1,-6,1,6,-1,6,1,6,1]
private theorem k452_6 : ClosedSkeleton12 w452_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_7 : List Int := [-6,1,1,1,-6,1,6,-1,6,1,6,1]
private theorem k452_7 : ClosedSkeleton12 w452_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_8 : List Int := [1,1,-6,1,-6,1,6,-1,6,1,6,1]
private theorem k452_8 : ClosedSkeleton12 w452_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_9 : List Int := [-1,-6,1,6,6,1,6,-1,6,1,6,1]
private theorem k452_9 : ClosedSkeleton12 w452_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_10 : List Int := [-6,-1,-1,-6,1,6,6,-1,6,1,6,1]
private theorem k452_10 : ClosedSkeleton12 w452_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_11 : List Int := [1,6,-1,-1,6,6,6,-1,6,1,6,1]
private theorem k452_11 : ClosedSkeleton12 w452_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w452_12 : List Int := [-6,-6,1,6,6,6,6,-1,6,1,6,1]
private theorem k452_12 : ClosedSkeleton12 w452_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket452 : List (List Int) := [w452_0,w452_1,w452_2,w452_3,w452_4,w452_5,w452_6,w452_7,w452_8,w452_9,w452_10,w452_11,w452_12]
private theorem cov452 : dfaShardWords suffix452 6 = bucket452 := by decide +kernel
theorem close452 (v : List Int) (hv : v ∈ dfaShardWords suffix452 6) : ClosedSkeleton12 v := by
  rw [cov452] at hv
  simp only [bucket452,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k452_0
  · exact hv.symm ▸ k452_1
  · exact hv.symm ▸ k452_2
  · exact hv.symm ▸ k452_3
  · exact hv.symm ▸ k452_4
  · exact hv.symm ▸ k452_5
  · exact hv.symm ▸ k452_6
  · exact hv.symm ▸ k452_7
  · exact hv.symm ▸ k452_8
  · exact hv.symm ▸ k452_9
  · exact hv.symm ▸ k452_10
  · exact hv.symm ▸ k452_11
  · exact hv.symm ▸ k452_12
#print axioms close452
end AK3.Cost13.Batch
