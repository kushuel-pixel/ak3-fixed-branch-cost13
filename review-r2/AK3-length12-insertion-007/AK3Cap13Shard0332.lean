import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix332 : List Int := [6,6,-1,-1,-6,1]
private def w332_0 : List Int := [1,6,1,6,-1,-1,6,6,-1,-1,-6,1]
private theorem k332_0 : ClosedSkeleton12 w332_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_1 : List Int := [6,1,6,6,-1,-1,6,6,-1,-1,-6,1]
private theorem k332_1 : ClosedSkeleton12 w332_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_2 : List Int := [6,6,-1,-1,-6,-1,6,6,-1,-1,-6,1]
private theorem k332_2 : ClosedSkeleton12 w332_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_3 : List Int := [-1,6,6,-1,-6,-1,6,6,-1,-1,-6,1]
private theorem k332_3 : ClosedSkeleton12 w332_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_4 : List Int := [-6,-1,-1,6,6,-1,6,6,-1,-1,-6,1]
private theorem k332_4 : ClosedSkeleton12 w332_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_5 : List Int := [-1,-6,-1,-6,1,1,6,6,-1,-1,-6,1]
private theorem k332_5 : ClosedSkeleton12 w332_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_6 : List Int := [-6,1,6,6,1,1,6,6,-1,-1,-6,1]
private theorem k332_6 : ClosedSkeleton12 w332_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_7 : List Int := [-6,-6,-1,-1,-6,1,6,6,-1,-1,-6,1]
private theorem k332_7 : ClosedSkeleton12 w332_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_8 : List Int := [1,-6,-6,1,6,1,6,6,-1,-1,-6,1]
private theorem k332_8 : ClosedSkeleton12 w332_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_9 : List Int := [6,-1,-1,6,6,1,6,6,-1,-1,-6,1]
private theorem k332_9 : ClosedSkeleton12 w332_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w332_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w332_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w332_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w332_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w332_9 28 (by decide +kernel))
private def w332_10 : List Int := [6,1,6,-1,-1,6,6,6,-1,-1,-6,1]
private theorem k332_10 : ClosedSkeleton12 w332_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_11 : List Int := [-6,-6,1,6,1,6,6,6,-1,-1,-6,1]
private theorem k332_11 : ClosedSkeleton12 w332_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_12 : List Int := [1,1,6,-1,6,6,6,6,-1,-1,-6,1]
private theorem k332_12 : ClosedSkeleton12 w332_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket332 : List (List Int) := [w332_0,w332_1,w332_2,w332_3,w332_4,w332_5,w332_6,w332_7,w332_8,w332_9,w332_10,w332_11,w332_12]
private theorem cov332 : dfaShardWords suffix332 6 = bucket332 := by decide +kernel
theorem close332 (v : List Int) (hv : v ∈ dfaShardWords suffix332 6) : ClosedSkeleton12 v := by
  rw [cov332] at hv
  simp only [bucket332,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k332_0
  · exact hv.symm ▸ k332_1
  · exact hv.symm ▸ k332_2
  · exact hv.symm ▸ k332_3
  · exact hv.symm ▸ k332_4
  · exact hv.symm ▸ k332_5
  · exact hv.symm ▸ k332_6
  · exact hv.symm ▸ k332_7
  · exact hv.symm ▸ k332_8
  · exact hv.symm ▸ k332_9
  · exact hv.symm ▸ k332_10
  · exact hv.symm ▸ k332_11
  · exact hv.symm ▸ k332_12
#print axioms close332
end AK3.Cost13.Batch
