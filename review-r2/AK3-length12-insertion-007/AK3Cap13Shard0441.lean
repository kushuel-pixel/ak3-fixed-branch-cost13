import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix441 : List Int := [-1,-1,-6,1,6,1]
private def w441_0 : List Int := [-1,-1,-1,-1,-1,-1,-1,-1,-6,1,6,1]
private theorem k441_0 : ClosedSkeleton12 w441_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_1 : List Int := [-6,1,1,6,-1,-1,-1,-1,-6,1,6,1]
private theorem k441_1 : ClosedSkeleton12 w441_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w441_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w441_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w441_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w441_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w441_1 28 (by decide +kernel))
private def w441_2 : List Int := [6,1,6,-1,-6,-1,-1,-1,-6,1,6,1]
private theorem k441_2 : ClosedSkeleton12 w441_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_3 : List Int := [1,-6,-1,-1,6,-1,-1,-1,-6,1,6,1]
private theorem k441_3 : ClosedSkeleton12 w441_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_4 : List Int := [1,-6,1,1,6,-1,-1,-1,-6,1,6,1]
private theorem k441_4 : ClosedSkeleton12 w441_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_5 : List Int := [1,6,1,-6,-1,-6,-1,-1,-6,1,6,1]
private theorem k441_5 : ClosedSkeleton12 w441_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_6 : List Int := [6,-1,-6,-6,1,-6,-1,-1,-6,1,6,1]
private theorem k441_6 : ClosedSkeleton12 w441_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_7 : List Int := [6,-1,6,6,1,-6,-1,-1,-6,1,6,1]
private theorem k441_7 : ClosedSkeleton12 w441_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_8 : List Int := [-1,6,6,1,-6,-6,-1,-1,-6,1,6,1]
private theorem k441_8 : ClosedSkeleton12 w441_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_9 : List Int := [-6,-6,-6,-6,-6,-6,-1,-1,-6,1,6,1]
private theorem k441_9 : ClosedSkeleton12 w441_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_10 : List Int := [1,1,-6,-1,-1,6,-1,-1,-6,1,6,1]
private theorem k441_10 : ClosedSkeleton12 w441_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w441_11 : List Int := [6,6,6,6,6,6,-1,-1,-6,1,6,1]
private theorem k441_11 : ClosedSkeleton12 w441_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket441 : List (List Int) := [w441_0,w441_1,w441_2,w441_3,w441_4,w441_5,w441_6,w441_7,w441_8,w441_9,w441_10,w441_11]
private theorem cov441 : dfaShardWords suffix441 6 = bucket441 := by decide +kernel
theorem close441 (v : List Int) (hv : v ∈ dfaShardWords suffix441 6) : ClosedSkeleton12 v := by
  rw [cov441] at hv
  simp only [bucket441,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k441_0
  · exact hv.symm ▸ k441_1
  · exact hv.symm ▸ k441_2
  · exact hv.symm ▸ k441_3
  · exact hv.symm ▸ k441_4
  · exact hv.symm ▸ k441_5
  · exact hv.symm ▸ k441_6
  · exact hv.symm ▸ k441_7
  · exact hv.symm ▸ k441_8
  · exact hv.symm ▸ k441_9
  · exact hv.symm ▸ k441_10
  · exact hv.symm ▸ k441_11
#print axioms close441
end AK3.Cost13.Batch
