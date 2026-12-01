import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix827 : List Int := [-6,-6,-6,1,1,6]
private def w827_0 : List Int := [-6,1,-6,-6,-6,-1,-6,-6,-6,1,1,6]
private theorem k827_0 : ClosedSkeleton12 w827_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_1 : List Int := [-6,1,6,6,6,-1,-6,-6,-6,1,1,6]
private theorem k827_1 : ClosedSkeleton12 w827_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_2 : List Int := [-1,-6,1,1,1,1,-6,-6,-6,1,1,6]
private theorem k827_2 : ClosedSkeleton12 w827_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w827_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w827_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w827_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w827_2 28 (by decide +kernel))
private def w827_3 : List Int := [-6,-6,-6,-1,-6,1,-6,-6,-6,1,1,6]
private theorem k827_3 : ClosedSkeleton12 w827_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_4 : List Int := [6,6,6,-1,-6,1,-6,-6,-6,1,1,6]
private theorem k827_4 : ClosedSkeleton12 w827_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_5 : List Int := [-6,-1,-6,-6,-6,1,-6,-6,-6,1,1,6]
private theorem k827_5 : ClosedSkeleton12 w827_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_6 : List Int := [-6,-1,6,6,6,1,-6,-6,-6,1,1,6]
private theorem k827_6 : ClosedSkeleton12 w827_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w827_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w827_6 28 (by decide +kernel))
private def w827_7 : List Int := [-6,1,1,6,1,-6,-6,-6,-6,1,1,6]
private theorem k827_7 : ClosedSkeleton12 w827_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_8 : List Int := [6,-1,-6,1,-6,-6,-6,-6,-6,1,1,6]
private theorem k827_8 : ClosedSkeleton12 w827_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w827_9 : List Int := [6,-1,6,1,-6,-6,-6,-6,-6,1,1,6]
private theorem k827_9 : ClosedSkeleton12 w827_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket827 : List (List Int) := [w827_0,w827_1,w827_2,w827_3,w827_4,w827_5,w827_6,w827_7,w827_8,w827_9]
private theorem cov827 : dfaShardWords suffix827 6 = bucket827 := by decide +kernel
theorem close827 (v : List Int) (hv : v ∈ dfaShardWords suffix827 6) : ClosedSkeleton12 v := by
  rw [cov827] at hv
  simp only [bucket827,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k827_0
  · exact hv.symm ▸ k827_1
  · exact hv.symm ▸ k827_2
  · exact hv.symm ▸ k827_3
  · exact hv.symm ▸ k827_4
  · exact hv.symm ▸ k827_5
  · exact hv.symm ▸ k827_6
  · exact hv.symm ▸ k827_7
  · exact hv.symm ▸ k827_8
  · exact hv.symm ▸ k827_9
#print axioms close827
end AK3.Cost13.Batch
