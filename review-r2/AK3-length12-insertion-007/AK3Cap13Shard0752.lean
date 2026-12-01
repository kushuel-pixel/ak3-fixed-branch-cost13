import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix752 : List Int := [6,1,6,-1,-1,6]
private def w752_0 : List Int := [6,1,-6,-6,-1,-1,6,1,6,-1,-1,6]
private theorem k752_0 : ClosedSkeleton12 w752_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_1 : List Int := [1,6,6,-1,-6,-1,6,1,6,-1,-1,6]
private theorem k752_1 : ClosedSkeleton12 w752_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_2 : List Int := [1,6,6,1,-6,-1,6,1,6,-1,-1,6]
private theorem k752_2 : ClosedSkeleton12 w752_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_3 : List Int := [1,1,1,1,6,-1,6,1,6,-1,-1,6]
private theorem k752_3 : ClosedSkeleton12 w752_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_4 : List Int := [1,-6,-1,-6,1,1,6,1,6,-1,-1,6]
private theorem k752_4 : ClosedSkeleton12 w752_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_5 : List Int := [1,-6,1,-6,1,1,6,1,6,-1,-1,6]
private theorem k752_5 : ClosedSkeleton12 w752_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_6 : List Int := [6,-1,-1,-6,-6,1,6,1,6,-1,-1,6]
private theorem k752_6 : ClosedSkeleton12 w752_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_7 : List Int := [-6,-6,-1,-1,6,1,6,1,6,-1,-1,6]
private theorem k752_7 : ClosedSkeleton12 w752_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_8 : List Int := [6,6,-1,-6,-1,6,6,1,6,-1,-1,6]
private theorem k752_8 : ClosedSkeleton12 w752_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_9 : List Int := [-6,-1,-6,1,1,6,6,1,6,-1,-1,6]
private theorem k752_9 : ClosedSkeleton12 w752_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w752_10 : List Int := [1,6,-1,6,6,6,6,1,6,-1,-1,6]
private theorem k752_10 : ClosedSkeleton12 w752_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w752_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w752_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w752_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w752_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w752_10 28 (by decide +kernel))
def bucket752 : List (List Int) := [w752_0,w752_1,w752_2,w752_3,w752_4,w752_5,w752_6,w752_7,w752_8,w752_9,w752_10]
private theorem cov752 : dfaShardWords suffix752 6 = bucket752 := by decide +kernel
theorem close752 (v : List Int) (hv : v ∈ dfaShardWords suffix752 6) : ClosedSkeleton12 v := by
  rw [cov752] at hv
  simp only [bucket752,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k752_0
  · exact hv.symm ▸ k752_1
  · exact hv.symm ▸ k752_2
  · exact hv.symm ▸ k752_3
  · exact hv.symm ▸ k752_4
  · exact hv.symm ▸ k752_5
  · exact hv.symm ▸ k752_6
  · exact hv.symm ▸ k752_7
  · exact hv.symm ▸ k752_8
  · exact hv.symm ▸ k752_9
  · exact hv.symm ▸ k752_10
#print axioms close752
end AK3.Cost13.Batch
