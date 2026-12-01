import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix122 : List Int := [6,1,-6,1,-6,-1]
private def w122_0 : List Int := [6,1,-6,-1,-1,-1,6,1,-6,1,-6,-1]
private theorem k122_0 : ClosedSkeleton12 w122_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_1 : List Int := [6,6,1,-6,-1,-1,6,1,-6,1,-6,-1]
private theorem k122_1 : ClosedSkeleton12 w122_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_2 : List Int := [1,1,6,-1,-6,-1,6,1,-6,1,-6,-1]
private theorem k122_2 : ClosedSkeleton12 w122_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w122_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_2 28 (by decide +kernel))
private def w122_3 : List Int := [1,6,-1,-6,-6,-1,6,1,-6,1,-6,-1]
private theorem k122_3 : ClosedSkeleton12 w122_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_4 : List Int := [-1,-1,6,-1,6,-1,6,1,-6,1,-6,-1]
private theorem k122_4 : ClosedSkeleton12 w122_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_5 : List Int := [-1,6,-1,6,6,-1,6,1,-6,1,-6,-1]
private theorem k122_5 : ClosedSkeleton12 w122_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_6 : List Int := [6,1,-6,1,1,1,6,1,-6,1,-6,-1]
private theorem k122_6 : ClosedSkeleton12 w122_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_7 : List Int := [1,1,-6,-1,-6,1,6,1,-6,1,-6,-1]
private theorem k122_7 : ClosedSkeleton12 w122_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_8 : List Int := [-1,-6,-1,6,6,1,6,1,-6,1,-6,-1]
private theorem k122_8 : ClosedSkeleton12 w122_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w122_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w122_8 28 (by decide +kernel))
private def w122_9 : List Int := [1,-6,-6,-1,-1,6,6,1,-6,1,-6,-1]
private theorem k122_9 : ClosedSkeleton12 w122_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_10 : List Int := [-1,-1,-6,-6,1,6,6,1,-6,1,-6,-1]
private theorem k122_10 : ClosedSkeleton12 w122_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_11 : List Int := [6,-1,-6,-1,6,6,6,1,-6,1,-6,-1]
private theorem k122_11 : ClosedSkeleton12 w122_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w122_12 : List Int := [6,-1,6,-1,6,6,6,1,-6,1,-6,-1]
private theorem k122_12 : ClosedSkeleton12 w122_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket122 : List (List Int) := [w122_0,w122_1,w122_2,w122_3,w122_4,w122_5,w122_6,w122_7,w122_8,w122_9,w122_10,w122_11,w122_12]
private theorem cov122 : dfaShardWords suffix122 6 = bucket122 := by decide +kernel
theorem close122 (v : List Int) (hv : v ∈ dfaShardWords suffix122 6) : ClosedSkeleton12 v := by
  rw [cov122] at hv
  simp only [bucket122,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k122_0
  · exact hv.symm ▸ k122_1
  · exact hv.symm ▸ k122_2
  · exact hv.symm ▸ k122_3
  · exact hv.symm ▸ k122_4
  · exact hv.symm ▸ k122_5
  · exact hv.symm ▸ k122_6
  · exact hv.symm ▸ k122_7
  · exact hv.symm ▸ k122_8
  · exact hv.symm ▸ k122_9
  · exact hv.symm ▸ k122_10
  · exact hv.symm ▸ k122_11
  · exact hv.symm ▸ k122_12
#print axioms close122
end AK3.Cost13.Batch
