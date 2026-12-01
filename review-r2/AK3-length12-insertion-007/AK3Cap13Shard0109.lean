import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix109 : List Int := [-6,1,1,1,-6,-1]
private def w109_0 : List Int := [1,1,6,6,-1,-1,-6,1,1,1,-6,-1]
private theorem k109_0 : ClosedSkeleton12 w109_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w109_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w109_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w109_0 28 (by decide +kernel))
private def w109_1 : List Int := [-6,1,6,-1,-6,-1,-6,1,1,1,-6,-1]
private theorem k109_1 : ClosedSkeleton12 w109_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_2 : List Int := [-6,1,6,1,-6,-1,-6,1,1,1,-6,-1]
private theorem k109_2 : ClosedSkeleton12 w109_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_3 : List Int := [6,1,-6,-1,6,-1,-6,1,1,1,-6,-1]
private theorem k109_3 : ClosedSkeleton12 w109_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_4 : List Int := [-1,-6,-6,-6,-6,1,-6,1,1,1,-6,-1]
private theorem k109_4 : ClosedSkeleton12 w109_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_5 : List Int := [1,-6,-1,6,-1,-6,-6,1,1,1,-6,-1]
private theorem k109_5 : ClosedSkeleton12 w109_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_6 : List Int := [1,-6,1,6,-1,-6,-6,1,1,1,-6,-1]
private theorem k109_6 : ClosedSkeleton12 w109_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w109_7 : List Int := [-6,-1,-6,-6,1,-6,-6,1,1,1,-6,-1]
private theorem k109_7 : ClosedSkeleton12 w109_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w109_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w109_7 28 (by decide +kernel))
def bucket109 : List (List Int) := [w109_0,w109_1,w109_2,w109_3,w109_4,w109_5,w109_6,w109_7]
private theorem cov109 : dfaShardWords suffix109 6 = bucket109 := by decide +kernel
theorem close109 (v : List Int) (hv : v ∈ dfaShardWords suffix109 6) : ClosedSkeleton12 v := by
  rw [cov109] at hv
  simp only [bucket109,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k109_0
  · exact hv.symm ▸ k109_1
  · exact hv.symm ▸ k109_2
  · exact hv.symm ▸ k109_3
  · exact hv.symm ▸ k109_4
  · exact hv.symm ▸ k109_5
  · exact hv.symm ▸ k109_6
  · exact hv.symm ▸ k109_7
#print axioms close109
end AK3.Cost13.Batch
