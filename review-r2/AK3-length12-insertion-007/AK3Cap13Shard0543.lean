import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix543 : List Int := [-1,-6,-1,6,-1,-6]
private def w543_0 : List Int := [1,6,6,-1,-1,-6,-1,-6,-1,6,-1,-6]
private theorem k543_0 : ClosedSkeleton12 w543_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_1 : List Int := [-1,-1,6,6,-1,-6,-1,-6,-1,6,-1,-6]
private theorem k543_1 : ClosedSkeleton12 w543_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_2 : List Int := [1,6,6,1,1,-6,-1,-6,-1,6,-1,-6]
private theorem k543_2 : ClosedSkeleton12 w543_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_3 : List Int := [-1,-1,6,6,1,-6,-1,-6,-1,6,-1,-6]
private theorem k543_3 : ClosedSkeleton12 w543_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_4 : List Int := [-6,-1,6,-1,-6,-6,-1,-6,-1,6,-1,-6]
private theorem k543_4 : ClosedSkeleton12 w543_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_5 : List Int := [1,-6,-6,-6,-6,-6,-1,-6,-1,6,-1,-6]
private theorem k543_5 : ClosedSkeleton12 w543_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_6 : List Int := [-1,-1,-1,-1,-1,6,-1,-6,-1,6,-1,-6]
private theorem k543_6 : ClosedSkeleton12 w543_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w543_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w543_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_6 28 (by decide +kernel))
private def w543_7 : List Int := [-6,1,1,6,-1,6,-1,-6,-1,6,-1,-6]
private theorem k543_7 : ClosedSkeleton12 w543_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_8 : List Int := [1,-6,-1,-1,6,6,-1,-6,-1,6,-1,-6]
private theorem k543_8 : ClosedSkeleton12 w543_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_9 : List Int := [1,-6,1,1,6,6,-1,-6,-1,6,-1,-6]
private theorem k543_9 : ClosedSkeleton12 w543_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w543_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w543_9 28 (by decide +kernel))
def bucket543 : List (List Int) := [w543_0,w543_1,w543_2,w543_3,w543_4,w543_5,w543_6,w543_7,w543_8,w543_9]
private theorem cov543 : dfaShardWords suffix543 6 = bucket543 := by decide +kernel
theorem close543 (v : List Int) (hv : v ∈ dfaShardWords suffix543 6) : ClosedSkeleton12 v := by
  rw [cov543] at hv
  simp only [bucket543,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k543_0
  · exact hv.symm ▸ k543_1
  · exact hv.symm ▸ k543_2
  · exact hv.symm ▸ k543_3
  · exact hv.symm ▸ k543_4
  · exact hv.symm ▸ k543_5
  · exact hv.symm ▸ k543_6
  · exact hv.symm ▸ k543_7
  · exact hv.symm ▸ k543_8
  · exact hv.symm ▸ k543_9
#print axioms close543
end AK3.Cost13.Batch
