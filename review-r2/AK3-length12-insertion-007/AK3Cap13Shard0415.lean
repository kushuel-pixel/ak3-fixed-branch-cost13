import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix415 : List Int := [-6,-1,-6,-1,6,1]
private def w415_0 : List Int := [-6,-1,-6,-1,-1,-1,-6,-1,-6,-1,6,1]
private theorem k415_0 : ClosedSkeleton12 w415_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w415_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w415_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w415_0 28 (by decide +kernel))
private def w415_1 : List Int := [1,1,6,1,-6,-1,-6,-1,-6,-1,6,1]
private theorem k415_1 : ClosedSkeleton12 w415_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_2 : List Int := [-1,6,1,-6,-6,-1,-6,-1,-6,-1,6,1]
private theorem k415_2 : ClosedSkeleton12 w415_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_3 : List Int := [1,1,6,1,6,-1,-6,-1,-6,-1,6,1]
private theorem k415_3 : ClosedSkeleton12 w415_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w415_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_3 28 (by decide +kernel))
private def w415_4 : List Int := [-1,6,1,6,6,-1,-6,-1,-6,-1,6,1]
private theorem k415_4 : ClosedSkeleton12 w415_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_5 : List Int := [-6,-1,-6,1,1,1,-6,-1,-6,-1,6,1]
private theorem k415_5 : ClosedSkeleton12 w415_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_6 : List Int := [-1,-1,6,-1,-6,1,-6,-1,-6,-1,6,1]
private theorem k415_6 : ClosedSkeleton12 w415_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_7 : List Int := [1,6,-1,6,6,1,-6,-1,-6,-1,6,1]
private theorem k415_7 : ClosedSkeleton12 w415_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_8 : List Int := [-6,-6,-6,-6,-1,-6,-6,-1,-6,-1,6,1]
private theorem k415_8 : ClosedSkeleton12 w415_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_9 : List Int := [-1,-6,-6,-6,-6,-6,-6,-1,-6,-1,6,1]
private theorem k415_9 : ClosedSkeleton12 w415_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket415 : List (List Int) := [w415_0,w415_1,w415_2,w415_3,w415_4,w415_5,w415_6,w415_7,w415_8,w415_9]
private theorem cov415 : dfaShardWords suffix415 6 = bucket415 := by decide +kernel
theorem close415 (v : List Int) (hv : v ∈ dfaShardWords suffix415 6) : ClosedSkeleton12 v := by
  rw [cov415] at hv
  simp only [bucket415,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k415_0
  · exact hv.symm ▸ k415_1
  · exact hv.symm ▸ k415_2
  · exact hv.symm ▸ k415_3
  · exact hv.symm ▸ k415_4
  · exact hv.symm ▸ k415_5
  · exact hv.symm ▸ k415_6
  · exact hv.symm ▸ k415_7
  · exact hv.symm ▸ k415_8
  · exact hv.symm ▸ k415_9
#print axioms close415
end AK3.Cost13.Batch
