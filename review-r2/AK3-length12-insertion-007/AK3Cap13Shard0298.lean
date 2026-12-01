import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix298 : List Int := [-6,-1,-1,6,1,1]
private def w298_0 : List Int := [-6,-1,6,-1,-1,-1,-6,-1,-1,6,1,1]
private theorem k298_0 : ClosedSkeleton12 w298_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_1 : List Int := [1,-6,-6,-6,-1,-1,-6,-1,-1,6,1,1]
private theorem k298_1 : ClosedSkeleton12 w298_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_2 : List Int := [1,6,6,6,-1,-1,-6,-1,-1,6,1,1]
private theorem k298_2 : ClosedSkeleton12 w298_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_3 : List Int := [6,-1,-1,-1,-6,-1,-6,-1,-1,6,1,1]
private theorem k298_3 : ClosedSkeleton12 w298_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w298_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_3 28 (by decide +kernel))
private def w298_4 : List Int := [6,1,1,1,-6,-1,-6,-1,-1,6,1,1]
private theorem k298_4 : ClosedSkeleton12 w298_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_5 : List Int := [-1,-6,1,-6,-6,-1,-6,-1,-1,6,1,1]
private theorem k298_5 : ClosedSkeleton12 w298_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w298_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_5 28 (by decide +kernel))
private def w298_6 : List Int := [-6,-1,-1,-1,6,-1,-6,-1,-1,6,1,1]
private theorem k298_6 : ClosedSkeleton12 w298_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_7 : List Int := [-6,1,1,1,6,-1,-6,-1,-1,6,1,1]
private theorem k298_7 : ClosedSkeleton12 w298_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_8 : List Int := [1,1,-6,1,6,-1,-6,-1,-1,6,1,1]
private theorem k298_8 : ClosedSkeleton12 w298_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_9 : List Int := [-6,-1,6,1,1,1,-6,-1,-1,6,1,1]
private theorem k298_9 : ClosedSkeleton12 w298_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_10 : List Int := [1,-6,-1,-6,-6,1,-6,-1,-1,6,1,1]
private theorem k298_10 : ClosedSkeleton12 w298_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_11 : List Int := [1,-6,1,-6,-6,1,-6,-1,-1,6,1,1]
private theorem k298_11 : ClosedSkeleton12 w298_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_12 : List Int := [-1,-1,-6,-1,6,1,-6,-1,-1,6,1,1]
private theorem k298_12 : ClosedSkeleton12 w298_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w298_13 : List Int := [-1,-1,-6,1,6,1,-6,-1,-1,6,1,1]
private theorem k298_13 : ClosedSkeleton12 w298_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w298_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w298_13 28 (by decide +kernel))
def bucket298 : List (List Int) := [w298_0,w298_1,w298_2,w298_3,w298_4,w298_5,w298_6,w298_7,w298_8,w298_9,w298_10,w298_11,w298_12,w298_13]
private theorem cov298 : dfaShardWords suffix298 6 = bucket298 := by decide +kernel
theorem close298 (v : List Int) (hv : v ∈ dfaShardWords suffix298 6) : ClosedSkeleton12 v := by
  rw [cov298] at hv
  simp only [bucket298,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k298_0
  · exact hv.symm ▸ k298_1
  · exact hv.symm ▸ k298_2
  · exact hv.symm ▸ k298_3
  · exact hv.symm ▸ k298_4
  · exact hv.symm ▸ k298_5
  · exact hv.symm ▸ k298_6
  · exact hv.symm ▸ k298_7
  · exact hv.symm ▸ k298_8
  · exact hv.symm ▸ k298_9
  · exact hv.symm ▸ k298_10
  · exact hv.symm ▸ k298_11
  · exact hv.symm ▸ k298_12
  · exact hv.symm ▸ k298_13
#print axioms close298
end AK3.Cost13.Batch
