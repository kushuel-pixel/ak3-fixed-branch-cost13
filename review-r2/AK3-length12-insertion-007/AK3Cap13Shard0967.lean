import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix967 : List Int := [-6,1,6,6,6,6]
private def w967_0 : List Int := [-6,1,-6,-6,-1,-1,-6,1,6,6,6,6]
private theorem k967_0 : ClosedSkeleton12 w967_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_1 : List Int := [-1,-6,-1,6,-1,-1,-6,1,6,6,6,6]
private theorem k967_1 : ClosedSkeleton12 w967_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_2 : List Int := [-6,-1,-1,-6,-6,-1,-6,1,6,6,6,6]
private theorem k967_2 : ClosedSkeleton12 w967_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_3 : List Int := [6,6,-1,-1,6,-1,-6,1,6,6,6,6]
private theorem k967_3 : ClosedSkeleton12 w967_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_4 : List Int := [-1,6,6,-1,6,-1,-6,1,6,6,6,6]
private theorem k967_4 : ClosedSkeleton12 w967_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_5 : List Int := [-6,1,-6,-6,1,1,-6,1,6,6,6,6]
private theorem k967_5 : ClosedSkeleton12 w967_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w967_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w967_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w967_5 28 (by decide +kernel))
private def w967_6 : List Int := [-1,-6,-1,6,1,1,-6,1,6,6,6,6]
private theorem k967_6 : ClosedSkeleton12 w967_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_7 : List Int := [-6,-1,-1,-6,-6,1,-6,1,6,6,6,6]
private theorem k967_7 : ClosedSkeleton12 w967_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_8 : List Int := [6,6,-1,-1,6,1,-6,1,6,6,6,6]
private theorem k967_8 : ClosedSkeleton12 w967_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_9 : List Int := [-1,6,6,-1,6,1,-6,1,6,6,6,6]
private theorem k967_9 : ClosedSkeleton12 w967_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w967_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w967_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w967_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_9 28 (by decide +kernel))
private def w967_10 : List Int := [-6,-6,1,-6,-1,-6,-6,1,6,6,6,6]
private theorem k967_10 : ClosedSkeleton12 w967_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_11 : List Int := [6,1,-6,1,1,-6,-6,1,6,6,6,6]
private theorem k967_11 : ClosedSkeleton12 w967_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w967_12 : List Int := [1,1,-6,-1,-6,-6,-6,1,6,6,6,6]
private theorem k967_12 : ClosedSkeleton12 w967_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w967_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w967_12 28 (by decide +kernel))
def bucket967 : List (List Int) := [w967_0,w967_1,w967_2,w967_3,w967_4,w967_5,w967_6,w967_7,w967_8,w967_9,w967_10,w967_11,w967_12]
private theorem cov967 : dfaShardWords suffix967 6 = bucket967 := by decide +kernel
theorem close967 (v : List Int) (hv : v ∈ dfaShardWords suffix967 6) : ClosedSkeleton12 v := by
  rw [cov967] at hv
  simp only [bucket967,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k967_0
  · exact hv.symm ▸ k967_1
  · exact hv.symm ▸ k967_2
  · exact hv.symm ▸ k967_3
  · exact hv.symm ▸ k967_4
  · exact hv.symm ▸ k967_5
  · exact hv.symm ▸ k967_6
  · exact hv.symm ▸ k967_7
  · exact hv.symm ▸ k967_8
  · exact hv.symm ▸ k967_9
  · exact hv.symm ▸ k967_10
  · exact hv.symm ▸ k967_11
  · exact hv.symm ▸ k967_12
#print axioms close967
end AK3.Cost13.Batch
