import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix522 : List Int := [1,1,1,-6,-1,-6]
private def w522_0 : List Int := [1,6,-1,-6,1,1,1,1,1,-6,-1,-6]
private theorem k522_0 : ClosedSkeleton12 w522_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_1 : List Int := [6,6,1,1,-6,1,1,1,1,-6,-1,-6]
private theorem k522_1 : ClosedSkeleton12 w522_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_2 : List Int := [-1,-1,-1,-1,6,1,1,1,1,-6,-1,-6]
private theorem k522_2 : ClosedSkeleton12 w522_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_3 : List Int := [-6,1,1,6,6,1,1,1,1,-6,-1,-6]
private theorem k522_3 : ClosedSkeleton12 w522_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w522_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_3 28 (by decide +kernel))
private def w522_4 : List Int := [-6,-1,-6,-1,-1,-6,1,1,1,-6,-1,-6]
private theorem k522_4 : ClosedSkeleton12 w522_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_5 : List Int := [6,6,-1,-6,1,-6,1,1,1,-6,-1,-6]
private theorem k522_5 : ClosedSkeleton12 w522_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_6 : List Int := [1,1,6,1,-6,-6,1,1,1,-6,-1,-6]
private theorem k522_6 : ClosedSkeleton12 w522_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_7 : List Int := [-1,6,1,-6,-6,-6,1,1,1,-6,-1,-6]
private theorem k522_7 : ClosedSkeleton12 w522_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w522_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w522_7 28 (by decide +kernel))
private def w522_8 : List Int := [-6,-1,-6,-1,-1,6,1,1,1,-6,-1,-6]
private theorem k522_8 : ClosedSkeleton12 w522_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_9 : List Int := [6,6,-1,-6,1,6,1,1,1,-6,-1,-6]
private theorem k522_9 : ClosedSkeleton12 w522_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w522_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w522_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w522_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w522_9 28 (by decide +kernel))
private def w522_10 : List Int := [1,1,6,1,6,6,1,1,1,-6,-1,-6]
private theorem k522_10 : ClosedSkeleton12 w522_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w522_11 : List Int := [-1,6,1,6,6,6,1,1,1,-6,-1,-6]
private theorem k522_11 : ClosedSkeleton12 w522_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket522 : List (List Int) := [w522_0,w522_1,w522_2,w522_3,w522_4,w522_5,w522_6,w522_7,w522_8,w522_9,w522_10,w522_11]
private theorem cov522 : dfaShardWords suffix522 6 = bucket522 := by decide +kernel
theorem close522 (v : List Int) (hv : v ∈ dfaShardWords suffix522 6) : ClosedSkeleton12 v := by
  rw [cov522] at hv
  simp only [bucket522,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k522_0
  · exact hv.symm ▸ k522_1
  · exact hv.symm ▸ k522_2
  · exact hv.symm ▸ k522_3
  · exact hv.symm ▸ k522_4
  · exact hv.symm ▸ k522_5
  · exact hv.symm ▸ k522_6
  · exact hv.symm ▸ k522_7
  · exact hv.symm ▸ k522_8
  · exact hv.symm ▸ k522_9
  · exact hv.symm ▸ k522_10
  · exact hv.symm ▸ k522_11
#print axioms close522
end AK3.Cost13.Batch
