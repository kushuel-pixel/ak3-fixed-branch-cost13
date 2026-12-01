import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix3 : List Int := [-1,-6,-1,-1,-1,-1]
private def w3_0 : List Int := [6,6,6,6,-1,-1,-1,-6,-1,-1,-1,-1]
private theorem k3_0 : ClosedSkeleton12 w3_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w3_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_0 28 (by decide +kernel))
private def w3_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,-6,-1,-1,-1,-1]
private theorem k3_1 : ClosedSkeleton12 w3_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w3_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w3_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_1 28 (by decide +kernel))
private def w3_2 : List Int := [-6,-6,-1,6,6,-1,-1,-6,-1,-1,-1,-1]
private theorem k3_2 : ClosedSkeleton12 w3_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_3 : List Int := [-1,-1,6,-1,-1,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_3 : ClosedSkeleton12 w3_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w3_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w3_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_3 28 (by decide +kernel))
private def w3_4 : List Int := [-1,6,-1,6,-1,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_4 : ClosedSkeleton12 w3_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w3_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_4 28 (by decide +kernel))
private def w3_5 : List Int := [1,-6,-1,-6,1,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_5 : ClosedSkeleton12 w3_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_6 : List Int := [1,-6,1,-6,1,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_6 : ClosedSkeleton12 w3_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w3_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w3_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w3_6 28 (by decide +kernel))
private def w3_7 : List Int := [6,-1,-1,-6,-6,-6,-1,-6,-1,-1,-1,-1]
private theorem k3_7 : ClosedSkeleton12 w3_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_8 : List Int := [-1,6,-1,-6,-1,6,-1,-6,-1,-1,-1,-1]
private theorem k3_8 : ClosedSkeleton12 w3_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_9 : List Int := [1,6,-1,6,-1,6,-1,-6,-1,-1,-1,-1]
private theorem k3_9 : ClosedSkeleton12 w3_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_10 : List Int := [-1,-6,-1,-6,1,6,-1,-6,-1,-1,-1,-1]
private theorem k3_10 : ClosedSkeleton12 w3_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_11 : List Int := [-6,1,6,6,1,6,-1,-6,-1,-1,-1,-1]
private theorem k3_11 : ClosedSkeleton12 w3_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_12 : List Int := [1,-6,-6,1,6,6,-1,-6,-1,-1,-1,-1]
private theorem k3_12 : ClosedSkeleton12 w3_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w3_13 : List Int := [6,-1,-1,6,6,6,-1,-6,-1,-1,-1,-1]
private theorem k3_13 : ClosedSkeleton12 w3_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket3 : List (List Int) := [w3_0,w3_1,w3_2,w3_3,w3_4,w3_5,w3_6,w3_7,w3_8,w3_9,w3_10,w3_11,w3_12,w3_13]
private theorem cov3 : dfaShardWords suffix3 6 = bucket3 := by decide +kernel
theorem close3 (v : List Int) (hv : v ∈ dfaShardWords suffix3 6) : ClosedSkeleton12 v := by
  rw [cov3] at hv
  simp only [bucket3,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k3_0
  · exact hv.symm ▸ k3_1
  · exact hv.symm ▸ k3_2
  · exact hv.symm ▸ k3_3
  · exact hv.symm ▸ k3_4
  · exact hv.symm ▸ k3_5
  · exact hv.symm ▸ k3_6
  · exact hv.symm ▸ k3_7
  · exact hv.symm ▸ k3_8
  · exact hv.symm ▸ k3_9
  · exact hv.symm ▸ k3_10
  · exact hv.symm ▸ k3_11
  · exact hv.symm ▸ k3_12
  · exact hv.symm ▸ k3_13
#print axioms close3
end AK3.Cost13.Batch
