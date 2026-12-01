import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix883 : List Int := [-6,-1,6,6,1,6]
private def w883_0 : List Int := [-6,1,-6,-1,-1,-1,-6,-1,6,6,1,6]
private theorem k883_0 : ClosedSkeleton12 w883_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_0 28 (by decide +kernel))
private def w883_1 : List Int := [1,6,1,-6,-6,-1,-6,-1,6,6,1,6]
private theorem k883_1 : ClosedSkeleton12 w883_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_2 : List Int := [-1,-1,6,1,6,-1,-6,-1,6,6,1,6]
private theorem k883_2 : ClosedSkeleton12 w883_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_2 28 (by decide +kernel))
private def w883_3 : List Int := [-6,1,-6,1,1,1,-6,-1,6,6,1,6]
private theorem k883_3 : ClosedSkeleton12 w883_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_4 : List Int := [-6,-6,1,-6,1,1,-6,-1,6,6,1,6]
private theorem k883_4 : ClosedSkeleton12 w883_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w883_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_4 28 (by decide +kernel))
private def w883_5 : List Int := [1,1,6,-1,-6,1,-6,-1,6,6,1,6]
private theorem k883_5 : ClosedSkeleton12 w883_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_6 : List Int := [1,6,-1,-6,-6,1,-6,-1,6,6,1,6]
private theorem k883_6 : ClosedSkeleton12 w883_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_7 : List Int := [-1,-1,6,-1,6,1,-6,-1,6,6,1,6]
private theorem k883_7 : ClosedSkeleton12 w883_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_8 : List Int := [-1,6,-1,6,6,1,-6,-1,6,6,1,6]
private theorem k883_8 : ClosedSkeleton12 w883_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w883_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w883_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w883_8 28 (by decide +kernel))
private def w883_9 : List Int := [1,1,6,6,-1,-6,-6,-1,6,6,1,6]
private theorem k883_9 : ClosedSkeleton12 w883_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_10 : List Int := [-1,6,6,1,1,-6,-6,-1,6,6,1,6]
private theorem k883_10 : ClosedSkeleton12 w883_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_11 : List Int := [-6,-6,-6,-6,1,-6,-6,-1,6,6,1,6]
private theorem k883_11 : ClosedSkeleton12 w883_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_12 : List Int := [-6,1,6,-1,-6,-6,-6,-1,6,6,1,6]
private theorem k883_12 : ClosedSkeleton12 w883_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w883_13 : List Int := [-6,1,6,1,-6,-6,-6,-1,6,6,1,6]
private theorem k883_13 : ClosedSkeleton12 w883_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket883 : List (List Int) := [w883_0,w883_1,w883_2,w883_3,w883_4,w883_5,w883_6,w883_7,w883_8,w883_9,w883_10,w883_11,w883_12,w883_13]
private theorem cov883 : dfaShardWords suffix883 6 = bucket883 := by decide +kernel
theorem close883 (v : List Int) (hv : v ∈ dfaShardWords suffix883 6) : ClosedSkeleton12 v := by
  rw [cov883] at hv
  simp only [bucket883,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k883_0
  · exact hv.symm ▸ k883_1
  · exact hv.symm ▸ k883_2
  · exact hv.symm ▸ k883_3
  · exact hv.symm ▸ k883_4
  · exact hv.symm ▸ k883_5
  · exact hv.symm ▸ k883_6
  · exact hv.symm ▸ k883_7
  · exact hv.symm ▸ k883_8
  · exact hv.symm ▸ k883_9
  · exact hv.symm ▸ k883_10
  · exact hv.symm ▸ k883_11
  · exact hv.symm ▸ k883_12
  · exact hv.symm ▸ k883_13
#print axioms close883
end AK3.Cost13.Batch
