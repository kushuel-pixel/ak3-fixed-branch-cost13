import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix728 : List Int := [-6,-6,-6,-6,-6,-6]
private def w728_0 : List Int := [-6,-1,6,-1,-1,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_0 : ClosedSkeleton12 w728_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_1 : List Int := [1,-6,-6,-6,-1,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_1 : ClosedSkeleton12 w728_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_2 : List Int := [1,6,6,6,-1,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_2 : ClosedSkeleton12 w728_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_3 : List Int := [6,-1,-1,-1,-6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_3 : ClosedSkeleton12 w728_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_4 : List Int := [6,1,1,1,-6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_4 : ClosedSkeleton12 w728_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w728_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_4 28 (by decide +kernel))
private def w728_5 : List Int := [-1,-6,1,-6,-6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_5 : ClosedSkeleton12 w728_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_6 : List Int := [-6,-1,-1,-1,6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_6 : ClosedSkeleton12 w728_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w728_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w728_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w728_6 28 (by decide +kernel))
private def w728_7 : List Int := [-6,1,1,1,6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_7 : ClosedSkeleton12 w728_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_8 : List Int := [1,1,-6,1,6,-1,-6,-6,-6,-6,-6,-6]
private theorem k728_8 : ClosedSkeleton12 w728_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_9 : List Int := [-6,-1,6,1,1,1,-6,-6,-6,-6,-6,-6]
private theorem k728_9 : ClosedSkeleton12 w728_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_10 : List Int := [1,-6,-1,-6,-6,1,-6,-6,-6,-6,-6,-6]
private theorem k728_10 : ClosedSkeleton12 w728_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_11 : List Int := [1,-6,1,-6,-6,1,-6,-6,-6,-6,-6,-6]
private theorem k728_11 : ClosedSkeleton12 w728_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_12 : List Int := [-1,-1,-6,-1,6,1,-6,-6,-6,-6,-6,-6]
private theorem k728_12 : ClosedSkeleton12 w728_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w728_13 : List Int := [-1,-1,-6,1,6,1,-6,-6,-6,-6,-6,-6]
private theorem k728_13 : ClosedSkeleton12 w728_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket728 : List (List Int) := [w728_0,w728_1,w728_2,w728_3,w728_4,w728_5,w728_6,w728_7,w728_8,w728_9,w728_10,w728_11,w728_12,w728_13]
private theorem cov728 : dfaShardWords suffix728 6 = bucket728 := by decide +kernel
theorem close728 (v : List Int) (hv : v ∈ dfaShardWords suffix728 6) : ClosedSkeleton12 v := by
  rw [cov728] at hv
  simp only [bucket728,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k728_0
  · exact hv.symm ▸ k728_1
  · exact hv.symm ▸ k728_2
  · exact hv.symm ▸ k728_3
  · exact hv.symm ▸ k728_4
  · exact hv.symm ▸ k728_5
  · exact hv.symm ▸ k728_6
  · exact hv.symm ▸ k728_7
  · exact hv.symm ▸ k728_8
  · exact hv.symm ▸ k728_9
  · exact hv.symm ▸ k728_10
  · exact hv.symm ▸ k728_11
  · exact hv.symm ▸ k728_12
  · exact hv.symm ▸ k728_13
#print axioms close728
end AK3.Cost13.Batch
