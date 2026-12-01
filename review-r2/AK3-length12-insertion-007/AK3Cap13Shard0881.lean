import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix881 : List Int := [6,6,1,6,1,6]
private def w881_0 : List Int := [-1,6,1,-6,-1,-1,6,6,1,6,1,6]
private theorem k881_0 : ClosedSkeleton12 w881_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_1 : List Int := [-1,6,1,6,-1,-1,6,6,1,6,1,6]
private theorem k881_1 : ClosedSkeleton12 w881_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_2 : List Int := [6,6,1,1,-6,-1,6,6,1,6,1,6]
private theorem k881_2 : ClosedSkeleton12 w881_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_3 : List Int := [-1,-1,-1,-1,6,-1,6,6,1,6,1,6]
private theorem k881_3 : ClosedSkeleton12 w881_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_4 : List Int := [-6,1,1,6,6,-1,6,6,1,6,1,6]
private theorem k881_4 : ClosedSkeleton12 w881_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_5 : List Int := [-6,-1,6,6,1,1,6,6,1,6,1,6]
private theorem k881_5 : ClosedSkeleton12 w881_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w881_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w881_5 28 (by decide +kernel))
private def w881_6 : List Int := [-1,-6,-6,1,-6,1,6,6,1,6,1,6]
private theorem k881_6 : ClosedSkeleton12 w881_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_7 : List Int := [-1,-6,-6,1,6,1,6,6,1,6,1,6]
private theorem k881_7 : ClosedSkeleton12 w881_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_8 : List Int := [6,1,-6,-1,-1,6,6,6,1,6,1,6]
private theorem k881_8 : ClosedSkeleton12 w881_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_9 : List Int := [6,6,1,-6,-1,6,6,6,1,6,1,6]
private theorem k881_9 : ClosedSkeleton12 w881_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_10 : List Int := [-6,1,-6,1,1,6,6,6,1,6,1,6]
private theorem k881_10 : ClosedSkeleton12 w881_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_11 : List Int := [-6,-6,1,-6,1,6,6,6,1,6,1,6]
private theorem k881_11 : ClosedSkeleton12 w881_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w881_12 : List Int := [-1,-1,6,-1,6,6,6,6,1,6,1,6]
private theorem k881_12 : ClosedSkeleton12 w881_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w881_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w881_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w881_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w881_12 28 (by decide +kernel))
private def w881_13 : List Int := [-1,6,-1,6,6,6,6,6,1,6,1,6]
private theorem k881_13 : ClosedSkeleton12 w881_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket881 : List (List Int) := [w881_0,w881_1,w881_2,w881_3,w881_4,w881_5,w881_6,w881_7,w881_8,w881_9,w881_10,w881_11,w881_12,w881_13]
private theorem cov881 : dfaShardWords suffix881 6 = bucket881 := by decide +kernel
theorem close881 (v : List Int) (hv : v ∈ dfaShardWords suffix881 6) : ClosedSkeleton12 v := by
  rw [cov881] at hv
  simp only [bucket881,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k881_0
  · exact hv.symm ▸ k881_1
  · exact hv.symm ▸ k881_2
  · exact hv.symm ▸ k881_3
  · exact hv.symm ▸ k881_4
  · exact hv.symm ▸ k881_5
  · exact hv.symm ▸ k881_6
  · exact hv.symm ▸ k881_7
  · exact hv.symm ▸ k881_8
  · exact hv.symm ▸ k881_9
  · exact hv.symm ▸ k881_10
  · exact hv.symm ▸ k881_11
  · exact hv.symm ▸ k881_12
  · exact hv.symm ▸ k881_13
#print axioms close881
end AK3.Cost13.Batch
