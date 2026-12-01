import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix337 : List Int := [-6,1,-6,-1,-6,1]
private def w337_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,1,-6,-1,-6,1]
private theorem k337_0 : ClosedSkeleton12 w337_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,1,-6,-1,-6,1]
private theorem k337_1 : ClosedSkeleton12 w337_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_2 : List Int := [1,1,1,-6,-1,-1,-6,1,-6,-1,-6,1]
private theorem k337_2 : ClosedSkeleton12 w337_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w337_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w337_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_2 28 (by decide +kernel))
private def w337_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,1,-6,-1,-6,1]
private theorem k337_3 : ClosedSkeleton12 w337_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_4 : List Int := [6,6,6,-1,-6,-1,-6,1,-6,-1,-6,1]
private theorem k337_4 : ClosedSkeleton12 w337_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,1,-6,-1,-6,1]
private theorem k337_5 : ClosedSkeleton12 w337_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w337_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_5 28 (by decide +kernel))
private def w337_6 : List Int := [-6,-1,6,6,6,-1,-6,1,-6,-1,-6,1]
private theorem k337_6 : ClosedSkeleton12 w337_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_7 : List Int := [6,-1,-1,-1,6,1,-6,1,-6,-1,-6,1]
private theorem k337_7 : ClosedSkeleton12 w337_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_8 : List Int := [6,1,1,1,6,1,-6,1,-6,-1,-6,1]
private theorem k337_8 : ClosedSkeleton12 w337_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_9 : List Int := [-6,-1,-1,6,-1,-6,-6,1,-6,-1,-6,1]
private theorem k337_9 : ClosedSkeleton12 w337_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_10 : List Int := [-6,-1,-1,6,1,-6,-6,1,-6,-1,-6,1]
private theorem k337_10 : ClosedSkeleton12 w337_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_11 : List Int := [6,1,-6,-1,-6,-6,-6,1,-6,-1,-6,1]
private theorem k337_11 : ClosedSkeleton12 w337_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_12 : List Int := [6,6,1,-6,-6,-6,-6,1,-6,-1,-6,1]
private theorem k337_12 : ClosedSkeleton12 w337_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket337 : List (List Int) := [w337_0,w337_1,w337_2,w337_3,w337_4,w337_5,w337_6,w337_7,w337_8,w337_9,w337_10,w337_11,w337_12]
private theorem cov337 : dfaShardWords suffix337 6 = bucket337 := by decide +kernel
theorem close337 (v : List Int) (hv : v ∈ dfaShardWords suffix337 6) : ClosedSkeleton12 v := by
  rw [cov337] at hv
  simp only [bucket337,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k337_0
  · exact hv.symm ▸ k337_1
  · exact hv.symm ▸ k337_2
  · exact hv.symm ▸ k337_3
  · exact hv.symm ▸ k337_4
  · exact hv.symm ▸ k337_5
  · exact hv.symm ▸ k337_6
  · exact hv.symm ▸ k337_7
  · exact hv.symm ▸ k337_8
  · exact hv.symm ▸ k337_9
  · exact hv.symm ▸ k337_10
  · exact hv.symm ▸ k337_11
  · exact hv.symm ▸ k337_12
#print axioms close337
end AK3.Cost13.Batch
