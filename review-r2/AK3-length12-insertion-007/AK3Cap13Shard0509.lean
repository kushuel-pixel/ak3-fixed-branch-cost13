import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix509 : List Int := [6,1,6,-1,-1,-6]
private def w509_0 : List Int := [1,-6,-1,-6,-1,-1,6,1,6,-1,-1,-6]
private theorem k509_0 : ClosedSkeleton12 w509_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_1 : List Int := [1,-6,1,-6,-1,-1,6,1,6,-1,-1,-6]
private theorem k509_1 : ClosedSkeleton12 w509_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_2 : List Int := [-1,-6,-6,-1,6,-1,6,1,6,-1,-1,-6]
private theorem k509_2 : ClosedSkeleton12 w509_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_3 : List Int := [-1,6,-1,6,1,1,6,1,6,-1,-1,-6]
private theorem k509_3 : ClosedSkeleton12 w509_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_4 : List Int := [1,6,6,-1,-6,1,6,1,6,-1,-1,-6]
private theorem k509_4 : ClosedSkeleton12 w509_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w509_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w509_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w509_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_4 28 (by decide +kernel))
private def w509_5 : List Int := [1,6,6,1,-6,1,6,1,6,-1,-1,-6]
private theorem k509_5 : ClosedSkeleton12 w509_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_6 : List Int := [1,1,1,1,6,1,6,1,6,-1,-1,-6]
private theorem k509_6 : ClosedSkeleton12 w509_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w509_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w509_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w509_6 28 (by decide +kernel))
private def w509_7 : List Int := [-6,-6,-1,-6,-1,6,6,1,6,-1,-1,-6]
private theorem k509_7 : ClosedSkeleton12 w509_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_8 : List Int := [-6,-6,-1,6,-1,6,6,1,6,-1,-1,-6]
private theorem k509_8 : ClosedSkeleton12 w509_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_9 : List Int := [6,-1,-6,1,1,6,6,1,6,-1,-1,-6]
private theorem k509_9 : ClosedSkeleton12 w509_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_10 : List Int := [6,-1,6,1,1,6,6,1,6,-1,-1,-6]
private theorem k509_10 : ClosedSkeleton12 w509_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_11 : List Int := [-1,-1,-1,6,1,6,6,1,6,-1,-1,-6]
private theorem k509_11 : ClosedSkeleton12 w509_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_12 : List Int := [1,1,1,6,1,6,6,1,6,-1,-1,-6]
private theorem k509_12 : ClosedSkeleton12 w509_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_13 : List Int := [1,6,1,6,6,6,6,1,6,-1,-1,-6]
private theorem k509_13 : ClosedSkeleton12 w509_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w509_14 : List Int := [6,1,6,6,6,6,6,1,6,-1,-1,-6]
private theorem k509_14 : ClosedSkeleton12 w509_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket509 : List (List Int) := [w509_0,w509_1,w509_2,w509_3,w509_4,w509_5,w509_6,w509_7,w509_8,w509_9,w509_10,w509_11,w509_12,w509_13,w509_14]
private theorem cov509 : dfaShardWords suffix509 6 = bucket509 := by decide +kernel
theorem close509 (v : List Int) (hv : v ∈ dfaShardWords suffix509 6) : ClosedSkeleton12 v := by
  rw [cov509] at hv
  simp only [bucket509,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k509_0
  · exact hv.symm ▸ k509_1
  · exact hv.symm ▸ k509_2
  · exact hv.symm ▸ k509_3
  · exact hv.symm ▸ k509_4
  · exact hv.symm ▸ k509_5
  · exact hv.symm ▸ k509_6
  · exact hv.symm ▸ k509_7
  · exact hv.symm ▸ k509_8
  · exact hv.symm ▸ k509_9
  · exact hv.symm ▸ k509_10
  · exact hv.symm ▸ k509_11
  · exact hv.symm ▸ k509_12
  · exact hv.symm ▸ k509_13
  · exact hv.symm ▸ k509_14
#print axioms close509
end AK3.Cost13.Batch
