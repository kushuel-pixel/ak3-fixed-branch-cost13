import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix909 : List Int := [-1,-1,6,-1,6,6]
private def w909_0 : List Int := [1,1,6,-1,-1,-1,-1,-1,6,-1,6,6]
private theorem k909_0 : ClosedSkeleton12 w909_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_0 28 (by decide +kernel))
private def w909_1 : List Int := [1,6,-1,-6,-1,-1,-1,-1,6,-1,6,6]
private theorem k909_1 : ClosedSkeleton12 w909_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w909_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_1 28 (by decide +kernel))
private def w909_2 : List Int := [-1,-6,-6,1,-6,-1,-1,-1,6,-1,6,6]
private theorem k909_2 : ClosedSkeleton12 w909_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_3 : List Int := [-1,-6,-6,1,6,-1,-1,-1,6,-1,6,6]
private theorem k909_3 : ClosedSkeleton12 w909_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,-1,6,-1,6,6]
private theorem k909_4 : ClosedSkeleton12 w909_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,-1,6,-1,6,6]
private theorem k909_5 : ClosedSkeleton12 w909_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_6 : List Int := [1,1,1,-6,-1,-6,-1,-1,6,-1,6,6]
private theorem k909_6 : ClosedSkeleton12 w909_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w909_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_6 28 (by decide +kernel))
private def w909_7 : List Int := [-1,-6,1,1,1,-6,-1,-1,6,-1,6,6]
private theorem k909_7 : ClosedSkeleton12 w909_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,-1,6,-1,6,6]
private theorem k909_8 : ClosedSkeleton12 w909_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_9 : List Int := [6,6,6,-1,-6,-6,-1,-1,6,-1,6,6]
private theorem k909_9 : ClosedSkeleton12 w909_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,-1,6,-1,6,6]
private theorem k909_10 : ClosedSkeleton12 w909_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_11 : List Int := [1,-6,-6,-6,1,6,-1,-1,6,-1,6,6]
private theorem k909_11 : ClosedSkeleton12 w909_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_12 : List Int := [1,6,6,6,1,6,-1,-1,6,-1,6,6]
private theorem k909_12 : ClosedSkeleton12 w909_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket909 : List (List Int) := [w909_0,w909_1,w909_2,w909_3,w909_4,w909_5,w909_6,w909_7,w909_8,w909_9,w909_10,w909_11,w909_12]
private theorem cov909 : dfaShardWords suffix909 6 = bucket909 := by decide +kernel
theorem close909 (v : List Int) (hv : v ∈ dfaShardWords suffix909 6) : ClosedSkeleton12 v := by
  rw [cov909] at hv
  simp only [bucket909,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k909_0
  · exact hv.symm ▸ k909_1
  · exact hv.symm ▸ k909_2
  · exact hv.symm ▸ k909_3
  · exact hv.symm ▸ k909_4
  · exact hv.symm ▸ k909_5
  · exact hv.symm ▸ k909_6
  · exact hv.symm ▸ k909_7
  · exact hv.symm ▸ k909_8
  · exact hv.symm ▸ k909_9
  · exact hv.symm ▸ k909_10
  · exact hv.symm ▸ k909_11
  · exact hv.symm ▸ k909_12
#print axioms close909
end AK3.Cost13.Batch
