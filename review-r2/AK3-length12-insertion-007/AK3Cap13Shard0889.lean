import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix889 : List Int := [1,6,6,6,1,6]
private def w889_0 : List Int := [-1,-1,-1,-1,-6,1,1,6,6,6,1,6]
private theorem k889_0 : ClosedSkeleton12 w889_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_1 : List Int := [-6,-1,6,-1,-1,-6,1,6,6,6,1,6]
private theorem k889_1 : ClosedSkeleton12 w889_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w889_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w889_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w889_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w889_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w889_1 28 (by decide +kernel))
private def w889_2 : List Int := [1,-6,-6,-6,-1,-6,1,6,6,6,1,6]
private theorem k889_2 : ClosedSkeleton12 w889_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_3 : List Int := [1,6,6,6,-1,-6,1,6,6,6,1,6]
private theorem k889_3 : ClosedSkeleton12 w889_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_4 : List Int := [-1,-6,-6,-6,1,-6,1,6,6,6,1,6]
private theorem k889_4 : ClosedSkeleton12 w889_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_5 : List Int := [6,6,-1,6,1,-6,1,6,6,6,1,6]
private theorem k889_5 : ClosedSkeleton12 w889_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_6 : List Int := [-1,6,6,6,1,-6,1,6,6,6,1,6]
private theorem k889_6 : ClosedSkeleton12 w889_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_7 : List Int := [6,-1,-1,-1,-6,-6,1,6,6,6,1,6]
private theorem k889_7 : ClosedSkeleton12 w889_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_8 : List Int := [6,1,1,1,-6,-6,1,6,6,6,1,6]
private theorem k889_8 : ClosedSkeleton12 w889_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_9 : List Int := [-1,-6,1,-6,-6,-6,1,6,6,6,1,6]
private theorem k889_9 : ClosedSkeleton12 w889_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_10 : List Int := [6,-1,-6,-1,-1,6,1,6,6,6,1,6]
private theorem k889_10 : ClosedSkeleton12 w889_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_11 : List Int := [6,-1,6,-1,-1,6,1,6,6,6,1,6]
private theorem k889_11 : ClosedSkeleton12 w889_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_12 : List Int := [-6,-6,-1,-6,1,6,1,6,6,6,1,6]
private theorem k889_12 : ClosedSkeleton12 w889_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_13 : List Int := [-6,-6,-1,6,1,6,1,6,6,6,1,6]
private theorem k889_13 : ClosedSkeleton12 w889_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w889_14 : List Int := [-1,-6,1,6,6,6,1,6,6,6,1,6]
private theorem k889_14 : ClosedSkeleton12 w889_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket889 : List (List Int) := [w889_0,w889_1,w889_2,w889_3,w889_4,w889_5,w889_6,w889_7,w889_8,w889_9,w889_10,w889_11,w889_12,w889_13,w889_14]
private theorem cov889 : dfaShardWords suffix889 6 = bucket889 := by decide +kernel
theorem close889 (v : List Int) (hv : v ∈ dfaShardWords suffix889 6) : ClosedSkeleton12 v := by
  rw [cov889] at hv
  simp only [bucket889,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k889_0
  · exact hv.symm ▸ k889_1
  · exact hv.symm ▸ k889_2
  · exact hv.symm ▸ k889_3
  · exact hv.symm ▸ k889_4
  · exact hv.symm ▸ k889_5
  · exact hv.symm ▸ k889_6
  · exact hv.symm ▸ k889_7
  · exact hv.symm ▸ k889_8
  · exact hv.symm ▸ k889_9
  · exact hv.symm ▸ k889_10
  · exact hv.symm ▸ k889_11
  · exact hv.symm ▸ k889_12
  · exact hv.symm ▸ k889_13
  · exact hv.symm ▸ k889_14
#print axioms close889
end AK3.Cost13.Batch
