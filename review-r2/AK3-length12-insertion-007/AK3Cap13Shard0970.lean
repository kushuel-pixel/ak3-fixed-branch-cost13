import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix970 : List Int := [1,6,6,6,6,6]
private def w970_0 : List Int := [-6,1,1,-6,1,1,1,6,6,6,6,6]
private theorem k970_0 : ClosedSkeleton12 w970_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w970_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w970_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w970_0 28 (by decide +kernel))
private def w970_1 : List Int := [1,1,-6,-6,1,1,1,6,6,6,6,6]
private theorem k970_1 : ClosedSkeleton12 w970_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_2 : List Int := [-1,6,-1,-1,-6,1,1,6,6,6,6,6]
private theorem k970_2 : ClosedSkeleton12 w970_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_3 : List Int := [-6,-1,-6,1,-6,1,1,6,6,6,6,6]
private theorem k970_3 : ClosedSkeleton12 w970_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_4 : List Int := [-1,6,-1,-1,6,1,1,6,6,6,6,6]
private theorem k970_4 : ClosedSkeleton12 w970_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_5 : List Int := [-6,-1,-6,1,6,1,1,6,6,6,6,6]
private theorem k970_5 : ClosedSkeleton12 w970_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_6 : List Int := [1,-6,-1,-6,-1,-6,1,6,6,6,6,6]
private theorem k970_6 : ClosedSkeleton12 w970_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w970_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w970_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w970_6 28 (by decide +kernel))
private def w970_7 : List Int := [1,-6,1,-6,-1,-6,1,6,6,6,6,6]
private theorem k970_7 : ClosedSkeleton12 w970_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_8 : List Int := [-1,-1,6,1,1,-6,1,6,6,6,6,6]
private theorem k970_8 : ClosedSkeleton12 w970_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_9 : List Int := [6,1,-6,-6,1,-6,1,6,6,6,6,6]
private theorem k970_9 : ClosedSkeleton12 w970_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_10 : List Int := [-1,-6,-1,-6,-1,6,1,6,6,6,6,6]
private theorem k970_10 : ClosedSkeleton12 w970_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_11 : List Int := [-6,1,6,6,-1,6,1,6,6,6,6,6]
private theorem k970_11 : ClosedSkeleton12 w970_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_12 : List Int := [1,6,1,6,1,6,1,6,6,6,6,6]
private theorem k970_12 : ClosedSkeleton12 w970_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_13 : List Int := [6,1,6,6,1,6,1,6,6,6,6,6]
private theorem k970_13 : ClosedSkeleton12 w970_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w970_14 : List Int := [1,-6,-6,-1,6,6,1,6,6,6,6,6]
private theorem k970_14 : ClosedSkeleton12 w970_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket970 : List (List Int) := [w970_0,w970_1,w970_2,w970_3,w970_4,w970_5,w970_6,w970_7,w970_8,w970_9,w970_10,w970_11,w970_12,w970_13,w970_14]
private theorem cov970 : dfaShardWords suffix970 6 = bucket970 := by decide +kernel
theorem close970 (v : List Int) (hv : v ∈ dfaShardWords suffix970 6) : ClosedSkeleton12 v := by
  rw [cov970] at hv
  simp only [bucket970,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k970_0
  · exact hv.symm ▸ k970_1
  · exact hv.symm ▸ k970_2
  · exact hv.symm ▸ k970_3
  · exact hv.symm ▸ k970_4
  · exact hv.symm ▸ k970_5
  · exact hv.symm ▸ k970_6
  · exact hv.symm ▸ k970_7
  · exact hv.symm ▸ k970_8
  · exact hv.symm ▸ k970_9
  · exact hv.symm ▸ k970_10
  · exact hv.symm ▸ k970_11
  · exact hv.symm ▸ k970_12
  · exact hv.symm ▸ k970_13
  · exact hv.symm ▸ k970_14
#print axioms close970
end AK3.Cost13.Batch
