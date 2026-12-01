import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix918 : List Int := [1,1,1,1,6,6]
private def w918_0 : List Int := [6,6,-1,-6,1,1,1,1,1,1,6,6]
private theorem k918_0 : ClosedSkeleton12 w918_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_1 : List Int := [1,1,6,1,-6,1,1,1,1,1,6,6]
private theorem k918_1 : ClosedSkeleton12 w918_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_2 : List Int := [-1,6,1,-6,-6,1,1,1,1,1,6,6]
private theorem k918_2 : ClosedSkeleton12 w918_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w918_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_2 28 (by decide +kernel))
private def w918_3 : List Int := [1,1,6,1,6,1,1,1,1,1,6,6]
private theorem k918_3 : ClosedSkeleton12 w918_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_4 : List Int := [-1,6,1,6,6,1,1,1,1,1,6,6]
private theorem k918_4 : ClosedSkeleton12 w918_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w918_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_4 28 (by decide +kernel))
private def w918_5 : List Int := [-1,-1,-6,-6,-1,-6,1,1,1,1,6,6]
private theorem k918_5 : ClosedSkeleton12 w918_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_6 : List Int := [1,-6,-6,1,1,-6,1,1,1,1,6,6]
private theorem k918_6 : ClosedSkeleton12 w918_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_7 : List Int := [6,-1,-1,6,1,-6,1,1,1,1,6,6]
private theorem k918_7 : ClosedSkeleton12 w918_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_8 : List Int := [-6,1,-6,-1,-6,-6,1,1,1,1,6,6]
private theorem k918_8 : ClosedSkeleton12 w918_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_9 : List Int := [6,1,-6,1,-6,-6,1,1,1,1,6,6]
private theorem k918_9 : ClosedSkeleton12 w918_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_10 : List Int := [-6,-1,-1,-6,-1,6,1,1,1,1,6,6]
private theorem k918_10 : ClosedSkeleton12 w918_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_11 : List Int := [6,-1,-1,-6,1,6,1,1,1,1,6,6]
private theorem k918_11 : ClosedSkeleton12 w918_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_12 : List Int := [1,6,1,1,6,6,1,1,1,1,6,6]
private theorem k918_12 : ClosedSkeleton12 w918_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_13 : List Int := [6,1,6,1,6,6,1,1,1,1,6,6]
private theorem k918_13 : ClosedSkeleton12 w918_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket918 : List (List Int) := [w918_0,w918_1,w918_2,w918_3,w918_4,w918_5,w918_6,w918_7,w918_8,w918_9,w918_10,w918_11,w918_12,w918_13]
private theorem cov918 : dfaShardWords suffix918 6 = bucket918 := by decide +kernel
theorem close918 (v : List Int) (hv : v ∈ dfaShardWords suffix918 6) : ClosedSkeleton12 v := by
  rw [cov918] at hv
  simp only [bucket918,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k918_0
  · exact hv.symm ▸ k918_1
  · exact hv.symm ▸ k918_2
  · exact hv.symm ▸ k918_3
  · exact hv.symm ▸ k918_4
  · exact hv.symm ▸ k918_5
  · exact hv.symm ▸ k918_6
  · exact hv.symm ▸ k918_7
  · exact hv.symm ▸ k918_8
  · exact hv.symm ▸ k918_9
  · exact hv.symm ▸ k918_10
  · exact hv.symm ▸ k918_11
  · exact hv.symm ▸ k918_12
  · exact hv.symm ▸ k918_13
#print axioms close918
end AK3.Cost13.Batch
