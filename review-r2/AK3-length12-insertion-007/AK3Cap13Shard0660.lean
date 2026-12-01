import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix660 : List Int := [1,1,-6,-1,-6,-6]
private def w660_0 : List Int := [-6,-1,-6,-6,1,1,1,1,-6,-1,-6,-6]
private theorem k660_0 : ClosedSkeleton12 w660_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_1 : List Int := [-1,6,6,1,6,1,1,1,-6,-1,-6,-6]
private theorem k660_1 : ClosedSkeleton12 w660_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_2 : List Int := [1,6,-1,-1,-1,-6,1,1,-6,-1,-6,-6]
private theorem k660_2 : ClosedSkeleton12 w660_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w660_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w660_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w660_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_2 28 (by decide +kernel))
private def w660_3 : List Int := [-6,-6,1,6,-1,-6,1,1,-6,-1,-6,-6]
private theorem k660_3 : ClosedSkeleton12 w660_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w660_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_3 28 (by decide +kernel))
private def w660_4 : List Int := [1,6,1,1,1,-6,1,1,-6,-1,-6,-6]
private theorem k660_4 : ClosedSkeleton12 w660_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_5 : List Int := [6,1,6,1,1,-6,1,1,-6,-1,-6,-6]
private theorem k660_5 : ClosedSkeleton12 w660_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_6 : List Int := [-1,-1,-6,-1,-6,-6,1,1,-6,-1,-6,-6]
private theorem k660_6 : ClosedSkeleton12 w660_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_7 : List Int := [-1,-1,-6,1,-6,-6,1,1,-6,-1,-6,-6]
private theorem k660_7 : ClosedSkeleton12 w660_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_8 : List Int := [1,-6,-1,-1,-1,6,1,1,-6,-1,-6,-6]
private theorem k660_8 : ClosedSkeleton12 w660_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_9 : List Int := [1,-6,1,1,1,6,1,1,-6,-1,-6,-6]
private theorem k660_9 : ClosedSkeleton12 w660_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket660 : List (List Int) := [w660_0,w660_1,w660_2,w660_3,w660_4,w660_5,w660_6,w660_7,w660_8,w660_9]
private theorem cov660 : dfaShardWords suffix660 6 = bucket660 := by decide +kernel
theorem close660 (v : List Int) (hv : v ∈ dfaShardWords suffix660 6) : ClosedSkeleton12 v := by
  rw [cov660] at hv
  simp only [bucket660,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k660_0
  · exact hv.symm ▸ k660_1
  · exact hv.symm ▸ k660_2
  · exact hv.symm ▸ k660_3
  · exact hv.symm ▸ k660_4
  · exact hv.symm ▸ k660_5
  · exact hv.symm ▸ k660_6
  · exact hv.symm ▸ k660_7
  · exact hv.symm ▸ k660_8
  · exact hv.symm ▸ k660_9
#print axioms close660
end AK3.Cost13.Batch
