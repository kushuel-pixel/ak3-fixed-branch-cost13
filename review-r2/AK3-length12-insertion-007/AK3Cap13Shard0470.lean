import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix470 : List Int := [6,1,1,6,6,1]
private def w470_0 : List Int := [6,-1,-1,-1,-1,-1,6,1,1,6,6,1]
private theorem k470_0 : ClosedSkeleton12 w470_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_1 : List Int := [-1,-6,1,-6,-1,-1,6,1,1,6,6,1]
private theorem k470_1 : ClosedSkeleton12 w470_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_2 : List Int := [-6,-6,1,1,-6,-1,6,1,1,6,6,1]
private theorem k470_2 : ClosedSkeleton12 w470_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_3 : List Int := [6,1,1,-6,-6,-1,6,1,1,6,6,1]
private theorem k470_3 : ClosedSkeleton12 w470_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_4 : List Int := [-6,-6,1,1,6,-1,6,1,1,6,6,1]
private theorem k470_4 : ClosedSkeleton12 w470_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_5 : List Int := [6,1,1,6,6,-1,6,1,1,6,6,1]
private theorem k470_5 : ClosedSkeleton12 w470_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_6 : List Int := [6,-1,-6,-6,1,1,6,1,1,6,6,1]
private theorem k470_6 : ClosedSkeleton12 w470_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_7 : List Int := [6,-1,6,6,1,1,6,1,1,6,6,1]
private theorem k470_7 : ClosedSkeleton12 w470_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_8 : List Int := [-1,6,6,1,-6,1,6,1,1,6,6,1]
private theorem k470_8 : ClosedSkeleton12 w470_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_9 : List Int := [-6,-6,-6,-6,-6,1,6,1,1,6,6,1]
private theorem k470_9 : ClosedSkeleton12 w470_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w470_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w470_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w470_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w470_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w470_9 28 (by decide +kernel))
private def w470_10 : List Int := [-6,1,-6,-1,-1,6,6,1,1,6,6,1]
private theorem k470_10 : ClosedSkeleton12 w470_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_11 : List Int := [6,6,1,-6,1,6,6,1,1,6,6,1]
private theorem k470_11 : ClosedSkeleton12 w470_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w470_12 : List Int := [-1,-1,6,1,6,6,6,1,1,6,6,1]
private theorem k470_12 : ClosedSkeleton12 w470_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket470 : List (List Int) := [w470_0,w470_1,w470_2,w470_3,w470_4,w470_5,w470_6,w470_7,w470_8,w470_9,w470_10,w470_11,w470_12]
private theorem cov470 : dfaShardWords suffix470 6 = bucket470 := by decide +kernel
theorem close470 (v : List Int) (hv : v ∈ dfaShardWords suffix470 6) : ClosedSkeleton12 v := by
  rw [cov470] at hv
  simp only [bucket470,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k470_0
  · exact hv.symm ▸ k470_1
  · exact hv.symm ▸ k470_2
  · exact hv.symm ▸ k470_3
  · exact hv.symm ▸ k470_4
  · exact hv.symm ▸ k470_5
  · exact hv.symm ▸ k470_6
  · exact hv.symm ▸ k470_7
  · exact hv.symm ▸ k470_8
  · exact hv.symm ▸ k470_9
  · exact hv.symm ▸ k470_10
  · exact hv.symm ▸ k470_11
  · exact hv.symm ▸ k470_12
#print axioms close470
end AK3.Cost13.Batch
