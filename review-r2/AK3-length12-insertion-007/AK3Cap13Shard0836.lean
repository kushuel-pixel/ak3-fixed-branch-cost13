import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix836 : List Int := [6,6,6,1,1,6]
private def w836_0 : List Int := [-6,1,-6,-6,-6,-1,6,6,6,1,1,6]
private theorem k836_0 : ClosedSkeleton12 w836_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_1 : List Int := [-6,1,6,6,6,-1,6,6,6,1,1,6]
private theorem k836_1 : ClosedSkeleton12 w836_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_2 : List Int := [-1,-6,1,1,1,1,6,6,6,1,1,6]
private theorem k836_2 : ClosedSkeleton12 w836_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w836_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w836_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w836_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w836_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w836_2 28 (by decide +kernel))
private def w836_3 : List Int := [-6,-6,-6,-1,-6,1,6,6,6,1,1,6]
private theorem k836_3 : ClosedSkeleton12 w836_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_4 : List Int := [6,6,6,-1,-6,1,6,6,6,1,1,6]
private theorem k836_4 : ClosedSkeleton12 w836_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_5 : List Int := [-6,-1,-6,-6,-6,1,6,6,6,1,1,6]
private theorem k836_5 : ClosedSkeleton12 w836_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_6 : List Int := [-6,-1,6,6,6,1,6,6,6,1,1,6]
private theorem k836_6 : ClosedSkeleton12 w836_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_7 : List Int := [-6,-6,-1,-1,-1,6,6,6,6,1,1,6]
private theorem k836_7 : ClosedSkeleton12 w836_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_8 : List Int := [-6,-6,1,1,1,6,6,6,6,1,1,6]
private theorem k836_8 : ClosedSkeleton12 w836_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_9 : List Int := [6,1,1,-6,1,6,6,6,6,1,1,6]
private theorem k836_9 : ClosedSkeleton12 w836_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_10 : List Int := [6,1,1,6,1,6,6,6,6,1,1,6]
private theorem k836_10 : ClosedSkeleton12 w836_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w836_11 : List Int := [-6,-1,6,1,6,6,6,6,6,1,1,6]
private theorem k836_11 : ClosedSkeleton12 w836_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket836 : List (List Int) := [w836_0,w836_1,w836_2,w836_3,w836_4,w836_5,w836_6,w836_7,w836_8,w836_9,w836_10,w836_11]
private theorem cov836 : dfaShardWords suffix836 6 = bucket836 := by decide +kernel
theorem close836 (v : List Int) (hv : v ∈ dfaShardWords suffix836 6) : ClosedSkeleton12 v := by
  rw [cov836] at hv
  simp only [bucket836,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k836_0
  · exact hv.symm ▸ k836_1
  · exact hv.symm ▸ k836_2
  · exact hv.symm ▸ k836_3
  · exact hv.symm ▸ k836_4
  · exact hv.symm ▸ k836_5
  · exact hv.symm ▸ k836_6
  · exact hv.symm ▸ k836_7
  · exact hv.symm ▸ k836_8
  · exact hv.symm ▸ k836_9
  · exact hv.symm ▸ k836_10
  · exact hv.symm ▸ k836_11
#print axioms close836
end AK3.Cost13.Batch
