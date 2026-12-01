import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix312 : List Int := [-1,6,1,6,1,1]
private def w312_0 : List Int := [-6,-1,6,6,-1,-1,-1,6,1,6,1,1]
private theorem k312_0 : ClosedSkeleton12 w312_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_1 : List Int := [1,-6,-6,-1,-6,-1,-1,6,1,6,1,1]
private theorem k312_1 : ClosedSkeleton12 w312_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,6,1,6,1,1]
private theorem k312_2 : ClosedSkeleton12 w312_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_3 : List Int := [6,6,-1,-6,1,-6,-1,6,1,6,1,1]
private theorem k312_3 : ClosedSkeleton12 w312_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_4 : List Int := [1,1,6,1,-6,-6,-1,6,1,6,1,1]
private theorem k312_4 : ClosedSkeleton12 w312_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_5 : List Int := [-1,6,1,-6,-6,-6,-1,6,1,6,1,1]
private theorem k312_5 : ClosedSkeleton12 w312_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_6 : List Int := [-6,-1,-6,-1,-1,6,-1,6,1,6,1,1]
private theorem k312_6 : ClosedSkeleton12 w312_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w312_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w312_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w312_6 28 (by decide +kernel))
private def w312_7 : List Int := [6,6,-1,-6,1,6,-1,6,1,6,1,1]
private theorem k312_7 : ClosedSkeleton12 w312_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_8 : List Int := [1,1,6,1,6,6,-1,6,1,6,1,1]
private theorem k312_8 : ClosedSkeleton12 w312_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w312_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_8 28 (by decide +kernel))
private def w312_9 : List Int := [-1,6,1,6,6,6,-1,6,1,6,1,1]
private theorem k312_9 : ClosedSkeleton12 w312_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket312 : List (List Int) := [w312_0,w312_1,w312_2,w312_3,w312_4,w312_5,w312_6,w312_7,w312_8,w312_9]
private theorem cov312 : dfaShardWords suffix312 6 = bucket312 := by decide +kernel
theorem close312 (v : List Int) (hv : v ∈ dfaShardWords suffix312 6) : ClosedSkeleton12 v := by
  rw [cov312] at hv
  simp only [bucket312,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k312_0
  · exact hv.symm ▸ k312_1
  · exact hv.symm ▸ k312_2
  · exact hv.symm ▸ k312_3
  · exact hv.symm ▸ k312_4
  · exact hv.symm ▸ k312_5
  · exact hv.symm ▸ k312_6
  · exact hv.symm ▸ k312_7
  · exact hv.symm ▸ k312_8
  · exact hv.symm ▸ k312_9
#print axioms close312
end AK3.Cost13.Batch
