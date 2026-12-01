import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix568 : List Int := [-6,1,1,1,1,-6]
private def w568_0 : List Int := [1,6,-1,-1,-1,-1,-6,1,1,1,1,-6]
private theorem k568_0 : ClosedSkeleton12 w568_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_1 : List Int := [-6,-6,1,6,-1,-1,-6,1,1,1,1,-6]
private theorem k568_1 : ClosedSkeleton12 w568_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_2 : List Int := [-1,-1,-6,-1,-6,-1,-6,1,1,1,1,-6]
private theorem k568_2 : ClosedSkeleton12 w568_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_3 : List Int := [-1,-1,-6,1,-6,-1,-6,1,1,1,1,-6]
private theorem k568_3 : ClosedSkeleton12 w568_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_4 : List Int := [-6,-6,-6,1,6,-1,-6,1,1,1,1,-6]
private theorem k568_4 : ClosedSkeleton12 w568_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_5 : List Int := [6,6,6,1,6,-1,-6,1,1,1,1,-6]
private theorem k568_5 : ClosedSkeleton12 w568_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_6 : List Int := [1,-6,-1,6,6,-1,-6,1,1,1,1,-6]
private theorem k568_6 : ClosedSkeleton12 w568_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_7 : List Int := [1,-6,1,6,6,-1,-6,1,1,1,1,-6]
private theorem k568_7 : ClosedSkeleton12 w568_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_8 : List Int := [-6,-1,-1,-6,-1,-6,-6,1,1,1,1,-6]
private theorem k568_8 : ClosedSkeleton12 w568_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_9 : List Int := [6,-1,-1,-6,1,-6,-6,1,1,1,1,-6]
private theorem k568_9 : ClosedSkeleton12 w568_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_10 : List Int := [-6,-1,-6,-1,-6,-6,-6,1,1,1,1,-6]
private theorem k568_10 : ClosedSkeleton12 w568_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_11 : List Int := [-1,6,1,1,-6,-6,-6,1,1,1,1,-6]
private theorem k568_11 : ClosedSkeleton12 w568_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w568_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w568_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w568_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w568_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w568_11 28 (by decide +kernel))
def bucket568 : List (List Int) := [w568_0,w568_1,w568_2,w568_3,w568_4,w568_5,w568_6,w568_7,w568_8,w568_9,w568_10,w568_11]
private theorem cov568 : dfaShardWords suffix568 6 = bucket568 := by decide +kernel
theorem close568 (v : List Int) (hv : v ∈ dfaShardWords suffix568 6) : ClosedSkeleton12 v := by
  rw [cov568] at hv
  simp only [bucket568,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k568_0
  · exact hv.symm ▸ k568_1
  · exact hv.symm ▸ k568_2
  · exact hv.symm ▸ k568_3
  · exact hv.symm ▸ k568_4
  · exact hv.symm ▸ k568_5
  · exact hv.symm ▸ k568_6
  · exact hv.symm ▸ k568_7
  · exact hv.symm ▸ k568_8
  · exact hv.symm ▸ k568_9
  · exact hv.symm ▸ k568_10
  · exact hv.symm ▸ k568_11
#print axioms close568
end AK3.Cost13.Batch
