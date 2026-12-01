import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix303 : List Int := [-1,6,-1,6,1,1]
private def w303_0 : List Int := [-1,-6,-1,-6,-1,-1,-1,6,-1,6,1,1]
private theorem k303_0 : ClosedSkeleton12 w303_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_1 : List Int := [-6,1,6,6,-1,-1,-1,6,-1,6,1,1]
private theorem k303_1 : ClosedSkeleton12 w303_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_2 : List Int := [-1,-6,-6,-1,-6,-1,-1,6,-1,6,1,1]
private theorem k303_2 : ClosedSkeleton12 w303_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_3 : List Int := [1,-6,-6,-1,6,-1,-1,6,-1,6,1,1]
private theorem k303_3 : ClosedSkeleton12 w303_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_4 : List Int := [-6,-6,-1,-6,-1,-6,-1,6,-1,6,1,1]
private theorem k303_4 : ClosedSkeleton12 w303_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_5 : List Int := [-6,-6,-1,6,-1,-6,-1,6,-1,6,1,1]
private theorem k303_5 : ClosedSkeleton12 w303_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_6 : List Int := [6,-1,-6,1,1,-6,-1,6,-1,6,1,1]
private theorem k303_6 : ClosedSkeleton12 w303_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_7 : List Int := [6,-1,6,1,1,-6,-1,6,-1,6,1,1]
private theorem k303_7 : ClosedSkeleton12 w303_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_8 : List Int := [-1,-1,-1,6,1,-6,-1,6,-1,6,1,1]
private theorem k303_8 : ClosedSkeleton12 w303_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_9 : List Int := [1,1,1,6,1,-6,-1,6,-1,6,1,1]
private theorem k303_9 : ClosedSkeleton12 w303_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w303_10 : List Int := [-1,-1,6,1,-6,-6,-1,6,-1,6,1,1]
private theorem k303_10 : ClosedSkeleton12 w303_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w303_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w303_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w303_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w303_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w303_10 28 (by decide +kernel))
private def w303_11 : List Int := [6,1,-6,-6,-6,-6,-1,6,-1,6,1,1]
private theorem k303_11 : ClosedSkeleton12 w303_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket303 : List (List Int) := [w303_0,w303_1,w303_2,w303_3,w303_4,w303_5,w303_6,w303_7,w303_8,w303_9,w303_10,w303_11]
private theorem cov303 : dfaShardWords suffix303 6 = bucket303 := by decide +kernel
theorem close303 (v : List Int) (hv : v ∈ dfaShardWords suffix303 6) : ClosedSkeleton12 v := by
  rw [cov303] at hv
  simp only [bucket303,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k303_0
  · exact hv.symm ▸ k303_1
  · exact hv.symm ▸ k303_2
  · exact hv.symm ▸ k303_3
  · exact hv.symm ▸ k303_4
  · exact hv.symm ▸ k303_5
  · exact hv.symm ▸ k303_6
  · exact hv.symm ▸ k303_7
  · exact hv.symm ▸ k303_8
  · exact hv.symm ▸ k303_9
  · exact hv.symm ▸ k303_10
  · exact hv.symm ▸ k303_11
#print axioms close303
end AK3.Cost13.Batch
