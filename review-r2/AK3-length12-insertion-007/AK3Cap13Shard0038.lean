import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix38 : List Int := [6,1,1,-6,-1,-1]
private def w38_0 : List Int := [-1,-1,-1,6,-1,-1,6,1,1,-6,-1,-1]
private theorem k38_0 : ClosedSkeleton12 w38_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w38_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w38_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w38_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w38_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w38_0 28 (by decide +kernel))
private def w38_1 : List Int := [1,1,1,6,-1,-1,6,1,1,-6,-1,-1]
private theorem k38_1 : ClosedSkeleton12 w38_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_2 : List Int := [6,-1,-6,-6,-6,-1,6,1,1,-6,-1,-1]
private theorem k38_2 : ClosedSkeleton12 w38_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_3 : List Int := [6,-1,6,6,6,-1,6,1,1,-6,-1,-1]
private theorem k38_3 : ClosedSkeleton12 w38_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_4 : List Int := [-6,-6,-1,-6,1,1,6,1,1,-6,-1,-1]
private theorem k38_4 : ClosedSkeleton12 w38_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_5 : List Int := [-6,-6,-1,6,1,1,6,1,1,-6,-1,-1]
private theorem k38_5 : ClosedSkeleton12 w38_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_6 : List Int := [-6,-1,-1,-1,-6,1,6,1,1,-6,-1,-1]
private theorem k38_6 : ClosedSkeleton12 w38_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_7 : List Int := [-6,1,1,1,-6,1,6,1,1,-6,-1,-1]
private theorem k38_7 : ClosedSkeleton12 w38_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_8 : List Int := [1,1,-6,1,-6,1,6,1,1,-6,-1,-1]
private theorem k38_8 : ClosedSkeleton12 w38_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_9 : List Int := [-1,-6,1,6,6,1,6,1,1,-6,-1,-1]
private theorem k38_9 : ClosedSkeleton12 w38_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_10 : List Int := [-6,-1,-1,-6,1,6,6,1,1,-6,-1,-1]
private theorem k38_10 : ClosedSkeleton12 w38_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_11 : List Int := [1,6,-1,-1,6,6,6,1,1,-6,-1,-1]
private theorem k38_11 : ClosedSkeleton12 w38_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w38_12 : List Int := [-6,-6,1,6,6,6,6,1,1,-6,-1,-1]
private theorem k38_12 : ClosedSkeleton12 w38_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket38 : List (List Int) := [w38_0,w38_1,w38_2,w38_3,w38_4,w38_5,w38_6,w38_7,w38_8,w38_9,w38_10,w38_11,w38_12]
private theorem cov38 : dfaShardWords suffix38 6 = bucket38 := by decide +kernel
theorem close38 (v : List Int) (hv : v ∈ dfaShardWords suffix38 6) : ClosedSkeleton12 v := by
  rw [cov38] at hv
  simp only [bucket38,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k38_0
  · exact hv.symm ▸ k38_1
  · exact hv.symm ▸ k38_2
  · exact hv.symm ▸ k38_3
  · exact hv.symm ▸ k38_4
  · exact hv.symm ▸ k38_5
  · exact hv.symm ▸ k38_6
  · exact hv.symm ▸ k38_7
  · exact hv.symm ▸ k38_8
  · exact hv.symm ▸ k38_9
  · exact hv.symm ▸ k38_10
  · exact hv.symm ▸ k38_11
  · exact hv.symm ▸ k38_12
#print axioms close38
end AK3.Cost13.Batch
