import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix425 : List Int := [6,-1,6,-1,6,1]
private def w425_0 : List Int := [-1,-1,-1,6,-1,-1,6,-1,6,-1,6,1]
private theorem k425_0 : ClosedSkeleton12 w425_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_1 : List Int := [1,1,1,6,-1,-1,6,-1,6,-1,6,1]
private theorem k425_1 : ClosedSkeleton12 w425_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_2 : List Int := [6,-1,-6,-6,-6,-1,6,-1,6,-1,6,1]
private theorem k425_2 : ClosedSkeleton12 w425_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_3 : List Int := [6,-1,6,6,6,-1,6,-1,6,-1,6,1]
private theorem k425_3 : ClosedSkeleton12 w425_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_4 : List Int := [-6,-6,-1,-6,1,1,6,-1,6,-1,6,1]
private theorem k425_4 : ClosedSkeleton12 w425_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_5 : List Int := [-6,-6,-1,6,1,1,6,-1,6,-1,6,1]
private theorem k425_5 : ClosedSkeleton12 w425_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_6 : List Int := [-6,-1,-1,-1,-6,1,6,-1,6,-1,6,1]
private theorem k425_6 : ClosedSkeleton12 w425_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w425_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_6 28 (by decide +kernel))
private def w425_7 : List Int := [-6,1,1,1,-6,1,6,-1,6,-1,6,1]
private theorem k425_7 : ClosedSkeleton12 w425_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_8 : List Int := [1,1,-6,1,-6,1,6,-1,6,-1,6,1]
private theorem k425_8 : ClosedSkeleton12 w425_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_9 : List Int := [-1,-6,1,6,6,1,6,-1,6,-1,6,1]
private theorem k425_9 : ClosedSkeleton12 w425_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w425_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w425_9 28 (by decide +kernel))
private def w425_10 : List Int := [-6,-1,-1,-6,1,6,6,-1,6,-1,6,1]
private theorem k425_10 : ClosedSkeleton12 w425_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_11 : List Int := [1,6,-1,-1,6,6,6,-1,6,-1,6,1]
private theorem k425_11 : ClosedSkeleton12 w425_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_12 : List Int := [-6,-6,1,6,6,6,6,-1,6,-1,6,1]
private theorem k425_12 : ClosedSkeleton12 w425_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket425 : List (List Int) := [w425_0,w425_1,w425_2,w425_3,w425_4,w425_5,w425_6,w425_7,w425_8,w425_9,w425_10,w425_11,w425_12]
private theorem cov425 : dfaShardWords suffix425 6 = bucket425 := by decide +kernel
theorem close425 (v : List Int) (hv : v ∈ dfaShardWords suffix425 6) : ClosedSkeleton12 v := by
  rw [cov425] at hv
  simp only [bucket425,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k425_0
  · exact hv.symm ▸ k425_1
  · exact hv.symm ▸ k425_2
  · exact hv.symm ▸ k425_3
  · exact hv.symm ▸ k425_4
  · exact hv.symm ▸ k425_5
  · exact hv.symm ▸ k425_6
  · exact hv.symm ▸ k425_7
  · exact hv.symm ▸ k425_8
  · exact hv.symm ▸ k425_9
  · exact hv.symm ▸ k425_10
  · exact hv.symm ▸ k425_11
  · exact hv.symm ▸ k425_12
#print axioms close425
end AK3.Cost13.Batch
