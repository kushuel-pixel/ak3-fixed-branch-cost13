import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix872 : List Int := [6,6,-1,6,1,6]
private def w872_0 : List Int := [6,-1,-1,-1,-1,-1,6,6,-1,6,1,6]
private theorem k872_0 : ClosedSkeleton12 w872_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_1 : List Int := [-1,-6,1,-6,-1,-1,6,6,-1,6,1,6]
private theorem k872_1 : ClosedSkeleton12 w872_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_2 : List Int := [-6,-6,1,1,-6,-1,6,6,-1,6,1,6]
private theorem k872_2 : ClosedSkeleton12 w872_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_3 : List Int := [6,1,1,-6,-6,-1,6,6,-1,6,1,6]
private theorem k872_3 : ClosedSkeleton12 w872_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_4 : List Int := [-6,-6,1,1,6,-1,6,6,-1,6,1,6]
private theorem k872_4 : ClosedSkeleton12 w872_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_5 : List Int := [6,1,1,6,6,-1,6,6,-1,6,1,6]
private theorem k872_5 : ClosedSkeleton12 w872_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w872_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w872_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w872_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w872_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w872_5 28 (by decide +kernel))
private def w872_6 : List Int := [6,-1,-6,-6,1,1,6,6,-1,6,1,6]
private theorem k872_6 : ClosedSkeleton12 w872_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_7 : List Int := [6,-1,6,6,1,1,6,6,-1,6,1,6]
private theorem k872_7 : ClosedSkeleton12 w872_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w872_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w872_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w872_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w872_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w872_7 28 (by decide +kernel))
private def w872_8 : List Int := [-1,6,6,1,-6,1,6,6,-1,6,1,6]
private theorem k872_8 : ClosedSkeleton12 w872_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_9 : List Int := [-6,-6,-6,-6,-6,1,6,6,-1,6,1,6]
private theorem k872_9 : ClosedSkeleton12 w872_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_10 : List Int := [-6,1,-6,-1,-1,6,6,6,-1,6,1,6]
private theorem k872_10 : ClosedSkeleton12 w872_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_11 : List Int := [6,6,1,-6,1,6,6,6,-1,6,1,6]
private theorem k872_11 : ClosedSkeleton12 w872_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w872_12 : List Int := [-1,-1,6,1,6,6,6,6,-1,6,1,6]
private theorem k872_12 : ClosedSkeleton12 w872_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket872 : List (List Int) := [w872_0,w872_1,w872_2,w872_3,w872_4,w872_5,w872_6,w872_7,w872_8,w872_9,w872_10,w872_11,w872_12]
private theorem cov872 : dfaShardWords suffix872 6 = bucket872 := by decide +kernel
theorem close872 (v : List Int) (hv : v ∈ dfaShardWords suffix872 6) : ClosedSkeleton12 v := by
  rw [cov872] at hv
  simp only [bucket872,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k872_0
  · exact hv.symm ▸ k872_1
  · exact hv.symm ▸ k872_2
  · exact hv.symm ▸ k872_3
  · exact hv.symm ▸ k872_4
  · exact hv.symm ▸ k872_5
  · exact hv.symm ▸ k872_6
  · exact hv.symm ▸ k872_7
  · exact hv.symm ▸ k872_8
  · exact hv.symm ▸ k872_9
  · exact hv.symm ▸ k872_10
  · exact hv.symm ▸ k872_11
  · exact hv.symm ▸ k872_12
#print axioms close872
end AK3.Cost13.Batch
