import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix945 : List Int := [-1,-1,-1,6,6,6]
private def w945_0 : List Int := [6,-1,-6,1,-6,-1,-1,-1,-1,6,6,6]
private theorem k945_0 : ClosedSkeleton12 w945_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w945_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w945_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w945_0 28 (by decide +kernel))
private def w945_1 : List Int := [6,-1,6,1,-6,-1,-1,-1,-1,6,6,6]
private theorem k945_1 : ClosedSkeleton12 w945_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-1,-1,6,6,6]
private theorem k945_2 : ClosedSkeleton12 w945_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_3 : List Int := [-1,6,1,-6,-1,-6,-1,-1,-1,6,6,6]
private theorem k945_3 : ClosedSkeleton12 w945_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_4 : List Int := [-1,6,1,6,-1,-6,-1,-1,-1,6,6,6]
private theorem k945_4 : ClosedSkeleton12 w945_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_5 : List Int := [1,6,-1,-6,1,-6,-1,-1,-1,6,6,6]
private theorem k945_5 : ClosedSkeleton12 w945_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_6 : List Int := [6,6,1,1,-6,-6,-1,-1,-1,6,6,6]
private theorem k945_6 : ClosedSkeleton12 w945_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w945_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-1,-1,6,6,6]
private theorem k945_7 : ClosedSkeleton12 w945_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w945_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w945_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w945_7 28 (by decide +kernel))
def bucket945 : List (List Int) := [w945_0,w945_1,w945_2,w945_3,w945_4,w945_5,w945_6,w945_7]
private theorem cov945 : dfaShardWords suffix945 6 = bucket945 := by decide +kernel
theorem close945 (v : List Int) (hv : v ∈ dfaShardWords suffix945 6) : ClosedSkeleton12 v := by
  rw [cov945] at hv
  simp only [bucket945,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k945_0
  · exact hv.symm ▸ k945_1
  · exact hv.symm ▸ k945_2
  · exact hv.symm ▸ k945_3
  · exact hv.symm ▸ k945_4
  · exact hv.symm ▸ k945_5
  · exact hv.symm ▸ k945_6
  · exact hv.symm ▸ k945_7
#print axioms close945
end AK3.Cost13.Batch
