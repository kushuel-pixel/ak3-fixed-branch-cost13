import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix89 : List Int := [6,6,-1,-1,-6,-1]
private def w89_0 : List Int := [1,6,1,-6,-1,-1,6,6,-1,-1,-6,-1]
private theorem k89_0 : ClosedSkeleton12 w89_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_1 : List Int := [-1,6,6,1,-6,-1,6,6,-1,-1,-6,-1]
private theorem k89_1 : ClosedSkeleton12 w89_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_2 : List Int := [-6,-6,-6,-6,-6,-1,6,6,-1,-1,-6,-1]
private theorem k89_2 : ClosedSkeleton12 w89_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_3 : List Int := [6,1,1,1,1,1,6,6,-1,-1,-6,-1]
private theorem k89_3 : ClosedSkeleton12 w89_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_4 : List Int := [-1,-6,1,-6,1,1,6,6,-1,-1,-6,-1]
private theorem k89_4 : ClosedSkeleton12 w89_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_5 : List Int := [1,-6,-6,1,-6,1,6,6,-1,-1,-6,-1]
private theorem k89_5 : ClosedSkeleton12 w89_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_6 : List Int := [-1,-1,-1,6,-1,6,6,6,-1,-1,-6,-1]
private theorem k89_6 : ClosedSkeleton12 w89_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w89_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w89_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w89_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w89_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w89_6 28 (by decide +kernel))
private def w89_7 : List Int := [1,1,1,6,-1,6,6,6,-1,-1,-6,-1]
private theorem k89_7 : ClosedSkeleton12 w89_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w89_8 : List Int := [6,-1,6,6,6,6,6,6,-1,-1,-6,-1]
private theorem k89_8 : ClosedSkeleton12 w89_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket89 : List (List Int) := [w89_0,w89_1,w89_2,w89_3,w89_4,w89_5,w89_6,w89_7,w89_8]
private theorem cov89 : dfaShardWords suffix89 6 = bucket89 := by decide +kernel
theorem close89 (v : List Int) (hv : v ∈ dfaShardWords suffix89 6) : ClosedSkeleton12 v := by
  rw [cov89] at hv
  simp only [bucket89,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k89_0
  · exact hv.symm ▸ k89_1
  · exact hv.symm ▸ k89_2
  · exact hv.symm ▸ k89_3
  · exact hv.symm ▸ k89_4
  · exact hv.symm ▸ k89_5
  · exact hv.symm ▸ k89_6
  · exact hv.symm ▸ k89_7
  · exact hv.symm ▸ k89_8
#print axioms close89
end AK3.Cost13.Batch
