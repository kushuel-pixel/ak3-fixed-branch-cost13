import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix576 : List Int := [-1,-1,-6,1,1,-6]
private def w576_0 : List Int := [-6,-1,-6,-1,-1,-1,-1,-1,-6,1,1,-6]
private theorem k576_0 : ClosedSkeleton12 w576_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_1 : List Int := [1,1,6,1,-6,-1,-1,-1,-6,1,1,-6]
private theorem k576_1 : ClosedSkeleton12 w576_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_2 : List Int := [-1,6,1,-6,-6,-1,-1,-1,-6,1,1,-6]
private theorem k576_2 : ClosedSkeleton12 w576_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_3 : List Int := [1,1,6,1,6,-1,-1,-1,-6,1,1,-6]
private theorem k576_3 : ClosedSkeleton12 w576_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w576_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w576_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_3 28 (by decide +kernel))
private def w576_4 : List Int := [-1,6,1,6,6,-1,-1,-1,-6,1,1,-6]
private theorem k576_4 : ClosedSkeleton12 w576_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_5 : List Int := [-6,-6,-6,-6,-1,-6,-1,-1,-6,1,1,-6]
private theorem k576_5 : ClosedSkeleton12 w576_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w576_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w576_5 28 (by decide +kernel))
private def w576_6 : List Int := [-1,-6,-6,-6,-6,-6,-1,-1,-6,1,1,-6]
private theorem k576_6 : ClosedSkeleton12 w576_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w576_7 : List Int := [1,1,1,1,1,6,-1,-1,-6,1,1,-6]
private theorem k576_7 : ClosedSkeleton12 w576_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket576 : List (List Int) := [w576_0,w576_1,w576_2,w576_3,w576_4,w576_5,w576_6,w576_7]
private theorem cov576 : dfaShardWords suffix576 6 = bucket576 := by decide +kernel
theorem close576 (v : List Int) (hv : v ∈ dfaShardWords suffix576 6) : ClosedSkeleton12 v := by
  rw [cov576] at hv
  simp only [bucket576,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k576_0
  · exact hv.symm ▸ k576_1
  · exact hv.symm ▸ k576_2
  · exact hv.symm ▸ k576_3
  · exact hv.symm ▸ k576_4
  · exact hv.symm ▸ k576_5
  · exact hv.symm ▸ k576_6
  · exact hv.symm ▸ k576_7
#print axioms close576
end AK3.Cost13.Batch
