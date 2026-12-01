import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix244 : List Int := [-6,1,1,1,1,1]
private def w244_0 : List Int := [6,-1,-6,-6,-1,-1,-6,1,1,1,1,1]
private theorem k244_0 : ClosedSkeleton12 w244_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_1 : List Int := [6,-1,6,6,-1,-1,-6,1,1,1,1,1]
private theorem k244_1 : ClosedSkeleton12 w244_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_2 : List Int := [1,-6,-6,1,-6,-1,-6,1,1,1,1,1]
private theorem k244_2 : ClosedSkeleton12 w244_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_3 : List Int := [1,6,1,-6,1,1,-6,1,1,1,1,1]
private theorem k244_3 : ClosedSkeleton12 w244_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_4 : List Int := [-6,-6,1,1,-6,1,-6,1,1,1,1,1]
private theorem k244_4 : ClosedSkeleton12 w244_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w244_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_4 28 (by decide +kernel))
private def w244_5 : List Int := [6,1,1,-6,-6,1,-6,1,1,1,1,1]
private theorem k244_5 : ClosedSkeleton12 w244_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w244_6 : List Int := [-6,-6,1,1,6,1,-6,1,1,1,1,1]
private theorem k244_6 : ClosedSkeleton12 w244_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w244_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w244_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w244_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w244_6 28 (by decide +kernel))
private def w244_7 : List Int := [6,1,1,6,6,1,-6,1,1,1,1,1]
private theorem k244_7 : ClosedSkeleton12 w244_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket244 : List (List Int) := [w244_0,w244_1,w244_2,w244_3,w244_4,w244_5,w244_6,w244_7]
private theorem cov244 : dfaShardWords suffix244 6 = bucket244 := by decide +kernel
theorem close244 (v : List Int) (hv : v ∈ dfaShardWords suffix244 6) : ClosedSkeleton12 v := by
  rw [cov244] at hv
  simp only [bucket244,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k244_0
  · exact hv.symm ▸ k244_1
  · exact hv.symm ▸ k244_2
  · exact hv.symm ▸ k244_3
  · exact hv.symm ▸ k244_4
  · exact hv.symm ▸ k244_5
  · exact hv.symm ▸ k244_6
  · exact hv.symm ▸ k244_7
#print axioms close244
end AK3.Cost13.Batch
