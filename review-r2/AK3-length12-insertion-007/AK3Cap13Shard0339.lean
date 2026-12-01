import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix339 : List Int := [-1,-6,-6,-1,-6,1]
private def w339_0 : List Int := [1,6,1,-6,-1,-1,-1,-6,-6,-1,-6,1]
private theorem k339_0 : ClosedSkeleton12 w339_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w339_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w339_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_0 28 (by decide +kernel))
private def w339_1 : List Int := [-1,6,6,1,-6,-1,-1,-6,-6,-1,-6,1]
private theorem k339_1 : ClosedSkeleton12 w339_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_2 : List Int := [-6,-6,-6,-6,-6,-1,-1,-6,-6,-1,-6,1]
private theorem k339_2 : ClosedSkeleton12 w339_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_3 : List Int := [-1,-1,-1,6,-1,-6,-1,-6,-6,-1,-6,1]
private theorem k339_3 : ClosedSkeleton12 w339_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_4 : List Int := [1,1,1,6,-1,-6,-1,-6,-6,-1,-6,1]
private theorem k339_4 : ClosedSkeleton12 w339_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_5 : List Int := [6,-1,-6,-6,-6,-6,-1,-6,-6,-1,-6,1]
private theorem k339_5 : ClosedSkeleton12 w339_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w339_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_5 28 (by decide +kernel))
private def w339_6 : List Int := [-1,-1,-1,6,-1,6,-1,-6,-6,-1,-6,1]
private theorem k339_6 : ClosedSkeleton12 w339_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w339_7 : List Int := [1,1,1,6,-1,6,-1,-6,-6,-1,-6,1]
private theorem k339_7 : ClosedSkeleton12 w339_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w339_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w339_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w339_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w339_7 28 (by decide +kernel))
private def w339_8 : List Int := [6,-1,6,6,6,6,-1,-6,-6,-1,-6,1]
private theorem k339_8 : ClosedSkeleton12 w339_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket339 : List (List Int) := [w339_0,w339_1,w339_2,w339_3,w339_4,w339_5,w339_6,w339_7,w339_8]
private theorem cov339 : dfaShardWords suffix339 6 = bucket339 := by decide +kernel
theorem close339 (v : List Int) (hv : v ∈ dfaShardWords suffix339 6) : ClosedSkeleton12 v := by
  rw [cov339] at hv
  simp only [bucket339,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k339_0
  · exact hv.symm ▸ k339_1
  · exact hv.symm ▸ k339_2
  · exact hv.symm ▸ k339_3
  · exact hv.symm ▸ k339_4
  · exact hv.symm ▸ k339_5
  · exact hv.symm ▸ k339_6
  · exact hv.symm ▸ k339_7
  · exact hv.symm ▸ k339_8
#print axioms close339
end AK3.Cost13.Batch
