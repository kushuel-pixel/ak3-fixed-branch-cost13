import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix310 : List Int := [1,-6,1,6,1,1]
private def w310_0 : List Int := [-6,-1,-6,-6,1,1,1,-6,1,6,1,1]
private theorem k310_0 : ClosedSkeleton12 w310_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_1 : List Int := [-1,6,6,1,6,1,1,-6,1,6,1,1]
private theorem k310_1 : ClosedSkeleton12 w310_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w310_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w310_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w310_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w310_1 28 (by decide +kernel))
private def w310_2 : List Int := [1,6,-1,-1,-1,-6,1,-6,1,6,1,1]
private theorem k310_2 : ClosedSkeleton12 w310_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_3 : List Int := [-6,-6,1,6,-1,-6,1,-6,1,6,1,1]
private theorem k310_3 : ClosedSkeleton12 w310_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w310_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_3 28 (by decide +kernel))
private def w310_4 : List Int := [1,6,1,1,1,-6,1,-6,1,6,1,1]
private theorem k310_4 : ClosedSkeleton12 w310_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_5 : List Int := [6,1,6,1,1,-6,1,-6,1,6,1,1]
private theorem k310_5 : ClosedSkeleton12 w310_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w310_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w310_5 28 (by decide +kernel))
private def w310_6 : List Int := [-1,-1,-6,-1,-6,-6,1,-6,1,6,1,1]
private theorem k310_6 : ClosedSkeleton12 w310_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_7 : List Int := [-1,-1,-6,1,-6,-6,1,-6,1,6,1,1]
private theorem k310_7 : ClosedSkeleton12 w310_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_8 : List Int := [1,-6,-1,-1,-1,6,1,-6,1,6,1,1]
private theorem k310_8 : ClosedSkeleton12 w310_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w310_9 : List Int := [1,-6,1,1,1,6,1,-6,1,6,1,1]
private theorem k310_9 : ClosedSkeleton12 w310_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket310 : List (List Int) := [w310_0,w310_1,w310_2,w310_3,w310_4,w310_5,w310_6,w310_7,w310_8,w310_9]
private theorem cov310 : dfaShardWords suffix310 6 = bucket310 := by decide +kernel
theorem close310 (v : List Int) (hv : v ∈ dfaShardWords suffix310 6) : ClosedSkeleton12 v := by
  rw [cov310] at hv
  simp only [bucket310,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k310_0
  · exact hv.symm ▸ k310_1
  · exact hv.symm ▸ k310_2
  · exact hv.symm ▸ k310_3
  · exact hv.symm ▸ k310_4
  · exact hv.symm ▸ k310_5
  · exact hv.symm ▸ k310_6
  · exact hv.symm ▸ k310_7
  · exact hv.symm ▸ k310_8
  · exact hv.symm ▸ k310_9
#print axioms close310
end AK3.Cost13.Batch
