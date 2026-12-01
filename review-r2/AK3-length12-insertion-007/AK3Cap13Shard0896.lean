import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix896 : List Int := [-6,-6,-1,-1,6,6]
private def w896_0 : List Int := [-6,-6,1,-6,-1,-1,-6,-6,-1,-1,6,6]
private theorem k896_0 : ClosedSkeleton12 w896_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_1 : List Int := [1,1,-6,-1,-6,-1,-6,-6,-1,-1,6,6]
private theorem k896_1 : ClosedSkeleton12 w896_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_2 : List Int := [-1,-6,-1,6,6,-1,-6,-6,-1,-1,6,6]
private theorem k896_2 : ClosedSkeleton12 w896_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_3 : List Int := [6,6,1,-6,1,1,-6,-6,-1,-1,6,6]
private theorem k896_3 : ClosedSkeleton12 w896_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_4 : List Int := [1,6,1,-6,-6,1,-6,-6,-1,-1,6,6]
private theorem k896_4 : ClosedSkeleton12 w896_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_5 : List Int := [-1,-1,6,1,6,1,-6,-6,-1,-1,6,6]
private theorem k896_5 : ClosedSkeleton12 w896_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w896_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_5 28 (by decide +kernel))
private def w896_6 : List Int := [-6,1,1,-6,-1,-6,-6,-6,-1,-1,6,6]
private theorem k896_6 : ClosedSkeleton12 w896_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_7 : List Int := [1,1,-6,-6,-1,-6,-6,-6,-1,-1,6,6]
private theorem k896_7 : ClosedSkeleton12 w896_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_8 : List Int := [-1,-6,-6,1,1,-6,-6,-6,-1,-1,6,6]
private theorem k896_8 : ClosedSkeleton12 w896_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w896_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_8 28 (by decide +kernel))
private def w896_9 : List Int := [1,6,1,1,-6,-6,-6,-6,-1,-1,6,6]
private theorem k896_9 : ClosedSkeleton12 w896_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_10 : List Int := [6,1,6,1,-6,-6,-6,-6,-1,-1,6,6]
private theorem k896_10 : ClosedSkeleton12 w896_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w896_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w896_10 28 (by decide +kernel))
def bucket896 : List (List Int) := [w896_0,w896_1,w896_2,w896_3,w896_4,w896_5,w896_6,w896_7,w896_8,w896_9,w896_10]
private theorem cov896 : dfaShardWords suffix896 6 = bucket896 := by decide +kernel
theorem close896 (v : List Int) (hv : v ∈ dfaShardWords suffix896 6) : ClosedSkeleton12 v := by
  rw [cov896] at hv
  simp only [bucket896,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k896_0
  · exact hv.symm ▸ k896_1
  · exact hv.symm ▸ k896_2
  · exact hv.symm ▸ k896_3
  · exact hv.symm ▸ k896_4
  · exact hv.symm ▸ k896_5
  · exact hv.symm ▸ k896_6
  · exact hv.symm ▸ k896_7
  · exact hv.symm ▸ k896_8
  · exact hv.symm ▸ k896_9
  · exact hv.symm ▸ k896_10
#print axioms close896
end AK3.Cost13.Batch
