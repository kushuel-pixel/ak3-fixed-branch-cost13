import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix676 : List Int := [-6,1,1,1,-6,-6]
private def w676_0 : List Int := [1,-6,-1,6,-1,-1,-6,1,1,1,-6,-6]
private theorem k676_0 : ClosedSkeleton12 w676_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_1 : List Int := [1,-6,1,6,-1,-1,-6,1,1,1,-6,-6]
private theorem k676_1 : ClosedSkeleton12 w676_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_2 : List Int := [-1,6,6,1,6,-1,-6,1,1,1,-6,-6]
private theorem k676_2 : ClosedSkeleton12 w676_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w676_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_2 28 (by decide +kernel))
private def w676_3 : List Int := [-1,-6,1,6,1,1,-6,1,1,1,-6,-6]
private theorem k676_3 : ClosedSkeleton12 w676_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_4 : List Int := [-1,-1,-6,-6,-6,1,-6,1,1,1,-6,-6]
private theorem k676_4 : ClosedSkeleton12 w676_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w676_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_4 28 (by decide +kernel))
private def w676_5 : List Int := [1,6,6,-1,6,1,-6,1,1,1,-6,-6]
private theorem k676_5 : ClosedSkeleton12 w676_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_6 : List Int := [1,6,6,1,6,1,-6,1,1,1,-6,-6]
private theorem k676_6 : ClosedSkeleton12 w676_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_7 : List Int := [-1,-1,6,6,6,1,-6,1,1,1,-6,-6]
private theorem k676_7 : ClosedSkeleton12 w676_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w676_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_7 28 (by decide +kernel))
private def w676_8 : List Int := [-1,6,-1,-1,-1,-6,-6,1,1,1,-6,-6]
private theorem k676_8 : ClosedSkeleton12 w676_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_9 : List Int := [-1,6,1,1,1,-6,-6,1,1,1,-6,-6]
private theorem k676_9 : ClosedSkeleton12 w676_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket676 : List (List Int) := [w676_0,w676_1,w676_2,w676_3,w676_4,w676_5,w676_6,w676_7,w676_8,w676_9]
private theorem cov676 : dfaShardWords suffix676 6 = bucket676 := by decide +kernel
theorem close676 (v : List Int) (hv : v ∈ dfaShardWords suffix676 6) : ClosedSkeleton12 v := by
  rw [cov676] at hv
  simp only [bucket676,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k676_0
  · exact hv.symm ▸ k676_1
  · exact hv.symm ▸ k676_2
  · exact hv.symm ▸ k676_3
  · exact hv.symm ▸ k676_4
  · exact hv.symm ▸ k676_5
  · exact hv.symm ▸ k676_6
  · exact hv.symm ▸ k676_7
  · exact hv.symm ▸ k676_8
  · exact hv.symm ▸ k676_9
#print axioms close676
end AK3.Cost13.Batch
