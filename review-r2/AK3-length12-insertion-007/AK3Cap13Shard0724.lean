import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix724 : List Int := [-6,1,-6,-6,-6,-6]
private def w724_0 : List Int := [6,1,-6,-6,-1,-1,-6,1,-6,-6,-6,-6]
private theorem k724_0 : ClosedSkeleton12 w724_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w724_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w724_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_0 28 (by decide +kernel))
private def w724_1 : List Int := [1,6,6,-1,-6,-1,-6,1,-6,-6,-6,-6]
private theorem k724_1 : ClosedSkeleton12 w724_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_2 : List Int := [1,6,6,1,-6,-1,-6,1,-6,-6,-6,-6]
private theorem k724_2 : ClosedSkeleton12 w724_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w724_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w724_2 28 (by decide +kernel))
private def w724_3 : List Int := [1,1,1,1,6,-1,-6,1,-6,-6,-6,-6]
private theorem k724_3 : ClosedSkeleton12 w724_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_4 : List Int := [1,-6,-1,-6,1,1,-6,1,-6,-6,-6,-6]
private theorem k724_4 : ClosedSkeleton12 w724_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_5 : List Int := [1,-6,1,-6,1,1,-6,1,-6,-6,-6,-6]
private theorem k724_5 : ClosedSkeleton12 w724_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_6 : List Int := [6,-1,-1,-6,-6,1,-6,1,-6,-6,-6,-6]
private theorem k724_6 : ClosedSkeleton12 w724_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w724_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_6 28 (by decide +kernel))
private def w724_7 : List Int := [-6,-6,-1,-1,6,1,-6,1,-6,-6,-6,-6]
private theorem k724_7 : ClosedSkeleton12 w724_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w724_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w724_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w724_7 28 (by decide +kernel))
private def w724_8 : List Int := [6,1,-6,-1,-1,-6,-6,1,-6,-6,-6,-6]
private theorem k724_8 : ClosedSkeleton12 w724_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_9 : List Int := [6,6,1,-6,-1,-6,-6,1,-6,-6,-6,-6]
private theorem k724_9 : ClosedSkeleton12 w724_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_10 : List Int := [-6,1,-6,1,1,-6,-6,1,-6,-6,-6,-6]
private theorem k724_10 : ClosedSkeleton12 w724_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_11 : List Int := [-6,-6,1,-6,1,-6,-6,1,-6,-6,-6,-6]
private theorem k724_11 : ClosedSkeleton12 w724_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_12 : List Int := [1,1,6,-1,-6,-6,-6,1,-6,-6,-6,-6]
private theorem k724_12 : ClosedSkeleton12 w724_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w724_13 : List Int := [1,6,-1,-6,-6,-6,-6,1,-6,-6,-6,-6]
private theorem k724_13 : ClosedSkeleton12 w724_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket724 : List (List Int) := [w724_0,w724_1,w724_2,w724_3,w724_4,w724_5,w724_6,w724_7,w724_8,w724_9,w724_10,w724_11,w724_12,w724_13]
private theorem cov724 : dfaShardWords suffix724 6 = bucket724 := by decide +kernel
theorem close724 (v : List Int) (hv : v ∈ dfaShardWords suffix724 6) : ClosedSkeleton12 v := by
  rw [cov724] at hv
  simp only [bucket724,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k724_0
  · exact hv.symm ▸ k724_1
  · exact hv.symm ▸ k724_2
  · exact hv.symm ▸ k724_3
  · exact hv.symm ▸ k724_4
  · exact hv.symm ▸ k724_5
  · exact hv.symm ▸ k724_6
  · exact hv.symm ▸ k724_7
  · exact hv.symm ▸ k724_8
  · exact hv.symm ▸ k724_9
  · exact hv.symm ▸ k724_10
  · exact hv.symm ▸ k724_11
  · exact hv.symm ▸ k724_12
  · exact hv.symm ▸ k724_13
#print axioms close724
end AK3.Cost13.Batch
