import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix477 : List Int := [-1,-1,6,6,6,1]
private def w477_0 : List Int := [-6,-6,-6,-1,-1,-1,-1,-1,6,6,6,1]
private theorem k477_0 : ClosedSkeleton12 w477_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_1 : List Int := [6,6,6,-1,-1,-1,-1,-1,6,6,6,1]
private theorem k477_1 : ClosedSkeleton12 w477_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w477_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w477_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w477_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_1 28 (by decide +kernel))
private def w477_2 : List Int := [-6,-1,-6,-6,-1,-1,-1,-1,6,6,6,1]
private theorem k477_2 : ClosedSkeleton12 w477_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_3 : List Int := [-1,-1,-6,-6,-6,-1,-1,-1,6,6,6,1]
private theorem k477_3 : ClosedSkeleton12 w477_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_4 : List Int := [1,6,6,-1,6,-1,-1,-1,6,6,6,1]
private theorem k477_4 : ClosedSkeleton12 w477_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_5 : List Int := [1,6,6,1,6,-1,-1,-1,6,6,6,1]
private theorem k477_5 : ClosedSkeleton12 w477_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_6 : List Int := [-1,-1,6,6,6,-1,-1,-1,6,6,6,1]
private theorem k477_6 : ClosedSkeleton12 w477_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_7 : List Int := [6,-1,-6,-1,-1,-6,-1,-1,6,6,6,1]
private theorem k477_7 : ClosedSkeleton12 w477_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_8 : List Int := [6,-1,6,-1,-1,-6,-1,-1,6,6,6,1]
private theorem k477_8 : ClosedSkeleton12 w477_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w477_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w477_8 28 (by decide +kernel))
private def w477_9 : List Int := [-6,-6,-1,-6,1,-6,-1,-1,6,6,6,1]
private theorem k477_9 : ClosedSkeleton12 w477_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_10 : List Int := [-6,-6,-1,6,1,-6,-1,-1,6,6,6,1]
private theorem k477_10 : ClosedSkeleton12 w477_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_11 : List Int := [-6,-1,-1,-1,-6,-6,-1,-1,6,6,6,1]
private theorem k477_11 : ClosedSkeleton12 w477_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_12 : List Int := [-6,1,1,1,-6,-6,-1,-1,6,6,6,1]
private theorem k477_12 : ClosedSkeleton12 w477_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_13 : List Int := [1,1,-6,1,-6,-6,-1,-1,6,6,6,1]
private theorem k477_13 : ClosedSkeleton12 w477_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_14 : List Int := [6,-1,-1,-1,6,6,-1,-1,6,6,6,1]
private theorem k477_14 : ClosedSkeleton12 w477_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w477_15 : List Int := [6,1,1,1,6,6,-1,-1,6,6,6,1]
private theorem k477_15 : ClosedSkeleton12 w477_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket477 : List (List Int) := [w477_0,w477_1,w477_2,w477_3,w477_4,w477_5,w477_6,w477_7,w477_8,w477_9,w477_10,w477_11,w477_12,w477_13,w477_14,w477_15]
private theorem cov477 : dfaShardWords suffix477 6 = bucket477 := by decide +kernel
theorem close477 (v : List Int) (hv : v ∈ dfaShardWords suffix477 6) : ClosedSkeleton12 v := by
  rw [cov477] at hv
  simp only [bucket477,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k477_0
  · exact hv.symm ▸ k477_1
  · exact hv.symm ▸ k477_2
  · exact hv.symm ▸ k477_3
  · exact hv.symm ▸ k477_4
  · exact hv.symm ▸ k477_5
  · exact hv.symm ▸ k477_6
  · exact hv.symm ▸ k477_7
  · exact hv.symm ▸ k477_8
  · exact hv.symm ▸ k477_9
  · exact hv.symm ▸ k477_10
  · exact hv.symm ▸ k477_11
  · exact hv.symm ▸ k477_12
  · exact hv.symm ▸ k477_13
  · exact hv.symm ▸ k477_14
  · exact hv.symm ▸ k477_15
#print axioms close477
end AK3.Cost13.Batch
