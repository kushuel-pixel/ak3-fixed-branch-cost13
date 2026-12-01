import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix839 : List Int := [6,-1,-1,-6,1,6]
private def w839_0 : List Int := [-6,-6,-6,-6,-1,-1,6,-1,-1,-6,1,6]
private theorem k839_0 : ClosedSkeleton12 w839_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_1 : List Int := [-1,-6,-6,-6,-6,-1,6,-1,-1,-6,1,6]
private theorem k839_1 : ClosedSkeleton12 w839_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w839_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_1 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w839_1 16 gates3 roots3) links3 = false
    have hp : readPairs w839_1 16 gates3 roots3 = [(code 29,code 19),(code 9,code 56),(code 7,code 14),(code 46,code 14),(code 12,code 15),(code 38,code 23),(code 49,code 4),(code 29,code 45),(code 1,code 55),(code 32,code 55),(code 3,code 15),(code 58,code 44),(code 9,code 39),(code 49,code 20),(code 40,code 33),(code 50,code 33),(code 27,code 15),(code 35,code 57)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w839_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_1 28 (by decide +kernel))
private def w839_2 : List Int := [6,6,1,1,1,1,6,-1,-1,-6,1,6]
private theorem k839_2 : ClosedSkeleton12 w839_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w839_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w839_2 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w839_2 28 (by decide +kernel))
private def w839_3 : List Int := [1,1,6,6,1,1,6,-1,-1,-6,1,6]
private theorem k839_3 : ClosedSkeleton12 w839_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_4 : List Int := [-6,-1,6,1,-6,1,6,-1,-1,-6,1,6]
private theorem k839_4 : ClosedSkeleton12 w839_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_5 : List Int := [6,-1,-6,1,6,1,6,-1,-1,-6,1,6]
private theorem k839_5 : ClosedSkeleton12 w839_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_6 : List Int := [6,-1,6,1,6,1,6,-1,-1,-6,1,6]
private theorem k839_6 : ClosedSkeleton12 w839_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_7 : List Int := [-1,-1,-1,6,6,1,6,-1,-1,-6,1,6]
private theorem k839_7 : ClosedSkeleton12 w839_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_8 : List Int := [1,1,1,6,6,1,6,-1,-1,-6,1,6]
private theorem k839_8 : ClosedSkeleton12 w839_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w839_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w839_8 28 (by decide +kernel))
private def w839_9 : List Int := [1,6,1,6,-1,6,6,-1,-1,-6,1,6]
private theorem k839_9 : ClosedSkeleton12 w839_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_10 : List Int := [6,1,6,6,-1,6,6,-1,-1,-6,1,6]
private theorem k839_10 : ClosedSkeleton12 w839_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_11 : List Int := [-1,6,-1,-6,1,6,6,-1,-1,-6,1,6]
private theorem k839_11 : ClosedSkeleton12 w839_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_12 : List Int := [1,6,-1,6,1,6,6,-1,-1,-6,1,6]
private theorem k839_12 : ClosedSkeleton12 w839_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w839_13 : List Int := [-6,-1,-1,6,6,6,6,-1,-1,-6,1,6]
private theorem k839_13 : ClosedSkeleton12 w839_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket839 : List (List Int) := [w839_0,w839_1,w839_2,w839_3,w839_4,w839_5,w839_6,w839_7,w839_8,w839_9,w839_10,w839_11,w839_12,w839_13]
private theorem cov839 : dfaShardWords suffix839 6 = bucket839 := by decide +kernel
theorem close839 (v : List Int) (hv : v ∈ dfaShardWords suffix839 6) : ClosedSkeleton12 v := by
  rw [cov839] at hv
  simp only [bucket839,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k839_0
  · exact hv.symm ▸ k839_1
  · exact hv.symm ▸ k839_2
  · exact hv.symm ▸ k839_3
  · exact hv.symm ▸ k839_4
  · exact hv.symm ▸ k839_5
  · exact hv.symm ▸ k839_6
  · exact hv.symm ▸ k839_7
  · exact hv.symm ▸ k839_8
  · exact hv.symm ▸ k839_9
  · exact hv.symm ▸ k839_10
  · exact hv.symm ▸ k839_11
  · exact hv.symm ▸ k839_12
  · exact hv.symm ▸ k839_13
#print axioms close839
end AK3.Cost13.Batch
