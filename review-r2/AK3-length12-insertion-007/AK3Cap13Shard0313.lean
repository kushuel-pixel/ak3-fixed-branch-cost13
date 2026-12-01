import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix313 : List Int := [1,6,1,6,1,1]
private def w313_0 : List Int := [-6,-1,6,6,1,1,1,6,1,6,1,1]
private theorem k313_0 : ClosedSkeleton12 w313_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_1 : List Int := [-1,-6,-6,1,-6,1,1,6,1,6,1,1]
private theorem k313_1 : ClosedSkeleton12 w313_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_2 : List Int := [-1,-6,-6,1,6,1,1,6,1,6,1,1]
private theorem k313_2 : ClosedSkeleton12 w313_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_3 : List Int := [6,1,6,-1,-1,-6,1,6,1,6,1,1]
private theorem k313_3 : ClosedSkeleton12 w313_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_4 : List Int := [-6,-6,1,6,1,-6,1,6,1,6,1,1]
private theorem k313_4 : ClosedSkeleton12 w313_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_5 : List Int := [-1,6,-1,-6,-6,-6,1,6,1,6,1,1]
private theorem k313_5 : ClosedSkeleton12 w313_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_6 : List Int := [6,1,-6,-1,-1,6,1,6,1,6,1,1]
private theorem k313_6 : ClosedSkeleton12 w313_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_7 : List Int := [6,6,1,-6,-1,6,1,6,1,6,1,1]
private theorem k313_7 : ClosedSkeleton12 w313_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_8 : List Int := [-6,1,-6,1,1,6,1,6,1,6,1,1]
private theorem k313_8 : ClosedSkeleton12 w313_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_9 : List Int := [-6,-6,1,-6,1,6,1,6,1,6,1,1]
private theorem k313_9 : ClosedSkeleton12 w313_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_10 : List Int := [-1,-1,6,-1,6,6,1,6,1,6,1,1]
private theorem k313_10 : ClosedSkeleton12 w313_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w313_10 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w313_10 10 gates3 roots3) links3 = false
    have hp : readPairs w313_10 10 gates3 roots3 = [(code 11,code 7),(code 6,code 19),(code 59,code 40),(code 19,code 31),(code 51,code 51),(code 13,code 59),(code 41,code 1),(code 28,code 4),(code 11,code 7),(code 4,code 25),(code 22,code 22),(code 43,code 11),(code 59,code 40),(code 37,code 39),(code 41,code 1),(code 39,code 36),(code 5,code 5),(code 30,code 41)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w313_10 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w313_10 22 gates3 roots3) links3 = false
    have hp : readPairs w313_10 22 gates3 roots3 = [(code 47,code 7),(code 36,code 23),(code 40,code 40),(code 13,code 40),(code 50,code 51),(code 50,code 0),(code 8,code 1),(code 31,code 44),(code 7,code 7),(code 43,code 7),(code 46,code 22),(code 46,code 0),(code 53,code 40),(code 25,code 57),(code 1,code 1),(code 30,code 1),(code 32,code 5),(code 32,code 0)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w313_10 28 (by decide +kernel))
private def w313_11 : List Int := [-1,6,-1,6,6,6,1,6,1,6,1,1]
private theorem k313_11 : ClosedSkeleton12 w313_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w313_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w313_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w313_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w313_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w313_11 28 (by decide +kernel))
def bucket313 : List (List Int) := [w313_0,w313_1,w313_2,w313_3,w313_4,w313_5,w313_6,w313_7,w313_8,w313_9,w313_10,w313_11]
private theorem cov313 : dfaShardWords suffix313 6 = bucket313 := by decide +kernel
theorem close313 (v : List Int) (hv : v ∈ dfaShardWords suffix313 6) : ClosedSkeleton12 v := by
  rw [cov313] at hv
  simp only [bucket313,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k313_0
  · exact hv.symm ▸ k313_1
  · exact hv.symm ▸ k313_2
  · exact hv.symm ▸ k313_3
  · exact hv.symm ▸ k313_4
  · exact hv.symm ▸ k313_5
  · exact hv.symm ▸ k313_6
  · exact hv.symm ▸ k313_7
  · exact hv.symm ▸ k313_8
  · exact hv.symm ▸ k313_9
  · exact hv.symm ▸ k313_10
  · exact hv.symm ▸ k313_11
#print axioms close313
end AK3.Cost13.Batch
