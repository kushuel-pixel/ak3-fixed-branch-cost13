import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix655 : List Int := [1,6,-1,-1,-6,-6]
private def w655_0 : List Int := [-6,-1,-1,-6,1,1,1,6,-1,-1,-6,-6]
private theorem k655_0 : ClosedSkeleton12 w655_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_1 : List Int := [6,-1,-6,-1,-6,1,1,6,-1,-1,-6,-6]
private theorem k655_1 : ClosedSkeleton12 w655_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_2 : List Int := [6,-1,6,-1,-6,1,1,6,-1,-1,-6,-6]
private theorem k655_2 : ClosedSkeleton12 w655_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_2 28 (by decide +kernel))
private def w655_3 : List Int := [1,6,-1,-1,6,1,1,6,-1,-1,-6,-6]
private theorem k655_3 : ClosedSkeleton12 w655_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_4 : List Int := [-6,-6,1,6,6,1,1,6,-1,-1,-6,-6]
private theorem k655_4 : ClosedSkeleton12 w655_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_4 28 (by decide +kernel))
private def w655_5 : List Int := [-6,-1,6,6,-1,-6,1,6,-1,-1,-6,-6]
private theorem k655_5 : ClosedSkeleton12 w655_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w655_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w655_5 28 (by decide +kernel))
private def w655_6 : List Int := [1,1,6,1,1,-6,1,6,-1,-1,-6,-6]
private theorem k655_6 : ClosedSkeleton12 w655_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_7 : List Int := [-1,6,1,-6,1,-6,1,6,-1,-1,-6,-6]
private theorem k655_7 : ClosedSkeleton12 w655_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_8 : List Int := [-1,6,1,6,1,-6,1,6,-1,-1,-6,-6]
private theorem k655_8 : ClosedSkeleton12 w655_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_9 : List Int := [1,-6,-6,-1,-6,-6,1,6,-1,-1,-6,-6]
private theorem k655_9 : ClosedSkeleton12 w655_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_10 : List Int := [1,-6,-1,-6,-1,6,1,6,-1,-1,-6,-6]
private theorem k655_10 : ClosedSkeleton12 w655_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_11 : List Int := [1,-6,1,-6,-1,6,1,6,-1,-1,-6,-6]
private theorem k655_11 : ClosedSkeleton12 w655_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_12 : List Int := [-1,-1,6,1,1,6,1,6,-1,-1,-6,-6]
private theorem k655_12 : ClosedSkeleton12 w655_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_13 : List Int := [6,1,-6,-6,1,6,1,6,-1,-1,-6,-6]
private theorem k655_13 : ClosedSkeleton12 w655_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w655_14 : List Int := [-1,-6,-6,-1,6,6,1,6,-1,-1,-6,-6]
private theorem k655_14 : ClosedSkeleton12 w655_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket655 : List (List Int) := [w655_0,w655_1,w655_2,w655_3,w655_4,w655_5,w655_6,w655_7,w655_8,w655_9,w655_10,w655_11,w655_12,w655_13,w655_14]
private theorem cov655 : dfaShardWords suffix655 6 = bucket655 := by decide +kernel
theorem close655 (v : List Int) (hv : v ∈ dfaShardWords suffix655 6) : ClosedSkeleton12 v := by
  rw [cov655] at hv
  simp only [bucket655,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k655_0
  · exact hv.symm ▸ k655_1
  · exact hv.symm ▸ k655_2
  · exact hv.symm ▸ k655_3
  · exact hv.symm ▸ k655_4
  · exact hv.symm ▸ k655_5
  · exact hv.symm ▸ k655_6
  · exact hv.symm ▸ k655_7
  · exact hv.symm ▸ k655_8
  · exact hv.symm ▸ k655_9
  · exact hv.symm ▸ k655_10
  · exact hv.symm ▸ k655_11
  · exact hv.symm ▸ k655_12
  · exact hv.symm ▸ k655_13
  · exact hv.symm ▸ k655_14
#print axioms close655
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix656 : List Int := [6,6,-1,-1,-6,-6]
private def w656_0 : List Int := [-6,1,6,-1,-1,-1,6,6,-1,-1,-6,-6]
private theorem k656_0 : ClosedSkeleton12 w656_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_1 : List Int := [6,6,1,6,-1,-1,6,6,-1,-1,-6,-6]
private theorem k656_1 : ClosedSkeleton12 w656_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_2 : List Int := [-1,-6,-1,-6,-6,-1,6,6,-1,-1,-6,-6]
private theorem k656_2 : ClosedSkeleton12 w656_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_3 : List Int := [1,1,-6,-1,6,-1,6,6,-1,-1,-6,-6]
private theorem k656_3 : ClosedSkeleton12 w656_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_4 : List Int := [-6,1,6,1,1,1,6,6,-1,-1,-6,-6]
private theorem k656_4 : ClosedSkeleton12 w656_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_5 : List Int := [6,6,1,6,1,1,6,6,-1,-1,-6,-6]
private theorem k656_5 : ClosedSkeleton12 w656_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_6 : List Int := [-1,-6,-1,-6,-6,1,6,6,-1,-1,-6,-6]
private theorem k656_6 : ClosedSkeleton12 w656_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w656_6 4 gates3 roots3) links3 = false
    have hp : readPairs w656_6 4 gates3 roots3 = [(code 15,code 7),(code 21,code 21),(code 52,code 30),(code 12,code 22),(code 18,code 2),(code 41,code 29),(code 15,code 1),(code 17,code 17),(code 10,code 13),(code 3,code 5),(code 16,code 52),(code 59,code 49),(code 15,code 40),(code 54,code 54),(code 2,code 43),(code 27,code 51),(code 42,code 10),(code 11,code 9)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w656_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w656_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w656_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w656_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w656_7 : List Int := [1,1,-6,-1,6,1,6,6,-1,-1,-6,-6]
private theorem k656_7 : ClosedSkeleton12 w656_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_8 : List Int := [1,1,6,6,-1,6,6,6,-1,-1,-6,-6]
private theorem k656_8 : ClosedSkeleton12 w656_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_9 : List Int := [-1,6,6,1,1,6,6,6,-1,-1,-6,-6]
private theorem k656_9 : ClosedSkeleton12 w656_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_10 : List Int := [-6,-6,-6,-6,1,6,6,6,-1,-1,-6,-6]
private theorem k656_10 : ClosedSkeleton12 w656_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_11 : List Int := [6,1,-6,-1,6,6,6,6,-1,-1,-6,-6]
private theorem k656_11 : ClosedSkeleton12 w656_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket656 : List (List Int) := [w656_0,w656_1,w656_2,w656_3,w656_4,w656_5,w656_6,w656_7,w656_8,w656_9,w656_10,w656_11]
private theorem cov656 : dfaShardWords suffix656 6 = bucket656 := by decide +kernel
theorem close656 (v : List Int) (hv : v ∈ dfaShardWords suffix656 6) : ClosedSkeleton12 v := by
  rw [cov656] at hv
  simp only [bucket656,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k656_0
  · exact hv.symm ▸ k656_1
  · exact hv.symm ▸ k656_2
  · exact hv.symm ▸ k656_3
  · exact hv.symm ▸ k656_4
  · exact hv.symm ▸ k656_5
  · exact hv.symm ▸ k656_6
  · exact hv.symm ▸ k656_7
  · exact hv.symm ▸ k656_8
  · exact hv.symm ▸ k656_9
  · exact hv.symm ▸ k656_10
  · exact hv.symm ▸ k656_11
#print axioms close656
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix657 : List Int := [-1,-1,-6,-1,-6,-6]
private def w657_0 : List Int := [1,-6,-1,6,-1,-1,-1,-1,-6,-1,-6,-6]
private theorem k657_0 : ClosedSkeleton12 w657_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_1 : List Int := [1,-6,1,6,-1,-1,-1,-1,-6,-1,-6,-6]
private theorem k657_1 : ClosedSkeleton12 w657_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w657_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w657_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_1 28 (by decide +kernel))
private def w657_2 : List Int := [-1,6,6,1,6,-1,-1,-1,-6,-1,-6,-6]
private theorem k657_2 : ClosedSkeleton12 w657_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_3 : List Int := [-1,6,-1,-1,-1,-6,-1,-1,-6,-1,-6,-6]
private theorem k657_3 : ClosedSkeleton12 w657_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_4 : List Int := [-1,6,1,1,1,-6,-1,-1,-6,-1,-6,-6]
private theorem k657_4 : ClosedSkeleton12 w657_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_5 : List Int := [-1,-6,-1,-1,-1,6,-1,-1,-6,-1,-6,-6]
private theorem k657_5 : ClosedSkeleton12 w657_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_6 : List Int := [-1,-1,-1,-6,-1,6,-1,-1,-6,-1,-6,-6]
private theorem k657_6 : ClosedSkeleton12 w657_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w657_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w657_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w657_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w657_6 28 (by decide +kernel))
private def w657_7 : List Int := [1,1,1,-6,-1,6,-1,-1,-6,-1,-6,-6]
private theorem k657_7 : ClosedSkeleton12 w657_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_8 : List Int := [-1,-6,1,1,1,6,-1,-1,-6,-1,-6,-6]
private theorem k657_8 : ClosedSkeleton12 w657_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w657_9 : List Int := [-6,-1,6,6,6,6,-1,-1,-6,-1,-6,-6]
private theorem k657_9 : ClosedSkeleton12 w657_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket657 : List (List Int) := [w657_0,w657_1,w657_2,w657_3,w657_4,w657_5,w657_6,w657_7,w657_8,w657_9]
private theorem cov657 : dfaShardWords suffix657 6 = bucket657 := by decide +kernel
theorem close657 (v : List Int) (hv : v ∈ dfaShardWords suffix657 6) : ClosedSkeleton12 v := by
  rw [cov657] at hv
  simp only [bucket657,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k657_0
  · exact hv.symm ▸ k657_1
  · exact hv.symm ▸ k657_2
  · exact hv.symm ▸ k657_3
  · exact hv.symm ▸ k657_4
  · exact hv.symm ▸ k657_5
  · exact hv.symm ▸ k657_6
  · exact hv.symm ▸ k657_7
  · exact hv.symm ▸ k657_8
  · exact hv.symm ▸ k657_9
#print axioms close657
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix658 : List Int := [-6,-1,-6,-1,-6,-6]
private def w658_0 : List Int := [1,-6,-6,-1,-1,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_0 : ClosedSkeleton12 w658_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_1 : List Int := [-6,1,-6,1,-6,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_1 : ClosedSkeleton12 w658_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_2 : List Int := [-6,-6,1,-6,-6,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_2 : ClosedSkeleton12 w658_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w658_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_2 28 (by decide +kernel))
private def w658_3 : List Int := [6,-1,-6,-1,6,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_3 : ClosedSkeleton12 w658_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_4 : List Int := [6,-1,6,-1,6,-1,-6,-1,-6,-1,-6,-6]
private theorem k658_4 : ClosedSkeleton12 w658_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_5 : List Int := [1,-6,-6,1,1,1,-6,-1,-6,-1,-6,-6]
private theorem k658_5 : ClosedSkeleton12 w658_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_6 : List Int := [6,-1,-1,6,1,1,-6,-1,-6,-1,-6,-6]
private theorem k658_6 : ClosedSkeleton12 w658_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_7 : List Int := [-6,1,-6,-1,-6,1,-6,-1,-6,-1,-6,-6]
private theorem k658_7 : ClosedSkeleton12 w658_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_8 : List Int := [6,1,-6,1,-6,1,-6,-1,-6,-1,-6,-6]
private theorem k658_8 : ClosedSkeleton12 w658_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w658_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w658_8 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w658_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_8 28 (by decide +kernel))
private def w658_9 : List Int := [-6,-1,-6,-1,6,1,-6,-1,-6,-1,-6,-6]
private theorem k658_9 : ClosedSkeleton12 w658_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_10 : List Int := [-1,6,1,1,6,1,-6,-1,-6,-1,-6,-6]
private theorem k658_10 : ClosedSkeleton12 w658_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_11 : List Int := [-1,-1,-6,-1,-1,-6,-6,-1,-6,-1,-6,-6]
private theorem k658_11 : ClosedSkeleton12 w658_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w658_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w658_11 28 (by decide +kernel))
private def w658_12 : List Int := [-1,-1,-6,1,1,-6,-6,-1,-6,-1,-6,-6]
private theorem k658_12 : ClosedSkeleton12 w658_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w658_13 : List Int := [1,1,1,1,-6,-6,-6,-1,-6,-1,-6,-6]
private theorem k658_13 : ClosedSkeleton12 w658_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket658 : List (List Int) := [w658_0,w658_1,w658_2,w658_3,w658_4,w658_5,w658_6,w658_7,w658_8,w658_9,w658_10,w658_11,w658_12,w658_13]
private theorem cov658 : dfaShardWords suffix658 6 = bucket658 := by decide +kernel
theorem close658 (v : List Int) (hv : v ∈ dfaShardWords suffix658 6) : ClosedSkeleton12 v := by
  rw [cov658] at hv
  simp only [bucket658,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k658_0
  · exact hv.symm ▸ k658_1
  · exact hv.symm ▸ k658_2
  · exact hv.symm ▸ k658_3
  · exact hv.symm ▸ k658_4
  · exact hv.symm ▸ k658_5
  · exact hv.symm ▸ k658_6
  · exact hv.symm ▸ k658_7
  · exact hv.symm ▸ k658_8
  · exact hv.symm ▸ k658_9
  · exact hv.symm ▸ k658_10
  · exact hv.symm ▸ k658_11
  · exact hv.symm ▸ k658_12
  · exact hv.symm ▸ k658_13
#print axioms close658
end AK3.Cost13.Batch
