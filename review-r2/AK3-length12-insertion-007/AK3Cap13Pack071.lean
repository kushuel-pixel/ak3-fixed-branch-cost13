import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix287 : List Int := [6,6,1,-6,1,1]
private def w287_0 : List Int := [-6,-6,-1,-1,-1,-1,6,6,1,-6,1,1]
private theorem k287_0 : ClosedSkeleton12 w287_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_1 : List Int := [-1,-6,-1,-1,-6,-1,6,6,1,-6,1,1]
private theorem k287_1 : ClosedSkeleton12 w287_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_2 : List Int := [-1,-1,-1,-6,-6,-1,6,6,1,-6,1,1]
private theorem k287_2 : ClosedSkeleton12 w287_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_3 : List Int := [1,1,1,-6,-6,-1,6,6,1,-6,1,1]
private theorem k287_3 : ClosedSkeleton12 w287_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_4 : List Int := [-6,-1,6,1,6,-1,6,6,1,-6,1,1]
private theorem k287_4 : ClosedSkeleton12 w287_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w287_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w287_4 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w287_4 28 (by decide +kernel))
private def w287_5 : List Int := [6,6,6,6,1,1,6,6,1,-6,1,1]
private theorem k287_5 : ClosedSkeleton12 w287_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_6 : List Int := [1,6,-1,-1,-6,1,6,6,1,-6,1,1]
private theorem k287_6 : ClosedSkeleton12 w287_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_7 : List Int := [-6,1,-6,1,6,1,6,6,1,-6,1,1]
private theorem k287_7 : ClosedSkeleton12 w287_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_8 : List Int := [6,-1,-1,-1,-1,6,6,6,1,-6,1,1]
private theorem k287_8 : ClosedSkeleton12 w287_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_9 : List Int := [-1,-6,1,-6,-1,6,6,6,1,-6,1,1]
private theorem k287_9 : ClosedSkeleton12 w287_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_10 : List Int := [1,6,1,-6,1,6,6,6,1,-6,1,1]
private theorem k287_10 : ClosedSkeleton12 w287_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w287_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w287_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w287_10 28 (by decide +kernel))
private def w287_11 : List Int := [-6,-6,1,1,6,6,6,6,1,-6,1,1]
private theorem k287_11 : ClosedSkeleton12 w287_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w287_12 : List Int := [6,1,1,6,6,6,6,6,1,-6,1,1]
private theorem k287_12 : ClosedSkeleton12 w287_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket287 : List (List Int) := [w287_0,w287_1,w287_2,w287_3,w287_4,w287_5,w287_6,w287_7,w287_8,w287_9,w287_10,w287_11,w287_12]
private theorem cov287 : dfaShardWords suffix287 6 = bucket287 := by decide +kernel
theorem close287 (v : List Int) (hv : v ∈ dfaShardWords suffix287 6) : ClosedSkeleton12 v := by
  rw [cov287] at hv
  simp only [bucket287,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k287_0
  · exact hv.symm ▸ k287_1
  · exact hv.symm ▸ k287_2
  · exact hv.symm ▸ k287_3
  · exact hv.symm ▸ k287_4
  · exact hv.symm ▸ k287_5
  · exact hv.symm ▸ k287_6
  · exact hv.symm ▸ k287_7
  · exact hv.symm ▸ k287_8
  · exact hv.symm ▸ k287_9
  · exact hv.symm ▸ k287_10
  · exact hv.symm ▸ k287_11
  · exact hv.symm ▸ k287_12
#print axioms close287
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix288 : List Int := [-1,-1,-6,-6,1,1]
private def w288_0 : List Int := [6,-1,-1,-1,6,-1,-1,-1,-6,-6,1,1]
private theorem k288_0 : ClosedSkeleton12 w288_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w288_1 : List Int := [6,1,1,1,6,-1,-1,-1,-6,-6,1,1]
private theorem k288_1 : ClosedSkeleton12 w288_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w288_2 : List Int := [1,1,1,1,1,-6,-1,-1,-6,-6,1,1]
private theorem k288_2 : ClosedSkeleton12 w288_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w288_3 : List Int := [6,6,-1,-6,-6,-6,-1,-1,-6,-6,1,1]
private theorem k288_3 : ClosedSkeleton12 w288_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w288_4 : List Int := [6,6,-1,6,6,6,-1,-1,-6,-6,1,1]
private theorem k288_4 : ClosedSkeleton12 w288_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w288_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w288_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w288_4 28 (by decide +kernel))
private def w288_5 : List Int := [-1,6,6,6,6,6,-1,-1,-6,-6,1,1]
private theorem k288_5 : ClosedSkeleton12 w288_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w288_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w288_5 28 (by decide +kernel))
def bucket288 : List (List Int) := [w288_0,w288_1,w288_2,w288_3,w288_4,w288_5]
private theorem cov288 : dfaShardWords suffix288 6 = bucket288 := by decide +kernel
theorem close288 (v : List Int) (hv : v ∈ dfaShardWords suffix288 6) : ClosedSkeleton12 v := by
  rw [cov288] at hv
  simp only [bucket288,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k288_0
  · exact hv.symm ▸ k288_1
  · exact hv.symm ▸ k288_2
  · exact hv.symm ▸ k288_3
  · exact hv.symm ▸ k288_4
  · exact hv.symm ▸ k288_5
#print axioms close288
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix289 : List Int := [-6,-1,-6,-6,1,1]
private def w289_0 : List Int := [-6,1,-6,-6,-1,-1,-6,-1,-6,-6,1,1]
private theorem k289_0 : ClosedSkeleton12 w289_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w289_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w289_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_0 28 (by decide +kernel))
private def w289_1 : List Int := [-1,-6,-1,6,-1,-1,-6,-1,-6,-6,1,1]
private theorem k289_1 : ClosedSkeleton12 w289_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_2 : List Int := [-6,-1,-1,-6,-6,-1,-6,-1,-6,-6,1,1]
private theorem k289_2 : ClosedSkeleton12 w289_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_3 : List Int := [6,6,-1,-1,6,-1,-6,-1,-6,-6,1,1]
private theorem k289_3 : ClosedSkeleton12 w289_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_4 : List Int := [-1,6,6,-1,6,-1,-6,-1,-6,-6,1,1]
private theorem k289_4 : ClosedSkeleton12 w289_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_5 : List Int := [-6,1,-6,-6,1,1,-6,-1,-6,-6,1,1]
private theorem k289_5 : ClosedSkeleton12 w289_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_6 : List Int := [-1,-6,-1,6,1,1,-6,-1,-6,-6,1,1]
private theorem k289_6 : ClosedSkeleton12 w289_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_7 : List Int := [-6,-1,-1,-6,-6,1,-6,-1,-6,-6,1,1]
private theorem k289_7 : ClosedSkeleton12 w289_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_8 : List Int := [6,6,-1,-1,6,1,-6,-1,-6,-6,1,1]
private theorem k289_8 : ClosedSkeleton12 w289_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w289_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w289_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w289_8 28 (by decide +kernel))
private def w289_9 : List Int := [-1,6,6,-1,6,1,-6,-1,-6,-6,1,1]
private theorem k289_9 : ClosedSkeleton12 w289_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_10 : List Int := [-6,-6,1,-6,-1,-6,-6,-1,-6,-6,1,1]
private theorem k289_10 : ClosedSkeleton12 w289_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_11 : List Int := [6,1,-6,1,1,-6,-6,-1,-6,-6,1,1]
private theorem k289_11 : ClosedSkeleton12 w289_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w289_12 : List Int := [1,1,-6,-1,-6,-6,-6,-1,-6,-6,1,1]
private theorem k289_12 : ClosedSkeleton12 w289_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w289_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w289_12 28 (by decide +kernel))
def bucket289 : List (List Int) := [w289_0,w289_1,w289_2,w289_3,w289_4,w289_5,w289_6,w289_7,w289_8,w289_9,w289_10,w289_11,w289_12]
private theorem cov289 : dfaShardWords suffix289 6 = bucket289 := by decide +kernel
theorem close289 (v : List Int) (hv : v ∈ dfaShardWords suffix289 6) : ClosedSkeleton12 v := by
  rw [cov289] at hv
  simp only [bucket289,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k289_0
  · exact hv.symm ▸ k289_1
  · exact hv.symm ▸ k289_2
  · exact hv.symm ▸ k289_3
  · exact hv.symm ▸ k289_4
  · exact hv.symm ▸ k289_5
  · exact hv.symm ▸ k289_6
  · exact hv.symm ▸ k289_7
  · exact hv.symm ▸ k289_8
  · exact hv.symm ▸ k289_9
  · exact hv.symm ▸ k289_10
  · exact hv.symm ▸ k289_11
  · exact hv.symm ▸ k289_12
#print axioms close289
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix290 : List Int := [6,-1,-6,-6,1,1]
private def w290_0 : List Int := [-1,6,-1,-6,-1,-1,6,-1,-6,-6,1,1]
private theorem k290_0 : ClosedSkeleton12 w290_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_1 : List Int := [1,6,-1,6,-1,-1,6,-1,-6,-6,1,1]
private theorem k290_1 : ClosedSkeleton12 w290_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_2 : List Int := [-6,-6,-1,-1,-6,-1,6,-1,-6,-6,1,1]
private theorem k290_2 : ClosedSkeleton12 w290_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_3 : List Int := [1,-6,-6,1,6,-1,6,-1,-6,-6,1,1]
private theorem k290_3 : ClosedSkeleton12 w290_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_4 : List Int := [6,-1,-1,6,6,-1,6,-1,-6,-6,1,1]
private theorem k290_4 : ClosedSkeleton12 w290_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w290_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w290_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_4 28 (by decide +kernel))
private def w290_5 : List Int := [1,6,1,6,1,1,6,-1,-6,-6,1,1]
private theorem k290_5 : ClosedSkeleton12 w290_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_6 : List Int := [6,1,6,6,1,1,6,-1,-6,-6,1,1]
private theorem k290_6 : ClosedSkeleton12 w290_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_7 : List Int := [-1,-6,-6,-1,-6,1,6,-1,-6,-6,1,1]
private theorem k290_7 : ClosedSkeleton12 w290_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w290_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w290_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w290_7 28 (by decide +kernel))
private def w290_8 : List Int := [1,-6,-6,-1,6,1,6,-1,-6,-6,1,1]
private theorem k290_8 : ClosedSkeleton12 w290_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_9 : List Int := [-6,1,6,-1,-1,6,6,-1,-6,-6,1,1]
private theorem k290_9 : ClosedSkeleton12 w290_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_10 : List Int := [6,6,1,6,-1,6,6,-1,-6,-6,1,1]
private theorem k290_10 : ClosedSkeleton12 w290_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_11 : List Int := [-6,1,6,1,1,6,6,-1,-6,-6,1,1]
private theorem k290_11 : ClosedSkeleton12 w290_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_12 : List Int := [6,6,1,6,1,6,6,-1,-6,-6,1,1]
private theorem k290_12 : ClosedSkeleton12 w290_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w290_13 : List Int := [1,1,-6,-1,6,6,6,-1,-6,-6,1,1]
private theorem k290_13 : ClosedSkeleton12 w290_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket290 : List (List Int) := [w290_0,w290_1,w290_2,w290_3,w290_4,w290_5,w290_6,w290_7,w290_8,w290_9,w290_10,w290_11,w290_12,w290_13]
private theorem cov290 : dfaShardWords suffix290 6 = bucket290 := by decide +kernel
theorem close290 (v : List Int) (hv : v ∈ dfaShardWords suffix290 6) : ClosedSkeleton12 v := by
  rw [cov290] at hv
  simp only [bucket290,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k290_0
  · exact hv.symm ▸ k290_1
  · exact hv.symm ▸ k290_2
  · exact hv.symm ▸ k290_3
  · exact hv.symm ▸ k290_4
  · exact hv.symm ▸ k290_5
  · exact hv.symm ▸ k290_6
  · exact hv.symm ▸ k290_7
  · exact hv.symm ▸ k290_8
  · exact hv.symm ▸ k290_9
  · exact hv.symm ▸ k290_10
  · exact hv.symm ▸ k290_11
  · exact hv.symm ▸ k290_12
  · exact hv.symm ▸ k290_13
#print axioms close290
end AK3.Cost13.Batch
